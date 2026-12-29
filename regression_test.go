package main

import (
	"context"
	"crypto/ecdsa"
	"crypto/elliptic"
	"crypto/rand"
	"crypto/tls"
	"crypto/x509"
	"crypto/x509/pkix"
	"database/sql"
	"database/sql/driver"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"math/big"
	"net"
	"os"
	"strings"
	"sync"
	"testing"
	"time"

	"github.com/sijms/go-ora/v2/configurations"
	"github.com/sijms/go-ora/v2/network"
)

// --- Minimal in-memory database/sql/driver mock (no external DB) ---

type mockCall struct {
	op    string
	query string
	args  []driver.NamedValue
}

type mockDBState struct {
	mu       sync.Mutex
	calls    []mockCall
	begins   int
	commits  int
	rollback int
	onQuery  func(query string, args []driver.NamedValue) (driver.Rows, error)
	onExec   func(query string, args []driver.NamedValue) (driver.Result, error)
}

func (m *mockDBState) record(op, query string, args []driver.NamedValue) {
	m.mu.Lock()
	defer m.mu.Unlock()
	cp := make([]driver.NamedValue, len(args))
	copy(cp, args)
	m.calls = append(m.calls, mockCall{op: op, query: query, args: cp})
}

type mockConnector struct{ state *mockDBState }

func (c *mockConnector) Connect(context.Context) (driver.Conn, error) {
	return &mockConn{state: c.state}, nil
}
func (c *mockConnector) Driver() driver.Driver { return mockSQLDriver{} }

type mockSQLDriver struct{}

func (mockSQLDriver) Open(string) (driver.Conn, error) { return nil, errors.New("use OpenDB") }

type mockConn struct{ state *mockDBState }

func (c *mockConn) Prepare(string) (driver.Stmt, error) { return nil, errors.New("unused") }
func (c *mockConn) Close() error                        { return nil }
func (c *mockConn) Begin() (driver.Tx, error)           { return c.BeginTx(context.Background(), driver.TxOptions{}) }
func (c *mockConn) BeginTx(context.Context, driver.TxOptions) (driver.Tx, error) {
	c.state.mu.Lock()
	c.state.begins++
	c.state.mu.Unlock()
	return &mockTx{state: c.state}, nil
}
func (c *mockConn) CheckNamedValue(*driver.NamedValue) error { return nil }
func (c *mockConn) QueryContext(_ context.Context, query string, args []driver.NamedValue) (driver.Rows, error) {
	c.state.record("query", query, args)
	if c.state.onQuery != nil {
		return c.state.onQuery(query, args)
	}
	return newMockRows([]string{"V"}, nil), nil
}
func (c *mockConn) ExecContext(_ context.Context, query string, args []driver.NamedValue) (driver.Result, error) {
	c.state.record("exec", query, args)
	if c.state.onExec != nil {
		return c.state.onExec(query, args)
	}
	return driver.RowsAffected(0), nil
}

type mockTx struct{ state *mockDBState }

func (tx *mockTx) Commit() error {
	tx.state.mu.Lock()
	tx.state.commits++
	tx.state.mu.Unlock()
	return nil
}
func (tx *mockTx) Rollback() error {
	tx.state.mu.Lock()
	tx.state.rollback++
	tx.state.mu.Unlock()
	return nil
}

type mockRows struct {
	cols     []string
	colTypes []string
	data     [][]driver.Value
	idx      int
}

func newMockRows(cols []string, data [][]driver.Value) *mockRows {
	return &mockRows{cols: cols, data: data}
}

func (r *mockRows) Columns() []string { return r.cols }
func (r *mockRows) Close() error      { return nil }
func (r *mockRows) Next(dest []driver.Value) error {
	if r.idx >= len(r.data) {
		return io.EOF
	}
	copy(dest, r.data[r.idx])
	r.idx++
	return nil
}
func (r *mockRows) ColumnTypeDatabaseTypeName(index int) string {
	if index < len(r.colTypes) {
		return r.colTypes[index]
	}
	return "VARCHAR2"
}

func newMockSession(t *testing.T, user string, state *mockDBState) (*OracleDriver, string, *session) {
	t.Helper()
	db := sql.OpenDB(&mockConnector{state: state})
	db.SetMaxOpenConns(1)
	conn, err := db.Conn(context.Background())
	if err != nil {
		t.Fatal(err)
	}
	s := &session{
		db:           db,
		conn:         conn,
		user:         strings.ToUpper(user),
		autoCommit:   true,
		charsetCache: map[string][]int{},
	}
	t.Cleanup(func() { _ = s.close() })
	d := NewOracleDriver()
	d.sessions["c1"] = s
	return d, "c1", s
}

// --- Regression tests for all audit findings ---

func TestVersionAndAPISync(t *testing.T) {
	if DriverVersion != "0.1.10" {
		t.Fatalf("DriverVersion = %q, want 0.1.10", DriverVersion)
	}
	if APIVersion != "0.1.6" {
		t.Fatalf("APIVersion = %q, want 0.1.6", APIVersion)
	}
	raw, err := os.ReadFile("manifest.json")
	if err != nil {
		t.Fatal(err)
	}
	var m struct {
		Version    string `json:"version"`
		APIVersion string `json:"apiVersion"`
	}
	if err := json.Unmarshal(raw, &m); err != nil {
		t.Fatal(err)
	}
	if m.Version != "0.1.10" || m.APIVersion != "0.1.6" {
		t.Fatalf("manifest = %+v, want version=0.1.10 apiVersion=0.1.6", m)
	}
}

func TestConnectURLSpecialPasswordsAndEmptyPassword(t *testing.T) {
	base := ConnectionConfig{Kind: "oracle", Host: "db.example.com", Port: 1521, ServiceName: "orclpdb", User: " app_user "}

	// Empty or nil passwords must be rejected cleanly before touching go-ora.
	empty := ""
	for _, pw := range []*string{nil, &empty} {
		if _, err := connectURL(base, pw); err == nil || err.(*DatabaseError).Code != "invalidConfig" {
			t.Fatalf("expected invalidConfig for empty/nil password, got %v", err)
		}
	}

	// ORA-01005 maps to authenticationFailed as defense in depth.
	if e := connectError(network.NewOracleError(1005)); e.Code != "authenticationFailed" {
		t.Fatalf("ORA-01005 mapped to %+v, want authenticationFailed", e)
	}

	// Special characters & Unicode must round-trip intact through go-ora's ParseConfig.
	passwords := []string{
		"p@ss:word/1?2&3%4#5!6^7",
		"with spaces and %20 literal",
		"密码@:1/?&%#!^🚀",
		"@@@:::///???###",
		" ",
	}
	for _, connectBy := range []string{"", "serviceName", "sid"} {
		for _, sslMode := range []string{"", "disable", "prefer", "require"} {
			for _, pw := range passwords {
				cfg := base
				cfg.ConnectBy = connectBy
				cfg.SSLMode = sslMode
				p := pw
				dsn, err := connectURL(cfg, &p)
				if err != nil {
					t.Fatalf("connectURL(%+v, %q) failed: %v", cfg, pw, err)
				}
				parsed, err := configurations.ParseConfig(dsn)
				if err != nil {
					t.Fatalf("go-ora ParseConfig(%q) failed: %v", dsn, err)
				}
				if parsed.UserID != "app_user" {
					t.Fatalf("UserID = %q, want app_user (dsn=%q)", parsed.UserID, dsn)
				}
				if parsed.DatabaseInfo.Password != pw {
					t.Fatalf("Password = %q, want %q (dsn=%q)", parsed.DatabaseInfo.Password, pw, dsn)
				}
				if parsed.PrefetchRows != 1000 {
					t.Fatalf("PrefetchRows = %d, want 1000", parsed.PrefetchRows)
				}
				if connectBy == "sid" {
					if parsed.SID != "orclpdb" || parsed.ServiceName != "" {
						t.Fatalf("SID=%q ServiceName=%q", parsed.SID, parsed.ServiceName)
					}
				} else {
					if parsed.ServiceName != "orclpdb" || parsed.SID != "" {
						t.Fatalf("ServiceName=%q SID=%q", parsed.ServiceName, parsed.SID)
					}
				}
				wantSSL := sslMode == "prefer" || sslMode == "require"
				if parsed.SSL != wantSSL {
					t.Fatalf("sslMode=%q: parsed.SSL=%v want %v", sslMode, parsed.SSL, wantSSL)
				}
				if wantSSL && parsed.SSLVerify {
					t.Fatalf("sslMode=%q: expected SSLVerify=false", sslMode)
				}
			}
		}
	}

	// Empty sslMode must produce the exact same DSN as "disable".
	pw := "secret@1"
	dsnEmpty, err := connectURL(base, &pw)
	if err != nil {
		t.Fatal(err)
	}
	disabled := base
	disabled.SSLMode = "disable"
	dsnDisable, err := connectURL(disabled, &pw)
	if err != nil {
		t.Fatal(err)
	}
	if dsnEmpty != dsnDisable {
		t.Fatalf("sslMode '' DSN %q != 'disable' DSN %q", dsnEmpty, dsnDisable)
	}
}

func TestRedactSecretsWithAtAndPathQueryBounds(t *testing.T) {
	cases := []struct{ in, want string }{
		{
			in:   `parse "oracle://admin:p@ss@word@host:1521/orcl": invalid`,
			want: `parse "oracle://***@host:1521/orcl": invalid`,
		},
		{
			in:   `dial oracle://admin:a:b@c:d@host:1521?SID=orcl failed`,
			want: `dial oracle://***@host:1521?SID=orcl failed`,
		},
		{
			in:   `oracle://host:1521/orcl?email=user@example.com`,
			want: `oracle://host:1521/orcl?email=user@example.com`,
		},
		{
			in:   `oracle://host:1521/orcl contact admin@example.com`,
			want: `oracle://host:1521/orcl contact admin@example.com`,
		},
		{
			in:   `first oracle://u:p@1@h1:1521/s1 then oracle://u2:p@2@h2:1521?SID=s2`,
			want: `first oracle://***@h1:1521/s1 then oracle://***@h2:1521?SID=s2`,
		},
	}
	for _, tc := range cases {
		if got := redactSecrets(tc.in); got != tc.want {
			t.Errorf("redactSecrets(%q)\n got %q\nwant %q", tc.in, got, tc.want)
		}
	}
}

func makeSelfSignedTLSConfig(t *testing.T) *tls.Config {
	t.Helper()
	key, err := ecdsa.GenerateKey(elliptic.P256(), rand.Reader)
	if err != nil {
		t.Fatal(err)
	}
	tmpl := &x509.Certificate{
		SerialNumber: big.NewInt(1),
		Subject:      pkix.Name{CommonName: "127.0.0.1"},
		NotBefore:    time.Now().Add(-time.Hour),
		NotAfter:     time.Now().Add(time.Hour),
		KeyUsage:     x509.KeyUsageKeyEncipherment | x509.KeyUsageDigitalSignature,
		ExtKeyUsage:  []x509.ExtKeyUsage{x509.ExtKeyUsageServerAuth},
		IPAddresses:  []net.IP{net.ParseIP("127.0.0.1")},
	}
	der, err := x509.CreateCertificate(rand.Reader, tmpl, tmpl, &key.PublicKey, key)
	if err != nil {
		t.Fatal(err)
	}
	return &tls.Config{Certificates: []tls.Certificate{{Certificate: [][]byte{der}, PrivateKey: key}}}
}

func TestSSLPreferNoDowngradeOnOracleErrorAndFastTLSProbe(t *testing.T) {
	pw := "secret"

	t.Run("never downgrades on OracleError in prefer mode", func(t *testing.T) {
		oraCodes := []int{28000, 28001, 1045, 12514, 1017, 1005}
		for _, code := range oraCodes {
			cfg := ConnectionConfig{Kind: "oracle", Host: "db.local", Port: 2484, ServiceName: "orcl", User: "u", SSLMode: "prefer"}
			var dials []string
			_, err := openWith(cfg, &pw,
				func(string, int, time.Duration) error { return nil },
				func(dsn, _ string) (*session, error) {
					dials = append(dials, dsn)
					return nil, fmt.Errorf("oracle rejected: %w", network.NewOracleError(code))
				},
				150*time.Millisecond,
			)
			if err == nil {
				t.Fatalf("ORA-%05d: expected error", code)
			}
			if len(dials) != 1 || !strings.Contains(dials[0], "SSL=enable") {
				t.Fatalf("ORA-%05d downgraded to plaintext! dials=%v", code, dials)
			}
			dbErr := err.(*DatabaseError)
			if (code == 1017 || code == 1005) && dbErr.Code != "authenticationFailed" {
				t.Fatalf("ORA-%05d: code=%q want authenticationFailed", code, dbErr.Code)
			}
		}
	})

	t.Run("downgrades on transport error after TLS probe in prefer mode", func(t *testing.T) {
		cfg := ConnectionConfig{Kind: "oracle", Host: "db.local", Port: 1521, ServiceName: "orcl", User: "u", SSLMode: "prefer"}
		var dials []string
		want := &session{user: "U"}
		got, err := openWith(cfg, &pw,
			func(string, int, time.Duration) error { return nil },
			func(dsn, _ string) (*session, error) {
				dials = append(dials, dsn)
				if strings.Contains(dsn, "SSL=enable") {
					return nil, io.EOF
				}
				return want, nil
			},
			150*time.Millisecond,
		)
		if err != nil || got != want {
			t.Fatalf("got (%v, %v), want (%v, nil)", got, err, want)
		}
		if len(dials) != 2 || !strings.Contains(dials[0], "SSL=enable") || strings.Contains(dials[1], "SSL=enable") {
			t.Fatalf("unexpected dials: %v", dials)
		}
	})

	t.Run("silent plaintext TCP listener fails TLS probe fast without deadlock", func(t *testing.T) {
		var wg sync.WaitGroup
		silentProbe := func(host string, port int, timeout time.Duration) error {
			ctx, cancel := context.WithTimeout(context.Background(), timeout)
			defer cancel()
			return probeTLSWithDialer(ctx, host, fmt.Sprintf("%s:%d", host, port), func(context.Context, string, string) (net.Conn, error) {
				client, server := net.Pipe()
				wg.Add(1)
				go func() {
					defer wg.Done()
					defer server.Close()
					// Simulate plaintext TNS listener that reads ClientHello and waits silently for TNS bytes.
					_, _ = io.Copy(io.Discard, server)
				}()
				return client, nil
			})
		}

		// prefer mode: probe times out quickly and falls back to plaintext without invoking go-ora TLS.
		cfg := ConnectionConfig{Kind: "oracle", Host: "127.0.0.1", Port: 1521, ServiceName: "orcl", User: "u", SSLMode: "prefer"}
		start := time.Now()
		var dials []string
		want := &session{user: "U"}
		got, err := openWith(cfg, &pw, silentProbe, func(dsn, _ string) (*session, error) {
			dials = append(dials, dsn)
			return want, nil
		}, 150*time.Millisecond)
		elapsed := time.Since(start)
		if err != nil || got != want {
			t.Fatalf("prefer fallback failed: got (%v, %v)", got, err)
		}
		if elapsed > 2*time.Second {
			t.Fatalf("TLS probe deadlocked/too slow: %v", elapsed)
		}
		if len(dials) != 1 || strings.Contains(dials[0], "SSL=enable") {
			t.Fatalf("expected single plaintext dial after probe timeout, got %v", dials)
		}

		// require mode: probe times out quickly and NEVER calls plaintext dial.
		reqCfg := cfg
		reqCfg.SSLMode = "require"
		dials = nil
		start = time.Now()
		_, err = openWith(reqCfg, &pw, silentProbe, func(dsn, _ string) (*session, error) {
			dials = append(dials, dsn)
			return want, nil
		}, 150*time.Millisecond)
		if err == nil || err.(*DatabaseError).Code != "connectionFailed" {
			t.Fatalf("require mode expected connectionFailed, got %v", err)
		}
		if time.Since(start) > 2*time.Second {
			t.Fatalf("require TLS probe too slow")
		}
		if len(dials) != 0 {
			t.Fatalf("require mode must not dial after failed TLS probe: %v", dials)
		}
		wg.Wait()
	})

	t.Run("non-TLS plaintext response falls back immediately in prefer mode", func(t *testing.T) {
		var wg sync.WaitGroup
		var gotProbeErr error
		nonTLSProbe := func(host string, port int, timeout time.Duration) error {
			ctx, cancel := context.WithTimeout(context.Background(), timeout)
			defer cancel()
			gotProbeErr = probeTLSWithDialer(ctx, host, fmt.Sprintf("%s:%d", host, port), func(context.Context, string, string) (net.Conn, error) {
				client, server := net.Pipe()
				wg.Add(1)
				go func() {
					defer wg.Done()
					defer server.Close()
					buf := make([]byte, 4096)
					_, _ = server.Read(buf)
					_, _ = server.Write([]byte("TNS_REFUSE_PLAINTEXT\r\n"))
				}()
				return client, nil
			})
			return gotProbeErr
		}
		cfg := ConnectionConfig{Kind: "oracle", Host: "127.0.0.1", Port: 1521, ServiceName: "orcl", User: "u", SSLMode: "prefer"}
		start := time.Now()
		var dials []string
		want := &session{user: "U"}
		got, err := openWith(cfg, &pw, nonTLSProbe, func(dsn, _ string) (*session, error) {
			dials = append(dials, dsn)
			return want, nil
		}, time.Second)
		if err != nil || got != want {
			t.Fatalf("prefer fallback failed: %v", err)
		}
		var recErr tls.RecordHeaderError
		if !errors.As(gotProbeErr, &recErr) {
			t.Fatalf("expected tls.RecordHeaderError, got %T (%v)", gotProbeErr, gotProbeErr)
		}
		if time.Since(start) > 200*time.Millisecond {
			t.Fatalf("non-TLS response should fail immediately, took %v", time.Since(start))
		}
		if len(dials) != 1 || strings.Contains(dials[0], "SSL=enable") {
			t.Fatalf("expected plaintext fallback, got %v", dials)
		}
		wg.Wait()
	})

	t.Run("real TLS server passes probe and keeps TLS even on OracleError", func(t *testing.T) {
		tlsCfg := makeSelfSignedTLSConfig(t)
		var wg sync.WaitGroup
		realTLSProbe := func(host string, port int, timeout time.Duration) error {
			ctx, cancel := context.WithTimeout(context.Background(), timeout)
			defer cancel()
			return probeTLSWithDialer(ctx, host, fmt.Sprintf("%s:%d", host, port), func(context.Context, string, string) (net.Conn, error) {
				client, server := net.Pipe()
				wg.Add(1)
				go func() {
					defer wg.Done()
					defer server.Close()
					srv := tls.Server(server, tlsCfg)
					_ = srv.Handshake()
					_, _ = io.Copy(io.Discard, srv)
				}()
				return client, nil
			})
		}
		cfg := ConnectionConfig{Kind: "oracle", Host: "127.0.0.1", Port: 2484, ServiceName: "orcl", User: "u", SSLMode: "prefer"}
		var dials []string
		_, err := openWith(cfg, &pw, realTLSProbe, func(dsn, _ string) (*session, error) {
			dials = append(dials, dsn)
			return nil, network.NewOracleError(28000)
		}, time.Second)
		if err == nil || !strings.Contains(err.Error(), "28000") {
			t.Fatalf("expected ORA-28000, got %v", err)
		}
		if len(dials) != 1 || !strings.Contains(dials[0], "SSL=enable") {
			t.Fatalf("must not downgrade after real TLS probe + OracleError, dials=%v", dials)
		}
		wg.Wait()
	})

	t.Run("TCP dial error fails fast without redundant plaintext retry", func(t *testing.T) {
		cfg := ConnectionConfig{Kind: "oracle", Host: "127.0.0.1", Port: 1521, ServiceName: "orcl", User: "u", SSLMode: "prefer"}
		dialCalled := false
		_, err := openWith(cfg, &pw,
			func(string, int, time.Duration) error {
				return &net.OpError{Op: "dial", Net: "tcp", Err: errors.New("connection refused")}
			},
			func(string, string) (*session, error) {
				dialCalled = true
				return nil, errors.New("should not dial")
			},
			time.Second,
		)
		if err == nil || err.(*DatabaseError).Code != "connectionFailed" {
			t.Fatalf("expected connectionFailed, got %v", err)
		}
		if dialCalled {
			t.Fatal("must not retry plaintext when TCP dial itself failed")
		}
	})

	t.Run("empty and disable sslMode skip probe", func(t *testing.T) {
		for _, mode := range []string{"", "disable"} {
			cfg := ConnectionConfig{Kind: "oracle", Host: "db.local", Port: 1521, ServiceName: "orcl", User: "u", SSLMode: mode}
			probed := false
			var dials []string
			want := &session{user: "U"}
			got, err := openWith(cfg, &pw,
				func(string, int, time.Duration) error { probed = true; return nil },
				func(dsn, _ string) (*session, error) { dials = append(dials, dsn); return want, nil },
				time.Second,
			)
			if err != nil || got != want || probed || len(dials) != 1 || strings.Contains(dials[0], "SSL=enable") {
				t.Fatalf("mode=%q: err=%v probed=%v dials=%v", mode, err, probed, dials)
			}
		}
	})
}

func TestStatementNationalQQuotesTerminatorsAndAlterSession(t *testing.T) {
	// National Q-quote smuggling attempts must be caught as mutations.
	for _, smuggled := range []string{
		"SELECT nq'[']' FROM emp FOR UPDATE -- '",
		"SELECT NQ'[']' FROM emp FOR UPDATE -- '",
		"SELECT nQ'(')' FROM emp FOR UPDATE -- '",
		"SELECT Nq'<'>' FROM emp FOR UPDATE -- '",
		"SELECT nq'{'}' FROM emp FOR UPDATE -- '",
		"SELECT nq'!'!' FROM emp FOR UPDATE -- '",
	} {
		if !isMutation(smuggled) {
			t.Errorf("national Q-quote smuggling missed: %q", smuggled)
		}
	}

	// Legitimate national Q-quoted reads must stay non-mutation.
	for _, clean := range []string{
		"SELECT nq'[it's;ok]' FROM dual",
		"SELECT NQ'[DELETE FROM emp;]' FROM dual",
		"SELECT nQ'!DROP TABLE emp;!' FROM dual",
		"SELECT Nq'<UPDATE emp SET a=1;>' FROM dual",
		"SELECT nq'[]' FROM dual",
		"SELECT nq FROM dual",
	} {
		if isMutation(clean) {
			t.Errorf("false positive on legitimate national Q-quote read: %q", clean)
		}
	}

	// Repeated trailing semicolons must all be stripped.
	stripCases := map[string]string{
		"SELECT 1 FROM dual;;":              "SELECT 1 FROM dual",
		"SELECT 1 FROM dual;;;":             "SELECT 1 FROM dual",
		"SELECT 1 FROM dual; ; -- note":     "SELECT 1 FROM dual  -- note",
		"SELECT 1 FROM dual; /* ; */ ;":     "SELECT 1 FROM dual /* ; */",
		"SELECT nq'[a;b]' FROM dual;;":      "SELECT nq'[a;b]' FROM dual",
		"SELECT ';' FROM dual;;":            "SELECT ';' FROM dual",
		"BEGIN NULL; END;":                  "BEGIN NULL; END;",
		"SELECT 1 FROM dual; DROP TABLE t;": "SELECT 1 FROM dual; DROP TABLE t;",
	}
	for in, want := range stripCases {
		if got := stripTerminator(in); got != want {
			t.Errorf("stripTerminator(%q) = %q, want %q", in, got, want)
		}
	}

	// ALTER SESSION / ALTER SYSTEM must NOT be classified as DDL.
	ddlCases := map[string]bool{
		"ALTER SESSION SET NLS_DATE_FORMAT = 'YYYY-MM-DD'": false,
		"  /* comment */ alter session set current_schema = hr": false,
		"ALTER SYSTEM FLUSH SHARED_POOL":                        false,
		"alter system checkpoint":                               false,
		"ALTER TABLE emp ADD note VARCHAR2(10)":                 true,
		"CREATE TABLE emp (id NUMBER)":                          true,
		"DROP TABLE emp":                                        true,
		"TRUNCATE TABLE emp":                                    true,
	}
	for in, want := range ddlCases {
		if got := isDDL(in); got != want {
			t.Errorf("isDDL(%q) = %v, want %v", in, got, want)
		}
	}
}

func TestTransactionDDLImplicitCommitAndRowsAffectedGuard(t *testing.T) {
	state := &mockDBState{}
	d, id, s := newMockSession(t, "HR", state)

	if err := d.SetAutoCommit(id, false); err != nil {
		t.Fatal(err)
	}

	// 1. ALTER SESSION with no active transaction must NOT start one.
	state.onExec = func(string, []driver.NamedValue) (driver.Result, error) { return driver.RowsAffected(-1), nil }
	res, err := d.ExecuteQuery(id, QueryRequest{QueryID: "q0", SQL: "ALTER SESSION SET NLS_DATE_FORMAT = 'YYYY-MM-DD'", MaxRows: 10, AllowMutation: true})
	if err != nil {
		t.Fatal(err)
	}
	if res.InTransaction || state.begins != 0 {
		t.Fatalf("ALTER SESSION without tx should not start tx: inTx=%v begins=%d", res.InTransaction, state.begins)
	}
	if res.RowsAffected != nil {
		t.Fatalf("negative RowsAffected(-1) must become nil, got %v", *res.RowsAffected)
	}
	rawJSON, err := json.Marshal(res)
	if err != nil {
		t.Fatal(err)
	}
	if !strings.Contains(string(rawJSON), `"rowsAffected":null`) {
		t.Fatalf("expected null rowsAffected in JSON: %s", rawJSON)
	}

	// 2. DML starts a manual transaction.
	state.onExec = func(string, []driver.NamedValue) (driver.Result, error) { return driver.RowsAffected(1), nil }
	res, err = d.ExecuteQuery(id, QueryRequest{QueryID: "q1", SQL: "INSERT INTO t VALUES (1)", MaxRows: 10, AllowMutation: true})
	if err != nil || !res.InTransaction || res.RowsAffected == nil || *res.RowsAffected != 1 {
		t.Fatalf("INSERT result=%+v err=%v", res, err)
	}

	// 3. ALTER SESSION & ALTER SYSTEM during active tx must NOT commit or end s.tx.
	state.onExec = func(string, []driver.NamedValue) (driver.Result, error) { return driver.RowsAffected(0), nil }
	for _, stmt := range []string{"ALTER SESSION SET CURRENT_SCHEMA = HR", "ALTER SYSTEM FLUSH SHARED_POOL"} {
		res, err = d.ExecuteQuery(id, QueryRequest{QueryID: "q2", SQL: stmt, MaxRows: 10, AllowMutation: true})
		if err != nil {
			t.Fatalf("%s failed: %v", stmt, err)
		}
		if !res.InTransaction || !s.inTransaction() {
			t.Fatalf("%s prematurely ended transaction", stmt)
		}
		if state.commits != 0 {
			t.Fatalf("%s unexpectedly committed tx (commits=%d)", stmt, state.commits)
		}
		if res.RowsAffected == nil || *res.RowsAffected != 0 {
			t.Fatalf("zero RowsAffected should be preserved as 0, got %v", res.RowsAffected)
		}
	}

	// 4. Failed true DDL with OracleError clears s.tx because Oracle implicitly committed before executing DDL.
	state.onExec = func(string, []driver.NamedValue) (driver.Result, error) {
		return nil, &network.OracleError{ErrCode: 955, ErrMsg: "ORA-00955: name is already used by an existing object"}
	}
	_, err = d.ExecuteQuery(id, QueryRequest{QueryID: "q3", SQL: "CREATE TABLE t (a INT)", MaxRows: 10, AllowMutation: true})
	if err == nil {
		t.Fatal("expected ORA-00955 error")
	}
	dbErr := err.(*DatabaseError)
	if dbErr.SQLState == nil || *dbErr.SQLState != "ORA-00955" {
		t.Fatalf("unexpected error: %+v", dbErr)
	}
	if s.inTransaction() {
		t.Fatal("s.tx must be cleared after failed DDL with OracleError")
	}
	if state.commits != 1 {
		t.Fatalf("expected 1 tx.Commit() to clear driver tx state, got %d", state.commits)
	}

	// 5. Failed DDL with non-Oracle transport error must NOT assume Oracle implicit commit.
	state.onExec = func(string, []driver.NamedValue) (driver.Result, error) { return driver.RowsAffected(1), nil }
	if _, err := d.ExecuteQuery(id, QueryRequest{QueryID: "q4", SQL: "INSERT INTO t VALUES (2)", MaxRows: 10, AllowMutation: true}); err != nil {
		t.Fatal(err)
	}
	state.onExec = func(string, []driver.NamedValue) (driver.Result, error) { return nil, io.EOF }
	if _, err := d.ExecuteQuery(id, QueryRequest{QueryID: "q5", SQL: "DROP TABLE t", MaxRows: 10, AllowMutation: true}); err == nil {
		t.Fatal("expected io.EOF error")
	}
	if !s.inTransaction() {
		t.Fatal("non-Oracle transport failure should not clear s.tx via implicit commit")
	}
}

func TestMetadataQueriesDescribeListStatsCharsetAndWireTypes(t *testing.T) {
	t.Run("DescribeTable preserves RAW length and pushes pk predicates", func(t *testing.T) {
		state := &mockDBState{}
		var gotDescQuery string
		var gotDescArgs []driver.NamedValue
		state.onQuery = func(query string, args []driver.NamedValue) (driver.Rows, error) {
			if strings.Contains(query, "all_tab_columns") {
				gotDescQuery = query
				gotDescArgs = args
				return newMockRows(
					[]string{"C1", "C2", "C3", "C4", "C5", "C6", "C7", "C8", "C9"},
					[][]driver.Value{
						{"ID", "RAW", int64(16), nil, nil, "N", nil, int64(1), "uuid key"},
						{"NAME", "VARCHAR2", int64(64), nil, nil, "Y", nil, int64(0), nil},
					},
				), nil
			}
			return newMockRows([]string{"VIEW_NAME"}, nil), nil
		}
		d, id, _ := newMockSession(t, "HR", state)
		desc, err := d.DescribeTable(id, "HR", "EMP")
		if err != nil {
			t.Fatal(err)
		}
		if !strings.Contains(gotDescQuery, "CASE WHEN c.data_type = 'RAW' THEN c.data_length ELSE c.char_length END") {
			t.Fatalf("DescribeTable missing RAW length CASE: %s", gotDescQuery)
		}
		if !strings.Contains(gotDescQuery, "k.owner = :1 AND k.table_name = :2") {
			t.Fatalf("DescribeTable missing pushed pk predicates: %s", gotDescQuery)
		}
		if len(gotDescArgs) != 4 || gotDescArgs[0].Value != "HR" || gotDescArgs[1].Value != "EMP" || gotDescArgs[2].Value != "HR" || gotDescArgs[3].Value != "EMP" {
			t.Fatalf("unexpected DescribeTable bind args: %+v", gotDescArgs)
		}
		if len(desc.Columns) != 2 || desc.Columns[0].DataType != "RAW(16)" || !desc.Columns[0].PrimaryKey {
			t.Fatalf("unexpected columns: %+v", desc.Columns)
		}
	})

	t.Run("ListTables filters NULL flags and IOT_OVERFLOW", func(t *testing.T) {
		state := &mockDBState{}
		var gotQuery string
		state.onQuery = func(query string, _ []driver.NamedValue) (driver.Rows, error) {
			gotQuery = query
			return newMockRows([]string{"TABLE_NAME"}, [][]driver.Value{{"EMP"}}), nil
		}
		d, id, _ := newMockSession(t, "HR", state)
		tables, err := d.ListTables(id, "HR")
		if err != nil || len(tables) != 1 {
			t.Fatalf("ListTables: %v %v", tables, err)
		}
		for _, want := range []string{
			"NVL(nested, 'NO') = 'NO'",
			"NVL(secondary, 'N') = 'N'",
			"NVL(dropped, 'NO') = 'NO'",
			"(iot_type IS NULL OR iot_type <> 'IOT_OVERFLOW')",
		} {
			if !strings.Contains(gotQuery, want) {
				t.Fatalf("ListTables missing %q in %s", want, gotQuery)
			}
		}
	})

	t.Run("ListSchemas includes all_objects in primary and 11g fallback", func(t *testing.T) {
		state := &mockDBState{}
		var queries []string
		state.onQuery = func(query string, _ []driver.NamedValue) (driver.Rows, error) {
			queries = append(queries, query)
			if len(queries) == 1 {
				return nil, &network.OracleError{ErrCode: 904, ErrMsg: "ORA-00904: \"U\".\"ORACLE_MAINTAINED\": invalid identifier"}
			}
			return newMockRows([]string{"USERNAME"}, [][]driver.Value{{"HR"}, {"PKG_ONLY"}}), nil
		}
		d, id, _ := newMockSession(t, "HR", state)
		schemas, err := d.ListSchemas(id)
		if err != nil || len(schemas) != 2 {
			t.Fatalf("ListSchemas: %v %v", schemas, err)
		}
		if len(queries) != 2 {
			t.Fatalf("expected 2 queries (primary + ORA-00904 fallback), got %d", len(queries))
		}
		for i, q := range queries {
			if !strings.Contains(q, "all_objects") {
				t.Fatalf("ListSchemas query %d missing all_objects: %s", i, q)
			}
		}
	})

	t.Run("stats filters segment_type LIKE TABLE% on user_segments and dba_segments", func(t *testing.T) {
		state := &mockDBState{}
		var segQueries []string
		state.onQuery = func(query string, _ []driver.NamedValue) (driver.Rows, error) {
			if strings.Contains(query, "user_segments") || strings.Contains(query, "dba_segments") {
				segQueries = append(segQueries, query)
				return newMockRows([]string{"SUM"}, [][]driver.Value{{"65536"}}), nil
			}
			return newMockRows([]string{"A", "B", "C", "D", "E"}, nil), nil
		}
		d, id, _ := newMockSession(t, "HR", state)
		if _, err := d.DescribeDetails(id, "HR", "EMP"); err != nil {
			t.Fatal(err)
		}
		if _, err := d.DescribeDetails(id, "OTHER", "EMP"); err != nil {
			t.Fatal(err)
		}
		if len(segQueries) != 2 {
			t.Fatalf("expected user_segments + dba_segments queries, got %v", segQueries)
		}
		for _, q := range segQueries {
			if !strings.Contains(q, "AND segment_type LIKE 'TABLE%'") {
				t.Fatalf("segment query missing TABLE%% filter: %s", q)
			}
		}
	})

	t.Run("listObjects omits self-references and uses NVL/IOT filter", func(t *testing.T) {
		state := &mockDBState{}
		var tablesQ, fkQ string
		state.onQuery = func(query string, _ []driver.NamedValue) (driver.Rows, error) {
			switch {
			case strings.Contains(query, "FROM all_tables"):
				tablesQ = query
				return newMockRows([]string{"TABLE_NAME"}, [][]driver.Value{{"EMP"}, {"DEPT"}}), nil
			case strings.Contains(query, "FROM all_constraints"):
				fkQ = query
				return newMockRows([]string{"T", "R"}, [][]driver.Value{{"EMP", "DEPT"}}), nil
			default:
				return newMockRows([]string{"T", "N"}, nil), nil
			}
		}
		d, id, _ := newMockSession(t, "HR", state)
		objs, err := d.ListObjects(id, "HR")
		if err != nil || len(objs) != 2 {
			t.Fatalf("ListObjects: %v %v", objs, err)
		}
		if !strings.Contains(fkQ, "AND k.table_name <> r.table_name") {
			t.Fatalf("listObjects FK query missing self-reference exclusion: %s", fkQ)
		}
		if !strings.Contains(tablesQ, "IOT_OVERFLOW") {
			t.Fatalf("listObjects table query missing IOT_OVERFLOW filter: %s", tablesQ)
		}
	})

	t.Run("charsetForms latches s.noDbmsSql on PLS-00201", func(t *testing.T) {
		state := &mockDBState{}
		execCalls := 0
		state.onExec = func(string, []driver.NamedValue) (driver.Result, error) {
			execCalls++
			return nil, &network.OracleError{ErrCode: 6550, ErrMsg: "ORA-06550: line 2, column 16:\nPLS-00201: identifier 'DBMS_SQL' must be declared"}
		}
		_, _, s := newMockSession(t, "HR", state)
		if forms := charsetForms(context.Background(), s, "SELECT a FROM t1"); forms != nil {
			t.Fatalf("expected nil forms, got %v", forms)
		}
		if !s.noDbmsSql {
			t.Fatal("expected s.noDbmsSql to be latched true")
		}
		if forms := charsetForms(context.Background(), s, "SELECT b FROM t2"); forms != nil {
			t.Fatalf("expected nil forms on latched session, got %v", forms)
		}
		if execCalls != 1 {
			t.Fatalf("expected exactly 1 DBMS_SQL attempt before latch, got %d", execCalls)
		}
	})

	t.Run("wireTypeNames maps TIMESTAMPTZ and TimeStampTZ", func(t *testing.T) {
		for _, wire := range []string{"TIMESTAMPTZ", "TimeStampTZ", "TimeStampTZ_DTY"} {
			if got := wireTypeNames[wire]; got != "TIMESTAMP WITH TIME ZONE" {
				t.Errorf("wireTypeNames[%q] = %q, want TIMESTAMP WITH TIME ZONE", wire, got)
			}
		}
		state := &mockDBState{}
		state.onQuery = func(string, []driver.NamedValue) (driver.Rows, error) {
			return &mockRows{
				cols:     []string{"TS"},
				colTypes: []string{"TIMESTAMPTZ"},
				data:     [][]driver.Value{{"2026-01-01 00:00:00 +00:00"}},
			}, nil
		}
		d, id, _ := newMockSession(t, "HR", state)
		res, err := d.ExecuteQuery(id, QueryRequest{QueryID: "tz", SQL: "SELECT systimestamp FROM dual", MaxRows: 10})
		if err != nil {
			t.Fatal(err)
		}
		if len(res.Columns) != 1 || res.Columns[0].DataType != "TIMESTAMP WITH TIME ZONE" {
			t.Fatalf("TIMESTAMPTZ column type = %+v, want TIMESTAMP WITH TIME ZONE", res.Columns)
		}
	})
}

func TestObjectDDLProgrammableObjectsAndAllSourceFallback(t *testing.T) {
	t.Run("programmable objects skip GET_DEPENDENT_DDL and include all 8 object types", func(t *testing.T) {
		for _, kind := range []string{"SEQUENCE", "FUNCTION", "PROCEDURE", "PACKAGE", "TYPE", "TRIGGER"} {
			state := &mockDBState{}
			var objLookupSQL string
			var depCalls int
			state.onQuery = func(query string, args []driver.NamedValue) (driver.Rows, error) {
				switch {
				case strings.Contains(query, "FROM all_objects"):
					objLookupSQL = query
					if kind == "PACKAGE" {
						return newMockRows([]string{"OBJECT_TYPE"}, [][]driver.Value{{"PACKAGE"}, {"PACKAGE BODY"}}), nil
					}
					if kind == "TYPE" {
						return newMockRows([]string{"OBJECT_TYPE"}, [][]driver.Value{{"TYPE"}, {"TYPE BODY"}}), nil
					}
					return newMockRows([]string{"OBJECT_TYPE"}, [][]driver.Value{{kind}}), nil
				case strings.Contains(query, "GET_DEPENDENT_DDL"):
					depCalls++
					return nil, errors.New("unexpected GET_DEPENDENT_DDL for " + kind)
				case strings.Contains(query, "GET_DDL"):
					if args[0].Value != kind {
						return nil, fmt.Errorf("GET_DDL kind = %v, want %s", args[0].Value, kind)
					}
					return newMockRows([]string{"DDL"}, [][]driver.Value{{"CREATE OR REPLACE " + kind + " MY_OBJ AS ...;"}}), nil
				default:
					return newMockRows([]string{"V"}, nil), nil
				}
			}
			d, id, _ := newMockSession(t, "HR", state)
			ddl, err := d.ObjectDDL(id, "HR", "MY_OBJ")
			if err != nil {
				t.Fatalf("%s ObjectDDL failed: %v", kind, err)
			}
			if !strings.HasPrefix(ddl, "CREATE OR REPLACE "+kind) {
				t.Fatalf("%s unexpected DDL: %q", kind, ddl)
			}
			if depCalls != 0 {
				t.Fatalf("%s must not call GET_DEPENDENT_DDL, got %d calls", kind, depCalls)
			}
			for _, reqType := range []string{"'TABLE'", "'VIEW'", "'TYPE'", "'SEQUENCE'", "'FUNCTION'", "'PROCEDURE'", "'PACKAGE'", "'TRIGGER'"} {
				if !strings.Contains(objLookupSQL, reqType) {
					t.Fatalf("all_objects filter missing %s: %s", reqType, objLookupSQL)
				}
			}
		}
	})

	t.Run("TABLE and VIEW call GET_DEPENDENT_DDL and ignore ORA-31603 on dependents", func(t *testing.T) {
		for _, kind := range []string{"TABLE", "VIEW"} {
			state := &mockDBState{}
			var deps []string
			state.onQuery = func(query string, args []driver.NamedValue) (driver.Rows, error) {
				switch {
				case strings.Contains(query, "FROM all_objects"):
					return newMockRows([]string{"OBJECT_TYPE"}, [][]driver.Value{{kind}}), nil
				case strings.Contains(query, "GET_DDL"):
					return newMockRows([]string{"DDL"}, [][]driver.Value{{"CREATE " + kind + " HR.T1 ...;"}}), nil
				case strings.Contains(query, "GET_DEPENDENT_DDL"):
					deps = append(deps, fmt.Sprint(args[0].Value))
					return nil, &network.OracleError{ErrCode: 31603, ErrMsg: "ORA-31603: object not found"}
				default:
					return newMockRows([]string{"A", "B", "C", "D", "E", "F", "G", "H", "I"}, nil), nil
				}
			}
			d, id, _ := newMockSession(t, "HR", state)
			ddl, err := d.ObjectDDL(id, "HR", "T1")
			if err != nil {
				t.Fatalf("%s ObjectDDL failed: %v", kind, err)
			}
			if ddl != "CREATE "+kind+" HR.T1 ...;" {
				t.Fatalf("unexpected DDL: %q", ddl)
			}
			if strings.Join(deps, ",") != "COMMENT,TRIGGER" {
				t.Fatalf("%s dependent DDL calls = %v, want [COMMENT TRIGGER]", kind, deps)
			}
		}
	})

	t.Run("ORA-31603 on PACKAGE falls back to ALL_SOURCE with spec before body", func(t *testing.T) {
		state := &mockDBState{}
		var sourceSQL string
		state.onQuery = func(query string, _ []driver.NamedValue) (driver.Rows, error) {
			switch {
			case strings.Contains(query, "FROM all_objects"):
				return newMockRows([]string{"OBJECT_TYPE"}, [][]driver.Value{{"PACKAGE"}, {"PACKAGE BODY"}}), nil
			case strings.Contains(query, "GET_DDL"):
				return nil, &network.OracleError{ErrCode: 31603, ErrMsg: "ORA-31603: object \"PKG_DEMO\" of type PACKAGE not found in schema \"HR\""}
			case strings.Contains(query, "FROM all_source"):
				sourceSQL = query
				return newMockRows([]string{"TYPE", "TEXT"}, [][]driver.Value{
					{"PACKAGE", "PACKAGE pkg_demo AS\n"},
					{"PACKAGE", "  PROCEDURE run;\n"},
					{"PACKAGE", "END pkg_demo;\n"},
					{"PACKAGE BODY", "PACKAGE BODY pkg_demo AS\n"},
					{"PACKAGE BODY", "  PROCEDURE run IS BEGIN NULL; END;\n"},
					{"PACKAGE BODY", "END pkg_demo;\n"},
				}), nil
			default:
				return newMockRows([]string{"V"}, nil), nil
			}
		}
		d, id, _ := newMockSession(t, "HR", state)
		ddl, err := d.ObjectDDL(id, "HR", "PKG_DEMO")
		if err != nil {
			t.Fatalf("ObjectDDL fallback failed: %v", err)
		}
		if !strings.Contains(sourceSQL, "CASE type WHEN 'PACKAGE' THEN 1 ELSE 2 END") {
			t.Fatalf("ALL_SOURCE query must order PACKAGE spec before body: %s", sourceSQL)
		}
		specIdx := strings.Index(ddl, "CREATE OR REPLACE PACKAGE pkg_demo AS")
		bodyIdx := strings.Index(ddl, "CREATE OR REPLACE PACKAGE BODY pkg_demo AS")
		if specIdx < 0 || bodyIdx < 0 || specIdx >= bodyIdx {
			t.Fatalf("spec must appear before body in fallback DDL:\n%s", ddl)
		}
	})

	t.Run("PLS-00201 on DBMS_METADATA falls back to ALL_SOURCE for ObjectDDL and ExportDDL", func(t *testing.T) {
		state := &mockDBState{}
		state.onExec = func(query string, _ []driver.NamedValue) (driver.Result, error) {
			if strings.Contains(query, "DBMS_METADATA") {
				return nil, &network.OracleError{ErrCode: 6550, ErrMsg: "ORA-06550: line 2, column 3:\nPLS-00201: identifier 'DBMS_METADATA' must be declared"}
			}
			return driver.RowsAffected(0), nil
		}
		state.onQuery = func(query string, _ []driver.NamedValue) (driver.Rows, error) {
			switch {
			case strings.Contains(query, "FROM all_objects"):
				return newMockRows([]string{"OBJECT_TYPE"}, [][]driver.Value{{"PROCEDURE"}}), nil
			case strings.Contains(query, "FROM all_source"):
				return newMockRows([]string{"TYPE", "TEXT"}, [][]driver.Value{
					{"PROCEDURE", "PROCEDURE p_demo IS\n"},
					{"PROCEDURE", "BEGIN\n"},
					{"PROCEDURE", "  NULL;\n"},
					{"PROCEDURE", "END p_demo;\n"},
				}), nil
			default:
				return newMockRows([]string{"V"}, nil), nil
			}
		}
		d, id, _ := newMockSession(t, "HR", state)
		ddl, err := d.ObjectDDL(id, "HR", "P_DEMO")
		if err != nil {
			t.Fatalf("ObjectDDL PLS-00201 fallback failed: %v", err)
		}
		if !strings.HasPrefix(ddl, "CREATE OR REPLACE PROCEDURE p_demo IS") {
			t.Fatalf("unexpected fallback DDL: %q", ddl)
		}
		exported, err := d.ExportDDL(id, "HR", "PROCEDURE", "P_DEMO")
		if err != nil {
			t.Fatalf("ExportDDL PLS-00201 fallback failed: %v", err)
		}
		if exported.DDL != ddl {
			t.Fatalf("ExportDDL fallback mismatch: %q != %q", exported.DDL, ddl)
		}
	})
}
