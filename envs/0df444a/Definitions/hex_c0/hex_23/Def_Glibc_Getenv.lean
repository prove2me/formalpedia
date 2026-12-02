-- Prove2me | Definitions.hex_c0.hex_23.Def_Glibc_Getenv
-- name    : Glibc_Getenv
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-01T23:58:17.958513+00:00
-- url     : https://prove2.me/theorems/c0238feb-8083-51e0-b901-c8430c6e33f7
-- title:
--   glibc 2.41, getenv — the hook contract, over the entries of environ
-- statement:
--   The contract `Glibc.getenvSpec env` for `char *getenv(const char *name)` as glibc 2.41 implements it (`stdlib/getenv.c`), in the form of DeepMind's external C hook contracts (`cExtern`, bundle `Musl_ExternHooks`): `name` in `x0`, the result in `x0`, with at most 4096 bytes of stack below the caller's stack pointer.
--
--   The environment is the parameter `env : Glibc.Environ`, the entries of `environ` in order. Each entry is the address of a `NAME=value` string and its bytes. `Glibc.envLookup env n` is what glibc finds:
--   - `none` for the empty name (glibc's “`name[0] == '\0'`” returns `NULL`);
--   - otherwise, for the first entry `(a, e)` whose bytes begin with `n` followed by `=`, the address `a + |n| + 1` and the bytes after the `=` (glibc's “`strncmp (name, entry, len) == 0 && entry[len] == '='`”, returning “`entry + len + 1`”);
--   - `none` when no entry matches.
--
--   A name that contains `=` is compared like any other; musl returns `NULL` for such a name instead. The caller lends the name (`Glibc.cStringRO`, read-only) and, when the variable is set, its value string (`Glibc.envValue`, read-only). The call returns the value's address or `0`, with both strings unchanged. `getenv` does not set `errno`.
--
--   `Glibc.EnvironOk env` says that each entry is a string without NUL bytes, at a nonzero address, and lies with its terminating NUL below $2^{48}$. A caller assumes it of the process's environment; it makes the address `getenv` returns for a set variable nonzero. The contract describes a snapshot: another thread changing the environment during the call is not modelled.
-- source:
--   GNU C Library 2.41 (sourceware.org/git/glibc.git, tag glibc-2.41), the version Debian 13 ships, stdlib/getenv.c, getenv, as a hook contract

module

public import Definitions.hex_46.hex_00.Def_Glibc_Base
public import Definitions.hex_51.hex_35.Def_Musl_ExternHooks

/-!
# Contract of glibc's `getenv`

`char *getenv(const char *name)` (glibc 2.41, `stdlib/getenv.c`): `name` in `x0`, the result in
`x0`; the callee may use `externStack` bytes of stack below the caller's stack pointer.

The environment is the parameter `env`, the entries of `environ` in order, each the address of a
`NAME=value` string and its bytes (without the terminating NUL). glibc returns `NULL` for the empty
name; otherwise it returns the address just past `name=` in the first entry that begins with the
bytes of `name` followed by `=`, or `NULL` when none does (`envLookup`). A name containing `=` is
compared like any other (musl returns `NULL` for it instead). `getenv` does not set `errno`.

The caller lends the name (NUL-terminated, read-only) and, when the variable is set, the rest of the
entry, its value string (read-only); both are returned unchanged. The environment is a snapshot:
another thread changing it during the call is not modelled.
-/

@[expose] public section

namespace Glibc

open Arm64 ProofLib VerifiedLibraries.Musl

/-- The entries of `environ`: each the address of a NUL-terminated `NAME=value` string and its
bytes. -/
abbrev Environ := List (BitVec 64 × List (BitVec 8))

/-- What `getenv(n)` finds in `env`: `none` for the empty name or when no entry begins with
`n ++ "="`; otherwise, for the first entry `(a, e)` that does, the address `a + |n| + 1` of the
value and the value's bytes, the rest of `e`. -/
def envLookup (env : Environ) (n : List (BitVec 8)) : Option (BitVec 64 × List (BitVec 8)) :=
  if n = [] then none else
    env.findSome? fun (a, e) =>
      if (n ++ [61#8]).isPrefixOf e then some (a + BitVec.ofNat 64 (n.length + 1), e.drop (n.length + 1))
      else none

/-- `env` is an environment a process can have: every entry is a string without NUL bytes, at a
nonzero address, lying with its NUL below `2^48`. -/
def EnvironOk (env : Environ) : Prop :=
  ∀ ae ∈ env, ae.1 ≠ 0 ∧ 0#8 ∉ ae.2 ∧ ae.1.toNat + ae.2.length + 1 ≤ 2 ^ 48

/-- The value string of the variable named `n` in `env`, read-only, when it is set; nothing when it
is not. -/
def envValue (env : Environ) (n : List (BitVec 8)) : SepProp :=
  match envLookup env n with
  | some (a, v) => cStringRO a v
  | none => emp

/-- The contract of `getenv(name)` in the environment `env`, ghost `(p, n)`: entered with the
NUL-terminated name `n` at `p = name` and the variable's value string (`envValue env n`), it returns
in `x0` the value's address when `envLookup env n = some (a, v)`, and `0` when it is `none`. -/
def getenvSpec (env : Environ) : Spec (BitVec 64 × List (BitVec 8)) :=
  cExtern
    (fun (p, _) s => s.readReg64 .x0 = p)
    (fun (p, n) => cStringRO p n ∗ envValue env n)
    (fun (p, n) sf =>
      ⌜sf.readReg64 .x0 = ((envLookup env n).map Prod.fst).getD 0⌝ ∗ cStringRO p n ∗ envValue env n)

end Glibc


