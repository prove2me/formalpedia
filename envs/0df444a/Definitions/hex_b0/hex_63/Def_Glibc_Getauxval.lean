-- Prove2me | Definitions.hex_b0.hex_63.Def_Glibc_Getauxval
-- name    : Glibc_Getauxval
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-01T23:57:46.43457+00:00
-- url     : https://prove2.me/theorems/b063ef43-d247-56a6-9452-f8d2a56747a2
-- title:
--   glibc 2.41, getauxval — the hook contract, errno included
-- statement:
--   The contract `Glibc.getauxvalSpec aux ea` for `unsigned long getauxval(unsigned long type)` as glibc 2.41 implements it (`misc/getauxval.c`), in the form of DeepMind's external C hook contracts (`cExtern`, bundle `Musl_ExternHooks`): `type` in `x0`, the result in `x0`, with at most 4096 bytes of stack below the caller's stack pointer.
--
--   The parameter `aux : BitVec 64 → Option (BitVec 64)` gives glibc's answer for each type. For `AT_HWCAP` (16) and `AT_HWCAP2` (26), glibc answers from its own copies of the two words. For glibc these two answers are therefore always `some`. For every other type, `aux` gives the first entry of that type in the process's auxiliary vector. With the calling thread's `errno` at `ea` holding `e`, the call returns `(aux type).getD 0`. It leaves `errno` at `e` when `aux type` is `some`, and sets it to `ENOENT` when it is `none` (`Glibc.auxErrno`). This is what glibc's source does, line for line: `__getauxval2` and then `__set_errno (ENOENT); return 0;`.
-- source:
--   GNU C Library 2.41 (sourceware.org/git/glibc.git, tag glibc-2.41), the version Debian 13 ships, misc/getauxval.c, getauxval, as a hook contract

module

public import Definitions.hex_46.hex_00.Def_Glibc_Base
public import Definitions.hex_51.hex_35.Def_Musl_ExternHooks

/-!
# Contract of glibc's `getauxval`

`unsigned long getauxval(unsigned long type)` (glibc 2.41, `misc/getauxval.c`): `type` in `x0`, the
result in `x0`; the callee may use `externStack` bytes of stack below the caller's stack pointer.

The parameter `aux` is what glibc answers for each type: `aux t = some v` when glibc has a value `v`
for `t`, `none` when it has none. For `AT_HWCAP` (16) and `AT_HWCAP2` (26) glibc answers from its own
copies of the two words, so for glibc `aux 16` and `aux 26` are always `some`; for any other type `aux`
is the first entry of that type in the process's auxiliary vector. For a type with a value, the call
returns it and leaves `errno` unchanged; for a type without one, it returns `0` and sets `errno` to
`ENOENT`.
-/

@[expose] public section

namespace Glibc

open Arm64 ProofLib VerifiedLibraries.Musl

/-- `errno` after `getauxval(t)`, entered with `errno = e`: unchanged when `aux t` has a value,
`ENOENT` otherwise. -/
def auxErrno (aux : BitVec 64 → Option (BitVec 64)) (t : BitVec 64) (e : BitVec 32) : BitVec 32 :=
  if (aux t).isSome then e else ENOENT

/-- The contract of `getauxval(type)` for the answers `aux`, with the calling thread's `errno` at
`ea`, ghost `(t, e)`: entered with `type = t` and `errno = e`, it returns `(aux t).getD 0` in `x0`,
with `errno = auxErrno aux t e`. -/
def getauxvalSpec (aux : BitVec 64 → Option (BitVec 64)) (ea : BitVec 64) :
    Spec (BitVec 64 × BitVec 32) :=
  cExtern
    (fun (t, _) s => s.readReg64 .x0 = t)
    (fun (_, e) => errnoAt ea e)
    (fun (t, e) sf => ⌜sf.readReg64 .x0 = (aux t).getD 0⌝ ∗ errnoAt ea (auxErrno aux t e))

end Glibc


