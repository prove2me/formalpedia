-- Prove2me | Definitions.hex_46.hex_00.Def_Glibc_Base
-- name    : Glibc_Base
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-01T23:57:12.432229+00:00
-- url     : https://prove2.me/theorems/460033c7-2e61-5787-90d3-2348ecaee2b9
-- title:
--   glibc contracts — a read-only C string and the calling thread's errno
-- statement:
--   Common pieces of the hook contracts for glibc functions (bundles `Glibc_Getauxval`, `Glibc_Getenv`, `Glibc_Strtoul`), in the form of DeepMind's external C hook contracts (`cExtern`, bundle `Musl_ExternHooks`).
--
--   - `Glibc.cStringRO a s`: the NUL-terminated string whose bytes are `s` (no NUL among them), at `a`, read-only.
--   - `Glibc.errnoAt ea e`: the calling thread's `errno`, a little-endian 4-byte `int` holding `e`, at `ea`, owned. `errno` is thread-local, and `__errno_location()` returns its address, the same for every call of one thread. A contract takes that address as a parameter and owns the four bytes. A function that sets `errno` writes them; one that does not set it returns them unchanged.
--   - `Glibc.ENOENT = 2`, `Glibc.EINVAL = 22`, `Glibc.ERANGE = 34`: the values Linux uses on AArch64 (`asm-generic/errno-base.h`, `asm-generic/errno.h`).
-- source:
--   GNU C Library 2.41 (sourceware.org/git/glibc.git, tag glibc-2.41), the version Debian 13 ships, errno (csu/errno-loc.c: __errno_location) and the Linux AArch64 values of ENOENT, EINVAL, ERANGE

module

public import Definitions.hex_a7.hex_e4.Def_Arm64_Spec_SepLogic

/-!
# glibc contracts: common definitions

The pieces shared by the contracts of glibc functions in the form of DeepMind's external C hook
contracts (`cExtern`): a NUL-terminated string lent read-only, and the calling thread's `errno`.

`errno` is a thread-local `int`; `__errno_location()` returns its address, the same for every call
of one thread. A contract takes that address `ea` as a parameter and owns the four bytes there: a
function that sets `errno` writes them, one that does not set it hands them back unchanged. The
values are those of Linux on AArch64 (`asm-generic/errno-base.h`, `asm-generic/errno.h`).
-/

@[expose] public section

namespace Glibc

open Arm64

/-- The NUL-terminated string with bytes `s` (no NUL among them) at `a`, read-only. -/
def cStringRO (a : BitVec 64) (s : List (BitVec 8)) : SepProp :=
  ⌜0#8 ∉ s⌝ ∗ (a ↦ᵣ (s ++ [0#8]))

/-- The calling thread's `errno`, at `ea`, holding `e` (a little-endian `int`), owned. -/
def errnoAt (ea : BitVec 64) (e : BitVec 32) : SepProp :=
  ea ↦₃₂ e

/-- `ENOENT`, "No such file or directory". -/
def ENOENT : BitVec 32 := 2#32

/-- `EINVAL`, "Invalid argument". -/
def EINVAL : BitVec 32 := 22#32

/-- `ERANGE`, "Math result not representable". -/
def ERANGE : BitVec 32 := 34#32

end Glibc


