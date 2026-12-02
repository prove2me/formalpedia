-- Prove2me | solution 1 for AesGcmKdw256.toInt_rem_dd
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T04:02:54.830256+00:00
-- url     : https://prove2.me/submissions/29b33057-a096-42a6-b87c-33264f8d0406

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics

section
-- module Solutions.AesGcmDebianAllKdecC.Run2
/-! # Running segments up to a continuation, and the branches -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmKdw

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj

/-! ## The signed conditions after `cmp a, b` -/

/-- Signed and natural order agree below `2^63`. -/
theorem toInt_small (a : BitVec 64) (h : a.toNat < 2 ^ 63) : a.toInt = a.toNat := by
  rw [BitVec.toInt_eq_toNat_cond, if_pos (by omega)]

end AesGcmKdw
end

section
-- module Solutions.AesGcmDebianAllKdecC.K256.TRunTS
/-! # The tail of the dec-256 kernel: `TStart` (`+0xef8 … +0xf2c`) and its branch -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmKdw256
open AesGcmKdw

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj Sp80038D Fips197

attribute [local irreducible] Arm64.Memory.read128 Arm64.polyMul

theorem toInt_rem_dd_oai (r : Nat) (h : r ≤ 8) : (BitVec.ofNat 64 (16 * r)).toInt = 16 * r := by
  rw [toInt_small _ (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)]
  push_cast; ring

end AesGcmKdw256
end

theorem solution : type_of% @AesGcmKdw256.toInt_rem_dd_oai := @AesGcmKdw256.toInt_rem_dd_oai
