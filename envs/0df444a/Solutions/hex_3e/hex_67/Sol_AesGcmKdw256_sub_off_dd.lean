-- Prove2me | solution 1 for AesGcmKdw256.sub_off_dd
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T04:02:53.78219+00:00
-- url     : https://prove2.me/submissions/3df9e513-f004-4a0e-9fa8-b014e3eda2f9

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
-- module Solutions.AesGcmDebianAllKdecC.K256.TRunTS
/-! # The tail of the dec-256 kernel: `TStart` (`+0xef8 … +0xf2c`) and its branch -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmKdw256

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj Sp80038D Fips197

attribute [local irreducible] Arm64.Memory.read128 Arm64.polyMul

theorem sub_off_dd_oai (a : BitVec 64) (n m : Nat) (h : m ≤ n) :
    (a + BitVec.ofNat 64 n) - (a + BitVec.ofNat 64 m) = BitVec.ofNat 64 (n - m) := by
  have e : BitVec.ofNat 64 n = BitVec.ofNat 64 m + BitVec.ofNat 64 (n - m) := by
    rw [← BitVec.ofNat_add]; congr 1; omega
  rw [e, ← BitVec.add_assoc, BitVec.add_comm (a + BitVec.ofNat 64 m), BitVec.add_sub_cancel]

end AesGcmKdw256
end

theorem solution : type_of% @AesGcmKdw256.sub_off_dd_oai := @AesGcmKdw256.sub_off_dd_oai
