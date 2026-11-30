-- Prove2me | solution 1 for ColomboGeneralK2.OddPlucker.qBigJOneP_addTwo
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:37:24.586185+00:00
-- url     : https://prove2.me/submissions/f11a3b90-fba2-48c2-94dd-9d55684ac017

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker
import Theorems.hex_74.hex_ea.Thm_ColomboGeneralK2_OddPlucker_frontPerm_zero
import Theorems.hex_42.hex_05.Thm_ColomboGeneralK2_OddPlucker_frontPerm_succ
import Theorems.hex_89.hex_57.Thm_ColomboGeneralK2_OddPlucker_qRow_zero
import Theorems.hex_bb.hex_b7.Thm_ColomboGeneralK2_OddPlucker_qRow_one
import Theorems.hex_78.hex_16.Thm_ColomboGeneralK2_OddPlucker_qRow_addTwo
import Theorems.hex_18.hex_ae.Thm_ColomboGeneralK2_OddPlucker_qBigJOneP_zero
import Theorems.hex_c9.hex_be.Thm_ColomboGeneralK2_OddPlucker_qBigJOneP_one
attribute [local simp] ColomboGeneralK2.OddPlucker.frontPerm_zero
attribute [local simp] ColomboGeneralK2.OddPlucker.frontPerm_succ
attribute [local simp] ColomboGeneralK2.OddPlucker.qRow_zero
attribute [local simp] ColomboGeneralK2.OddPlucker.qRow_one
attribute [local simp] ColomboGeneralK2.OddPlucker.qRow_addTwo
attribute [local simp] ColomboGeneralK2.OddPlucker.qBigJOneP_zero
attribute [local simp] ColomboGeneralK2.OddPlucker.qBigJOneP_one

set_option autoImplicit true
open ColomboGeneralK2
open ColomboGeneralK2.OddPlucker
open Matrix
variable {R : Type*} [CommRing R]
namespace ColomboGeneralK2.OddPlucker
theorem _root_.solution {n : Nat} (p : Fin (n + 3))
    (hpLast : p < Fin.last (n + 2)) (x : Fin n) :
    qBigJOneP p hpLast ⟨(x : Nat) + 2, by omega⟩ =
      (prefixPos p hpLast).succAbove x.succ := by
  change (Fin.cycleIcc 1 (prefixPos p hpLast)).symm ⟨(x : Nat) + 2, by omega⟩ = _
  rw [Equiv.symm_apply_eq]
  by_cases h : x.succ.castSucc < prefixPos p hpLast
  · rw [Fin.succAbove_of_castSucc_lt _ _ h]
    rw [Fin.cycleIcc_of_ge_of_lt (i := (1 : Fin (n + 2)))
      (j := prefixPos p hpLast) (k := x.succ.castSucc)
      (by change 1 ≤ (x : Nat) + 1; omega) h]
    apply Fin.ext
    rw [Fin.val_add_one_of_lt (Fin.castSucc_lt_last x.succ)]
    rfl
  · have hle : prefixPos p hpLast ≤ x.succ.castSucc := le_of_not_gt h
    rw [Fin.succAbove_of_le_castSucc _ _ hle]
    exact (Fin.cycleIcc_of_gt (i := (1 : Fin (n + 2)))
      (j := prefixPos p hpLast) (k := x.succ.succ)
      (lt_of_le_of_lt hle x.succ.castSucc_lt_succ)).symm
end ColomboGeneralK2.OddPlucker
