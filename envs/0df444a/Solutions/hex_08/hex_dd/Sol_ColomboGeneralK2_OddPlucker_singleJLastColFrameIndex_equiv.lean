-- Prove2me | solution 1 for ColomboGeneralK2.OddPlucker.singleJLastColFrameIndex_equiv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:28:21.905418+00:00
-- url     : https://prove2.me/submissions/11ba8f43-48ee-40ff-b754-4d780b9fbcce

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Definitions.hex_e8.hex_49.Def_ColomboGeneralK2_OddPlucker
import Theorems.hex_74.hex_ea.Thm_ColomboGeneralK2_OddPlucker_frontPerm_zero
import Theorems.hex_42.hex_05.Thm_ColomboGeneralK2_OddPlucker_frontPerm_succ
import Theorems.hex_89.hex_57.Thm_ColomboGeneralK2_OddPlucker_qRow_zero
import Theorems.hex_bb.hex_b7.Thm_ColomboGeneralK2_OddPlucker_qRow_one
import Theorems.hex_78.hex_16.Thm_ColomboGeneralK2_OddPlucker_qRow_addTwo
import Theorems.hex_18.hex_ae.Thm_ColomboGeneralK2_OddPlucker_qBigJOneP_zero
import Theorems.hex_c9.hex_be.Thm_ColomboGeneralK2_OddPlucker_qBigJOneP_one
import Theorems.hex_3a.hex_6e.Thm_ColomboGeneralK2_OddPlucker_qBigJOneP_addTwo
attribute [local simp] ColomboGeneralK2.OddPlucker.frontPerm_zero
attribute [local simp] ColomboGeneralK2.OddPlucker.frontPerm_succ
attribute [local simp] ColomboGeneralK2.OddPlucker.qRow_zero
attribute [local simp] ColomboGeneralK2.OddPlucker.qRow_one
attribute [local simp] ColomboGeneralK2.OddPlucker.qRow_addTwo
attribute [local simp] ColomboGeneralK2.OddPlucker.qBigJOneP_zero
attribute [local simp] ColomboGeneralK2.OddPlucker.qBigJOneP_one
attribute [local simp] ColomboGeneralK2.OddPlucker.qBigJOneP_addTwo

set_option autoImplicit true
open ColomboGeneralK2
open ColomboGeneralK2.OddPlucker
open Matrix
variable {R : Type*} [CommRing R]
namespace ColomboGeneralK2.OddPlucker
theorem _root_.solution {n : Nat} (p : Fin (n + 3))
    (hpLast : p < Fin.last (n + 2)) (i : Fin (n + 1)) :
    singleJLastColFrameIndex p ((singleSumEquiv n).symm i) =
      smallJLastEmb p (qLastSmall n i) := by
  rcases h : (singleSumEquiv n).symm i with x | x
  · have hi : i = singleSumEquiv n (Sum.inl x) := by rw [← h]; simp
    subst i
    fin_cases x
    have harg : singleSumEquiv n (Sum.inl ⟨0, by omega⟩) = (0 : Fin (n + 1)) := by
      apply Fin.ext
      simp [singleSumEquiv]
    rw [harg]
    change Fin.last (n + 2) = smallJLastEmb p (frontPerm (Fin.last n) 0)
    rw [frontPerm_zero]
    apply Fin.ext
    change n + 2 = ((p.succAbove (Fin.last (n + 1)) : Fin (n + 3)) : Nat)
    rw [Fin.succAbove_of_le_castSucc]
    · rfl
    · change (p : Nat) ≤ n + 1
      omega
  · have hi : i = singleSumEquiv n (Sum.inr x) := by rw [← h]; simp
    subst i
    have harg : singleSumEquiv n (Sum.inr x) = x.succ := by
      apply Fin.ext
      simp [singleSumEquiv]
    rw [harg]
    change commonColEmb p x = smallJLastEmb p (frontPerm (Fin.last n) x.succ)
    rw [frontPerm_succ]
    rw [Fin.succAbove_last_apply]
    apply Fin.ext
    change ((p.succAbove ⟨(x : Nat) + 1, by omega⟩ : Fin (n + 3)) : Nat) =
      ((p.succAbove ⟨(x : Nat) + 1, by omega⟩ : Fin (n + 3)) : Nat)
    rfl
end ColomboGeneralK2.OddPlucker
