-- Prove2me | solution 1 for ColomboGeneralK2.OddPlucker.singleDenColFrameIndex_equiv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:28:40.253648+00:00
-- url     : https://prove2.me/submissions/e65d8987-0e8b-4a3e-bb84-6869ecf4b4c2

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
import Theorems.hex_95.hex_42.Thm_ColomboGeneralK2_OddPlucker_interiorEmb_internalPos
import Theorems.hex_c5.hex_71.Thm_ColomboGeneralK2_OddPlucker_interiorEmb_succAbove_internal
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
    (hp0 : 0 < p) (hpLast : p < Fin.last (n + 2)) (i : Fin (n + 1)) :
    singleDenColFrameIndex p ((singleSumEquiv n).symm i) =
      interiorEmb n (qDen p hp0 hpLast i) := by
  rcases h : (singleSumEquiv n).symm i with x | x
  · have hi : i = singleSumEquiv n (Sum.inl x) := by rw [← h]; simp
    subst i
    fin_cases x
    change p = interiorEmb n
      (qDen p hp0 hpLast (singleSumEquiv n (Sum.inl ⟨0, by omega⟩)))
    have harg : singleSumEquiv n (Sum.inl ⟨0, by omega⟩) = (0 : Fin (n + 1)) := by
      apply Fin.ext
      simp [singleSumEquiv]
    rw [harg]
    change p = interiorEmb n (frontPerm (internalPos p hp0 hpLast) 0)
    rw [frontPerm_zero, interiorEmb_internalPos]
  · have hi : i = singleSumEquiv n (Sum.inr x) := by rw [← h]; simp
    subst i
    have harg : singleSumEquiv n (Sum.inr x) = x.succ := by
      apply Fin.ext
      simp [singleSumEquiv]
    rw [harg]
    change commonColEmb p x =
      interiorEmb n (frontPerm (internalPos p hp0 hpLast) x.succ)
    rw [frontPerm_succ, interiorEmb_succAbove_internal]
end ColomboGeneralK2.OddPlucker
