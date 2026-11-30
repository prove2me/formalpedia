-- Prove2me | solution 1 for ColomboGeneralK2.Odd.refineList_cons_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:39:47.8408+00:00
-- url     : https://prove2.me/submissions/d5218535-c149-488c-a869-bac3050c7a17

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_be.hex_0d.Def_ColomboGeneralK2_OddBSplineRefinement
import Definitions.hex_c0.hex_b7.Def_ColomboGeneralK2_OddFiniteBSpline
import Definitions.hex_39.hex_df.Def_ColomboGeneralK2_OddCriticalSplitBridge
import Definitions.hex_f0.hex_4d.Def_ColomboGeneralK2_OddTwoFanData
import Definitions.hex_65.hex_7f.Def_ColomboGeneralK2_OddBSplineCollocation
import Theorems.hex_08.hex_f6.Thm_ColomboGeneralK2_Odd_refineMatrix_mul_apply
import Theorems.hex_5f.hex_bd.Thm_ColomboGeneralK2_Odd_TwoFanData_mergeOpenIndex_val
import Theorems.hex_26.hex_e0.Thm_ColomboGeneralK2_Odd_TwoFanData_openKnot_mergeOpenIndex
import Theorems.hex_c9.hex_f7.Thm_ColomboGeneralK2_Odd_betaColumns_one
import Theorems.hex_0c.hex_4d.Thm_ColomboGeneralK2_Odd_betaColumns_zero
import Theorems.hex_64.hex_71.Thm_ColomboGeneralK2_Odd_betaConstant_one
import Theorems.hex_cd.hex_44.Thm_ColomboGeneralK2_Odd_betaConstant_two
import Theorems.hex_ea.hex_39.Thm_ColomboGeneralK2_Odd_betaConstant_zero
import Theorems.hex_a9.hex_a0.Thm_ColomboGeneralK2_Odd_fullDomainCoefficient_one
import Theorems.hex_38.hex_53.Thm_ColomboGeneralK2_Odd_fullDomainCoefficient_three
import Theorems.hex_0c.hex_3c.Thm_ColomboGeneralK2_Odd_fullDomainCoefficient_two
import Theorems.hex_e1.hex_26.Thm_ColomboGeneralK2_Odd_groupingSign_one
import Theorems.hex_07.hex_07.Thm_ColomboGeneralK2_Odd_groupingSign_three
import Theorems.hex_76.hex_a2.Thm_ColomboGeneralK2_Odd_groupingSign_two
import Theorems.hex_68.hex_42.Thm_ColomboGeneralK2_Odd_insertGapOrderEmb_apply_gapSlot
import Theorems.hex_f5.hex_98.Thm_ColomboGeneralK2_Odd_insertGapOrderEmb_apply_succAbove
import Theorems.hex_11.hex_bf.Thm_ColomboGeneralK2_Odd_knotAt_ge
import Theorems.hex_c9.hex_b0.Thm_ColomboGeneralK2_Odd_knotAt_lt
import Theorems.hex_04.hex_16.Thm_ColomboGeneralK2_Odd_pairWedge_betaColumns
import Theorems.hex_18.hex_a6.Thm_ColomboGeneralK2_Odd_splineOn_succ
import Theorems.hex_84.hex_de.Thm_ColomboGeneralK2_Odd_splineOn_zero
import Theorems.hex_7a.hex_30.Thm_ColomboGeneralK2_Odd_truncPow_of_nonpos
import Theorems.hex_f4.hex_3f.Thm_ColomboGeneralK2_Odd_truncPow_of_pos
import Theorems.hex_f9.hex_14.Thm_ColomboGeneralK2_erasePairVector_get
import Theorems.hex_df.hex_cc.Thm_ColomboGeneralK2_selectedPairMatrix_apply
import Theorems.hex_80.hex_27.Thm_ColomboGeneralK2_selectedPairMatrix_pairCol
import Theorems.hex_cd.hex_57.Thm_ColomboGeneralK2_sortedPairEquiv_apply
attribute [local simp] ColomboGeneralK2.Odd.TwoFanData.mergeOpenIndex_val
attribute [local simp] ColomboGeneralK2.Odd.TwoFanData.openKnot_mergeOpenIndex
attribute [local simp] ColomboGeneralK2.Odd.betaColumns_one
attribute [local simp] ColomboGeneralK2.Odd.betaColumns_zero
attribute [local simp] ColomboGeneralK2.Odd.betaConstant_one
attribute [local simp] ColomboGeneralK2.Odd.betaConstant_two
attribute [local simp] ColomboGeneralK2.Odd.betaConstant_zero
attribute [local simp] ColomboGeneralK2.Odd.fullDomainCoefficient_one
attribute [local simp] ColomboGeneralK2.Odd.fullDomainCoefficient_three
attribute [local simp] ColomboGeneralK2.Odd.fullDomainCoefficient_two
attribute [local simp] ColomboGeneralK2.Odd.groupingSign_one
attribute [local simp] ColomboGeneralK2.Odd.groupingSign_three
attribute [local simp] ColomboGeneralK2.Odd.groupingSign_two
attribute [local simp] ColomboGeneralK2.Odd.insertGapOrderEmb_apply_gapSlot
attribute [local simp] ColomboGeneralK2.Odd.insertGapOrderEmb_apply_succAbove
attribute [local simp] ColomboGeneralK2.Odd.knotAt_ge
attribute [local simp] ColomboGeneralK2.Odd.knotAt_lt
attribute [local simp] ColomboGeneralK2.Odd.pairWedge_betaColumns
attribute [local simp] ColomboGeneralK2.Odd.splineOn_succ
attribute [local simp] ColomboGeneralK2.Odd.splineOn_zero
attribute [local simp] ColomboGeneralK2.Odd.truncPow_of_nonpos
attribute [local simp] ColomboGeneralK2.Odd.truncPow_of_pos
attribute [local simp] ColomboGeneralK2.erasePairVector_get
attribute [local simp] ColomboGeneralK2.selectedPairMatrix_apply
attribute [local simp] ColomboGeneralK2.selectedPairMatrix_pairCol
attribute [local simp] ColomboGeneralK2.sortedPairEquiv_apply



set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
namespace ColomboGeneralK2.Odd
theorem _root_.solution {n : Nat} [NeZero n] (K : Fin n → ℝ) (τ : ℝ) (L' : List ℝ)
    (k i : Nat) (hi : i < n - k - 1)
    (hiL : i < (n + 1) - k - 1) (hiR : i + 1 < (n + 1) - k - 1)
    (j : Fin ((n + 1) + L'.length - k - 1))
    (hj' : (j : Nat) < n + (τ :: L').length - k - 1) :
    refineList (τ :: L') K k ⟨i, hi⟩ ⟨(j : Nat), hj'⟩ =
      aCoeff K τ i k * refineList L' (insertKnot K τ) k ⟨i, hiL⟩ j +
        bCoeff K τ i k * refineList L' (insertKnot K τ) k ⟨i + 1, hiR⟩ j := by
  rw [refineList]
  have hrow : n - k ≤ (n + 1) - k - 1 := by omega
  have hcol : n + (τ :: L').length - k - 1 ≤ (n + 1) + L'.length - k - 1 := by
    simp only [List.length_cons]
    exact Nat.sub_le_sub_right (Nat.sub_le_sub_right (by omega) k) 1
  change ((refineMatrix K τ k * (refineList L' (insertKnot K τ) k).submatrix
      (finCastLEOrderEmb hrow) id).submatrix id (finCastLEOrderEmb hcol)) ⟨i, hi⟩
      ⟨(j : Nat), hj'⟩ =
    aCoeff K τ i k * refineList L' (insertKnot K τ) k ⟨i, hiL⟩ j +
      bCoeff K τ i k * refineList L' (insertKnot K τ) k ⟨i + 1, hiR⟩ j
  simp only [Matrix.submatrix_apply]
  have hi0 : i < n - k := by omega
  have hi1 : i + 1 < n - k := by omega
  have hmul := refineMatrix_mul_apply K τ k
    (R' := (refineList L' (insertKnot K τ) k).submatrix (finCastLEOrderEmb hrow) id)
    (i := i) (hi := hi) (hi0 := hi0) (hi1 := hi1)
    (j := (finCastLEOrderEmb hcol) ⟨(j : Nat), hj'⟩)
  change (refineMatrix K τ k * (refineList L' (insertKnot K τ) k).submatrix
      (finCastLEOrderEmb hrow) id) ⟨i, hi⟩ ((finCastLEOrderEmb hcol) ⟨(j : Nat), hj'⟩) =
    aCoeff K τ i k * refineList L' (insertKnot K τ) k ⟨i, hiL⟩ j +
      bCoeff K τ i k * refineList L' (insertKnot K τ) k ⟨i + 1, hiR⟩ j
  rw [hmul]
  simp only [Matrix.submatrix_apply]
  have h1 : (finCastLEOrderEmb hrow) ⟨i, hi0⟩ = ⟨i, hiL⟩ := Fin.ext rfl
  have h2 : (finCastLEOrderEmb hcol) ⟨(j : Nat), hj'⟩ = j := Fin.ext rfl
  have h3 : (finCastLEOrderEmb hrow) ⟨i + 1, hi1⟩ = ⟨i + 1, hiR⟩ := Fin.ext rfl
  rw [h1, h2, h3]
  rfl
end ColomboGeneralK2.Odd
