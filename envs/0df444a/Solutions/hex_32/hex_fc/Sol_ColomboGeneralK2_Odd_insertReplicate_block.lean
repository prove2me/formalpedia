-- Prove2me | solution 1 for ColomboGeneralK2.Odd.insertReplicate_block
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:48:25.138769+00:00
-- url     : https://prove2.me/submissions/e8761277-e133-46b3-8bdd-eaa9af22332c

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
import Theorems.hex_a2.hex_b2.Thm_ColomboGeneralK2_Odd_insertList_nil_knotAt
import Theorems.hex_68.hex_68.Thm_ColomboGeneralK2_Odd_insertList_cons_knotAt
import Theorems.hex_6a.hex_ea.Thm_ColomboGeneralK2_Odd_insertPos_insertKnot_same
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
import Theorems.hex_73.hex_fd.Thm_ColomboGeneralK2_Odd_insertKnot_mono
import Theorems.hex_11.hex_bf.Thm_ColomboGeneralK2_Odd_knotAt_ge
import Theorems.hex_a8.hex_4e.Thm_ColomboGeneralK2_Odd_knotAt_insertKnot_eq
import Theorems.hex_63.hex_64.Thm_ColomboGeneralK2_Odd_knotAt_insertKnot_gt
import Theorems.hex_7f.hex_aa.Thm_ColomboGeneralK2_Odd_knotAt_insertKnot_lt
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
theorem _root_.solution {n : Nat} [NeZero n] {K : Fin n → ℝ} (hK : Monotone K)
    (τ : ℝ) (t : Nat) {μ : Nat} (hμlen : insertPos K τ + μ ≤ n)
    (hμflat : ∀ j, insertPos K τ ≤ j → j < insertPos K τ + μ → knotAt K j = τ)
    (hμlt : 0 < insertPos K τ → knotAt K (insertPos K τ - 1) < τ)
    (hμgt : insertPos K τ + μ < n → τ < knotAt K (insertPos K τ + μ)) :
    (∀ j, insertPos K τ ≤ j → j < insertPos K τ + μ + t →
      knotAt (insertList (List.replicate t τ) K) j = τ) ∧
    (0 < insertPos K τ →
      knotAt (insertList (List.replicate t τ) K) (insertPos K τ - 1) < τ) ∧
    (insertPos K τ + μ + t < n + t →
      τ < knotAt (insertList (List.replicate t τ) K) (insertPos K τ + μ + t)) := by
  induction t generalizing n K hK τ μ hμlen hμflat hμlt hμgt with
  | zero =>
      have hrep : List.replicate 0 τ = [] := rfl
      rw [hrep]
      constructor
      · intro j hj1 hj2
        rw [insertList_nil_knotAt]
        exact hμflat j hj1 hj2
      · constructor
        · intro hp0
          rw [insertList_nil_knotAt]
          exact hμlt hp0
        · intro hgt
          rw [insertList_nil_knotAt]
          have hgt' : insertPos K τ + μ < n := by omega
          exact hμgt hgt'
  | succ t ih =>
      have hp : insertPos (insertKnot K τ) τ = insertPos K τ :=
        insertPos_insertKnot_same hK τ
      have hμ'flat : ∀ j, insertPos (insertKnot K τ) τ ≤ j →
          j < insertPos (insertKnot K τ) τ + (μ + 1) →
          knotAt (insertKnot K τ) j = τ := by
        intro j hj1 hj2
        rw [hp] at hj1 hj2
        by_cases hje : j = insertPos K τ
        · rw [hje, knotAt_insertKnot_eq]
        · have hjgt : insertPos K τ < j := by omega
          have hjlen : j ≤ n := by omega
          rw [knotAt_insertKnot_gt K τ hjgt hjlen]
          have hj1m : j - 1 < n := by omega
          rw [knotAt_lt K (j - 1) hj1m]
          simpa [knotAt_lt K (j - 1) hj1m] using
            (hμflat (j - 1) (by omega) (by omega))
      have hμ'lt : 0 < insertPos (insertKnot K τ) τ →
          knotAt (insertKnot K τ) (insertPos (insertKnot K τ) τ - 1) < τ := by
        intro hp0
        rw [hp] at hp0 ⊢
        have hlt : insertPos K τ - 1 < insertPos K τ := by omega
        rw [knotAt_insertKnot_lt K τ hlt]
        exact hμlt hp0
      have hμ'gt : insertPos (insertKnot K τ) τ + (μ + 1) < n + 1 →
          τ < knotAt (insertKnot K τ) (insertPos (insertKnot K τ) τ + (μ + 1)) := by
        intro hgt
        rw [hp] at hgt ⊢
        have hidx : insertPos K τ + (μ + 1) = insertPos K τ + μ + 1 := by omega
        rw [hidx]
        have hjgt : insertPos K τ < insertPos K τ + μ + 1 := by omega
        have hjlen : insertPos K τ + μ + 1 ≤ n := by omega
        rw [knotAt_insertKnot_gt K τ hjgt hjlen]
        have hj1 : insertPos K τ + μ + 1 - 1 < n := by omega
        have hidx : insertPos K τ + μ + 1 - 1 = insertPos K τ + μ := by omega
        rw [hidx]
        rw [knotAt_lt K (insertPos K τ + μ) hj1]
        have hgt' : insertPos K τ + μ < n := by omega
        simpa [knotAt_lt K (insertPos K τ + μ) hj1] using hμgt hgt'
      have hih := ih (n := n + 1) (K := insertKnot K τ) (insertKnot_mono hK τ) τ
        (μ := μ + 1) (show insertPos (insertKnot K τ) τ + (μ + 1) ≤ n + 1 by omega)
        hμ'flat hμ'lt hμ'gt
      have hcons : knotAt (insertList (τ :: List.replicate t τ) K) =
          knotAt (insertList (List.replicate t τ) (insertKnot K τ)) :=
        insertList_cons_knotAt K τ (List.replicate t τ)
      constructor
      · intro j hj1 hj2
        rw [show List.replicate (t + 1) τ = τ :: List.replicate t τ by rfl]
        rw [hcons]
        exact hih.1 j (by rwa [hp]) (by
          rw [hp]
          omega)
      · constructor
        · intro hp0
          rw [show List.replicate (t + 1) τ = τ :: List.replicate t τ by rfl]
          rw [hcons, ← hp]
          exact hih.2.1 (by rwa [hp])
        · intro hgt
          rw [show List.replicate (t + 1) τ = τ :: List.replicate t τ by rfl]
          rw [hcons]
          have hidx : insertPos K τ + μ + (t + 1) = insertPos K τ + (μ + 1) + t := by omega
          rw [hidx, ← hp]
          exact hih.2.2 (by
            rw [hp]
            omega)
end ColomboGeneralK2.Odd
