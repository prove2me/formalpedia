-- Prove2me | solution 1 for ColomboGeneralK2.Odd.refineList_isTotallyNonnegative
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:41:20.459941+00:00
-- url     : https://prove2.me/submissions/bcbd1820-d48f-425e-b6ab-405f1da22573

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
import Theorems.hex_b8.hex_91.Thm_ColomboGeneralK2_Odd_isTotallyNonnegative_submatrix
import Theorems.hex_2b.hex_4f.Thm_ColomboGeneralK2_Odd_selectorMatrix_isTotallyNonnegative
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
import Theorems.hex_b7.hex_41.Thm_ColomboGeneralK2_Odd_isTotallyNonnegative_mul
import Theorems.hex_11.hex_bf.Thm_ColomboGeneralK2_Odd_knotAt_ge
import Theorems.hex_c9.hex_b0.Thm_ColomboGeneralK2_Odd_knotAt_lt
import Theorems.hex_04.hex_16.Thm_ColomboGeneralK2_Odd_pairWedge_betaColumns
import Theorems.hex_fc.hex_ac.Thm_ColomboGeneralK2_Odd_refineMatrix_isTotallyNonnegative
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
theorem _root_.solution (L : List ℝ) {n : Nat} [NeZero n] (K : Fin n → ℝ)
    (hK : Monotone K) (k : Nat) : IsTotallyNonnegative (refineList L K k) := by
  induction L generalizing n K hK k with
  | nil =>
      let p : Fin (n - k - 1) → Fin (n - k - 1) := id
      have hp : StrictMono p := by
        intro a b hab
        exact hab
      have hsel := selectorMatrix_isTotallyNonnegative p hp
      simpa [refineList, p, Fin.ext_iff] using hsel
  | cons τ L' ih =>
      have hK' : Monotone (insertKnot K τ) := insertKnot_mono hK τ
      have hR : IsTotallyNonnegative (refineList L' (insertKnot K τ) k) := ih (insertKnot K τ) hK' k
      let hrow : n - k ≤ (n + 1) - k - 1 := by omega
      let hcol : n + L'.length + 1 - k - 1 ≤ (n + 1) + L'.length - k - 1 := by omega
      have hR' : IsTotallyNonnegative ((refineList L' (insertKnot K τ) k).submatrix (finCastLEOrderEmb hrow) id) :=
        isTotallyNonnegative_submatrix (refineList L' (insertKnot K τ) k)
          (finCastLEOrderEmb hrow) (OrderEmbedding.id _) hR
      have hmul : IsTotallyNonnegative
          (refineMatrix K τ k * (refineList L' (insertKnot K τ) k).submatrix (finCastLEOrderEmb hrow) id) :=
        isTotallyNonnegative_mul (refineMatrix K τ k)
          ((refineList L' (insertKnot K τ) k).submatrix (finCastLEOrderEmb hrow) id)
          (refineMatrix_isTotallyNonnegative hK τ k) hR'
      let M : Matrix (Fin (n - k - 1)) (Fin ((n + 1) + L'.length - k - 1)) ℝ :=
        refineMatrix K τ k * (refineList L' (insertKnot K τ) k).submatrix (finCastLEOrderEmb hrow) id
      have hres : IsTotallyNonnegative (M.submatrix id (finCastLEOrderEmb hcol)) :=
        isTotallyNonnegative_submatrix M (OrderEmbedding.id _) (finCastLEOrderEmb hcol) hmul
      simpa [refineList, hrow, hcol] using hres
end ColomboGeneralK2.Odd
