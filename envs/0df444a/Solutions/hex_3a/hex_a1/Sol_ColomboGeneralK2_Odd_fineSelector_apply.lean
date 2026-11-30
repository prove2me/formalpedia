-- Prove2me | solution 1 for ColomboGeneralK2.Odd.fineSelector_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:42:58.990472+00:00
-- url     : https://prove2.me/submissions/b41651c6-7f22-4a8a-b44c-d2f06a387d6a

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
import Theorems.hex_77.hex_4f.Thm_ColomboGeneralK2_Odd_splineOn_flat_selector
import Theorems.hex_e9.hex_db.Thm_ColomboGeneralK2_Odd_knotAt_lt_of_lt_insertPos
import Theorems.hex_b2.hex_4b.Thm_ColomboGeneralK2_Odd_fineKnotVector_mono
import Theorems.hex_cc.hex_a5.Thm_ColomboGeneralK2_Odd_insertPos_fineKnotVector
import Theorems.hex_16.hex_39.Thm_ColomboGeneralK2_Odd_knotAt_openKnot_first
import Theorems.hex_13.hex_6e.Thm_ColomboGeneralK2_Odd_fineSampleAnchor_lt_length
import Theorems.hex_90.hex_ab.Thm_ColomboGeneralK2_Odd_fineSample_block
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
theorem _root_.solution {m : Nat} (D : TwoFanData m) (x : Fin (2 * m) → ℝ)
    [instN : NeZero (4 * m - 2 + 2 * m * (m - 1))]
    (hx : StrictMono x) (hinside : SamplesInsideAnchors D x) (r : Fin (2 * m)) (j : Nat)
    (hj : j + (m - 2) + 1 ≤ 4 * m - 2 + 2 * m * (m - 1)) :
    splineOn (fineKnotVector D x) j (m - 2) (x r) = if j = fineSelectorVal D x r then 1 else 0 := by
  letI : NeZero (4 * m - 2) := ⟨by have hm := D.hm; omega⟩
  have hblock := fineSample_block D x hx hinside r
  have hleN := fineSampleAnchor_lt_length D x hx hinside r
  have hm0 : 2 ≤ m := D.hm
  have ha0 : 0 < fineSampleAnchor D x r := by
    have hmem : ⟨0, by have hm := D.hm; omega⟩ ∈
        Finset.univ.filter (fun i : Fin (4 * m - 2) => D.openKnot i < x r) := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [← knotAt_lt D.openKnot 0 (by have hm := D.hm; omega)]
      rw [knotAt_openKnot_first D]
      exact (hinside r).1
    have hpos : 0 < (Finset.univ.filter (fun i : Fin (4 * m - 2) => D.openKnot i < x r)).card :=
      Finset.card_pos.mpr ⟨⟨0, by have hm := D.hm; omega⟩, hmem⟩
    change 0 < insertPos D.openKnot (x r) + (r : Nat) * (m - 1)
    exact Nat.lt_of_lt_of_le hpos (Nat.le_add_right _ ((r : Nat) * (m - 1)))
  have hsum1 : 1 ≤ fineSampleAnchor D x r + fineSampleEqCount D x r + (m - 1) := by omega
  have hb1 : (fineSampleAnchor D x r + fineSampleEqCount D x r + (m - 1) - 1) + 1 =
      fineSampleAnchor D x r + fineSampleEqCount D x r + (m - 1) := by omega
  have hbn : fineSampleAnchor D x r + fineSampleEqCount D x r + (m - 1) - 1 + 1 <
      4 * m - 2 + 2 * m * (m - 1) := by
    rw [hb1]
    omega
  have hb : fineSampleAnchor D x r ≤
      fineSampleAnchor D x r + fineSampleEqCount D x r + (m - 1) - 1 := by
    have hm := D.hm
    omega
  have hleft' : knotAt (fineKnotVector D x) (fineSampleAnchor D x r - 1) < x r := by
    have hlt : fineSampleAnchor D x r - 1 < insertPos (fineKnotVector D x) (x r) := by
      rw [insertPos_fineKnotVector D x hx r]
      exact Nat.sub_one_lt (Nat.ne_of_gt ha0)
    have hjn : fineSampleAnchor D x r - 1 < 4 * m - 2 + 2 * m * (m - 1) := by omega
    exact knotAt_lt_of_lt_insertPos (fineKnotVector_mono D x) (x r) hjn hlt
  have hright' : x r < knotAt (fineKnotVector D x)
      (fineSampleAnchor D x r + fineSampleEqCount D x r + (m - 1) - 1 + 1) := by
    rw [hb1]
    exact hblock.2.2 (by omega : fineSampleAnchor D x r + fineSampleEqCount D x r + (m - 1) <
      4 * m - 2 + 2 * m * (m - 1))
  have hsel := splineOn_flat_selector (fineKnotVector_mono D x) (x r) (m - 2) hb hbn
    (by
      have hm := D.hm
      omega : m - 2 ≤ fineSampleAnchor D x r + fineSampleEqCount D x r + (m - 1) - 1 - fineSampleAnchor D x r)
    (by
      intro j hj1 hj2
      exact hblock.1 j hj1 (by omega : j < fineSampleAnchor D x r + fineSampleEqCount D x r + (m - 1)))
    hleft' hright'
  have hselval : fineSampleAnchor D x r + fineSampleEqCount D x r + (m - 1) - 1 - (m - 2) = fineSelectorVal D x r := by
    unfold fineSelectorVal
    omega
  simpa [hselval] using hsel j hj
end ColomboGeneralK2.Odd
