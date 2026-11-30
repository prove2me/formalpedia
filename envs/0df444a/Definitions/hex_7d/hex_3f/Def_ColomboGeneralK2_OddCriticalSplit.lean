-- Prove2me | Definitions.hex_7d.hex_3f.Def_ColomboGeneralK2_OddCriticalSplit
-- name    : ColomboGeneralK2_OddCriticalSplit
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T01:18:27.367846+00:00
-- url     : https://prove2.me/theorems/7d3fba62-c696-5447-9482-bd6c17294b7e
-- title:
--   Odd Critical Split
-- statement:
--   Definitions and structural lemmas for Odd Critical Split, from hkjtsgmc79-boop (see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Positivity of Odd Colombo Determinants via B-Spline Collocation and Pfaffian Identities development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddCriticalSplit.lean

import Definitions.hex_01.hex_d3.Def_ColomboGeneralK2_OddCriticalTieFree
import Definitions.hex_af.hex_a8.Def_ColomboGeneralK2_OddPairedSplitLimit
import Mathlib.Data.Finset.Sort
import Theorems.hex_42.hex_05.Thm_ColomboGeneralK2_OddPlucker_frontPerm_succ
import Theorems.hex_74.hex_ea.Thm_ColomboGeneralK2_OddPlucker_frontPerm_zero
import Theorems.hex_3a.hex_6e.Thm_ColomboGeneralK2_OddPlucker_qBigJOneP_addTwo
import Theorems.hex_c9.hex_be.Thm_ColomboGeneralK2_OddPlucker_qBigJOneP_one
import Theorems.hex_18.hex_ae.Thm_ColomboGeneralK2_OddPlucker_qBigJOneP_zero
import Theorems.hex_78.hex_16.Thm_ColomboGeneralK2_OddPlucker_qRow_addTwo
import Theorems.hex_bb.hex_b7.Thm_ColomboGeneralK2_OddPlucker_qRow_one
import Theorems.hex_89.hex_57.Thm_ColomboGeneralK2_OddPlucker_qRow_zero
import Theorems.hex_c8.hex_4c.Thm_ColomboGeneralK2_Odd_FanMinorWindow_bl_params
import Theorems.hex_25.hex_69.Thm_ColomboGeneralK2_Odd_FanMinorWindow_br_params
import Theorems.hex_e6.hex_51.Thm_ColomboGeneralK2_Odd_FanMinorWindow_fanRows_val
import Theorems.hex_40.hex_c7.Thm_ColomboGeneralK2_Odd_FanMinorWindow_firstLeft_val
import Theorems.hex_5a.hex_36.Thm_ColomboGeneralK2_Odd_FanMinorWindow_lastRight_val
import Theorems.hex_91.hex_cd.Thm_ColomboGeneralK2_Odd_FanMinorWindow_leftOneFan_q
import Theorems.hex_7c.hex_1b.Thm_ColomboGeneralK2_Odd_FanMinorWindow_leftOneFan_side
import Theorems.hex_0c.hex_d3.Thm_ColomboGeneralK2_Odd_FanMinorWindow_mid_params
import Theorems.hex_0b.hex_cc.Thm_ColomboGeneralK2_Odd_FanMinorWindow_q_eq
import Theorems.hex_60.hex_30.Thm_ColomboGeneralK2_Odd_FanMinorWindow_rightOneFan_q
import Theorems.hex_6a.hex_91.Thm_ColomboGeneralK2_Odd_FanMinorWindow_rightOneFan_side
import Theorems.hex_b5.hex_d0.Thm_ColomboGeneralK2_Odd_FanMinorWindow_seamKnot_slide
import Theorems.hex_cb.hex_ca.Thm_ColomboGeneralK2_Odd_FanMinorWindow_tl_params
import Theorems.hex_4c.hex_e0.Thm_ColomboGeneralK2_Odd_FanMinorWindow_tr_params
import Theorems.hex_1a.hex_ab.Thm_ColomboGeneralK2_Odd_OneFanWindow_firstLabel_val
import Theorems.hex_6d.hex_7b.Thm_ColomboGeneralK2_Odd_OneFanWindow_lastLabel_val
import Theorems.hex_58.hex_52.Thm_ColomboGeneralK2_Odd_OneFanWindow_rootAt_eq_openKnot
import Theorems.hex_08.hex_e7.Thm_ColomboGeneralK2_Odd_OneFanWindow_rows_val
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
import Theorems.hex_ca.hex_d9.Thm_ColomboGeneralK2_Odd_prefixOrderEmb_apply
import Theorems.hex_18.hex_a6.Thm_ColomboGeneralK2_Odd_splineOn_succ
import Theorems.hex_84.hex_de.Thm_ColomboGeneralK2_Odd_splineOn_zero
import Theorems.hex_62.hex_8c.Thm_ColomboGeneralK2_Odd_splitDet_self
import Theorems.hex_2f.hex_47.Thm_ColomboGeneralK2_Odd_splitMatrix_self
import Theorems.hex_9c.hex_12.Thm_ColomboGeneralK2_Odd_suffixOrderEmb_apply
import Theorems.hex_7a.hex_30.Thm_ColomboGeneralK2_Odd_truncPow_of_nonpos
import Theorems.hex_f4.hex_3f.Thm_ColomboGeneralK2_Odd_truncPow_of_pos
import Theorems.hex_f9.hex_14.Thm_ColomboGeneralK2_erasePairVector_get
import Theorems.hex_7b.hex_5a.Thm_ColomboGeneralK2_groupedSelectedPairMatrix_det_one
import Theorems.hex_1d.hex_00.Thm_ColomboGeneralK2_groupedSelectedPairMatrix_det_three
import Theorems.hex_c9.hex_51.Thm_ColomboGeneralK2_groupedSelectedPairMatrix_det_two
import Theorems.hex_ce.hex_a2.Thm_ColomboGeneralK2_groupedSelectedPairMatrix_left
import Theorems.hex_bf.hex_bd.Thm_ColomboGeneralK2_groupedSelectedPairMatrix_right
import Theorems.hex_a5.hex_86.Thm_ColomboGeneralK2_pairColumnEquiv_left_val
import Theorems.hex_9c.hex_81.Thm_ColomboGeneralK2_pairColumnEquiv_right_val
import Theorems.hex_76.hex_79.Thm_ColomboGeneralK2_perfectShufflePerm_grouped_left
import Theorems.hex_72.hex_10.Thm_ColomboGeneralK2_perfectShufflePerm_grouped_right
import Theorems.hex_77.hex_5e.Thm_ColomboGeneralK2_perfectShufflePerm_sign_one
import Theorems.hex_87.hex_43.Thm_ColomboGeneralK2_perfectShufflePerm_sign_three
import Theorems.hex_c9.hex_67.Thm_ColomboGeneralK2_perfectShufflePerm_sign_two
import Theorems.hex_df.hex_cc.Thm_ColomboGeneralK2_selectedPairMatrix_apply
import Theorems.hex_80.hex_27.Thm_ColomboGeneralK2_selectedPairMatrix_pairCol
import Theorems.hex_cd.hex_57.Thm_ColomboGeneralK2_sortedPairEquiv_apply
import Theorems.hex_ec.hex_eb.Thm_ColomboGeneralK2_sumSideEquiv_inl
import Theorems.hex_9b.hex_41.Thm_ColomboGeneralK2_sumSideEquiv_inr
attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.bl_params
attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.br_params
attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.fanRows_val
attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.firstLeft_val
attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.lastRight_val
attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.leftOneFan_q
attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.leftOneFan_side
attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.mid_params
attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.q_eq
attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.rightOneFan_q
attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.rightOneFan_side
attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.seamKnot_slide
attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.tl_params
attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.tr_params
attribute [local simp] ColomboGeneralK2.Odd.OneFanWindow.firstLabel_val
attribute [local simp] ColomboGeneralK2.Odd.OneFanWindow.lastLabel_val
attribute [local simp] ColomboGeneralK2.Odd.OneFanWindow.rootAt_eq_openKnot
attribute [local simp] ColomboGeneralK2.Odd.OneFanWindow.rows_val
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
attribute [local simp] ColomboGeneralK2.Odd.prefixOrderEmb_apply
attribute [local simp] ColomboGeneralK2.Odd.splineOn_succ
attribute [local simp] ColomboGeneralK2.Odd.splineOn_zero
attribute [local simp] ColomboGeneralK2.Odd.splitDet_self
attribute [local simp] ColomboGeneralK2.Odd.splitMatrix_self
attribute [local simp] ColomboGeneralK2.Odd.suffixOrderEmb_apply
attribute [local simp] ColomboGeneralK2.Odd.truncPow_of_nonpos
attribute [local simp] ColomboGeneralK2.Odd.truncPow_of_pos
attribute [local simp] ColomboGeneralK2.OddPlucker.frontPerm_succ
attribute [local simp] ColomboGeneralK2.OddPlucker.frontPerm_zero
attribute [local simp] ColomboGeneralK2.OddPlucker.qBigJOneP_addTwo
attribute [local simp] ColomboGeneralK2.OddPlucker.qBigJOneP_one
attribute [local simp] ColomboGeneralK2.OddPlucker.qBigJOneP_zero
attribute [local simp] ColomboGeneralK2.OddPlucker.qRow_addTwo
attribute [local simp] ColomboGeneralK2.OddPlucker.qRow_one
attribute [local simp] ColomboGeneralK2.OddPlucker.qRow_zero
attribute [local simp] ColomboGeneralK2.erasePairVector_get
attribute [local simp] ColomboGeneralK2.groupedSelectedPairMatrix_det_one
attribute [local simp] ColomboGeneralK2.groupedSelectedPairMatrix_det_three
attribute [local simp] ColomboGeneralK2.groupedSelectedPairMatrix_det_two
attribute [local simp] ColomboGeneralK2.groupedSelectedPairMatrix_left
attribute [local simp] ColomboGeneralK2.groupedSelectedPairMatrix_right
attribute [local simp] ColomboGeneralK2.pairColumnEquiv_left_val
attribute [local simp] ColomboGeneralK2.pairColumnEquiv_right_val
attribute [local simp] ColomboGeneralK2.perfectShufflePerm_grouped_left
attribute [local simp] ColomboGeneralK2.perfectShufflePerm_grouped_right
attribute [local simp] ColomboGeneralK2.perfectShufflePerm_sign_one
attribute [local simp] ColomboGeneralK2.perfectShufflePerm_sign_three
attribute [local simp] ColomboGeneralK2.perfectShufflePerm_sign_two
attribute [local simp] ColomboGeneralK2.selectedPairMatrix_apply
attribute [local simp] ColomboGeneralK2.selectedPairMatrix_pairCol
attribute [local simp] ColomboGeneralK2.sortedPairEquiv_apply
attribute [local simp] ColomboGeneralK2.sumSideEquiv_inl
attribute [local simp] ColomboGeneralK2.sumSideEquiv_inr


set_option autoImplicit true
namespace ColomboGeneralK2.Odd
open Filter
open scoped BigOperators Topology
noncomputable section
def CrossFamilyDistinct {m : Nat} (s u : Fin m → Real) : Prop :=
  ∀ i j, s i ≠ u j
structure SortedKnotLabel (m : Nat) where
  val : Fin m ⊕ Fin m
deriving DecidableEq, Fintype
def sortedKnotLabelEquiv (m : Nat) :
    (Fin m ⊕ Fin m) ≃ SortedKnotLabel m where
  toFun := SortedKnotLabel.mk
  invFun := SortedKnotLabel.val
  left_inv _ := rfl
  right_inv _ := rfl
theorem sumElim_injective_of_crossFamilyDistinct {m : Nat}
    {s u : Fin m → Real} (hs : StrictMono s) (hu : StrictMono u)
    (hcross : CrossFamilyDistinct s u) :
    Function.Injective (Sum.elim s u) := by
  intro a b hab
  cases a with
  | inl i =>
      cases b with
      | inl j =>
          simp only [Sum.elim_inl] at hab
          exact congrArg Sum.inl (hs.injective hab)
      | inr j =>
          simp only [Sum.elim_inl, Sum.elim_inr] at hab
          exact (hcross i j hab).elim
  | inr i =>
      cases b with
      | inl j =>
          simp only [Sum.elim_inr, Sum.elim_inl] at hab
          exact (hcross j i hab.symm).elim
      | inr j =>
          simp only [Sum.elim_inr] at hab
          exact congrArg Sum.inr (hu.injective hab)
def anchorRadius {m : Nat} (x : Fin (2 * m) → Real)
    (s u : Fin m → Real) : Real :=
  ∑ i, |s i| + ∑ j, |u j| + ∑ k, |x k| + 1
noncomputable def twoFanDataOfDistinct {m : Nat}
    (hm : 3 ≤ m) (x : Fin (2 * m) → Real) (s u : Fin m → Real)
    (hs : StrictMono s) (hu : StrictMono u) (hpair : Paired s u)
    (hcross : CrossFamilyDistinct s u) : TwoFanData m := by
  have hf0 : Function.Injective (Sum.elim s u) :=
    sumElim_injective_of_crossFamilyDistinct hs hu hcross
  let f : SortedKnotLabel m → Real := fun a ↦ Sum.elim s u a.val
  have hf : Function.Injective f := by
    intro a b hab
    cases a with
    | mk a =>
      cases b with
      | mk b =>
        exact congrArg SortedKnotLabel.mk (hf0 hab)
  letI : LinearOrder (SortedKnotLabel m) := LinearOrder.lift' f hf
  let e : Fin (2 * m) ≃o SortedKnotLabel m :=
    Fintype.orderIsoFinOfCardEq (SortedKnotLabel m) (k := 2 * m) (by
      simpa [two_mul] using
        (Fintype.card_congr (sortedKnotLabelEquiv m).symm))
  refine
    { hm := by omega
      merge :=
        { rank := (sortedKnotLabelEquiv m).trans e.symm.toEquiv
          left_strict := ?_
          right_strict := ?_
          paired := ?_ }
      z := fun q ↦ f (e q)
      z_strict := ?_
      leftAnchor := -anchorRadius x s u
      rightAnchor := anchorRadius x s u
      leftAnchor_lt := ?_
      lt_rightAnchor := ?_ }
  · intro i j hij
    apply e.symm.strictMono
    change s i < s j
    exact hs hij
  · intro i j hij
    apply e.symm.strictMono
    change u i < u j
    exact hu hij
  · intro j
    apply e.symm.strictMono
    change s j < u j
    exact hpair j
  · intro a b hab
    change f (e a) < f (e b)
    exact e.strictMono hab
  · intro q
    have hs0 : 0 ≤ ∑ i, |s i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hu0 : 0 ≤ ∑ i, |u i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hx0 : 0 ≤ ∑ i, |x i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hR : |f (e q)| < anchorRadius x s u := by
      cases hq : (e q).val with
      | inl i =>
        have hi : |s i| ≤ ∑ j, |s j| :=
          Finset.single_le_sum (fun j _ ↦ abs_nonneg (s j)) (Finset.mem_univ i)
        have hfe : f (e q) = s i := by simp [f, hq]
        rw [hfe]
        unfold anchorRadius
        linarith
      | inr i =>
        have hi : |u i| ≤ ∑ j, |u j| :=
          Finset.single_le_sum (fun j _ ↦ abs_nonneg (u j)) (Finset.mem_univ i)
        have hfe : f (e q) = u i := by simp [f, hq]
        rw [hfe]
        unfold anchorRadius
        linarith
    exact lt_of_lt_of_le (neg_lt_neg hR) (neg_abs_le _)
  · intro q
    have hs0 : 0 ≤ ∑ i, |s i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hu0 : 0 ≤ ∑ i, |u i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hx0 : 0 ≤ ∑ i, |x i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hR : |f (e q)| < anchorRadius x s u := by
      cases hq : (e q).val with
      | inl i =>
        have hi : |s i| ≤ ∑ j, |s j| :=
          Finset.single_le_sum (fun j _ ↦ abs_nonneg (s j)) (Finset.mem_univ i)
        have hfe : f (e q) = s i := by simp [f, hq]
        rw [hfe]
        unfold anchorRadius
        linarith
      | inr i =>
        have hi : |u i| ≤ ∑ j, |u j| :=
          Finset.single_le_sum (fun j _ ↦ abs_nonneg (u j)) (Finset.mem_univ i)
        have hfe : f (e q) = u i := by simp [f, hq]
        rw [hfe]
        unfold anchorRadius
        linarith
    exact lt_of_le_of_lt (le_abs_self _) hR
end
end ColomboGeneralK2.Odd


