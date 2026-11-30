-- Prove2me | solution 2 for ColomboGeneralK2.Odd.knotAt_eq_lt_add
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:39:14.391135+00:00
-- url     : https://prove2.me/submissions/4c41c2ac-02cd-48e6-87fc-37745a3b63cc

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
import Theorems.hex_73.hex_6b.Thm_ColomboGeneralK2_Odd_card_fin_between
import Theorems.hex_33.hex_9a.Thm_ColomboGeneralK2_Odd_knotAt_eq_of_between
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
theorem _root_.solution {n : Nat} [NeZero n] {K : Fin n → ℝ} (hK : Monotone K)
    (τ : ℝ) {j : Nat} (hjn : j < n) (hjτ : knotAt K j = τ) :
    j < insertPos K τ + eqCount K τ := by
  by_contra hnot
  have hge : insertPos K τ + eqCount K τ ≤ j := le_of_not_gt hnot
  have hp : insertPos K τ ≤ j := by omega
  have hsub : Finset.univ.filter (fun i : Fin n => insertPos K τ ≤ (i : Nat) ∧
      (i : Nat) < insertPos K τ + eqCount K τ) ⊆
      Finset.univ.filter (fun i : Fin n => K i = τ) := by
    intro i hi
    have h := (Finset.mem_filter.mp hi).2
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    simpa [knotAt_lt K (i : Nat) i.isLt] using knotAt_eq_of_between hK τ h.1 h.2 i.isLt
  have hmem : ⟨j, hjn⟩ ∈ Finset.univ.filter (fun i : Fin n => K i = τ) := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    simpa [knotAt_lt K j hjn] using hjτ
  have hdis : Disjoint (Finset.univ.filter (fun i : Fin n => insertPos K τ ≤ (i : Nat) ∧
      (i : Nat) < insertPos K τ + eqCount K τ)) ({⟨j, hjn⟩} : Finset (Fin n)) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    have hi : (i : Nat) < insertPos K τ + eqCount K τ := (Finset.mem_filter.mp hi1).2.2
    have hij : i = ⟨j, hjn⟩ := Finset.mem_singleton.mp hi2
    have hval : (i : Nat) = j := by simpa using congrArg Fin.val hij
    omega
  have hsubU : Finset.univ.filter (fun i : Fin n => insertPos K τ ≤ (i : Nat) ∧
      (i : Nat) < insertPos K τ + eqCount K τ) ∪ ({⟨j, hjn⟩} : Finset (Fin n)) ⊆
      Finset.univ.filter (fun i : Fin n => K i = τ) := by
    intro i hi
    rw [Finset.mem_union] at hi
    rcases hi with h1 | h2
    · exact hsub h1
    · rw [Finset.mem_singleton] at h2
      rw [h2]
      exact hmem
  have hcard : (Finset.univ.filter (fun i : Fin n => insertPos K τ ≤ (i : Nat) ∧
      (i : Nat) < insertPos K τ + eqCount K τ)).card = eqCount K τ := by
    simpa [Nat.add_sub_cancel_left] using
      (card_fin_between (n := n) (a := insertPos K τ) (b := insertPos K τ + eqCount K τ)
        (by omega) (by omega))
  have hcardU : (Finset.univ.filter (fun i : Fin n => insertPos K τ ≤ (i : Nat) ∧
      (i : Nat) < insertPos K τ + eqCount K τ) ∪ ({⟨j, hjn⟩} : Finset (Fin n))).card =
      eqCount K τ + 1 := by
    rw [Finset.card_union_of_disjoint hdis]
    rw [hcard]
    simp
  have hle : eqCount K τ + 1 ≤ eqCount K τ := by
    rw [← hcardU]
    unfold eqCount
    exact Finset.card_le_card hsubU
  omega
end ColomboGeneralK2.Odd
