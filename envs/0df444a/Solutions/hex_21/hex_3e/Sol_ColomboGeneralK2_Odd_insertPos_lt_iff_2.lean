-- Prove2me | solution 2 for ColomboGeneralK2.Odd.insertPos_lt_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:37:43.861791+00:00
-- url     : https://prove2.me/submissions/d2238b61-6832-4330-aec9-543b884ced2e

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_c0.hex_b7.Def_ColomboGeneralK2_OddFiniteBSpline
import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_be.hex_0d.Def_ColomboGeneralK2_OddBSplineRefinement
import Theorems.hex_9e.hex_f5.Thm_ColomboGeneralK2_Odd_card_fin_below
import Theorems.hex_27.hex_1c.Thm_ColomboGeneralK2_Odd_insertPos_dclosed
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
    (τ : ℝ) (i : Fin n) :
    K i < τ ↔ (i : Nat) < insertPos K τ := by
  let S : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ K i < τ)
  have hdown : ∀ ⦃i j : Fin n⦄, j ∈ S → i ≤ j → i ∈ S := by
    intro i j hj hij
    rw [Finset.mem_filter] at hj ⊢
    exact ⟨Finset.mem_univ _, insertPos_dclosed hK hj.2 hij⟩
  have hcard_lt : ∀ i : Fin n,
      (Finset.univ.filter (fun j : Fin n ↦ (j : Nat) < (i : Nat))).card = (i : Nat) := by
    intro i
    exact card_fin_below n (i : Nat) (le_of_lt i.2)
  have hS : S = Finset.univ.filter (fun i : Fin n ↦ (i : Nat) < S.card) := by
    ext i
    constructor
    · intro hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_contra hnot
      have hsub : Finset.univ.filter (fun j : Fin n ↦ (j : Nat) ≤ (i : Nat)) ⊆ S := by
        intro j hj
        have hjle : (j : Nat) ≤ (i : Nat) := (Finset.mem_filter.mp hj).2
        have hij : j ≤ i := Fin.le_iff_val_le_val.mpr hjle
        exact hdown hi hij
      have hcard : (Finset.univ.filter (fun j : Fin n ↦ (j : Nat) ≤ (i : Nat))).card =
          (i : Nat) + 1 := by
        have hE : (Finset.univ.filter (fun j : Fin n ↦ (j : Nat) ≤ (i : Nat))) =
            Finset.univ.filter (fun j : Fin n ↦ (j : Nat) < (i : Nat) + 1) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        rw [hE, card_fin_below n ((i : Nat) + 1) (by omega)]
      have hge : (i : Nat) + 1 ≤ S.card := by
        rw [← hcard]
        exact Finset.card_le_card hsub
      omega
    · intro hi
      rw [Finset.mem_filter] at hi
      by_contra hnot
      have hsub : S ⊆ Finset.univ.filter (fun j : Fin n ↦ (j : Nat) < (i : Nat)) := by
        intro j hj
        by_contra hnotj
        have hlt_not : ¬ (j : Nat) < (i : Nat) := by
          intro hlt
          exact hnotj (by rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hlt⟩)
        have hij : i ≤ j := Fin.le_iff_val_le_val.mpr (not_lt.mp hlt_not)
        exact hnot (hdown hj hij)
      have hcard : (Finset.univ.filter (fun j : Fin n ↦ (j : Nat) < (i : Nat))).card = (i : Nat) :=
        card_fin_below n (i : Nat) (le_of_lt i.2)
      have hle : S.card ≤ (i : Nat) := by
        rw [← hcard]
        exact Finset.card_le_card hsub
      omega
  unfold insertPos
  constructor
  · intro hi
    have hmem : i ∈ S := by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hi⟩
    rw [hS] at hmem
    exact (Finset.mem_filter.mp hmem).2
  · intro hi
    have hmem : i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : Nat) < S.card) := by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by simpa [S] using hi⟩
    rw [← hS] at hmem
    exact (Finset.mem_filter.mp hmem).2
end ColomboGeneralK2.Odd
