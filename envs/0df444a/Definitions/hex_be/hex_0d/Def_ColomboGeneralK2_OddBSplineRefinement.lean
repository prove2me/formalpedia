-- Prove2me | Definitions.hex_be.hex_0d.Def_ColomboGeneralK2_OddBSplineRefinement
-- name    : ColomboGeneralK2_OddBSplineRefinement
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T00:46:13.509132+00:00
-- url     : https://prove2.me/theorems/be0de346-74a6-53f4-b242-ee8cc931d618
-- title:
--   Odd BSpline Refinement
-- statement:
--   Definitions and structural lemmas for Odd BSpline Refinement, from hkjtsgmc79-boop (see pinned Apache-2.0 LICENSE and CITATION.cff)'s pinned Positivity of Odd Colombo Determinants via B-Spline Collocation and Pfaffian Identities development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineRefinement.lean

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
namespace ColomboGeneralK2.Odd
noncomputable section
def insertPos {n : Nat} [NeZero n] (K : Fin n → ℝ) (τ : ℝ) : Nat :=
  (Finset.univ.filter (fun i : Fin n ↦ K i < τ)).card
theorem insertPos_le {n : Nat} [NeZero n] (K : Fin n → ℝ) (τ : ℝ) :
    insertPos K τ ≤ n := by
  unfold insertPos
  have h : (Finset.univ.filter (fun i : Fin n ↦ K i < τ)).card ≤
      (Finset.univ : Finset (Fin n)).card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  simpa [Finset.card_univ, Fintype.card_fin] using h
def insertKnot {n : Nat} [NeZero n] (K : Fin n → ℝ) (τ : ℝ) : Fin (n + 1) → ℝ :=
  fun i ↦
    if h1 : (i : Nat) < insertPos K τ then
      K ⟨(i : Nat), lt_of_lt_of_le h1 (insertPos_le K τ)⟩
    else if h2 : (i : Nat) = insertPos K τ then τ
    else K ⟨(i : Nat) - 1, by
      have hi : (i : Nat) < n + 1 := i.2
      have hnlt : ¬ (i : Nat) < insertPos K τ := h1
      have hneq : (i : Nat) ≠ insertPos K τ := h2
      omega⟩
def aCoeff {n : Nat} [NeZero n] (K : Fin n → ℝ) (τ : ℝ) (i k : Nat) : ℝ :=
  let p := insertPos K τ
  if i + k + 1 < p then 1
  else if p ≤ i then 0
  else (τ - knotAt K i) / (knotAt (insertKnot K τ) (i + k + 1) - knotAt K i)
def bCoeff {n : Nat} [NeZero n] (K : Fin n → ℝ) (τ : ℝ) (i k : Nat) : ℝ :=
  let p := insertPos K τ
  if i + k + 1 < p then 0
  else if p ≤ i then 1
  else (knotAt (insertKnot K τ) (i + k + 2) - τ) /
    (knotAt (insertKnot K τ) (i + k + 2) - knotAt (insertKnot K τ) (i + 1))
def refineMatrix {n : Nat} [NeZero n] (K : Fin n → ℝ) (τ : ℝ) (k : Nat) :
    Matrix (Fin (n - k - 1)) (Fin (n - k)) ℝ :=
  fun i j ↦ if (j : Nat) = (i : Nat) then aCoeff K τ (i : Nat) k
    else if (j : Nat) = (i : Nat) + 1 then bCoeff K τ (i : Nat) k
    else 0
end
end ColomboGeneralK2.Odd


