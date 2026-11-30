-- Prove2me | solution 1 for GlobalTheory.FlagCurve.toForm_pLow_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:11:17.954253+00:00
-- url     : https://prove2.me/submissions/09663c15-ae66-4a9c-a0aa-0e1f56cb98c3

import Mathlib
import Definitions.hex_b1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperFact
import Definitions.hex_88.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WinSet
import Definitions.hex_4d.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormLowPolyEqNegSumCrossing

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.FlagPoly GlobalTheory.FlagForm GlobalTheory.FlagCurve Formalism.DegreeFormula
open GlobalTheory GlobalTheory.FlagCurve
namespace GlobalTheory.FlagCurve
theorem _root_.solution (ι : Type) [Fintype ι] [DecidableEq ι] (N j : ℕ) (τ : ι) :
    (toForm (pLow j τ 1 : Pol ι N) : FormPol ι N) =
      -∑ s ∈ (crSet ι N j).filter (fun s => s.1 = τ), X s := by
  have h1 : ∑ s ∈ (crSet ι N j).filter (fun s => s.1 = τ), (X s : FormPol ι N) =
      ∑ a : Fin N, ∑ b : Fin N,
        if a < b ∧ (a : ℕ) < j ∧ j ≤ (b : ℕ) then X (τ, a, b) else 0 := by
    rw [crSet, Finset.filter_filter, Finset.sum_filter, Fintype.sum_prod_type,
      Finset.sum_eq_single τ]
    · rw [Fintype.sum_prod_type]
      simp only [and_true]
    · intro t _ ht
      simp [ht]
    · simp
  rw [h1, toForm, pLow, map_sum, Finset.sum_filter]
  simp only [pow_one, aeval_X, rootForm]
  have h2 : ∀ i : Fin N, (if (i : ℕ) < j then
      ((∑ a : Fin N, if a < i then X (τ, a, i) else 0) -
        ∑ b : Fin N, if i < b then X (τ, i, b) else 0 : FormPol ι N) else 0) =
      (∑ a : Fin N, if a < i ∧ (i : ℕ) < j then X (τ, a, i) else 0) -
        ∑ b : Fin N, if i < b ∧ (i : ℕ) < j then X (τ, i, b) else 0 := by
    intro i
    by_cases h : (i : ℕ) < j <;> simp [h]
  simp only [h2]
  rw [Finset.sum_sub_distrib, Finset.sum_comm, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hab : a < b
  · have hab' : (a : ℕ) < b := hab
    by_cases hb : (b : ℕ) < j
    · have ha : (a : ℕ) < j := by omega
      simp [hab, hb, ha, not_le.mpr hb]
    · by_cases ha : (a : ℕ) < j
      · simp [hab, hb, ha, not_lt.mp hb]
      · simp [hb, ha]
  · simp [hab]
end GlobalTheory.FlagCurve
