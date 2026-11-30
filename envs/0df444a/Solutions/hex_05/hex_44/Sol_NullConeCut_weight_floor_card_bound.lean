-- Prove2me | solution 1 for NullConeCut.weight_floor_card_bound
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-28T00:54:04.136022+00:00
-- url     : https://prove2.me/submissions/342eab73-d1c3-48e0-902e-eecaf69b92a1

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

theorem solution {ι : Type*} (P : Finset ι) (w : ι → ℝ) {c B : ℝ}
    (hc : 0 < c) (floor : ∀ i ∈ P, c ≤ w i) (budget : ∑ i ∈ P, w i ≤ B) :
    (P.card : ℝ) * c ≤ ∑ i ∈ P, w i ∧ (P.card : ℝ) ≤ B / c := by
  have mass : (P.card : ℝ) * c ≤ ∑ i ∈ P, w i := by
    simpa using Finset.sum_le_sum floor
  exact ⟨mass, (le_div_iff₀ hc).mpr (mass.trans budget)⟩
