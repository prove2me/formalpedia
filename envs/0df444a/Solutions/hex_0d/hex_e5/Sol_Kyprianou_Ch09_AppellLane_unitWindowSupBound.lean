-- Prove2me | solution 1 for Kyprianou.Ch09.AppellLane.unitWindowSupBound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T03:20:34.303861+00:00
-- url     : https://prove2.me/submissions/966d6d49-0b93-4cd7-a0d2-e0e948f04956

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.NNReal.Defs
import Mathlib.Order.ConditionallyCompleteLattice.Basic

set_option autoImplicit false
open Set
open scoped NNReal BigOperators

/-- Bound the running maximum on an integer time interval by the sum of
the nonnegative running maxima of the local increments on its unit blocks. -/
theorem solution (f : ℝ≥0 → ℝ) (B : ℕ → ℝ)
    (hB : ∀ k, 0 ≤ B k)
    (hInc : ∀ k : ℕ, ∀ s : ℝ≥0, s ≤ 1 →
      f ((k : ℝ≥0) + s) - f (k : ℝ≥0) ≤ B k) :
    ∀ N : ℕ, sSup (f '' Iic (N : ℝ≥0)) ≤ f 0 + ∑ k ∈ Finset.range N, B k := by
  have hpath (N : ℕ) : ∀ t : ℝ≥0, t ≤ (N : ℝ≥0) →
      f t ≤ f 0 + ∑ k ∈ Finset.range N, B k := by
    induction N with
    | zero =>
      intro t ht
      have he : t = 0 := le_antisymm (by simpa using ht) zero_le
      simp [he]
    | succ N ih =>
      intro t ht
      rw [Finset.sum_range_succ, ← add_assoc]
      by_cases he : t ≤ (N : ℝ≥0)
      · exact (ih t he).trans (le_add_of_nonneg_right (hB N))
      · have htn : (N : ℝ≥0) ≤ t := le_of_not_ge he
        have hdiff : t - (N : ℝ≥0) ≤ 1 := tsub_le_iff_right.mpr
          (by simpa [Nat.cast_succ, add_comm] using ht)
        have hdel := hInc N (t - (N : ℝ≥0)) hdiff
        rw [add_tsub_cancel_of_le htn] at hdel
        exact ((sub_le_iff_le_add).mp hdel).trans
          (by simpa [add_comm] using add_le_add_right (ih N le_rfl) (B N))
  intro N
  apply csSup_le (show (f '' Iic (N : ℝ≥0)).Nonempty from
    ⟨f 0, 0, (show 0 ≤ (N : ℝ≥0) from zero_le), rfl⟩)
  rintro _ ⟨t, ht, rfl⟩
  exact hpath N t ht
