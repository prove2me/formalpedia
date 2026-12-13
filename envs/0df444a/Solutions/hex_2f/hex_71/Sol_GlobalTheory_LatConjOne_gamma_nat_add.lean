-- Prove2me | solution 1 for GlobalTheory.LatConjOne.gamma_nat_add
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T04:09:32.307809+00:00
-- url     : https://prove2.me/submissions/f610c4fd-cfae-4f52-a310-549020d0dc40

import Mathlib

theorem solution (k m : ℕ) (hk : 1 ≤ k) :
    Real.Gamma ((k : ℝ) + m) = ((k - 1).factorial : ℝ) * ∏ j ∈ Finset.range m, ((k : ℝ) + j) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  induction m with
  | zero =>
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero, Finset.range_zero,
      Finset.prod_empty, mul_one, Nat.add_sub_cancel]
    exact Real.Gamma_nat_eq_factorial n
  | succ m ih =>
    have hne : ((n + 1 : ℕ) : ℝ) + m ≠ 0 := by positivity
    have h1 : ((n + 1 : ℕ) : ℝ) + ((m + 1 : ℕ) : ℝ) = (((n + 1 : ℕ) : ℝ) + m) + 1 := by push_cast; ring
    rw [h1, Real.Gamma_add_one hne, ih, Finset.prod_range_succ]
    ring
