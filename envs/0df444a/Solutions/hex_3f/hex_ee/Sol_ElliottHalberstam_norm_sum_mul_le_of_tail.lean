-- Prove2me | solution 1 for ElliottHalberstam.norm_sum_mul_le_of_tail
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:10:28.91946+00:00
-- url     : https://prove2.me/submissions/b279bb18-0f21-4c86-898d-3ebfe8b796e0

import Mathlib

open Finset
variable {q : ℕ} [NeZero q]
omit [NeZero q] in
theorem solution (c : ℕ → ℂ) (B : ℝ) (N : ℕ)
    (hB : ∀ k, ‖∑ n ∈ Ico k N, c n‖ ≤ B) :
    ∀ (L a : ℕ) (f : ℕ → ℝ), Monotone f → 0 ≤ f a → a + L + 1 = N →
      ‖∑ n ∈ Ico a N, c n * (f n : ℂ)‖ ≤ B * f (N - 1) := by
  intro L
  induction L with
  | zero =>
    intro a f _ hfa haN
    have h := hB a
    rw [show N = a + 1 by omega, Nat.Ico_succ_singleton, sum_singleton] at h ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hfa,
      Nat.add_sub_cancel]
    exact mul_le_mul_of_nonneg_right h hfa
  | succ L ih =>
    intro a f hf hfa haN
    have hsplit : ∑ n ∈ Ico a N, c n * (f n : ℂ) =
        (∑ n ∈ Ico a N, c n) * (f a : ℂ) +
          ∑ n ∈ Ico (a + 1) N, c n * ((f n - f a : ℝ) : ℂ) := by
      have h1 : ∑ n ∈ Ico a N, c n * ((f n - f a : ℝ) : ℂ) =
          ∑ n ∈ Ico (a + 1) N, c n * ((f n - f a : ℝ) : ℂ) := by
        rw [sum_eq_sum_Ico_succ_bot (by omega : a < N)]
        simp
      rw [← h1, sum_mul, ← sum_add_distrib]
      refine sum_congr rfl fun n _ ↦ ?_
      push_cast; ring
    have h2 := ih (a + 1) (fun n ↦ f n - f a) (fun m n hmn ↦ sub_le_sub_right (hf hmn) _)
      (sub_nonneg.2 (hf (Nat.le_succ a))) (by omega)
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hfa]
    have h3 := mul_le_mul_of_nonneg_right (hB a) hfa
    have h4 : B * f (N - 1) = B * f a + B * (f (N - 1) - f a) := by ring
    rw [h4]
    exact add_le_add h3 h2
