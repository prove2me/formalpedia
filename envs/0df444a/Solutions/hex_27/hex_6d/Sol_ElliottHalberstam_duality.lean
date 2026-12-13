-- Prove2me | solution 1 for ElliottHalberstam.duality
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:09:42.047455+00:00
-- url     : https://prove2.me/submissions/4f0ba0c0-3c85-4b7b-9c84-aecbf11a40a8

import Mathlib
import Definitions.hex_20.hex_86.Def_EH_LargeSieve

open Finset
open ElliottHalberstam
theorem solution {ι κ : Type*} (s : Finset ι) (t : Finset κ) (c : ι → κ → ℂ) {D : ℝ}
    (hD : 0 ≤ D)
    (h : ∀ b : ι → ℂ, ∑ n ∈ t, ‖∑ r ∈ s, b r * c r n‖ ^ 2 ≤ D * ∑ r ∈ s, ‖b r‖ ^ 2)
    (a : κ → ℂ) :
    ∑ r ∈ s, ‖∑ n ∈ t, a n * c r n‖ ^ 2 ≤ D * ∑ n ∈ t, ‖a n‖ ^ 2 := by
  set S : ι → ℂ := fun r ↦ ∑ n ∈ t, a n * c r n with hS
  set b : ι → ℂ := fun r ↦ (starRingEnd ℂ) (S r) with hb
  set T : κ → ℂ := fun n ↦ ∑ r ∈ s, b r * c r n with hT
  set X : ℝ := ∑ r ∈ s, ‖S r‖ ^ 2 with hX
  set Aa : ℝ := ∑ n ∈ t, ‖a n‖ ^ 2 with hAa
  have hX0 : 0 ≤ X := sum_nonneg fun _ _ ↦ by positivity
  have hA0 : 0 ≤ Aa := sum_nonneg fun _ _ ↦ by positivity
  have hbn : ∑ r ∈ s, ‖b r‖ ^ 2 = X := by
    rw [hX]; exact sum_congr rfl fun r _ ↦ by rw [hb]; simp only [RCLike.norm_conj]
  have e1 : (X : ℂ) = ∑ n ∈ t, a n * T n := by
    calc (X : ℂ) = ∑ r ∈ s, b r * S r := by
          rw [hX, Complex.ofReal_sum]
          refine sum_congr rfl fun r _ ↦ ?_
          rw [hb]; simp only
          rw [mul_comm, Complex.mul_conj']; push_cast; rfl
      _ = ∑ r ∈ s, ∑ n ∈ t, a n * (b r * c r n) := by
          refine sum_congr rfl fun r _ ↦ ?_
          rw [hS]; simp only
          rw [mul_sum]; exact sum_congr rfl fun n _ ↦ by ring
      _ = ∑ n ∈ t, ∑ r ∈ s, a n * (b r * c r n) := sum_comm
      _ = ∑ n ∈ t, a n * T n := by simp only [hT, mul_sum]
  have e2 : X ≤ ∑ n ∈ t, ‖a n‖ * ‖T n‖ := by
    have hXn : X = ‖(X : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hX0]
    rw [hXn, e1]
    exact (norm_sum_le _ _).trans (sum_le_sum fun n _ ↦ (norm_mul _ _).le)
  have e3 : (∑ n ∈ t, ‖a n‖ * ‖T n‖) ^ 2 ≤ Aa * ∑ n ∈ t, ‖T n‖ ^ 2 :=
    sum_mul_sq_le_sq_mul_sq t _ _
  have e4 : ∑ n ∈ t, ‖T n‖ ^ 2 ≤ D * X := by rw [← hbn]; exact h b
  have e5 : X ^ 2 ≤ Aa * (D * X) :=
    calc X ^ 2 ≤ (∑ n ∈ t, ‖a n‖ * ‖T n‖) ^ 2 := pow_le_pow_left₀ hX0 e2 2
      _ ≤ Aa * ∑ n ∈ t, ‖T n‖ ^ 2 := e3
      _ ≤ Aa * (D * X) := mul_le_mul_of_nonneg_left e4 hA0
  rcases eq_or_lt_of_le hX0 with h0 | hpos
  · rw [← h0]; positivity
  · by_contra hc
    push Not at hc
    nlinarith [mul_lt_mul_of_pos_right hc hpos]
