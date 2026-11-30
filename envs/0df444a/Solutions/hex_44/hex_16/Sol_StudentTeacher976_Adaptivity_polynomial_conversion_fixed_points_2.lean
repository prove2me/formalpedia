-- Prove2me | solution 2 for StudentTeacher976.Adaptivity.polynomial_conversion_fixed_points
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T16:45:07.860015+00:00
-- url     : https://prove2.me/submissions/7024f6ad-85ac-45bd-aeb3-3bdc38443ddf

import Theorems.hex_63.hex_4e.Thm_StudentTeacher976_Adaptivity_bounded_monotone_conversion_crossing
set_option autoImplicit false
theorem solution (g : ℕ → ℕ) (hg : Monotone g)
    (ε : ℝ) (hε : 0 < ε)
    (hbound : ∀ m : ℕ, 0 < m → 1 ≤ g m ∧ (g m : ℝ) ≤ (m : ℝ) ^ (1 - ε)) :
    ∃ d : ℕ, ∀ n : ℕ, 0 < n → ∃ k : ℕ,
      0 < k ∧ k ≤ (n + 1) ^ d ∧ k = g (n * k) := by
  obtain ⟨d, hd⟩ := exists_nat_gt (1 / ε)
  have hdε : 1 ≤ (d : ℝ) * ε := by
    have := (div_lt_iff₀ hε).mp hd
    linarith
  refine ⟨d, ?_⟩
  intro n hn
  let B := (n + 1) ^ d
  have hBpos : 0 < B := by dsimp [B]; positivity
  have hnreal : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hBre : (0 : ℝ) < B := by exact_mod_cast hBpos
  have hpow : (n : ℝ) ^ (1 - ε) < (B : ℝ) ^ ε := by
    calc
      (n : ℝ) ^ (1 - ε) ≤ (n : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hnreal (by linarith)
      _ = (n : ℝ) := Real.rpow_one _
      _ < (n : ℝ) + 1 := by linarith
      _ = ((n : ℝ) + 1) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ ((n : ℝ) + 1) ^ ((d : ℝ) * ε) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) hdε
      _ = (B : ℝ) ^ ε := by
        simp only [B, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
        rw [Real.rpow_mul (by positivity), Real.rpow_natCast]
  have hstrict : ((n * B : ℕ) : ℝ) ^ (1 - ε) < (B : ℝ) := by
    calc
      ((n * B : ℕ) : ℝ) ^ (1 - ε) =
          (n : ℝ) ^ (1 - ε) * (B : ℝ) ^ (1 - ε) := by
        rw [Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]
      _ < (B : ℝ) ^ ε * (B : ℝ) ^ (1 - ε) :=
        mul_lt_mul_of_pos_right hpow (Real.rpow_pos_of_pos hBre _)
      _ = (B : ℝ) := by
        rw [← Real.rpow_add hBre]
        simp
  have hnat : g (n * B) < B := by
    exact_mod_cast lt_of_le_of_lt (hbound (n * B) (by positivity)).2 hstrict
  exact StudentTeacher976.Adaptivity.bounded_monotone_conversion_crossing g hg n B (hbound n hn).1 hBpos (Nat.le_of_lt hnat)


