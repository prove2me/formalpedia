-- Prove2me | solution 2 for QACTC0Aux.bernoulli_block_bound
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T04:15:35.791909+00:00
-- url     : https://prove2.me/submissions/22c6e3ef-bcb8-4995-a245-8977d91a5961

import Mathlib

set_option autoImplicit false


/-- Standard two-sided Bernoulli sandwich for the quantity 1 - (1 - 1/n^2)^m. -/
theorem solution (n m : ℕ) (hn : 1 ≤ n) (hm : m ≤ n ^ 2) :
    (m : ℝ) / (2 * (n : ℝ) ^ 2) ≤ 1 - (1 - 1 / (n : ℝ) ^ 2) ^ m ∧
      1 - (1 - 1 / (n : ℝ) ^ 2) ^ m ≤ (m : ℝ) / (n : ℝ) ^ 2 := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hN : (0:ℝ) < (n:ℝ)^2 := by positivity
  set x : ℝ := 1 / (n:ℝ)^2 with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := by rw [hx, div_le_one hN]; nlinarith
  have hmx : (m:ℝ) * x ≤ 1 := by
    rw [hx, mul_one_div, div_le_one hN]; exact_mod_cast hm
  have key : ∀ k : ℕ, (1 - x) ^ k ≤ 1 - k * x + (k * (k - 1) / 2) * x ^ 2 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : 0 ≤ 1 - x := by linarith
      calc (1 - x) ^ (k+1) = (1 - x) ^ k * (1 - x) := pow_succ _ _
        _ ≤ (1 - k * x + (k * (k - 1) / 2) * x ^ 2) * (1 - x) := mul_le_mul_of_nonneg_right ih h1
        _ ≤ _ := by
          push_cast
          have hk : (0:ℝ) ≤ k := by positivity
          have : 0 ≤ (k * (k - 1) / 2) * x ^ 3 := by
            rcases Nat.eq_zero_or_pos k with h | h
            · subst h; simp
            · have : (1:ℝ) ≤ k := by exact_mod_cast h
              have : 0 ≤ (k:ℝ) - 1 := by linarith
              positivity
          nlinarith
  have bern : 1 - (m:ℝ) * x ≤ (1 - x) ^ m := by
    have := one_add_mul_le_pow (a := -x) (by linarith) m
    simpa [sub_eq_add_neg] using this
  constructor
  · have hk := key m
    have e : (m:ℝ) / (2 * (n:ℝ)^2) = m * x / 2 := by rw [hx]; field_simp
    rw [e]
    have hm0 : (0:ℝ) ≤ m := by positivity
    have : (m * (m - 1) / 2) * x ^ 2 ≤ m * x / 2 := by
      have : (m:ℝ) * x * ((m - 1) * x) ≤ m * x * 1 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith
      nlinarith
    linarith
  · have e : (m:ℝ) / (n:ℝ)^2 = m * x := by rw [hx]; field_simp
    rw [e]; linarith


