-- Prove2me | solution 1 for PrattColoring.Barrier.miss_probability_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T21:04:37.441307+00:00
-- url     : https://prove2.me/submissions/787d7c88-d66c-437d-bd49-ad44e1ec4f82

import Mathlib

theorem solution (k T : ℕ) (hk : 1 ≤ k) (hT : Real.log (4 * k) ≤ T) :
    (1 - Real.log (4 * k) / T) ^ T ≤ 1 / (4 * k) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h4 : (1 : ℝ) < 4 * k := by linarith
  have hlog : 0 < Real.log (4 * k) := Real.log_pos h4
  have hTpos : (0 : ℝ) < T := lt_of_lt_of_le hlog hT
  set x := Real.log (4 * k) / T with hx
  have hx1 : x ≤ 1 := by rw [hx, div_le_one hTpos]; exact hT
  have h0 : 0 ≤ 1 - x := by linarith
  calc (1 - x) ^ T ≤ (Real.exp (-x)) ^ T :=
        pow_le_pow_left₀ h0 (by have := Real.add_one_le_exp (-x); linarith) T
    _ = Real.exp (-(x * T)) := by rw [← Real.exp_nat_mul]; ring_nf
    _ = 1 / (4 * k) := by
        rw [hx, div_mul_cancel₀ _ hTpos.ne', Real.exp_neg, Real.exp_log (by linarith), one_div]
