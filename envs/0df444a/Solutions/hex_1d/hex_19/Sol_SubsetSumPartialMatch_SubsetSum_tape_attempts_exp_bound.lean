-- Prove2me | solution 1 for SubsetSumPartialMatch.SubsetSum.tape_attempts_exp_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T17:00:03.56+00:00
-- url     : https://prove2.me/submissions/9c4bd5ee-2b45-41bb-b282-98d17ce1b43f

import Mathlib

theorem solution (n : ℕ) (hn : 1 ≤ n) :
    (1 - 1 / (2 * (n : ℝ))) ^ (n ^ 2) ≤ Real.exp (-(n : ℝ) / 2) := by
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set x : ℝ := 1 / (2 * (n : ℝ)) with hx
  have hx0 : 0 ≤ 1 - x := by
    rw [hx, sub_nonneg, div_le_one (by positivity)]; linarith
  have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  calc (1 - x) ^ (n ^ 2) ≤ Real.exp (-x) ^ (n ^ 2) := pow_le_pow_left₀ hx0 h1 _
    _ = Real.exp (-x * (n ^ 2 : ℕ)) := by rw [← Real.exp_nat_mul]; ring_nf
    _ = Real.exp (-(n : ℝ) / 2) := by
        congr 1; rw [hx]; push_cast; field_simp
