-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.half_tail
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:07:56.095349+00:00
-- url     : https://prove2.me/submissions/38e8858d-945a-4dce-a9ae-1035665b8bfd

import Mathlib

set_option autoImplicit false

theorem solution (J k : ℕ) (hk : J ≤ 2 * k) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (J.choose k : ℝ) * q ^ k ≤ (2 * Real.sqrt q) ^ J := by
  have hs0 : 0 ≤ Real.sqrt q := Real.sqrt_nonneg q
  have hs1 : Real.sqrt q ≤ 1 := Real.sqrt_le_one.mpr hq1
  have hqk : q ^ k = Real.sqrt q ^ (2 * k) := by
    rw [pow_mul, Real.sq_sqrt hq0]
  have h1 : q ^ k ≤ Real.sqrt q ^ J := by
    rw [hqk]; exact pow_le_pow_of_le_one hs0 hs1 hk
  have h2 : (J.choose k : ℝ) ≤ 2 ^ J := by exact_mod_cast Nat.choose_le_two_pow J k
  rw [mul_pow]
  exact mul_le_mul h2 h1 (pow_nonneg hq0 _) (by positivity)
