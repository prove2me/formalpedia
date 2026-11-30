-- Prove2me | solution 1 for PrattColoring.Barrier.guess_size_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T21:57:19.424611+00:00
-- url     : https://prove2.me/submissions/507f4a8a-eec3-43ea-bd64-12b8e683b703

import Mathlib

theorem solution (k m : ℕ) (hk : 1 ≤ k) (hm : 6 * k ≤ m) :
    (m : ℝ) / (12 * k) < ((m / (6 * k) : ℕ) : ℝ) := by
  set q := m / (6 * k) with hq
  have h6 : 0 < 6 * k := by omega
  have hq1 : 1 ≤ q := (Nat.le_div_iff_mul_le h6).2 (by omega)
  have hlt : m < (q + 1) * (6 * k) := by
    have := Nat.lt_succ_self (m / (6 * k)); rw [Nat.div_lt_iff_lt_mul h6] at this; exact this
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  rw [div_lt_iff₀ (by positivity)]
  have hlt' : (m : ℝ) < ((q : ℝ) + 1) * (6 * k) := by exact_mod_cast hlt
  have hq1' : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  nlinarith
