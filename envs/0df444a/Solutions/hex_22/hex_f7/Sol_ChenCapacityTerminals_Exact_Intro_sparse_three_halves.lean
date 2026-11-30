-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Intro.sparse_three_halves
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:05:18.413731+00:00
-- url     : https://prove2.me/submissions/38c0ad7a-36ba-496b-a98b-f12283f86c58

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

set_option autoImplicit false

theorem solution (n m c ε : ℝ) (hn : 1 ≤ n) (hm0 : 0 ≤ m) (hc : 0 ≤ c) (hmc : m ≤ c * n) (hε : 0 ≤ ε) :
    -- with m ≤ c n, the bound (m + n)^(1+ε) √n is at most (c + 1)^(1+ε) n^(3/2 + ε) ...
    (m + n) ^ (1 + ε) * Real.sqrt n ≤ (c + 1) ^ (1 + ε) * n ^ (3 / 2 + ε) ∧
    -- ... and the size bound (m + n) √n is at most (c + 1) n^(3/2)
    (m + n) * Real.sqrt n ≤ (c + 1) * n ^ (3 / 2 : ℝ) := by
  have hn0 : 0 < n := by linarith
  have hmn : m + n ≤ (c + 1) * n := by nlinarith
  have hsq : Real.sqrt n = n ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow n
  have hpos : 0 ≤ m + n := by linarith
  constructor
  · have h1 : (m + n) ^ (1 + ε) ≤ ((c + 1) * n) ^ (1 + ε) :=
      Real.rpow_le_rpow hpos hmn (by linarith)
    rw [Real.mul_rpow (by linarith) hn0.le] at h1
    have h2 : n ^ (1 + ε) * n ^ (1 / 2 : ℝ) = n ^ (3 / 2 + ε) := by
      rw [← Real.rpow_add hn0]; congr 1; ring
    calc (m + n) ^ (1 + ε) * Real.sqrt n ≤ (c + 1) ^ (1 + ε) * n ^ (1 + ε) * Real.sqrt n :=
          mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
      _ = (c + 1) ^ (1 + ε) * n ^ (3 / 2 + ε) := by rw [hsq, mul_assoc, h2]
  · have h2 : n * n ^ (1 / 2 : ℝ) = n ^ (3 / 2 : ℝ) := by
      have h3 : n ^ (3 / 2 : ℝ) = n ^ (1 : ℝ) * n ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hn0]; norm_num
      rw [h3, Real.rpow_one]
    calc (m + n) * Real.sqrt n ≤ (c + 1) * n * Real.sqrt n :=
          mul_le_mul_of_nonneg_right hmn (Real.sqrt_nonneg _)
      _ = (c + 1) * n ^ (3 / 2 : ℝ) := by rw [hsq, mul_assoc, h2]
