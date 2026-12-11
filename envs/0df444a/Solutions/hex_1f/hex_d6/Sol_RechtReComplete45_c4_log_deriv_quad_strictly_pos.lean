-- Prove2me | solution 1 for RechtReComplete45.c4_log_deriv_quad_strictly_pos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T20:56:54.3173+00:00
-- url     : https://prove2.me/submissions/58494a90-c9b4-4059-8416-0946103cd8f7

import Definitions.hex_c9.hex_52.Def_RechtReComplete45_9EP97Z
open RechtReComplete45

theorem solution (n : Int) : 3 * n * n - 8 * n + 6 > 0 := by
  have h : (3*n-4)*(3*n-4) ≥ 0 := by
    rcases Int.le_total 0 (3*n-4) with h | h
    · exact Int.mul_nonneg h h
    · have := Int.mul_nonneg (by omega : 0 ≤ -(3*n-4)) (by omega : 0 ≤ -(3*n-4))
      rwa [Int.neg_mul_neg] at this
  have e : (3*n-4)*(3*n-4) = 9*(n*n) - 24*n + 16 := by
    simp only [Int.sub_mul, Int.mul_sub, Int.mul_assoc]
    have : n * (3 * n) = 3 * (n * n) := Int.mul_left_comm _ _ _
    omega
  have e2 : 3 * n * n = 3 * (n*n) := Int.mul_assoc 3 n n
  omega
