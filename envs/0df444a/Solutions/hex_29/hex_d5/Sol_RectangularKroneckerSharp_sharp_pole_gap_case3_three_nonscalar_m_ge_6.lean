-- Prove2me | solution 1 for RectangularKroneckerSharp.sharp_pole_gap_case3_three_nonscalar_m_ge_6
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T11:58:57.738568+00:00
-- url     : https://prove2.me/submissions/0fd016aa-fbd2-45c1-b424-1936aef8911a

import Mathlib.Tactic

theorem solution (m A B C dimV : Int) (hm : m ≥ 6)
    (hcs : 3 * dimV ≤ m * (A + B + C))
    (hA : A ≤ m * m - 2 * (m - 1))
    (hB : B ≤ m * m - 2 * (m - 1))
    (hC : C ≤ m * m - 2 * (m - 1)) :
    (m * (m * m) - 3 * (m * m) + 3) - (dimV - (A + B + C - 3)) ≥
    2 * ((m - 3) * (m - 1)) ∧
    2 * ((m - 3) * (m - 1)) > m * m - 2 * m + 2 := by
  have hS : A + B + C ≤ 3 * (m * m - 2 * (m - 1)) := by linarith
  have hm0 : (0:Int) ≤ m := by omega
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hS hm0, mul_nonneg (by omega : (0:Int) ≤ m - 6) hm0, mul_nonneg (by omega : (0:Int) ≤ m - 6) (by omega : (0:Int) ≤ m - 6)]
  · nlinarith [mul_nonneg (by omega : (0:Int) ≤ m - 6) hm0]
