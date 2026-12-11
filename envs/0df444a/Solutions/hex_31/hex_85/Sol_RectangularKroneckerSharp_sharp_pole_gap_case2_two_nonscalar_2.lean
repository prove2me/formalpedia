-- Prove2me | solution 2 for RectangularKroneckerSharp.sharp_pole_gap_case2_two_nonscalar
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T12:00:13.36015+00:00
-- url     : https://prove2.me/submissions/d3d10822-24ab-476d-ae27-a82beae2a903

import Mathlib.Tactic

theorem solution (m A B dimV : Int) (hm : m ≥ 4)
    (hV : 2 * dimV ≤ m * (A + B))
    (hA : A ≤ m * m - 2 * (m - 1)) (hB : B ≤ m * m - 2 * (m - 1)) :
    (m * (m * m) - 3 * (m * m) + 3) - (dimV - (A + B + m * m - 3)) ≥
    2 * ((m - 2) * (m - 1)) ∧
    2 * ((m - 2) * (m - 1)) > m * m - 2 * m + 2 := by
  have hS : A + B ≤ 2 * (m * m - 2 * (m - 1)) := by linarith
  have hm0 : (0:Int) ≤ m := by omega
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hS hm0, mul_nonneg (by omega : (0:Int) ≤ m - 4) hm0, mul_nonneg (by omega : (0:Int) ≤ m - 4) (by omega : (0:Int) ≤ m - 4)]
  · nlinarith [mul_nonneg (by omega : (0:Int) ≤ m - 4) hm0]
