-- Prove2me | solution 1 for RectangularKroneckerSharp.kronecker_exponent_ge_2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T11:58:56.855744+00:00
-- url     : https://prove2.me/submissions/aef59704-3fe6-452b-b9f7-9fbffebefd8f

import Mathlib.Tactic

theorem solution (m : Int) (hm : m ≥ 3) :
    m * (m * m) - 3 * (m * m) + 2 ≥ 2 := by
  nlinarith [mul_nonneg (by omega : (0:Int) ≤ m - 3) (sq_nonneg m)]
