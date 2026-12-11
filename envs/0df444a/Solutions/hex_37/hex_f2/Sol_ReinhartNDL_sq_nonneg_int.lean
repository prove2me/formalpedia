-- Prove2me | solution 1 for ReinhartNDL.sq_nonneg_int
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:37:05.231396+00:00
-- url     : https://prove2.me/submissions/fc9691f5-2345-4248-a14b-01803d99a861

import Definitions.hex_34.hex_95.Def_ReinhartNormalizedDistanceLaplacianCore_8JDTRK

open ReinhartNDL

theorem solution (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have ha : a ≤ 0 := Int.le_of_lt (Int.not_le.mp h)
    have hna : 0 ≤ -a := Int.neg_nonneg_of_nonpos ha
    have hm : 0 ≤ (-a) * (-a) := Int.mul_nonneg hna hna
    have heq : (-a) * (-a) = a * a := by
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    rw [← heq]
    exact hm
