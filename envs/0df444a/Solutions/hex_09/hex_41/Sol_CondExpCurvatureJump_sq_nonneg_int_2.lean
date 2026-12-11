-- Prove2me | solution 2 for CondExpCurvatureJump.sq_nonneg_int
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T03:28:38.328844+00:00
-- url     : https://prove2.me/submissions/0b982568-f5f9-47a1-a8cc-44c1813f784d

import Definitions.hex_08.hex_2c.Def_CondExpCurvatureJump_9RBRVW

open CondExpCurvatureJump

theorem solution (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · have := Int.mul_nonneg (Int.neg_nonneg_of_nonpos h) (Int.neg_nonneg_of_nonpos h)
    rwa [Int.neg_mul_neg] at this
