-- Prove2me | solution 2 for StrongBMVStabilitySharp.sq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:45:25.943846+00:00
-- url     : https://prove2.me/submissions/91f03271-90c9-4d43-9093-e5c8cf28f361

import Definitions.hex_a6.hex_6e.Def_StrongBMVStabilitySharp_8ZYRMA

open StrongBMVStabilitySharp StrongBMVStabilitySharp.Mat2 StrongBMVStabilitySharp.Z5

theorem solution (x : Int) : x * x ≥ 0 := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · have h' : (-x) * (-x) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
    rw [Int.neg_mul, Int.mul_neg, Int.neg_neg] at h'
    exact h'
