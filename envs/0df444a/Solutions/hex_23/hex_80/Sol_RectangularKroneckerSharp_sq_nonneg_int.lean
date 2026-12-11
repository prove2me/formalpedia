-- Prove2me | solution 1 for RectangularKroneckerSharp.sq_nonneg_int
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:56:22.825789+00:00
-- url     : https://prove2.me/submissions/b61dafbd-1c5e-42d0-bf45-05cb612c1cef

theorem solution (x : Int) : x * x ≥ 0 := by
  by_cases h : x ≥ 0
  · exact Int.mul_nonneg h h
  · have hneg : -x ≥ 0 := by omega
    have hmul : (-x) * (-x) ≥ 0 := Int.mul_nonneg hneg hneg
    rw [Int.neg_mul_neg] at hmul
    exact hmul
