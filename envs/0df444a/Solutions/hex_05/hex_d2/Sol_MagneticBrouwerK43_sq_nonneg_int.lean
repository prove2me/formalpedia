-- Prove2me | solution 1 for MagneticBrouwerK43.sq_nonneg_int
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T16:19:05.254576+00:00
-- url     : https://prove2.me/submissions/ec8ab78e-80ea-4df0-a8d5-bc5cb3c7ac4a

theorem solution (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -x := Int.neg_nonneg_of_nonpos h
    have hmul : 0 ≤ (-x) * (-x) := Int.mul_nonneg h' h'
    rw [Int.neg_mul_neg] at hmul
    exact hmul
