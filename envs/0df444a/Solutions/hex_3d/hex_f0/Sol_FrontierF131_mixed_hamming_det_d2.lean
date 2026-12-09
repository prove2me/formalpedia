-- Prove2me | solution 1 for FrontierF131.mixed_hamming_det_d2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T22:46:41.554834+00:00
-- url     : https://prove2.me/submissions/0abc1bb5-e707-4650-843c-f2d13b8bf1a4

theorem solution (q1 q2 : Int) :
    0 - 1 * ((q1 - 1) * (-q2) - 0) + 1 * (0 - (-q1) * (q2 - 1)) =
      (q1 - 1) * q2 + q1 * (q2 - 1) := by
  rw [Int.mul_neg, Int.neg_mul]
  omega
