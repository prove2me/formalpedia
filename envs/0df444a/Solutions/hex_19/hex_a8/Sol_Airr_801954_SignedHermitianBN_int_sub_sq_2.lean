-- Prove2me | solution 2 for Airr_801954.SignedHermitianBN.int_sub_sq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:06:34.890419+00:00
-- url     : https://prove2.me/submissions/5e543ab8-45a0-42f7-896e-0c6df454d569

theorem solution (a b : Int) : (a - b) * (a - b) = a * a - 2 * (a * b) + b * b := by
  rw [Int.mul_sub, Int.sub_mul, Int.sub_mul, Int.mul_comm b a]
  omega
