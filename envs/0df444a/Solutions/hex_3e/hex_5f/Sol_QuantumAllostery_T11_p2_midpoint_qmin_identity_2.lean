-- Prove2me | solution 2 for QuantumAllostery.T11_p2_midpoint_qmin_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:15:45.643652+00:00
-- url     : https://prove2.me/submissions/12991d10-e6c8-4408-9235-df8e2165779e

theorem solution (al a : Int) :
    (1 + al * a) * (1 + al * a) - 4 * (al * a) = (1 - al * a) * (1 - al * a) := by
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_one]
  omega
