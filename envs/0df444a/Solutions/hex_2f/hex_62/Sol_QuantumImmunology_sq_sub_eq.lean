-- Prove2me | solution 1 for QuantumImmunology.sq_sub_eq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T04:23:29.573272+00:00
-- url     : https://prove2.me/submissions/c65ec1cc-41e9-4fbd-b2ac-8d2d41064b69

theorem solution (a b : Int) : (a - b) * (a - b) = a * a - 2 * (a * b) + b * b := by
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm b a]
  omega
