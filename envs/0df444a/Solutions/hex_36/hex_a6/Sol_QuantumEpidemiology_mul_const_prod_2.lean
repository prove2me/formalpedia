-- Prove2me | solution 2 for QuantumEpidemiology.mul_const_prod
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:22:27.496604+00:00
-- url     : https://prove2.me/submissions/21bec84b-dd55-42f7-823b-0be0e123c064

theorem solution (k1 k2 x y : Int) : (k1 * x) * (k2 * y) = (k1 * k2) * (x * y) := by
  rw [Int.mul_assoc, Int.mul_left_comm x k2 y, ← Int.mul_assoc]
