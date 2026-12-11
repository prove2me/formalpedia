-- Prove2me | solution 1 for RectangularKroneckerSharp.sq_add_int
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:56:50.947908+00:00
-- url     : https://prove2.me/submissions/e43a6742-9d0d-4487-bdce-273796ef58ce

theorem solution (x y : Int) : (x + y) * (x + y) = x * x + 2 * (x * y) + y * y := by
  rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm y x]
  omega
