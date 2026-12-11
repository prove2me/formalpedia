-- Prove2me | solution 1 for QuantumBiologicalClocks.diff_of_sq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:12:02.626189+00:00
-- url     : https://prove2.me/submissions/c6dca356-c694-4222-90fb-b73efc191e1e

theorem solution (x y : Int) :
    (x - y) * (x + y) = x * x - y * y := by
  have h1 : (x - y) * (x + y) = x * (x + y) - y * (x + y) := Int.sub_mul x y (x + y)
  have h2 : x * (x + y) = x * x + x * y := Int.mul_add x x y
  have h3 : y * (x + y) = y * x + y * y := Int.mul_add y x y
  have h4 : y * x = x * y := Int.mul_comm y x
  omega
