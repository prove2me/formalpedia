-- Prove2me | solution 2 for QuantumMolecularMotors.mul_add_sq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:12:32.226552+00:00
-- url     : https://prove2.me/submissions/922d5bd3-7de5-4a3b-a32e-1aef49f03021

theorem solution (x y : Int) :
    (x + y) * (x + y) = x * x + 2 * x * y + y * y := by
  have h1 : (x + y) * (x + y) = x * (x + y) + y * (x + y) := Int.add_mul x y (x + y)
  have h2 : x * (x + y) = x * x + x * y := Int.mul_add x x y
  have h3 : y * (x + y) = y * x + y * y := Int.mul_add y x y
  have h4 : y * x = x * y := Int.mul_comm y x
  have h5 : 2 * x * y = x * y + x * y := by
    have : 2 * x = x + x := by omega
    rw [this, Int.add_mul]
  omega
