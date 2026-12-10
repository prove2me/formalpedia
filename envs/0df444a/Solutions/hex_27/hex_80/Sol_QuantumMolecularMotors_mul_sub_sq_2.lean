-- Prove2me | solution 2 for QuantumMolecularMotors.mul_sub_sq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:12:15.543157+00:00
-- url     : https://prove2.me/submissions/5f64c2fb-f7ad-47c3-ab1b-6aedf55b2cbd

theorem solution (x y : Int) :
    (x - y) * (x - y) = x * x - 2 * x * y + y * y := by
  have h1 : (x - y) * (x - y) = x * (x - y) - y * (x - y) := Int.sub_mul x y (x - y)
  have h2 : x * (x - y) = x * x - x * y := Int.mul_sub x x y
  have h3 : y * (x - y) = y * x - y * y := Int.mul_sub y x y
  have h4 : y * x = x * y := Int.mul_comm y x
  have h5 : 2 * x * y = x * y + x * y := by
    have : 2 * x = x + x := by omega
    rw [this, Int.add_mul]
  omega
