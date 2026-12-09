-- Prove2me | solution 1 for QDeformedDiscreteRicci.dist2_complete_square
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T10:08:00.189937+00:00
-- url     : https://prove2.me/submissions/04fc308b-6b55-4249-9630-44aef0b8b916

theorem solution (y z : Int) :
    z * z - 4 * y * z + 3 * y * y = (z - 2 * y) * (z - 2 * y) - y * y := by
  have h1 : (z - 2 * y) * (z - 2 * y) = z * z - 4 * (y * z) + 4 * (y * y) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have c1 : z * (2 * y) = 2 * (y * z) := by
      rw [← Int.mul_assoc, Int.mul_comm z 2, Int.mul_assoc, Int.mul_comm z y]
    have c2 : 2 * y * z = 2 * (y * z) := Int.mul_assoc 2 y z
    have c3 : 2 * y * (2 * y) = 4 * (y * y) := by
      rw [Int.mul_assoc 2 y (2 * y), ← Int.mul_assoc y 2 y, Int.mul_comm y 2, Int.mul_assoc 2 y y, ← Int.mul_assoc 2 2 (y * y)]
      omega
    rw [c1, c2, c3]
    omega
  have c4 : 4 * y * z = 4 * (y * z) := Int.mul_assoc 4 y z
  have c5 : 3 * y * y = 3 * (y * y) := Int.mul_assoc 3 y y
  rw [h1, c4, c5]
  omega
