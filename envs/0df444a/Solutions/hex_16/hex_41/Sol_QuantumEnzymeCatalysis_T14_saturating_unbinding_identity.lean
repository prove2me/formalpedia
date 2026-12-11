-- Prove2me | solution 1 for QuantumEnzymeCatalysis.T14_saturating_unbinding_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:03:01.945418+00:00
-- url     : https://prove2.me/submissions/ad891762-7a0b-4db9-82f2-25234c9d966e

theorem solution (k y : Int) :
    4 * (k + 1) * (k * k + k * y + 2 * k + y * y - y + 1) -
    (3 * k + 1) * ((k + y + 1) * (k + y + 1)) =
    (k + 3) * ((y - k - 1) * (y - k - 1)) := by
  have sq1 : (k + y + 1) * (k + y + 1) = k * k + y * y + 2 * (k * y) + 2 * k + 2 * y + 1 := by
    simp only [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]
    rw [Int.mul_comm y k]; omega
  have sq2 : (y - k - 1) * (y - k - 1) = y * y + k * k - 2 * (k * y) - 2 * y + 2 * k + 1 := by
    simp only [Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_one]
    rw [Int.mul_comm y k]; omega
  rw [sq1, sq2]
  simp only [Int.add_mul, Int.mul_add, Int.mul_sub, Int.one_mul, Int.mul_one]
  have a1 : k * (k * y) = k * k * y := (Int.mul_assoc k k y).symm
  have a2 : k * (2 * (k * y)) = 2 * (k * k * y) := by rw [← Int.mul_assoc, Int.mul_comm k 2, Int.mul_assoc, a1]
  have a3 : 3 * k * (k * k) = 3 * (k * (k * k)) := Int.mul_assoc 3 k (k * k)
  have a4 : 3 * k * (y * y) = 3 * (k * (y * y)) := Int.mul_assoc 3 k (y * y)
  have a5 : 3 * k * (2 * (k * y)) = 6 * (k * k * y) := by
    rw [Int.mul_assoc, ← Int.mul_assoc k 2, Int.mul_comm k 2, Int.mul_assoc 2 k (k * y), a1, ← Int.mul_assoc 3 2]; rfl
  have a6 : 3 * k * (2 * k) = 6 * (k * k) := by
    rw [Int.mul_assoc, ← Int.mul_assoc k 2, Int.mul_comm k 2, Int.mul_assoc 2 k k, ← Int.mul_assoc 3 2]; rfl
  have a7 : 3 * k * (2 * y) = 6 * (k * y) := by
    rw [Int.mul_assoc, ← Int.mul_assoc k 2, Int.mul_comm k 2, Int.mul_assoc 2 k y, ← Int.mul_assoc 3 2]; rfl
  have a8 : k * (2 * k) = 2 * (k * k) := by rw [← Int.mul_assoc, Int.mul_comm k 2, Int.mul_assoc]
  have a9 : k * (2 * y) = 2 * (k * y) := by rw [← Int.mul_assoc, Int.mul_comm k 2, Int.mul_assoc]
  have a10 : 4 * k * (k * k) = 4 * (k * (k * k)) := Int.mul_assoc 4 k (k * k)
  have a11 : 4 * k * (k * y) = 4 * (k * k * y) := by rw [Int.mul_assoc, a1]
  have a12 : 4 * k * (2 * k) = 8 * (k * k) := by
    rw [Int.mul_assoc, ← Int.mul_assoc k 2, Int.mul_comm k 2, Int.mul_assoc 2 k k, ← Int.mul_assoc 4 2]; rfl
  have a13 : 4 * k * (y * y) = 4 * (k * (y * y)) := Int.mul_assoc 4 k (y * y)
  have a14 : 4 * k * y = 4 * (k * y) := Int.mul_assoc 4 k y
  rw [a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14]; omega
