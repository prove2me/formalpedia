-- Prove2me | solution 1 for UniversalHermitianLaplacianEnergy.cubic_stability_basin2_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T16:51:14.685783+00:00
-- url     : https://prove2.me/submissions/31921ee8-c808-4c24-aa9e-ebc75025ee8f

theorem solution (n k : Int) :
    4 * (n * (n * n)) - 27 * (k * k * (n - k)) =
      ((3 * k - 2 * n) * (3 * k - 2 * n)) * (3 * k + n) := by
  have hl : 27 * (k * k * (n - k)) = 27 * (k * (k * n)) - 27 * (k * (k * k)) := by
    rw [Int.mul_sub, Int.mul_sub, Int.mul_assoc k k n, Int.mul_assoc k k k]
  have hr : ((3 * k - 2 * n) * (3 * k - 2 * n)) * (3 * k + n) =
      4 * (n * (n * n)) - 27 * (k * (k * n)) + 27 * (k * (k * k)) := by
    have hsq : (3 * k - 2 * n) * (3 * k - 2 * n) = 9 * (k * k) - 12 * (k * n) + 4 * (n * n) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have s1 : 3 * k * (3 * k) = 9 * (k * k) := by
        rw [Int.mul_assoc 3 k _, ← Int.mul_assoc k 3 _, Int.mul_comm k 3, Int.mul_assoc 3 k k]; omega
      have s2 : 3 * k * (2 * n) = 6 * (k * n) := by
        rw [Int.mul_assoc 3 k _, ← Int.mul_assoc k 2 _, Int.mul_comm k 2, Int.mul_assoc 2 k n]; omega
      have s3 : 2 * n * (3 * k) = 6 * (k * n) := by rw [Int.mul_comm (2 * n) (3 * k), s2]
      have s4 : 2 * n * (2 * n) = 4 * (n * n) := by
        rw [Int.mul_assoc 2 n _, ← Int.mul_assoc n 2 _, Int.mul_comm n 2, Int.mul_assoc 2 n n]; omega
      omega
    rw [hsq, Int.mul_add, Int.add_mul, Int.sub_mul, Int.add_mul, Int.sub_mul]
    have r1 : 9 * (k * k) * (3 * k) = 27 * (k * (k * k)) := by
      calc 9 * (k * k) * (3 * k) = 9 * ((k * k) * (3 * k)) := Int.mul_assoc _ _ _
        _ = 9 * (3 * ((k * k) * k)) := by rw [← Int.mul_assoc (k * k) 3 k, Int.mul_comm (k * k) 3, Int.mul_assoc 3 (k * k) k]
        _ = 27 * (k * (k * k)) := by rw [Int.mul_comm (k * k) k]; omega
    have r2 : 12 * (k * n) * (3 * k) = 36 * (k * (k * n)) := by
      calc 12 * (k * n) * (3 * k) = 12 * ((k * n) * (3 * k)) := Int.mul_assoc _ _ _
        _ = 12 * (3 * ((k * n) * k)) := by rw [← Int.mul_assoc (k * n) 3 k, Int.mul_comm (k * n) 3, Int.mul_assoc 3 (k * n) k]
        _ = 36 * (k * (k * n)) := by rw [Int.mul_comm (k * n) k, ← Int.mul_assoc k k n, Int.mul_assoc k k n]; omega
    have r3 : 4 * (n * n) * (3 * k) = 12 * (k * (n * n)) := by
      calc 4 * (n * n) * (3 * k) = 4 * ((n * n) * (3 * k)) := Int.mul_assoc _ _ _
        _ = 4 * (3 * (k * (n * n))) := by rw [Int.mul_comm (n * n) (3 * k), Int.mul_assoc 3 k (n * n)]
        _ = 12 * (k * (n * n)) := by omega
    have r4 : 9 * (k * k) * n = 9 * (k * (k * n)) := by
      rw [Int.mul_assoc 9 (k * k) n, Int.mul_assoc k k n]
    have r5 : 12 * (k * n) * n = 12 * (k * (n * n)) := by
      rw [Int.mul_assoc 12 (k * n) n, Int.mul_assoc k n n]
    have r6 : 4 * (n * n) * n = 4 * (n * (n * n)) := by
      rw [Int.mul_assoc 4 (n * n) n, Int.mul_comm (n * n) n]
    omega
  omega
