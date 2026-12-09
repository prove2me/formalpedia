-- Prove2me | solution 1 for UniversalHermitianLaplacianEnergy.quasi_complete_r_term_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T16:52:45.70372+00:00
-- url     : https://prove2.me/submissions/1ee0523d-ed8e-416c-a1d3-6bf4725e7774

import Theorems.hex_42.hex_66.Thm_UniversalHermitianLaplacianEnergy_sq_nonneg

open UniversalHermitianLaplacianEnergy

theorem solution (n k : Int) (hn : 0 <= n) (hk : 0 <= k) :
    4 * (k * k) * (3 * n - 4 * k) <= n * (n * n) := by
  have hid : n * (n * n) - 4 * (k * k) * (3 * n - 4 * k) =
      ((2 * k - n) * (2 * k - n)) * (4 * k + n) := by
    have hl : 4 * (k * k) * (3 * n - 4 * k) = 12 * (k * (k * n)) - 16 * (k * (k * k)) := by
      rw [Int.mul_sub]
      have a1 : 4 * (k * k) * (3 * n) = 12 * (k * (k * n)) := by
        rw [Int.mul_assoc 4 (k * k) _, ← Int.mul_assoc (k * k) 3 n, Int.mul_comm (k * k) 3,
            Int.mul_assoc 3 (k * k) n, Int.mul_assoc k k n]; omega
      have a2 : 4 * (k * k) * (4 * k) = 16 * (k * (k * k)) := by
        rw [Int.mul_assoc 4 (k * k) _, ← Int.mul_assoc (k * k) 4 k, Int.mul_comm (k * k) 4,
            Int.mul_assoc 4 (k * k) k, Int.mul_comm (k * k) k]; omega
      omega
    have hsq : (2 * k - n) * (2 * k - n) = 4 * (k * k) - 4 * (k * n) + n * n := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have s1 : 2 * k * (2 * k) = 4 * (k * k) := by
        rw [Int.mul_assoc 2 k _, ← Int.mul_assoc k 2 k, Int.mul_comm k 2, Int.mul_assoc 2 k k]; omega
      have s2 : 2 * k * n = 2 * (k * n) := Int.mul_assoc 2 k n
      have s3 : n * (2 * k) = 2 * (k * n) := by rw [Int.mul_comm n (2 * k), s2]
      omega
    rw [hsq, Int.mul_add, Int.add_mul, Int.sub_mul, Int.add_mul, Int.sub_mul]
    have r1 : 4 * (k * k) * (4 * k) = 16 * (k * (k * k)) := by
      rw [Int.mul_assoc 4 (k * k) _, ← Int.mul_assoc (k * k) 4 k, Int.mul_comm (k * k) 4,
          Int.mul_assoc 4 (k * k) k, Int.mul_comm (k * k) k]; omega
    have r2 : 4 * (k * n) * (4 * k) = 16 * (k * (k * n)) := by
      rw [Int.mul_assoc 4 (k * n) _, ← Int.mul_assoc (k * n) 4 k, Int.mul_comm (k * n) 4,
          Int.mul_assoc 4 (k * n) k, Int.mul_comm (k * n) k, ← Int.mul_assoc k k n, Int.mul_assoc k k n]; omega
    have r3 : n * n * (4 * k) = 4 * (k * (n * n)) := by
      rw [Int.mul_comm (n * n) (4 * k), Int.mul_assoc 4 k (n * n)]
    have r4 : 4 * (k * k) * n = 4 * (k * (k * n)) := by
      rw [Int.mul_assoc 4 (k * k) n, Int.mul_assoc k k n]
    have r5 : 4 * (k * n) * n = 4 * (k * (n * n)) := by
      rw [Int.mul_assoc 4 (k * n) n, Int.mul_assoc k n n]
    have r6 : n * n * n = n * (n * n) := Int.mul_comm (n * n) n
    omega
  have hp : 0 <= ((2 * k - n) * (2 * k - n)) * (4 * k + n) :=
    Int.mul_nonneg (sq_nonneg (2 * k - n)) (by omega)
  omega
