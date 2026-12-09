-- Prove2me | solution 2 for NDLEnergy.diameter2_stability_constants
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:04:13.154092+00:00
-- url     : https://prove2.me/submissions/b76b5d13-4807-4231-9518-61018b237277

import Definitions.hex_b3.hex_57.Def_NormalizedDistanceLaplacianEnergyCore_9N4TBM

open NDLEnergy

theorem solution (A B t n : Int)
    (hB : 0 ≤ B) (ht0 : 0 ≤ t) (ht2n : t ≤ 2 * n) :
    2 * (A + B) ≤ 2 * A + 3 * B ∧ 16 * (t * t) ≤ 64 * (n * n) := by
  constructor
  · omega
  · have h1 : t * t ≤ (2 * n) * (2 * n) := by
      have a : t * t ≤ (2 * n) * t := Int.mul_le_mul_of_nonneg_right ht2n ht0
      have b : (2 * n) * t ≤ (2 * n) * (2 * n) := Int.mul_le_mul_of_nonneg_left ht2n (by omega)
      exact Int.le_trans a b
    have h2 : (2 * n) * (2 * n) = 4 * (n * n) := by
      rw [Int.mul_assoc, Int.mul_left_comm n 2, ← Int.mul_assoc]
      rfl
    rw [h2] at h1
    have h3 := Int.mul_le_mul_of_nonneg_left h1 (by decide : (0 : Int) ≤ 16)
    have h4 : 16 * (4 * (n * n)) = 64 * (n * n) := by
      rw [← Int.mul_assoc]; rfl
    rw [h4] at h3
    exact h3
