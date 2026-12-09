-- Prove2me | solution 1 for NDLEnergy.diameter2_stability_constants
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T15:00:57.702693+00:00
-- url     : https://prove2.me/submissions/faa525e3-f476-403f-8fbc-f7015f3c22e4

import Definitions.hex_b3.hex_57.Def_NormalizedDistanceLaplacianEnergyCore_9N4TBM

open NDLEnergy
theorem solution (A B t n : Int)
    (hB : 0 ≤ B) (ht0 : 0 ≤ t) (ht2n : t ≤ 2 * n) :
    2 * (A + B) ≤ 2 * A + 3 * B ∧ 16 * (t * t) ≤ 64 * (n * n) := by
  refine ⟨by omega, ?_⟩
  have h1 : t * t ≤ t * (2 * n) := Int.mul_le_mul_of_nonneg_left ht2n ht0
  have h2 : t * (2 * n) ≤ (2 * n) * (2 * n) := Int.mul_le_mul_of_nonneg_right ht2n (by omega)
  have e : (2 * n) * (2 * n) = 4 * (n * n) := by grind
  omega
