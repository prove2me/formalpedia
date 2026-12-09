-- Prove2me | solution 1 for NDLEnergy.metric_weighted_pair_bound
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T15:00:46.895294+00:00
-- url     : https://prove2.me/submissions/6a7a23e1-00d7-416e-b083-7e408491d5ba

import Definitions.hex_b3.hex_57.Def_NormalizedDistanceLaplacianEnergyCore_9N4TBM

open NDLEnergy
theorem solution (n d tu tv w : Int)
    (hd : 0 ≤ d) (hw : 0 ≤ w) (hsum : n * d ≤ tu + tv) :
    n * (d * d * w) ≤ (tu * d + tv * d) * w := by
  have h := Int.mul_le_mul_of_nonneg_right hsum (Int.mul_nonneg hd hw)
  have e1 : n * (d * d * w) = n * d * (d * w) := by grind
  have e2 : (tu * d + tv * d) * w = (tu + tv) * (d * w) := by grind
  rw [e1, e2]; exact h
