-- Prove2me | solution 2 for NDLEnergy.metric_weighted_pair_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:02:14.360593+00:00
-- url     : https://prove2.me/submissions/7d6be705-21ea-4b8f-b144-09e0d3cbd5fd

import Definitions.hex_b3.hex_57.Def_NormalizedDistanceLaplacianEnergyCore_9N4TBM

open NDLEnergy

theorem solution (n d tu tv w : Int)
    (hd : 0 ≤ d) (hw : 0 ≤ w) (hsum : n * d ≤ tu + tv) :
    n * (d * d * w) ≤ (tu * d + tv * d) * w := by
  have h1 : n * d * d ≤ (tu + tv) * d := Int.mul_le_mul_of_nonneg_right hsum hd
  have h2 : n * d * d * w ≤ (tu + tv) * d * w := Int.mul_le_mul_of_nonneg_right h1 hw
  have hl : n * (d * d * w) = n * d * d * w := by
    rw [← Int.mul_assoc, ← Int.mul_assoc]
  have hr : (tu * d + tv * d) * w = (tu + tv) * d * w := by
    rw [← Int.add_mul tu tv d]
  rw [hl, hr]
  exact h2
