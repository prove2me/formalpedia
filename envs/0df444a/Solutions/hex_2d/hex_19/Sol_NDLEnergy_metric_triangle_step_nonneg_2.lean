-- Prove2me | solution 2 for NDLEnergy.metric_triangle_step_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:01:57.669705+00:00
-- url     : https://prove2.me/submissions/39c01a8e-cfae-4c2a-9430-b64c45041bcd

import Definitions.hex_b3.hex_57.Def_NormalizedDistanceLaplacianEnergyCore_9N4TBM

open NDLEnergy

theorem solution (duv duw dwv : Int)
    (hpos : 0 ≤ duv) (htri : duv ≤ duw + dwv) :
    0 ≤ duv * (duw + dwv - duv) ∧
      duv * (duw + dwv - duv) = duv * duw + duv * dwv - duv * duv := by
  constructor
  · have hdiff : 0 ≤ duw + dwv - duv := by omega
    exact Int.mul_nonneg hpos hdiff
  · rw [Int.mul_sub, Int.mul_add]
