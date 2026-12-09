-- Prove2me | solution 1 for NDLEnergy.metric_triangle_step_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T15:01:02.536678+00:00
-- url     : https://prove2.me/submissions/128e1b10-602a-49be-a14a-6c91b2696c15

import Definitions.hex_b3.hex_57.Def_NormalizedDistanceLaplacianEnergyCore_9N4TBM

open NDLEnergy
theorem solution (duv duw dwv : Int)
    (hpos : 0 ≤ duv) (htri : duv ≤ duw + dwv) :
    0 ≤ duv * (duw + dwv - duv) ∧
      duv * (duw + dwv - duv) = duv * duw + duv * dwv - duv * duv := by
  exact ⟨Int.mul_nonneg hpos (by omega), by grind⟩
