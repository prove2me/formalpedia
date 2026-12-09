-- Prove2me | solution 1 for NDLEnergy.phase_transition_metric_vs_kantorovich
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T15:00:59.171905+00:00
-- url     : https://prove2.me/submissions/f0d8be96-e74a-4502-89cb-17d5927dd6b1

import Definitions.hex_b3.hex_57.Def_NormalizedDistanceLaplacianEnergyCore_9N4TBM

open NDLEnergy
theorem solution (D : Int) :
    (D + 1) * (D + 1) - 8 * D = (D - 3) * (D - 3) - 8 ∧
      (6 ≤ D → 8 * D < (D + 1) * (D + 1)) := by
  refine ⟨by grind, fun h => ?_⟩
  have e : (D + 1) * (D + 1) - 8 * D = (D - 3) * (D - 3) - 8 := by grind
  have h1 : 3 * 3 ≤ (D - 3) * (D - 3) := Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
  omega
