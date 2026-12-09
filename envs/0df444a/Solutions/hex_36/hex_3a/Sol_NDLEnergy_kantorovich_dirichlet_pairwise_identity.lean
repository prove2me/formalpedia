-- Prove2me | solution 1 for NDLEnergy.kantorovich_dirichlet_pairwise_identity
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T15:00:52.625246+00:00
-- url     : https://prove2.me/submissions/9aa05cea-c615-4814-a872-b93e42b05570

import Definitions.hex_b3.hex_57.Def_NormalizedDistanceLaplacianEnergyCore_9N4TBM

open NDLEnergy
theorem solution (d xu xv : Int) :
    d * ((xu - xv) * (xu - xv)) = d * (xu * xu) + d * (xv * xv) - 2 * d * (xu * xv) ∧
      (0 ≤ d → 0 ≤ d * ((xu - xv) * (xu - xv))) := by
  refine ⟨by grind, fun hd => Int.mul_nonneg hd ?_⟩
  rcases Int.le_total 0 (xu - xv) with h | h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h
