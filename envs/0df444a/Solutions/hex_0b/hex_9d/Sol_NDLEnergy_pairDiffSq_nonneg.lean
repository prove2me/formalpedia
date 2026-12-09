-- Prove2me | solution 1 for NDLEnergy.pairDiffSq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T14:58:12.643561+00:00
-- url     : https://prove2.me/submissions/bd37d3b5-4333-433d-ac24-3db90ec6615b

import Definitions.hex_b3.hex_57.Def_NormalizedDistanceLaplacianEnergyCore_9N4TBM
import Theorems.hex_01.hex_31.Thm_NDLEnergy_pairDiffSqRow_nonneg

open NDLEnergy

theorem solution (xs ys : List Int) :
    0 ≤ pairDiffSq xs ys := by
  induction xs with
  | nil => exact Int.le_refl 0
  | cons x xs ih =>
    dsimp [pairDiffSq]
    exact Int.add_nonneg (pairDiffSqRow_nonneg x ys) ih
