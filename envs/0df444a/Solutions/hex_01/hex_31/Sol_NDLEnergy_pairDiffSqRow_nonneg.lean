-- Prove2me | solution 1 for NDLEnergy.pairDiffSqRow_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T14:57:55.694145+00:00
-- url     : https://prove2.me/submissions/4dd4040b-3b51-4a3a-92d5-b7ea1d52c8ae

import Definitions.hex_b3.hex_57.Def_NormalizedDistanceLaplacianEnergyCore_9N4TBM
import Theorems.hex_8a.hex_44.Thm_NDLEnergy_sq_nonneg_int

open NDLEnergy

theorem solution (a : Int) (ys : List Int) :
    0 ≤ pairDiffSqRow a ys := by
  induction ys with
  | nil => exact Int.le_refl 0
  | cons y ys ih =>
    dsimp [pairDiffSqRow]
    exact Int.add_nonneg (sq_nonneg_int (a - y)) ih
