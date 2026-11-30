-- Prove2me | solution 1 for O3.euclideanEstimateFunction_strongLower
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:42:11.108735+00:00
-- url     : https://prove2.me/submissions/601f082f-ae14-41e0-b90c-ea930692fa2d

import Definitions.hex_6a.hex_70.Def_O3_Stage8EuclideanWeights
import Definitions.hex_85.hex_a1.Def_O3_Stage8EuclideanMinimizer
import Definitions.hex_7c.hex_73.Def_O3_Stage3Anchor
import Definitions.hex_8f.hex_cd.Def_O3_Stage2RouteC
import Definitions.hex_49.hex_c2.Def_O3_Stage2RouteD
import Definitions.hex_99.hex_80.Def_O3_Stage8EuclideanPhase
import Theorems.hex_00.hex_b3.Thm_O3_euclideanEstimateFunction_eq_canonical
import Theorems.hex_d9.hex_85.Thm_O3_Stage8EuclideanMinimizer_euclideanPsi_strongLower_at_minimizer


set_option autoImplicit true
open O3
namespace O3
theorem _root_.solution {d : ℕ}
    (P : AdmissibleInstance d 2) {M : ℝ} (hM : 0 < M)
    (k : ℕ) (x : Vec d) :
    euclideanEstimateFunction P M k x ≥
      euclideanEstimateMinimum P M k + M / 2 *
        (lpNorm 2 (x - euclideanEstimateMinimizer P M k)) ^ (2 : ℕ) := by
  rw [euclideanEstimateFunction_eq_canonical P M k x]
  change _ ≥ euclideanEstimateFunction P M k
      (euclideanEstimateMinimizer P M k) + _
  rw [euclideanEstimateFunction_eq_canonical P M k
    (euclideanEstimateMinimizer P M k)]
  exact Stage8EuclideanMinimizer.euclideanPsi_strongLower_at_minimizer
    hM _ _ _ x
end O3
