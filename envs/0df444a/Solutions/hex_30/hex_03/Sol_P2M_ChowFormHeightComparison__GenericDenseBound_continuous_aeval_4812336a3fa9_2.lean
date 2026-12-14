-- Prove2me | solution 2 for P2M_ChowFormHeightComparison__GenericDenseBound_continuous_aeval_4812336a3fa9
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:28:57.90112+00:00
-- url     : https://prove2.me/submissions/a4d59455-0901-4f14-9775-da4864065429

import Mathlib
import Definitions.hex_0d.hex_16.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PRatPrimeDense
import Definitions.hex_4e.hex_46.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PFiniteSeparatingModel
import Definitions.hex_1d.hex_c4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PRootsNear
import Definitions.hex_56.hex_55.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PRootsBounded
import Definitions.hex_7f.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPolyNonvanishDense
import Definitions.hex_e0.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PNoetherProjection
import Definitions.hex_05.hex_95.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PRootsLiftToZeros
import Definitions.hex_6d.hex_21.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_ContinuousAeval
import Theorems.hex_05.hex_3d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_RatPrimeDense_continuous_aeval_9170a0851d8e
import Theorems.hex_44.hex_09.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_RootsBounded_continuous_aeval_e3fd01398676

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Filter Topology NumberField
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.GenericDenseBound
theorem solution {n : ℕ} (f : MvPolynomial (Fin n) ℚ) : Continuous fun z : Fin n → ℂ => aeval z f := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold aeval; first | fun_prop | continuity | measurability | simp_all | aesop)
