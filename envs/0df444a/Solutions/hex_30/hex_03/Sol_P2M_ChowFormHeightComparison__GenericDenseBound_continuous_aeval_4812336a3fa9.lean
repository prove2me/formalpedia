-- Prove2me | solution 1 for P2M_ChowFormHeightComparison__GenericDenseBound_continuous_aeval_4812336a3fa9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T09:58:55.832184+00:00
-- url     : https://prove2.me/submissions/536791b5-764e-49d8-b1bf-3cd245970d75

import Mathlib
import Definitions.hex_0d.hex_16.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PRatPrimeDense
import Definitions.hex_4e.hex_46.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PFiniteSeparatingModel
import Definitions.hex_1d.hex_c4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PRootsNear
import Definitions.hex_56.hex_55.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PRootsBounded
import Definitions.hex_7f.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPolyNonvanishDense
import Definitions.hex_e0.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PNoetherProjection
import Definitions.hex_05.hex_95.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PRootsLiftToZeros
import Definitions.hex_6d.hex_21.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_ContinuousAeval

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
namespace ChowFormHeightComparison₂.GenericDenseBound
theorem _root_.solution {n : ℕ} (f : MvPolynomial (Fin n) ℚ) : Continuous fun z : Fin n → ℂ => aeval z f := by
  have : (fun z : Fin n → ℂ => aeval z f) = fun z => eval z (map (algebraMap ℚ ℂ) f) := by
    funext z
    rw [eval_map, aeval_def]
  rw [this]
  exact MvPolynomial.continuous_eval _
end ChowFormHeightComparison₂.GenericDenseBound
