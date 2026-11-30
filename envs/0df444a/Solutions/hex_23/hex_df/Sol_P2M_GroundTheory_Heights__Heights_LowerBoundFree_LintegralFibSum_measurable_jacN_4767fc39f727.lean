-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_LintegralFibSum_measurable_jacN_4767fc39f727
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T17:18:53.718812+00:00
-- url     : https://prove2.me/submissions/c6a3b77d-26cf-4181-922b-2b99d826fc16

import Mathlib
import Definitions.hex_4f.hex_2b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeG
import Definitions.hex_6e.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_LintegralFibSum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MeasureTheory Set Filter Function ReciprocityTheory.ChartRestriction.G.Geo
open GroundTheory.Heights₂.Heights.LowerBoundFree.LintegralFibSum
variable {e : ℕ}
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.LintegralFibSum
theorem _root_.solution (Q : (Fin e → ℂ) → (Fin e → ℂ)) : Measurable (jacN Q) := by
  unfold jacN
  exact ((continuous_norm.comp ContinuousLinearMap.continuous_det).measurable.comp
    (measurable_fderiv ℂ Q)).pow_const 2
end GroundTheory.Heights₂.Heights.LowerBoundFree.LintegralFibSum
