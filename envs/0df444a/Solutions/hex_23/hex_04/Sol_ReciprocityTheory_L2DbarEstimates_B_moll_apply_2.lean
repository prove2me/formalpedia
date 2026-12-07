-- Prove2me | solution 2 for ReciprocityTheory.L2DbarEstimates.B.moll_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:46:08.523352+00:00
-- url     : https://prove2.me/submissions/a200089a-afee-4027-ba82-7e9d8a2bea7a

import Definitions.hex_23.hex_17.Def_ReciprocityTheory_L2DbarEstimates_Mollifiers_MollifierL2LocTendsto
import Definitions.hex_52.hex_e0.Def_ReciprocityTheory_L2DbarEstimates_Mollifiers_HasCompactSupport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.B
open MeasureTheory Filter Topology Set Metric
open scoped Convolution ContDiff ENNReal Pointwise
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
theorem solution (K : Kernel E μ) (u : E → ℂ) (x : E) :
    moll K u x = ∫ t, K.toFun t • u (x - t) ∂μ := by 
  rfl
