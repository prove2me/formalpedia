-- Prove2me | solution 1 for ReciprocityTheory.L2DbarEstimates.F.deriv_smoothTransition_of_neg
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T13:31:47.350694+00:00
-- url     : https://prove2.me/submissions/16ed49e5-7720-4c6a-a381-e49aa489390e

import Definitions.hex_4d.hex_e2.Def_ReciprocityTheory_L2DbarEstimates_Localization_UnweightBackStatement
import Definitions.hex_83.hex_f9.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_Imports
import Definitions.hex_41.hex_9b.Def_ReciprocityTheory_L2DbarEstimates_Localization_DerivSmoothTransitionOfOneLt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.F
open MeasureTheory Filter Topology Set
open scoped ENNReal InnerProductSpace ComplexConjugate ContDiff
noncomputable section
namespace ReciprocityTheory.L2DbarEstimates.F
theorem _root_.solution {t : ℝ} (ht : t < 0) : deriv Real.smoothTransition t = 0 := by
  have h : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
    filter_upwards [Iio_mem_nhds ht] with s hs
    exact Real.smoothTransition.zero_of_nonpos (le_of_lt hs)
  rw [h.deriv_eq]
  simp
end ReciprocityTheory.L2DbarEstimates.F
