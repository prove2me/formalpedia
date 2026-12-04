-- Prove2me | solution 1 for GlobalTheory.PeakWeightLevi.hasDerivAt_logShift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T23:36:20.796665+00:00
-- url     : https://prove2.me/submissions/5e51c64b-4634-4469-8e48-afa45f89cf8e

import Mathlib
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_e6.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_KaUnfoldPfC
import Definitions.hex_06.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfM
import Definitions.hex_94.hex_70.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_DifferentiableChart
import Definitions.hex_a7.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_FirstMinimumInvariantContinuousPosOnFrames
import Definitions.hex_81.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormFactorAndDensityNearOneInFlagChart
import Definitions.hex_0d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramChartSubFormEntryLe
import Definitions.hex_d3.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviFormCutoffLogWeightLowerBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
open GlobalTheory GlobalTheory.PeakWeightLevi
open Complex ComplexConjugate Filter
namespace GlobalTheory.PeakWeightLevi
theorem _root_.solution {δ s : ℝ} (hs : 0 < s + δ) :
    HasDerivAt (fun s => Real.log ((s + δ) / 2)) (s + δ)⁻¹ s := by
  have h1 : HasDerivAt (fun s : ℝ => (s + δ) / 2) (1 / 2) s :=
    ((hasDerivAt_id' s).add_const δ).div_const 2
  convert h1.log (by positivity) using 1
  field_simp
end GlobalTheory.PeakWeightLevi
