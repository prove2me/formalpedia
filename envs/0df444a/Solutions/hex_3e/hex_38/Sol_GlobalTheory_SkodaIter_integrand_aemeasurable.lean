-- Prove2me | solution 1 for GlobalTheory.SkodaIter.integrand_aemeasurable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:18:42.743816+00:00
-- url     : https://prove2.me/submissions/e97564cb-b1e8-4145-831f-3d54117d7764

import Mathlib
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_4b.hex_dc.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfC
import Definitions.hex_e8.hex_37.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfD
import Definitions.hex_0a.hex_3a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfJ
import Definitions.hex_7f.hex_46.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_IntegrandAemeasurable
import Theorems.hex_f5.hex_30.Thm_GlobalTheory_SkodaIter_normSq_continuousOn
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology Metric
open scoped ContDiff ENNReal
open GlobalTheory GlobalTheory.SkodaIter
noncomputable section
variable {n : ℕ} {U : Set (V n)}
namespace GlobalTheory.SkodaIter
theorem _root_.solution (hU : IsOpen U) {s : Fin n → V n → ℂ}
    (hs : ∀ k, DifferentiableOn ℂ (s k) U) {ph : V n → ℝ} (hph : ContinuousOn ph U) (t : ℝ)
    {G : V n → ℂ} (hG : DifferentiableOn ℂ G U) :
    AEMeasurable (integrand s ph t G) (volume.restrict U) := by
  have hUm := hU.measurableSet
  have h1 : AEMeasurable (fun z => ‖G z‖ ^ 2) (volume.restrict U) :=
    (hG.continuousOn.norm.pow 2).aemeasurable hUm
  have h2 : AEMeasurable (fun z => ∑ k, ‖s k z‖ ^ 2) (volume.restrict U) :=
    (normSq_continuousOn hs).aemeasurable hUm
  have h3 : AEMeasurable (fun z => Real.exp (-ph z)) (volume.restrict U) :=
    (Real.continuous_exp.comp_continuousOn hph.neg).aemeasurable hUm
  exact ENNReal.measurable_ofReal.comp_aemeasurable ((h1.mul (h2.pow_const (-t))).mul h3)
end GlobalTheory.SkodaIter
