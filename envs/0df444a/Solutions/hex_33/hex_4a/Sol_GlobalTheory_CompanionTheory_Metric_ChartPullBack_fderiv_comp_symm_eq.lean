-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Metric.ChartPullBack.fderiv_comp_symm_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:52:37.337966+00:00
-- url     : https://prove2.me/submissions/1312ef18-5ef8-41a3-8917-1c8f55a42bc8

import Mathlib
import Definitions.hex_d6.hex_3c.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegGlue
import Definitions.hex_4a.hex_b9.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegChartC
import Definitions.hex_3c.hex_fa.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailCut
import Definitions.hex_82.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_C2TendstoPullbackThroughChart
import Theorems.hex_cb.hex_25.Thm_GlobalTheory_CompanionTheory_Metric_ChartPullBack_comp_symm_eventuallyEq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Metric Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.M.FinHolAtlas
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Metric GlobalTheory.CompanionTheory.Metric.ChartPullBack
namespace GlobalTheory.CompanionTheory.Metric.ChartPullBack
theorem _root_.solution {e : ℕ} {X : Type} [TopologicalSpace X]
    (c : OpenPartialHomeomorph X (Fin e → ℂ)) (f : (Fin e → ℂ) → ℝ) {z : Fin e → ℂ}
    (hz : z ∈ c.target) : fderiv ℝ ((f ∘ c) ∘ c.symm) z = fderiv ℝ f z :=
  (comp_symm_eventuallyEq c f hz).fderiv_eq
end GlobalTheory.CompanionTheory.Metric.ChartPullBack
