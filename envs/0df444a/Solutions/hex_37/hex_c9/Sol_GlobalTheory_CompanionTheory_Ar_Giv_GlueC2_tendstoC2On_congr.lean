-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.GlueC2.tendstoC2On_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:47:38.837056+00:00
-- url     : https://prove2.me/submissions/dff1d159-672f-46ab-b363-08944f8e9e64

import Mathlib
import Definitions.hex_d6.hex_3c.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegGlue
import Definitions.hex_4a.hex_b9.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegChartC
import Definitions.hex_3c.hex_fa.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailCut
import Definitions.hex_c4.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_RegularizedMaxC2ExampleRealLine
import Definitions.hex_d5.hex_0a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_TendstoLocallyUniformlyOnOfNhds
import Definitions.hex_92.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularizationGlueC2Explicit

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv GlobalTheory.CompanionTheory.Ar.Giv.GlueC2
open GroundTheory.Heights₂.Heights.AnalyticLimit (TendstoC2On)
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace GlobalTheory.CompanionTheory.Ar.Giv.GlueC2
theorem _root_.solution {U N : Set E} (hU : IsOpen U) (hN : N ⊆ U) {G G' : ℝ → E → ℝ} {p : E → ℝ}
    (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ z ∈ U, G' t z = G t z) (hc : TendstoC2On G' p N) :
    TendstoC2On G p N := by
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ z ∈ N, G' t =ᶠ[𝓝 z] G t := by
    filter_upwards [h] with t ht z hz
    filter_upwards [hU.mem_nhds (hN hz)] with y hy using ht y hy
  refine ⟨hc.1.congr ?_, hc.2.1.congr ?_, hc.2.2.congr ?_⟩
  · filter_upwards [hev] with t ht z hz using (ht z hz).eq_of_nhds
  · filter_upwards [hev] with t ht z hz using (ht z hz).fderiv_eq
  · filter_upwards [hev] with t ht z hz using (ht z hz).fderiv.fderiv_eq
end GlobalTheory.CompanionTheory.Ar.Giv.GlueC2
