-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.OntoH.ae_mem_nonvanishingLocus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:29:07.942513+00:00
-- url     : https://prove2.me/submissions/6547470c-c0f7-4304-856e-e1964a720a4f

import Definitions.hex_9e.hex_89.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfF
import Definitions.hex_44.hex_0a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfG
import Definitions.hex_06.hex_0d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExhaustFStatementPfE
import Definitions.hex_2e.hex_d9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfH
import Theorems.hex_d7.hex_ad.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoH_muF_ac
import Theorems.hex_54.hex_f8.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExF_isOpen_OmF
import Theorems.hex_86.hex_fd.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoB_isOpen_OmF
import Theorems.hex_39.hex_dc.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoC_isOpen_nonvanishingLocus
import Theorems.hex_5c.hex_2e.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoD_null_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.OntoH
open NumberField Complex Matrix Topology Filter MeasureTheory Set Metric ReciprocityTheory.ChartRestriction.G.FD
  ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.OntoB
  ReciprocityTheory.ChartRestriction.G.AR.Up.OntoC ReciprocityTheory.ChartRestriction.G.AR.Up.OntoD ReciprocityTheory.ChartRestriction.G.AR.Up.OntoE
  ReciprocityTheory.ChartRestriction.G.AR.Up.OntoF ReciprocityTheory.ChartRestriction.G.AR.Up.OntoG
open scoped ComplexConjugate ContDiff ENNReal
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r) (x0 : Frame X.Ψ r)
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.OntoH
theorem _root_.solution {g1 : V (nd X) → ℂ} (hg1 : DifferentiableOn ℂ g1 (OmF X x0))
    (hC : IsPreconnected (OmF X x0)) (hne : ∃ z ∈ OmF X x0, g1 z ≠ 0) :
    ∀ᵐ z ∂muF X x0, z ∈ Om1 X x0 g1 := by
  have h0 : volume.restrict (OmF X x0) (Om1 X x0 g1)ᶜ = 0 := by
    rw [Measure.restrict_apply (isOpen_nonvanishingLocus X x0 hg1).measurableSet.compl]
    refine measure_mono_null ?_ (null_zero (isOpen_OmF X x0) hC hg1 hne)
    intro z hz
    refine ⟨hz.2, ?_⟩
    by_contra h
    exact hz.1 ⟨hz.2, h⟩
  rw [Filter.eventually_iff, mem_ae_iff]
  exact muF_ac X x0 h0
end ReciprocityTheory.ChartRestriction.G.AR.Up.OntoH
