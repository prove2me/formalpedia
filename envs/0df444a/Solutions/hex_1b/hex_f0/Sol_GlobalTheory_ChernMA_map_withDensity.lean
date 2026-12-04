-- Prove2me | solution 1 for GlobalTheory.ChernMA.map_withDensity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T08:56:14.050898+00:00
-- url     : https://prove2.me/submissions/b68dc2d4-d0e0-4bf6-8e58-5ccc3b4180c0

import Mathlib
import Definitions.hex_8d.hex_a6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IsPotentialPullbackStatement
import Definitions.hex_f1.hex_f5.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Measure
import Definitions.hex_e8.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NefFibOfIsNef
import Definitions.hex_34.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AnalyticOnNhdFinChartIff
import Definitions.hex_13.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IntegrableMonomialMulConjComplexGaussian
import Definitions.hex_24.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictChernPart
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Set Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.L2DbarEstimates (V cHess bas wd wdb)
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open GlobalTheory.Points GlobalTheory.ChartGlue GlobalTheory.CxPts GlobalTheory.FinChart
open scoped ENNReal
open GlobalTheory GlobalTheory.ChernMA
namespace GlobalTheory.ChernMA
theorem _root_.solution {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {m : Measure α}
    {s : α → β} (hs : AEMeasurable s m) {g : β → ℝ≥0∞} (hg : Measurable g) :
    (m.map s).withDensity g = (m.withDensity (g ∘ s)).map s := by
  ext T hT
  rw [Measure.map_apply_of_aemeasurable (hs.mono_ac (withDensity_absolutelyContinuous _ _)) hT,
    withDensity_apply _ hT, ← lintegral_indicator hT,
    lintegral_map' (hg.indicator hT).aemeasurable hs,
    withDensity_apply₀ _ (hs.nullMeasurableSet_preimage hT),
    ← lintegral_indicator₀ (hs.nullMeasurableSet_preimage hT)]
  rfl
end GlobalTheory.ChernMA
