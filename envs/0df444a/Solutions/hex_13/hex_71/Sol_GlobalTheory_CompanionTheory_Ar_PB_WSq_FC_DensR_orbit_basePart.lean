-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.WSq.FC.DensR.orbit_basePart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:53:09.115718+00:00
-- url     : https://prove2.me/submissions/d351d586-ee7e-4198-94e2-f82ca8ad6cb7

import Mathlib
import Definitions.hex_cb.hex_60.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BasePartFlagPt
import Definitions.hex_f7.hex_33.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BaseMetricVectorLogResolutionStatement
import Definitions.hex_9f.hex_73.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagPointInMultiprojectivePointsStatement
import Definitions.hex_0e.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsFlagPointInOrbitStatement
import Definitions.hex_9b.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BaseChartHolomorphicCompositionStatement
import Definitions.hex_37.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BaseVectorProperties
import Definitions.hex_69.hex_47.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PlkFlagPt
import Definitions.hex_ef.hex_28.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PluckerNonvanishingOrbitInvariant
import Definitions.hex_cf.hex_64.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAnalyticDenseGoodPoints

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.WSq
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WSq.FC GlobalTheory.CompanionTheory.Ar.PB.WSq.FC.DensR
variable {K : Type} {ι : K → Type}
namespace GlobalTheory.CompanionTheory.Ar.PB.WSq.FC.DensR
theorem _root_.solution {σ : Type} (blk : σ → Option K) {z z' : (Σ k, ι k) → ℂ} (h : SameOrbit z z') :
    SameOrbit (basePart blk z) (basePart blk z') := by
  obtain ⟨c, hc, rfl⟩ := h
  exact ⟨fun k => c k.1, fun k => hc k.1, rfl⟩
end GlobalTheory.CompanionTheory.Ar.PB.WSq.FC.DensR
