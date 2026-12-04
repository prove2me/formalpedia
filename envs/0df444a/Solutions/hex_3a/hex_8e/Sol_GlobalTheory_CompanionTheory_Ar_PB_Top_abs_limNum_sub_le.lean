-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.Top.abs_limNum_sub_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T09:35:56.856657+00:00
-- url     : https://prove2.me/submissions/4ef717ad-46f6-4c3e-8cce-2a6cd0e0f8ee

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_39.hex_04.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_AgreementIffGuarded
import Definitions.hex_c2.hex_88.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RealisationHeightIndependenceStatement
import Definitions.hex_ca.hex_78.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GapEqWeightSubNextStatement
import Definitions.hex_8e.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AgreementPositiveStatement
import Definitions.hex_64.hex_08.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FormPolyIsHomogeneousAndEval
import Definitions.hex_64.hex_43.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AbsCoeffProdXLeOne
import Definitions.hex_e9.hex_39.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_KillNoneFormPoly
import Definitions.hex_70.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_Coefficients

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.Top
namespace GlobalTheory.CompanionTheory.Ar.PB.Top
theorem _root_.solution {D : ℕ} {σ : Type} {S : AnSys D σ} {K : Type} [Fintype K] {ι : K → Type}
    [∀ k, Fintype (ι k)] {P : Ideal (MRing ι)} (Re Re' : Realis S P) (II : IntersectionSystem)
    (w : Fin (D + 1) → σ) (B : ℝ) (ht : 0 < S.t₀)
    (h1 : Tendsto (fun t => Re.num II t w) (𝓝[>] 0) (𝓝 (Re.limNum II w)))
    (h2 : Tendsto (fun t => Re'.num II t w) (𝓝[>] 0) (𝓝 (Re'.limNum II w)))
    (hb : ∀ t, 0 < t → t ≤ S.t₀ → |Re.num II t w - Re'.num II t w| ≤ B) :
    |Re.limNum II w - Re'.limNum II w| ≤ B := by
  refine le_of_tendsto (h1.sub h2).abs ?_
  filter_upwards [Ioc_mem_nhdsGT ht] with t ht'
  exact hb t ht'.1 ht'.2
end GlobalTheory.CompanionTheory.Ar.PB.Top
