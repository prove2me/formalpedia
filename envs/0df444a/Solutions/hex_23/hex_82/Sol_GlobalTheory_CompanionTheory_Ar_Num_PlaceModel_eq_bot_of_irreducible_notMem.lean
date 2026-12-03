-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.PlaceModel.eq_bot_of_irreducible_notMem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T01:25:11.916626+00:00
-- url     : https://prove2.me/submissions/83722e82-d25c-4ce8-854d-94f15c009d08

import Mathlib
import Definitions.hex_78.hex_97.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_LocalAtPlaces
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_59.hex_01.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_IsMultiProjPrimeExtTo
import Definitions.hex_ab.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreFlagCutChartSectionTools
import Definitions.hex_aa.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_LocalizationModelOverPlace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top GroundTheory.Heights₂.Heights.ModelLeaves
open ReciprocityTheory.ChartRestriction.G.Geo (HermLine IsSmoothHerm IsArithVar IsHorizontal mcPts mCoordIdeal IsIntersectionFamily IsIntersectionSystem IntersectionSystem ptsIntegral geoNum charOf recR arInt ChartBundle chartRing)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.PlaceModel
noncomputable section
attribute [local instance] MvPolynomial.algebraMvPolynomial
variable {K : Type} {ι : K → Type} {Ω : Type} [Field Ω] {y : (Σ k, ι k) → Ω}
variable [Fintype K] [DecidableEq K] [∀ k, Fintype (ι k)]
  {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra O Ω]
namespace GlobalTheory.CompanionTheory.Ar.Num.PlaceModel
theorem _root_.solution {c : Ideal O} (hc : c.IsPrime) {ϖ : O} (hϖ : Irreducible ϖ)
    (h : ϖ ∉ c) : c = ⊥ := by
  by_contra hne
  have hmax : c.IsMaximal := hc.isMaximal hne
  apply h
  rw [IsLocalRing.eq_maximalIdeal hmax]
  exact (IsLocalRing.mem_maximalIdeal ϖ).2 hϖ.not_isUnit
end GlobalTheory.CompanionTheory.Ar.Num.PlaceModel
