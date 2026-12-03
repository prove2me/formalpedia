-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.PlaceModel.comap_C_pointIdeal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T01:25:10.826694+00:00
-- url     : https://prove2.me/submissions/c16d0ff1-b5b4-4571-961a-5af55c00f844

import Mathlib
import Definitions.hex_78.hex_97.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_LocalAtPlaces
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_59.hex_01.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_IsMultiProjPrimeExtTo
import Definitions.hex_ab.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreFlagCutChartSectionTools
import Definitions.hex_aa.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_LocalizationModelOverPlace
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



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
theorem _root_.solution (hO : Function.Injective (algebraMap O Ω)) :
    (pointIdeal O y : Ideal (MRing ι O)).comap (C : O →+* MRing ι O) = ⊥ := by
  rw [eq_bot_iff]
  intro a ha
  have h0 : pointConeMap O y (C a) = 0 := ha
  simp only [pointConeMap, aeval_C, MvPolynomial.algebraMap_apply] at h0
  have h1 : algebraMap O Ω a = 0 := MvPolynomial.C_injective K Ω (by simpa using h0)
  exact (Submodule.mem_bot _).2 (hO (by rw [h1, map_zero]))
end GlobalTheory.CompanionTheory.Ar.Num.PlaceModel
