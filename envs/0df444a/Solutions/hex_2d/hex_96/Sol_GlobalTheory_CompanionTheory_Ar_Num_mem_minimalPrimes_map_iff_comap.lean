-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.mem_minimalPrimes_map_iff_comap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T01:43:59.430384+00:00
-- url     : https://prove2.me/submissions/7c150fc8-d7ac-444a-9838-64b9b7a01f00

import Mathlib
import Definitions.hex_78.hex_97.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_LocalAtPlaces
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_f2.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PMinimalPrimeMultiHomog
import Definitions.hex_75.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_PointIdealComapPrimeLiftStatement
import Definitions.hex_53.hex_54.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_LocalizationModelOverPlaceStatement
import Definitions.hex_e3.hex_70.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_ResidueModelAtPrimeStatement
import Definitions.hex_62.hex_23.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_PowerSumsVanishAtPlaces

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num
namespace GlobalTheory.CompanionTheory.Ar.Num
theorem _root_.solution {K : Type} {ι : K → Type} {R R' : Type} [CommRing R] [CommRing R']
    [Algebra R R'] (Mo : Submonoid R) [IsLocalization Mo R'] (J : Ideal (MRing ι R)) (W' : Ideal (MRing ι R')) :
    W' ∈ (J.map (MvPolynomial.map (algebraMap R R') : MRing ι R →+* MRing ι R')).minimalPrimes ↔
      W'.comap (MvPolynomial.map (algebraMap R R') : MRing ι R →+* MRing ι R') ∈ J.minimalPrimes := by
  letI := MvPolynomial.algebraMvPolynomial (σ := (Σ k, ι k)) (R := R) (S := R')
  haveI : IsLocalization (Mo.map (C (σ := (Σ k, ι k)) (R := R))) (MRing ι R') :=
    MvPolynomial.isLocalization Mo R'
  have h := IsLocalization.minimalPrimes_map (Mo.map (C (σ := (Σ k, ι k)) (R := R))) (MRing ι R') J
  have e : algebraMap (MRing ι R) (MRing ι R') = MvPolynomial.map (algebraMap R R') := rfl
  rw [e] at h
  rw [h]
  rfl
end GlobalTheory.CompanionTheory.Ar.Num
