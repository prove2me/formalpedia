-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.Places.exists_prime_of_comap_C
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T02:26:37.717811+00:00
-- url     : https://prove2.me/submissions/32c408b1-5842-426f-89ea-b2e93e737bf4

import Mathlib
import Definitions.hex_78.hex_97.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_LocalAtPlaces
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_cd.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_OfSteps
import Definitions.hex_f0.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_DivCycleMapLocalisation
import Definitions.hex_fd.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_VerticalNumberZeroOfHorizontalStatement
import Definitions.hex_b9.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_VerticalNumberLocalCycleStatement
import Definitions.hex_75.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_PointIdealComapPrimeLiftStatement
import Definitions.hex_53.hex_54.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_LocalizationModelOverPlaceStatement
import Definitions.hex_e3.hex_70.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_ResidueModelAtPrimeStatement
import Definitions.hex_cf.hex_90.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FinitePlacesModelFamily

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
set_option maxSynthPendingDepth 1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.Places
variable {K : Type} {ι : K → Type}
variable {A O : Type} [CommRing A] [CommRing O] [Algebra A O] (m : Ideal A) [m.IsPrime]
  [IsLocalization.AtPrime O m]
attribute [local instance] MvPolynomial.algebraMvPolynomial
include m
namespace GlobalTheory.CompanionTheory.Ar.Num.Places
theorem _root_.solution {W : Ideal (MRing ι A)} (hW : W.IsPrime)
    (hm : W.comap (C : A →+* MRing ι A) = m) :
    ∃ W' : Ideal (MRing ι O), W'.IsPrime ∧ W'.comap (MvPolynomial.map (algebraMap A O)) = W := by
  haveI : IsLocalization (m.primeCompl.map (C (σ := (Σ k, ι k)) (R := A))) (MRing ι O) :=
    MvPolynomial.isLocalization m.primeCompl O
  have hdisj : Disjoint ((m.primeCompl.map (C (σ := (Σ k, ι k)) (R := A)) : Submonoid (MRing ι A)) :
      Set (MRing ι A)) (W : Set (MRing ι A)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨s, hs, rfl⟩ hsW
    exact hs (by rw [← hm]; exact hsW)
  exact ⟨W.map (algebraMap (MRing ι A) (MRing ι O)),
    IsLocalization.isPrime_of_isPrime_disjoint _ _ _ hW hdisj,
    IsLocalization.comap_map_of_isPrime_disjoint _ _ hW hdisj⟩
end GlobalTheory.CompanionTheory.Ar.Num.Places
