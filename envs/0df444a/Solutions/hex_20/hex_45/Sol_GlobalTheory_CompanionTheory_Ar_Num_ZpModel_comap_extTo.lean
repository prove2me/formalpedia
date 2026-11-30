-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.ZpModel.comap_extTo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:18:50.738044+00:00
-- url     : https://prove2.me/submissions/7732fa71-86f5-4638-930e-b1b46ee61924

import Mathlib
import Definitions.hex_78.hex_97.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_LocalAtPlaces
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_9a.hex_34.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PDvrConeDimTrdeg
import Definitions.hex_33.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_AssemblyDimensionInequality
import Definitions.hex_84.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_IsVerticalDivOfIsVerticalDivisorAlt
import Definitions.hex_59.hex_01.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_IsMultiProjPrimeExtTo
import Theorems.hex_16.hex_0a.Thm_GlobalTheory_CompanionTheory_Ar_Num_ZpModel_algebraMap_eq
import Theorems.hex_09.hex_ca.Thm_GlobalTheory_CompanionTheory_Ar_Num_ZpModel_disjoint_consts
import Theorems.hex_7e.hex_3f.Thm_GlobalTheory_CompanionTheory_Ar_Num_ZpModel_extTo_eq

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.ZpModel
noncomputable section
attribute [local instance] MvPolynomial.algebraMvPolynomial
variable {K : Type} (ι : K → Type) (p : Nat.Primes)
attribute [local instance] isLocalization_consts
variable {ι} {P : Ideal (MRing ι ℤ)}
namespace GlobalTheory.CompanionTheory.Ar.Num.ZpModel
theorem _root_.solution (hP : P.IsPrime) (hC : P.comap (C : ℤ →+* MRing ι ℤ) = ⊥) :
    (extTo (ZP p) P).comap (MvPolynomial.map (Int.castRingHom (ZP p))) = P := by
  have h := IsLocalization.under_map_of_isPrime_disjoint (consts ι p) (MRing ι (ZP p)) hP
    (disjoint_consts p hC)
  rw [extTo_eq, ← algebraMap_eq]
  exact h
end GlobalTheory.CompanionTheory.Ar.Num.ZpModel
