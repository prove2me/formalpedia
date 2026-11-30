-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.ZpModel.disjoint_consts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:05:24.622832+00:00
-- url     : https://prove2.me/submissions/6ec50ff1-8e62-4346-958a-eef862f83b46

import Mathlib
import Definitions.hex_78.hex_97.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_LocalAtPlaces
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_9a.hex_34.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PDvrConeDimTrdeg
import Definitions.hex_33.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_AssemblyDimensionInequality
import Definitions.hex_84.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_IsVerticalDivOfIsVerticalDivisorAlt
import Definitions.hex_59.hex_01.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_IsMultiProjPrimeExtTo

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
theorem _root_.solution (hC : P.comap (C : ℤ →+* MRing ι ℤ) = ⊥) :
    Disjoint (consts ι p : Set (MRing ι ℤ)) (P : Set (MRing ι ℤ)) := by
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨a, ha, rfl⟩ hmem
  have h0 : a ∈ P.comap (C : ℤ →+* MRing ι ℤ) := hmem
  rw [hC] at h0
  have h1 : a = 0 := (Submodule.mem_bot _).1 h0
  subst h1
  exact ha (Ideal.zero_mem _)
end GlobalTheory.CompanionTheory.Ar.Num.ZpModel
