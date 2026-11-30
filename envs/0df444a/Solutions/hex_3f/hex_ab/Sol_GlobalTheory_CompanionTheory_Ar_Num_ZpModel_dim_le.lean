-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.ZpModel.dim_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:13:28.383225+00:00
-- url     : https://prove2.me/submissions/dca5f4f0-ad1f-434d-98c1-9a6b36005ee4

import Mathlib
import Definitions.hex_78.hex_97.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_LocalAtPlaces
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_9a.hex_34.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PDvrConeDimTrdeg
import Definitions.hex_33.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_AssemblyDimensionInequality
import Definitions.hex_84.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_IsVerticalDivOfIsVerticalDivisorAlt
import Definitions.hex_59.hex_01.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_IsMultiProjPrimeExtTo
import Theorems.hex_16.hex_0a.Thm_GlobalTheory_CompanionTheory_Ar_Num_ZpModel_algebraMap_eq
import Theorems.hex_9f.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PFContracted_key_d10b44fcabab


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
theorem _root_.solution (P : Ideal (MRing ι ℤ)) :
    ringKrullDim (MRing ι (ZP p) ⧸ extTo (ZP p) P) ≤ ringKrullDim (MRing ι ℤ ⧸ P) := by
  refine Order.krullDim_le_of_strictMono
    (fun J : PrimeSpectrum (MRing ι (ZP p) ⧸ extTo (ZP p) P) =>
      (⟨J.asIdeal.comap (quotHom p P), inferInstance⟩ : PrimeSpectrum (MRing ι ℤ ⧸ P))) ?_
  refine Monotone.strictMono_of_injective (fun J J' h => Ideal.comap_mono h) ?_
  intro J J' h
  have h1 : J.asIdeal.comap (quotHom p P) = J'.asIdeal.comap (quotHom p P) :=
    congrArg PrimeSpectrum.asIdeal h
  have key : ∀ J : PrimeSpectrum (MRing ι (ZP p) ⧸ extTo (ZP p) P),
      ((((J.asIdeal.comap (quotHom p P)).comap (Ideal.Quotient.mk P)).map
        (algebraMap (MRing ι ℤ) (MRing ι (ZP p)))).map (Ideal.Quotient.mk (extTo (ZP p) P))) =
        J.asIdeal := by
    intro J
    have e : (J.asIdeal.comap (quotHom p P)).comap (Ideal.Quotient.mk P) =
        (J.asIdeal.comap (Ideal.Quotient.mk (extTo (ZP p) P))).comap
          (algebraMap (MRing ι ℤ) (MRing ι (ZP p))) := by
      rw [Ideal.comap_comap, Ideal.comap_comap, algebraMap_eq]
      congr 1
    rw [e]
    have e2 := IsLocalization.map_comap (consts ι p) (MRing ι (ZP p))
      (J.asIdeal.comap (Ideal.Quotient.mk (extTo (ZP p) P)))
    erw [e2]
    exact Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective _
  apply PrimeSpectrum.ext
  rw [← key J, ← key J', h1]
end GlobalTheory.CompanionTheory.Ar.Num.ZpModel
