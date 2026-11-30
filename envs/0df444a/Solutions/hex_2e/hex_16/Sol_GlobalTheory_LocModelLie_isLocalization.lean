-- Prove2me | solution 1 for GlobalTheory.LocModelLie.isLocalization
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T02:39:25.187915+00:00
-- url     : https://prove2.me/submissions/8e3aa2a8-91db-486b-b9a8-13d3783baaf3

import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_35.hex_09.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LieLatticeLocalizationModelLieAlgebraStatement
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_b5.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SABBaseChangeSt
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_5d.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LieLatticeOfIsLocalModelAtPrime
import Theorems.hex_46.hex_04.Thm_GlobalTheory_LocModelLie_isUnit_of_valuation_eq_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CM
open GlobalTheory GlobalTheory.LocModelLie
variable {K : Type} [Field K] [NumberField K] {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Algebra R K] [IsFractionRing R K]
namespace GlobalTheory.LocModelLie
theorem _root_.solution [Algebra (𝓞 K) R] [IsScalarTower (𝓞 K) R K] (𝔭 : HeightOneSpectrum (𝓞 K))
    (hR : ∀ r : R, 𝔭.valuation K (algebraMap R K r) ≤ 1) : IsLocalization 𝔭.asIdeal.primeCompl R := by
  refine (isLocalization_iff _ _).2 ⟨fun s => isUnit_of_valuation_eq_one 𝔭 hR ?_, fun r => ?_, fun {x y} h => ⟨1, ?_⟩⟩
  · rw [← IsScalarTower.algebraMap_apply]
    exact 𝔭.valuation_eq_one_iff_notMem.2 s.2
  · obtain ⟨n, d, h⟩ := 𝔭.exists_primeCompl_mul_eq_of_integer _ (hR r)
    refine ⟨(n, d), IsFractionRing.injective R K ?_⟩
    rw [map_mul, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply, h]
  · have := congrArg (algebraMap R K) h
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply] at this
    rw [IsFractionRing.injective (𝓞 K) K this]
end GlobalTheory.LocModelLie
