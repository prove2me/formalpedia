-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.LatFlag.exists_natCast_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T01:43:10.251989+00:00
-- url     : https://prove2.me/submissions/199a79c6-1b8b-4d33-ab26-f9a8f17ada51

import Mathlib
import Definitions.hex_ff.hex_42.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsLatFlagPair
import Definitions.hex_97.hex_c3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_HeckeSectionsIsotropicCommutatorPairingPower
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_75.hex_35.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DedekindConstantsDegreeOneStatement
import Definitions.hex_53.hex_54.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_LocalizationModelOverPlaceStatement
import Definitions.hex_28.hex_74.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalization
import Definitions.hex_92.hex_64.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeChartExistsUniquePoint
import Definitions.hex_1c.hex_68.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DedekindConstantsDegreeTwo
import Theorems.hex_e8.hex_08.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_isUnit
import Theorems.hex_29.hex_8e.Thm_GroundTheory_Arith_Iwasawa_IsDistinguished_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.LatFlag
namespace GlobalTheory.CompanionTheory.Ar.Num.LatFlag
theorem _root_.solution (A : Type) [CommRing A] [IsDomain A] [Module.Finite ℤ A] (m : Ideal A) [m.IsPrime]
    (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra A O] [IsLocalization.AtPrime O m]
    (hinj : Function.Injective (algebraMap A O)) (p : ℕ) (hp : p.Prime) (ϖ : O) (hϖ : Irreducible ϖ) :
    ∃ (n : ℕ) (u : O), IsUnit u ∧ (p : O) = u * ϖ ^ n := by
  have hp0 : (p : O) ≠ 0 := by
    intro h0
    have hA0 : (p : A) = 0 := hinj (by rw [map_natCast, h0, map_zero])
    haveI : Finite A := Module.finite_of_fg_torsion A (fun x => ⟨⟨(p : ℤ), mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast hp.ne_zero)⟩, by
      show (p : ℤ) • x = 0
      rw [← Int.cast_smul_eq_zsmul A, Int.cast_natCast, hA0, zero_smul]⟩)
    have hF : IsField A := Finite.isField_of_domain A
    obtain ⟨⟨a, t⟩, h⟩ := IsLocalization.surj m.primeCompl ϖ
    have hu : IsUnit (algebraMap A O t) := IsLocalization.map_units O t
    have ha : a ≠ 0 := by
      rintro rfl
      rw [map_zero] at h
      exact hu.ne_zero ((mul_eq_zero.1 h).resolve_left hϖ.ne_zero)
    have hua : IsUnit a := by
      obtain ⟨b, hb⟩ := hF.mul_inv_cancel ha
      exact IsUnit.of_mul_eq_one _ hb
    have : IsUnit (ϖ * algebraMap A O t) := by
      have h' : ϖ * algebraMap A O t = algebraMap A O a := h
      rw [h']; exact hua.map _
    exact hϖ.not_isUnit (isUnit_of_mul_isUnit_left this)
  obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.associated_pow_irreducible hp0 hϖ
  refine ⟨n, ((u⁻¹ : Oˣ) : O), (u⁻¹).isUnit, ?_⟩
  rw [← hu, mul_comm, mul_assoc, Units.mul_inv, mul_one]
end GlobalTheory.CompanionTheory.Ar.Num.LatFlag
