-- Prove2me | solution 1 for GlobalTheory.Unif.PolyStep.ker_factor
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T01:13:04.384119+00:00
-- url     : https://prove2.me/submissions/27221472-dee5-4472-acfb-7dc3960e465a

import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_17.hex_95.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SerreVanishingVeryAmpleStatement
import Definitions.hex_80.hex_89.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFormCorrection
import Definitions.hex_15.hex_15.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsSectionEqMulOfVanishingModElementStatement
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.Unif GlobalTheory.Unif.PolyStep
open MvPolynomial
variable {X X' X'' Z : Scheme.{0}} {R R' : Type} [CommRing R] [CommRing R']
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] {ϖ : V}
theorem _root_.solution (hϖ : Irreducible ϖ) {m n : ℕ}
    (h : IsLocalRing.maximalIdeal V ^ n ≤ IsLocalRing.maximalIdeal V ^ m) :
    RingHom.ker (Ideal.Quotient.factor h) = Ideal.span {Ideal.Quotient.mk _ (ϖ ^ m)}  := by
  have hm : IsLocalRing.maximalIdeal V = Ideal.span {ϖ} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ
  have hmem : ∀ z : V, z ∈ IsLocalRing.maximalIdeal V ^ m ↔ ϖ ^ m ∣ z := fun z => by
    rw [hm, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  ext x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [RingHom.mem_ker, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem, hmem,
    Ideal.mem_span_singleton]
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨Ideal.Quotient.mk _ z, by simp⟩
  · rintro ⟨c, hc⟩
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective c
    have h0 : Ideal.Quotient.mk (IsLocalRing.maximalIdeal V ^ n) (y - ϖ ^ m * z) = 0 := by
      rw [map_sub, map_mul, ← hc, sub_self]
    rw [Ideal.Quotient.eq_zero_iff_mem] at h0
    have h2 : y - ϖ ^ m * z ∈ IsLocalRing.maximalIdeal V ^ m := h h0
    rw [hmem] at h2
    have h3 : ϖ ^ m ∣ (y - ϖ ^ m * z) + ϖ ^ m * z := dvd_add h2 (dvd_mul_right _ z)
    simpa using h3

