-- Prove2me | solution 1 for GlobalTheory.Unif.PolyStep.nilpotent_ker
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T01:12:02.818168+00:00
-- url     : https://prove2.me/submissions/02f29eba-b18a-432d-9c35-8c846e4a8dd1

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
theorem _root_.solution (hϖ : Irreducible ϖ) {n : ℕ}
    (h : IsLocalRing.maximalIdeal V ^ n ≤ IsLocalRing.maximalIdeal V ^ (0 + 1)) :
    IsNilpotent (RingHom.ker (Ideal.Quotient.factor h))  := by
  refine ⟨n, ?_⟩
  have hle : RingHom.ker (Ideal.Quotient.factor h) ≤
      Ideal.map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal V ^ n)) (IsLocalRing.maximalIdeal V) := by
    intro x hx
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [RingHom.mem_ker, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem] at hx
    exact Ideal.mem_map_of_mem _ (by simpa using hx)
  have h2 : RingHom.ker (Ideal.Quotient.factor h) ^ n ≤ ⊥ := by
    calc RingHom.ker (Ideal.Quotient.factor h) ^ n
        ≤ (Ideal.map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal V ^ n)) (IsLocalRing.maximalIdeal V)) ^ n :=
          Ideal.pow_right_mono hle n
      _ = Ideal.map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal V ^ n)) (IsLocalRing.maximalIdeal V ^ n) :=
          (Ideal.map_pow _ _ _).symm
      _ = ⊥ := Ideal.map_quotient_self _
  exact le_bot_iff.1 h2

