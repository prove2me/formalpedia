-- Prove2me | Definitions.hex_76.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrimitiveCrystalHodgeLiftClasses
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_PrimitiveCrystalHodgeLiftClasses
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T01:48:06.264514+00:00
-- url     : https://prove2.me/theorems/76745ef2-e6f5-56ab-80fa-af180e7057ae
-- title:
--   Primitive Crystal Hodge Lift Classes
-- statement:
--   Definitions and structural lemmas for Primitive Crystal Hodge Lift Classes, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/PrimitiveCrystalHodgeLiftClasses.lean

import Mathlib
import Definitions.hex_4b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CanonicalOfAbelianDeRham_c9016fb181591eb4
import Theorems.hex_aa.hex_be.Thm_GlobalTheory_Cris_IsMor_of_dividedPowersZeroIdeal
import Theorems.hex_73.hex_bf.Thm_GlobalTheory_Published_AbelianDeRham_Free_prim
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_e2.hex_21.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_id
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj DividedPowers
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.SqLift
variable {R : Type} [CommRing R] {I : Ideal R}
def primitiveCrystalHodgeLiftClasses (κ : DividedPowers I) {S : Scheme.{0}} {t : S ⟶ Sp R} (A₀ : Over S) [GrpObj A₀] (X : Over (Sp R))
    (i : A₀.left ⟶ X.left) (w : i ≫ X.hom = A₀.hom ≫ t) : Submodule R (prim κ t A₀) :=
  ((F1 (X.hom ≫ 𝟙 _)).map (IsMor.of_dividedPowersZeroIdeal (s := X.hom ≫ 𝟙 _) κ (s' := A₀.hom ≫ t) (σ := RingHom.id R) (φ := i)
    (by rw [Cris.spMap_id, Category.comp_id, Category.comp_id, w])).pull1).comap (prim κ t A₀).subtype
def schemeFil (κ : DividedPowers I) {S : Scheme.{0}} {t : S ⟶ Sp R} (A₀ : Over S) [GrpObj A₀] (X : Over (Sp R))
    (i : A₀.left ⟶ X.left) (w : i ≫ X.hom = A₀.hom ≫ t) : Submodule R (Crys κ t A₀) :=
  (primitiveCrystalHodgeLiftClasses κ A₀ X i w).dualAnnihilator
def NilExp (κ : DividedPowers I) (N : ℕ) : Prop :=
  ∀ l : List (ℕ × R), (∀ p ∈ l, p.2 ∈ I) → N ≤ (l.map Prod.fst).sum → (l.map fun p ↦ κ.dpow p.1 p.2).prod = 0
structure IsStep {R₁ R₀ : Type} [CommRing R₁] [CommRing R₀] (κ : DividedPowers I) (π : R →+* R₀) {J : Ideal R}
    (hJ : J ^ 2 = 0) (ρ : R →+* R₁) {I₁ : Ideal R₁} (κ₁ : DividedPowers I₁) (π₁ : R₁ →+* R₀) : Prop where
  nil : IsNilDP κ
  nil₁ : IsNilDP κ₁
  surj : Function.Surjective ρ
  surj₁ : Function.Surjective π₁
  comp : π₁.comp ρ = π
  ker : RingHom.ker π = I
  kerJ : RingHom.ker ρ = J
  ker₁ : RingHom.ker π₁ = I₁
  dp : IsDPMorphism κ κ₁ ρ
  dpJ : IsDPMorphism (divided₂ hJ) κ (RingHom.id R)
def SqLifting : Prop :=
  ∀ (R : Type) [CommRing R] (I : Ideal R) (h : I ^ 2 = 0) (R₀ : Type) [CommRing R₀] (π : R →+* R₀),
    Function.Surjective π → RingHom.ker π = I →
      GlobalTheory.Published.GrothendieckMessing.LiftObj (divided₂ h) π ∧ GlobalTheory.Published.GrothendieckMessing.LiftHom (divided₂ h) π
end GlobalTheory.SqLift


