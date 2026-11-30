-- Prove2me | Definitions.hex_ca.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsNoetherianRingDualNumber_cfe0f04a08bf1696
-- name    : P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsNoetherianRingDualNumber_cfe0f04a08bf1696
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T01:55:32.120131+00:00
-- url     : https://prove2.me/theorems/ca4c62c8-3929-5442-b776-4d9821124029
-- title:
--   Is Noetherian Ring Dual Number
-- statement:
--   Definitions and structural lemmas for Is Noetherian Ring Dual Number, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/IsNoetherianRingDualNumber.lean

import Mathlib
import Definitions.hex_76.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrimitiveCrystalHodgeLiftClasses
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
namespace GlobalTheory.Published
open GlobalTheory.SqLift
def AbelianSchemeLifts.At {R R₀ : Type} [CommRing R] [CommRing R₀] {I : Ideal R} (hI : I ^ 2 = 0) (π : R →+* R₀) :
    Prop :=
  ∀ (g : ℕ) (A₀ : Over (Sp R₀)) [GrpObj A₀] (A' : Over (Sp R)) [GrpObj A'] (i' : A₀.left ⟶ A'.left)
    (h' : IsGrpPullback A₀ A' (spMap π) i'), IsAbelianScheme A' → SmoothOfRelativeDimension g A'.hom →
    ((∀ (X : Over (Sp R)) (i : A₀.left ⟶ X.left) (h : IsPullback i A₀.hom X.hom (spMap π)), Smooth X.hom →
        ∃ F : Submodule R (HdR A'), GrothendieckMessing.IsAdmissible h' F ∧
          schemeFil (divided₂ hI) A₀ X i h.w = F.comap (crysToDR (divided₂ hI) h')) ∧
      ∀ F : Submodule R (HdR A'), GrothendieckMessing.IsAdmissible h' F →
        ∃ (X : Over (Sp R)) (i : A₀.left ⟶ X.left) (h : IsPullback i A₀.hom X.hom (spMap π)), Smooth X.hom ∧
          schemeFil (divided₂ hI) A₀ X i h.w = F.comap (crysToDR (divided₂ hI) h')) ∧
    ∀ (X Y : Over (Sp R)) (i : A₀.left ⟶ X.left) (j : A₀.left ⟶ Y.left) (h : IsPullback i A₀.hom X.hom (spMap π))
      (k : IsPullback j A₀.hom Y.hom (spMap π)), Smooth X.hom → Smooth Y.hom →
      schemeFil (divided₂ hI) A₀ X i h.w = schemeFil (divided₂ hI) A₀ Y j k.w → ∃ e : X ≅ Y, i ≫ e.hom.left = j
def AbelianSchemeLifts : Prop :=
  ∀ (R : Type) [CommRing R] [IsNoetherianRing R] (I : Ideal R) (hI : I ^ 2 = 0) (R₀ : Type) [CommRing R₀]
    (π : R →+* R₀), Function.Surjective π → RingHom.ker π = I → AbelianSchemeLifts.At hI π
namespace AbelianSchemeLifts.At
variable {R R₀ : Type} [CommRing R] [CommRing R₀] {I : Ideal R} {hI : I ^ 2 = 0} {π : R →+* R₀} {g : ℕ}
  {A₀ : Over (Sp R₀)} [GrpObj A₀] {A' : Over (Sp R)} [GrpObj A'] {i' : A₀.left ⟶ A'.left}
end AbelianSchemeLifts.At
instance isNoetherianRing_dualNumber (R : Type) [CommRing R] [IsNoetherianRing R] :
    IsNoetherianRing (DualNumber R) :=
  haveI : Module.Finite R (DualNumber R) := inferInstanceAs (Module.Finite R (R × R))
  IsNoetherianRing.of_finite R _
end GlobalTheory.Published


