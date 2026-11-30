-- Prove2me | Definitions.hex_8d.hex_19.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCocharLie
-- name    : Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCocharLie
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T08:13:51.570575+00:00
-- url     : https://prove2.me/theorems/8d19550e-44bd-5284-9ffa-bc31e5e286e4
-- title:
--   Is Cochar Lie
-- statement:
--   Definitions and structural lemmas for Is Cochar Lie, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/IsCocharLie.lean

import Mathlib
import Definitions.hex_1e.hex_d0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LieModel
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {S : Scheme.{0}} {X : Type} [AddCommGroup X]
def charVal {A : Type} [CommRing A] {a : Sp A ⟶ S} (t : Over.mk a ⟶ splitTorus S X) (χ : X) : A :=
  (Spec.preimage (t.left ≫ pullback.fst (splitTorusAff ZU X).hom (toZ S) : Sp A ⟶ Spec (torusRing ZU X))).hom
    (AddMonoidAlgebra.single χ 1)
def KillsOver {G : Over S} [GrpObj G] (u : splitTorus S X ⟶ G) (Y : AddSubgroup X) {B : Type} [CommRing B]
    (b : Sp B ⟶ S) : Prop :=
  ∀ (A : Type) [CommRing A] (g : B →+* A) (t : Over.mk (spMap g ≫ b) ⟶ splitTorus S X),
    (∀ y ∈ Y, charVal t y = 1) → t ≫ u = 1
def IsCocharLie {R : Type} [CommRing R] {x : Sp R ⟶ S} (M : LieModel (splitTorus S X) x (X →+ R)) : Prop :=
  ∀ (δ : X →+ R) (χ : X), charVal (M.pt δ) χ = TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr (δ χ)
def LieModel.Lifts {G : Over S} [GrpObj G] {R R' : Type} [CommRing R] [CommRing R'] {x : Sp R ⟶ S}
    {E : Type} [AddCommGroup E] [Module R E] (M : LieModel G x E) (c : R →+* R') {S' : Scheme.{0}} {G' : Over S'}
    (φ : G'.left ⟶ G.left) {x' : Sp R' ⟶ S'} (e : E) (v : epsAt x' ⟶ G') : Prop :=
  v.left ≫ φ = spMap (dualMap c) ≫ (M.pt e).left
end GlobalTheory.CompanionTheory.Ar


