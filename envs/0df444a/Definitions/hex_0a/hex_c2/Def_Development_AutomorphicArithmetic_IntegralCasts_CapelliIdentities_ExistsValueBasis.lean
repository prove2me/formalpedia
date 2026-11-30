-- Prove2me | Definitions.hex_0a.hex_c2.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsValueBasis
-- name    : Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsValueBasis
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T11:34:47.612392+00:00
-- url     : https://prove2.me/theorems/0ac272e9-07d9-4981-8ca9-5ad9100a13ff
-- title:
--   Exists Value Basis
-- statement:
--   Definitions and structural lemmas for Exists Value Basis, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ExistsValueBasis.lean

import Mathlib
import Definitions.hex_ef.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCptGen
import Definitions.hex_1e.hex_d0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LieModel
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_43.hex_97.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_CoordsAt
import Definitions.hex_4b.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EtaleLocalizationAtPrimeTensorOfLowHeight
import Definitions.hex_37.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EigLat
import Definitions.hex_7f.hex_03.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_FormallySmoothSurjectiveDerivation
import Definitions.hex_9a.hex_b0.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_FormallySmoothSectionStalk
import Definitions.hex_b4.hex_62.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_OneLeftCongr
import Definitions.hex_33.hex_95.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SpanLinearIndependentBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace UpperTheory.Reformulated.B.Ga4
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar
structure Chart {X : Scheme.{0}} (G : Over X) [GrpObj G] (p : X) where
  B : CommRingCat.{0}
  al : X.presheaf.stalk p ⟶ B
  sg : B ⟶ X.presheaf.stalk p
  j : Spec B ⟶ G.left
  s : X ⟶ G.left
  n : ℕ
  d : B → Fin n → X.presheaf.stalk p
  one : ∀ {T : Scheme.{0}} (x : T ⟶ X), (1 : Over.mk x ⟶ G).left = x ≫ s
  mono : Mono j
  ovr : j ≫ G.hom = Spec.map al ≫ X.fromSpecStalk p
  sec : Spec.map sg ≫ j = X.fromSpecStalk p ≫ s
  fac : ∀ (R R' : CommRingCat.{0}) [IsLocalRing R] (π : R' ⟶ R) (φ : X.presheaf.stalk p ⟶ R)
    (v : Spec R' ⟶ G.left), Function.Surjective π.hom → (∀ x, π.hom x = 0 → x * x = 0) →
      Spec.map π ≫ v = Spec.map φ ≫ X.fromSpecStalk p ≫ s → ∃ g : B ⟶ R', v = Spec.map g ≫ j
  surj : Function.Surjective d
  ex : ∀ (R : Type) [CommRing R] (φ : X.presheaf.stalk p →+* R) (c : Fin n → R), ∃ g : B →+* DualNumber R,
    (∀ a, g (al.hom a) = TrivSqZeroExt.inl (φ a)) ∧ (∀ b, (g b).fst = φ (sg.hom b)) ∧
      ∀ b, (g b).snd = ∑ i, φ (d b i) * c i
  all : ∀ (R : Type) [CommRing R] (φ : X.presheaf.stalk p →+* R) (g : B →+* DualNumber R),
    (∀ a, g (al.hom a) = TrivSqZeroExt.inl (φ a)) → (∀ b, (g b).fst = φ (sg.hom b)) →
      ∃ c : Fin n → R, ∀ b, (g b).snd = ∑ i, φ (d b i) * c i
variable {X : Scheme.{0}} {G : Over X} [GrpObj G] {p : X} (C : Chart G p)
def Chart.Rep {R : Type} [CommRing R] (φ : X.presheaf.stalk p →+* R) (c : Fin C.n → R)
    (v : Spec (CommRingCat.of (DualNumber R)) ⟶ G.left) : Prop :=
  ∃ g : C.B →+* DualNumber R, (∀ b, (g b).fst = φ (C.sg.hom b)) ∧
    (∀ b, (g b).snd = ∑ i, φ (C.d b i) * c i) ∧ v = Spec.map (CommRingCat.ofHom g) ≫ C.j
variable {R : Type} [CommRing R]
end UpperTheory.Reformulated.B.Ga4


