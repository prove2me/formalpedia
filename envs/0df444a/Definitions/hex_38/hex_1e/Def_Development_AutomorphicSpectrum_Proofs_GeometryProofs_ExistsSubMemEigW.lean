-- Prove2me | Definitions.hex_38.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsSubMemEigW
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsSubMemEigW
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T10:03:08.75974+00:00
-- url     : https://prove2.me/theorems/381e9ba5-ac73-5783-aac3-f1dde9c0bc13
-- title:
--   Exists Sub Mem Eig W
-- statement:
--   Definitions and structural lemmas for Exists Sub Mem Eig W, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsSubMemEigW.lean

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GermSys
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Flat.DegZ
open Module
section Map
variable {R S : Type} [CommRing R] [CommRing S] {d : ℕ}
def vmap (f : R →+* S) (y : (Fin d → R) × (Fin d → R)) : (Fin d → S) × (Fin d → S) :=
  (fun i => f (y.1 i), fun i => f (y.2 i))
variable {O : Type} [CommRing O] [StarRing O]
end Map
end GlobalTheory.CompanionTheory.Ar.Flat.DegZ
namespace GlobalTheory.CompanionTheory.Ar.Flat.DegZ
section H
variable {E : Type} [Field E] [NumberField E] [StarRing (𝓞 E)]
def IsHBasis {R : Type} [CommRing R] {d r : ℕ} (B : Germ.FB R d (𝓞 E))
    (x : Fin r → (Fin d → R) × (Fin d → R)) : Prop :=
  LinearIndependent R (fun q : Fin r × Module.Free.ChooseBasisIndex ℤ (𝓞 E) =>
      rhoH B (RingOfIntegers.basis E q.2) (x q.1)) ∧
    Submodule.span R (Set.range fun q : Fin r × Module.Free.ChooseBasisIndex ℤ (𝓞 E) =>
      rhoH B (RingOfIntegers.basis E q.2) (x q.1)) = ⊤
def eigW {R : Type} [CommRing R] {d : ℕ} (B : Germ.FB R d (𝓞 E)) (τ : 𝓞 E →+* R) :
    Submodule R ((Fin d → R) × (Fin d → R)) :=
  ⨆ a : 𝓞 E, LinearMap.range (rhoH B a - τ a • LinearMap.id)
end H
section Gen
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {X : Scheme.{0}} [StarRing (𝓞 E)]
  {Ω : Type} [Field Ω] {t : SAB H X} {ξ : Spec (CommRingCat.of Ω) ⟶ X} {d : ℕ}
  {M : LieModel t.G ξ (Fin d → Ω)}
def toVec (Ω : Type) [Field Ω] (d : ℕ) :
    ((Fin d → Ω) × (Fin d → Ω)) →ₗ[Ω] (Fin d → Ω) × Module.Dual Ω (Fin d → Ω) :=
  LinearMap.prodMap LinearMap.id (dotProductBilin Ω Ω)
def toH (S : GermSys t ξ M) (p : Cpt ξ) (y : (Fin d → X.presheaf.stalk p.1) × (Fin d → X.presheaf.stalk p.1)) :
    (Fin d → Ω) × Module.Dual Ω (Fin d → Ω) :=
  toVec Ω d (transH (S.φ p) (S.ψ p) (S.lam p) (vmap (genMap ξ p) y))
end Gen
end GlobalTheory.CompanionTheory.Ar.Flat.DegZ


