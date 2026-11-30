-- Prove2me | Definitions.hex_25.hex_55.Def_Development_EtaleCohomology_EtaleSheaves_CechFiltPf
-- name    : Development_EtaleCohomology_EtaleSheaves_CechFiltPf
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T19:49:51.727133+00:00
-- url     : https://prove2.me/theorems/25555de0-c79d-558b-8b7f-b40c8d06fe56
-- title:
--   Cech Filt Pf
-- statement:
--   Definitions and structural lemmas for Cech Filt Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/CechFiltPf.lean

import Definitions.hex_c1.hex_a5.Def_Development_EtaleCohomology_EtaleSheaves_CechLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex CochainComplex.HomComplex
namespace LateralTheory.E.CechFiltPf
def Piece : Prop := ∀ (R : Type) [CommRing R] (F : Shv R) {E₀ E : Spc} (g : E₀ ⟶ E) (p : ℕ) (n : ℤ),
  Subsingleton (Hrel R (disc.map (g.app (op (SimplexCategory.mk p)))) F (n - p)) →
  Subsingleton (HK R (mappingCone ((HomologicalComplex.single (Shv R) (ComplexShape.up ℤ) (-(p : ℤ))).map
    (((chains R).map g).f (-(p : ℤ))))) F n)
def Filt : Prop := ∀ (R : Type) [CommRing R] (F : Shv R) {E₀ E : Spc} (g : E₀ ⟶ E) (n : ℤ),
  (∀ p : ℕ, Subsingleton (HK R (mappingCone ((HomologicalComplex.single (Shv R) (ComplexShape.up ℤ) (-(p : ℤ))).map
    (((chains R).map g).f (-(p : ℤ))))) F n)) →
  Subsingleton (Hrel R g F n)
universe u v
def FiltGen : Prop := ∀ {C : Type u} [Category.{v} C] [Abelian C] {K L I : CochainComplex C ℤ} (φ : K ⟶ L) (n : ℤ),
  (∀ j, 0 < j → IsZero (K.X j)) → (∀ j, 0 < j → IsZero (L.X j)) → (∀ j, j < 0 → IsZero (I.X j)) →
  (∀ k ≤ 0, Subsingleton (CohomologyClass (mappingCone ((HomologicalComplex.single C (ComplexShape.up ℤ) k).map (φ.f k))) I n)) →
  Subsingleton (CohomologyClass (mappingCone φ) I n)
def DiscLvl : Prop := ∀ (R : Type) [CommRing R] (F : Shv R) {P Q : PSh} (h : P ⟶ Q) (m : ℤ),
  Subsingleton (Hrel R (disc.map h) F m) →
  Subsingleton (HK R (mappingCone ((HomologicalComplex.single (Shv R) (ComplexShape.up ℤ) 0).map ((free R).map h))) F m)
def ShiftLvl : Prop := ∀ (R : Type) [CommRing R] (F : Shv R) {E₀ E : Spc} (g : E₀ ⟶ E) (p : ℕ) (n : ℤ),
  Subsingleton (HK R (mappingCone ((HomologicalComplex.single (Shv R) (ComplexShape.up ℤ) 0).map
    ((free R).map (g.app (op (SimplexCategory.mk p)))))) F (n - p)) →
  Subsingleton (HK R (mappingCone ((HomologicalComplex.single (Shv R) (ComplexShape.up ℤ) (-(p : ℤ))).map
    (((chains R).map g).f (-(p : ℤ))))) F n)
end LateralTheory.E.CechFiltPf


