-- Prove2me | Definitions.hex_f3.hex_9d.Def_Development_EtaleCohomology_EtaleSheaves_LeafExcRingPf
-- name    : Development_EtaleCohomology_EtaleSheaves_LeafExcRingPf
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T20:25:38.129399+00:00
-- url     : https://prove2.me/theorems/f39dcecb-ba55-552b-8eb6-331f0b7ab3f1
-- title:
--   Leaf Exc Ring Pf
-- statement:
--   Definitions and structural lemmas for Leaf Exc Ring Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafExcRingPf.lean

import Definitions.hex_91.hex_4f.Def_Development_EtaleCohomology_EtaleSheaves_LeafChartRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC
namespace LateralTheory.E.LeafExcRingPf
open LateralTheory.E.t_E6Cut
example {X : Scheme.{0}} (p : ℕ) (T : Scheme.{0}) : Sx (sch.obj X) p T = (T ⟶ X) := rfl
example {X Y : Scheme.{0}} (f : X ⟶ Y) (p : ℕ) (T : Scheme.{0}) (u : Sx (sch.obj X) p T) :
  sxMap (sch.map f) u = (show T ⟶ X from u) ≫ f := rfl
example {X : Scheme.{0}} (p : ℕ) {V T : Scheme.{0}} (k : V ⟶ T) (u : Sx (sch.obj X) p T) :
  sxRes k u = k ≫ (show T ⟶ X from u) := rfl
instance monoSch {X Y : Scheme.{0}} (f : X ⟶ Y) [Mono f] : Mono (sch.map f) := by
  have h1 : ∀ n, Mono ((sch.map f).app n) := fun n => by
    have h2 : ∀ T, Mono (((sch.map f).app n).app T) := fun T => by
      rw [CategoryTheory.mono_iff_injective]
      intro u v h
      exact (cancel_mono f).1 h
    exact NatTrans.mono_of_mono_app _
  exact NatTrans.mono_of_mono_app _
def LeafCov1 : Prop := ∀ {B W : Type} [CommRing B] [CommRing W] (α : B →+* W) (I : Ideal B), α.Etale → QIso α I →
  ∀ (U : (Spec (CommRingCat.of B)).Opens), IsCompl' I U → ∀ (T : Scheme.{0}) (y : T ⟶ Spec (CommRingCat.of B)),
  EtLoc T fun V k => (∃ u : V ⟶ (U : Scheme.{0}), u ≫ U.ι = k ≫ y) ∨
    ∃ a : V ⟶ Spec (CommRingCat.of W), a ≫ Spec.map (CommRingCat.ofHom α) = k ≫ y
def LeafCov2 : Prop := ∀ {B W : Type} [CommRing B] [CommRing W] (α : B →+* W) (I : Ideal B), α.Etale → QIso α I →
  ∀ (U : (Spec (CommRingCat.of B)).Opens), IsCompl' I U → ∀ (T : Scheme.{0}) (a b : T ⟶ Spec (CommRingCat.of W)),
  a ≫ Spec.map (CommRingCat.ofHom α) = b ≫ Spec.map (CommRingCat.ofHom α) →
  EtLoc T fun V k => k ≫ a = k ≫ b ∨
    ∃ u : V ⟶ (U : Scheme.{0}), u ≫ U.ι = k ≫ a ≫ Spec.map (CommRingCat.ofHom α)
def LeafPb : Prop := ∀ (R : Type) [CommRing R] (F : Shv R) (c : ℤ) {X Y : Scheme.{0}} (g : Y ⟶ X) (U : X.Opens),
  Conn R F c (pullback.snd (sch.map U.ι) (sch.map g)) ↔ Conn R F c (sch.map (g ⁻¹ᵁ U).ι)
end LateralTheory.E.LeafExcRingPf


