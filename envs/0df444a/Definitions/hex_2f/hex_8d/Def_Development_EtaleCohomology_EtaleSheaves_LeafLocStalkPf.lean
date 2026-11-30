-- Prove2me | Definitions.hex_2f.hex_8d.Def_Development_EtaleCohomology_EtaleSheaves_LeafLocStalkPf
-- name    : Development_EtaleCohomology_EtaleSheaves_LeafLocStalkPf
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T19:38:08.9079+00:00
-- url     : https://prove2.me/theorems/2f8d49de-8d75-5af2-9562-5a9b9cf7bc5c
-- title:
--   Leaf Loc Stalk Pf
-- statement:
--   Definitions and structural lemmas for Leaf Loc Stalk Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafLocStalkPf.lean

import Definitions.hex_33.hex_b6.Def_Development_EtaleCohomology_EtaleSheaves_LeafDescCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4
namespace LateralTheory.E.LeafLocStalkPf
def RelZS (R : Type) [CommRing R] (F : Shv R) (n : ℤ) {U E : Spc} (u : U ⟶ E) : Prop :=
  (∀ m : ℤ, m + 1 = n → Function.Surjective (pull R u F m)) ∧ Function.Injective (pull R u F n)
def StalkH (q : ℕ) [NeZero q] {Y X : Scheme.{0}} (f : Y ⟶ X) (i : ℤ) : Prop :=
  ∀ (A : Type) [CommRing A] (s : Sp A ⟶ X), SH A → IsUnit (q : A) →
    Eqv _ (pullback.snd (cechAug f) (sch.map s)) (tw q i)
def QAll (q : ℕ) [NeZero q] (n : ℤ) : Prop :=
  ∀ {Y X : Scheme.{0}} (f : Y ⟶ X) [IsProper f], IsUnit (q : Γ(X, ⊤)) → ∀ i : ℤ, StalkH q f i →
    RelZS (ZMod q) (tw q i) n (cechAug f)
def LocSurj : Prop := Hyps → ∀ (q : ℕ) [NeZero q] (n : ℤ), (∀ m < n, QAll q m) →
  ∀ {Y X : Scheme.{0}} (f : Y ⟶ X) [IsProper f], IsUnit (q : Γ(X, ⊤)) → ∀ i : ℤ, StalkH q f i →
    ∀ m : ℤ, m + 1 = n → Function.Surjective (pull (ZMod q) (cechAug f) (tw q i) m)
def LocInj : Prop := Hyps → ∀ (q : ℕ) [NeZero q] (n : ℤ), (∀ m < n, QAll q m) →
  ∀ {Y X : Scheme.{0}} (f : Y ⟶ X) [IsProper f], IsUnit (q : Γ(X, ⊤)) → ∀ i : ℤ, StalkH q f i →
    Function.Injective (pull (ZMod q) (cechAug f) (tw q i) n)
def LeafLocStalk : Prop := Hyps → ∀ (q : ℕ) [NeZero q] {Y X : Scheme.{0}} (f : Y ⟶ X) [IsProper f], IsUnit (q : Γ(X, ⊤)) →
  ∀ i : ℤ, (∀ (A : Type) [CommRing A] (s : Sp A ⟶ X), SH A → IsUnit (q : A) →
    Eqv _ (pullback.snd (cechAug f) (sch.map s)) (tw q i)) → Eqv _ (cechAug f) (tw q i)
end LateralTheory.E.LeafLocStalkPf


