-- Prove2me | Definitions.hex_fa.hex_11.Def_Development_EtaleCohomology_EtaleSheaves_LeafPointTransferCut
-- name    : Development_EtaleCohomology_EtaleSheaves_LeafPointTransferCut
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T19:38:16.461904+00:00
-- url     : https://prove2.me/theorems/fa117376-9d0f-5c93-a077-9a0977f58846
-- title:
--   Leaf Point Transfer Cut
-- statement:
--   Definitions and structural lemmas for Leaf Point Transfer Cut, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafPointTransferCut.lean

import Definitions.hex_3e.hex_aa.Def_Development_EtaleCohomology_EtaleSheaves_LeafPointCut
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
namespace LateralTheory.E.E8
def relF (R : Type) [CommRing R] {U E : Spc} (f : U ⟶ E) (F : Shv R) (n : ℤ) : Hrel R f F n →+ H R E F n :=
  HK.pull R (mappingCone.inr ((chains R).map f)) F n
def LeafRelExact : Prop := ∀ (R : Type) [CommRing R] {U E : Spc} (f : U ⟶ E) (F : Shv R) (n : ℤ) (c : H R E F n),
  pull R f F n c = 0 ↔ ∃ e : Hrel R f F n, relF R f F n e = c
def LeafRelTransfer : Prop := Base → ∀ (q : ℕ) [NeZero q] (k : Type) [Field k] [IsAlgClosed k], IsUnit (q : k) →
  ∀ {X : Scheme.{0}} [IsIntegral X] (p : X ⟶ Spec (CommRingCat.of k)) [IsProper p] (d : ℕ) [SmoothOfRelativeDimension d p]
    {P : Scheme.{0}} [IsIntegral P] (r : P ⟶ Spec (CommRingCat.of k)) [IsProper r] [SmoothOfRelativeDimension d r],
  RatModel r d →
  ∃ (x : Spec (CommRingCat.of k) ⟶ X) (_ : x ≫ p = 𝟙 _) (U : X.Opens) (_ : (U : Set X) = (Set.range x)ᶜ)
    (y : Spec (CommRingCat.of k) ⟶ P) (_ : y ≫ r = 𝟙 _) (W : P.Opens) (_ : (W : Set P) = (Set.range y)ᶜ)
    (T : Ht q (sch.obj X) (2 * d) d →+ Ht q (sch.obj P) (2 * d) d)
    (Tr : Hrel (ZMod q) (sch.map U.ι) (tw q d) (2 * d) →+ Hrel (ZMod q) (sch.map W.ι) (tw q d) (2 * d)),
    Function.Surjective Tr ∧
      ∀ e, T (relF (ZMod q) (sch.map U.ι) (tw q d) (2 * d) e) = relF (ZMod q) (sch.map W.ι) (tw q d) (2 * d) (Tr e)
def LeafRelPoint : Prop := Base → ∀ (q : ℕ) [NeZero q] (k : Type) [Field k] [IsAlgClosed k], IsUnit (q : k) →
  ∀ {Y : Scheme.{0}} (r : Y ⟶ Spec (CommRingCat.of k)) (d : ℕ) [SmoothOfRelativeDimension d r]
    (y : Spec (CommRingCat.of k) ⟶ Y), y ≫ r = 𝟙 _ → ∀ W : Y.Opens, (W : Set Y) = (Set.range y)ᶜ →
    ∃ g : Hrel (ZMod q) (sch.map W.ι) (tw q d) (2 * d), addOrderOf g = q ∧ ∀ e, ∃ m : ℤ, e = m • g
def LeafRelTransferOrd : Prop := Base → ∀ (q : ℕ) [NeZero q] (k : Type) [Field k] [IsAlgClosed k], IsUnit (q : k) →
  ∀ {X : Scheme.{0}} [IsIntegral X] (p : X ⟶ Spec (CommRingCat.of k)) [IsProper p] (d : ℕ) [SmoothOfRelativeDimension d p]
    {P : Scheme.{0}} [IsIntegral P] (r : P ⟶ Spec (CommRingCat.of k)) [IsProper r] [SmoothOfRelativeDimension d r],
  RatModel r d →
  ∃ (x : Spec (CommRingCat.of k) ⟶ X) (_ : x ≫ p = 𝟙 _) (U : X.Opens) (_ : (U : Set X) = (Set.range x)ᶜ)
    (y : Spec (CommRingCat.of k) ⟶ P) (_ : y ≫ r = 𝟙 _) (W : P.Opens) (_ : (W : Set P) = (Set.range y)ᶜ)
    (T : Ht q (sch.obj X) (2 * d) d →+ Ht q (sch.obj P) (2 * d) d)
    (Tr : Hrel (ZMod q) (sch.map U.ι) (tw q d) (2 * d) →+ Hrel (ZMod q) (sch.map W.ι) (tw q d) (2 * d)),
    (∃ e, addOrderOf (Tr e) = q) ∧
      ∀ e, T (relF (ZMod q) (sch.map U.ι) (tw q d) (2 * d) e) = relF (ZMod q) (sch.map W.ι) (tw q d) (2 * d) (Tr e)
end LateralTheory.E.E8
end


