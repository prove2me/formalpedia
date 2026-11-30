-- Prove2me | Definitions.hex_24.hex_4f.Def_Development_EtaleCohomology_EtaleSheaves_LeafAffCoverVanishPf
-- name    : Development_EtaleCohomology_EtaleSheaves_LeafAffCoverVanishPf
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T19:42:36.352175+00:00
-- url     : https://prove2.me/theorems/244f40ce-cd9c-5ab0-b666-1ddae3a3a5f7
-- title:
--   Leaf Aff Cover Vanish Pf
-- statement:
--   Definitions and structural lemmas for Leaf Aff Cover Vanish Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafAffCoverVanishPf.lean

import Definitions.hex_fa.hex_11.Def_Development_EtaleCohomology_EtaleSheaves_LeafPointTransferCut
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
def LeafArtinAffine : Prop := Base → ∀ (q : ℕ) [NeZero q] (k : Type) [Field k] [IsAlgClosed k], IsUnit (q : k) →
  ∀ {X : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of k)) [IsProper p] (d : ℕ), DimLE p d →
  ∀ V : X.Opens, IsAffineOpen V → ∀ (n i : ℤ), (d : ℤ) < n → Subsingleton (H (ZMod q) (sch.obj V) (tw q i) n)
def LeafMVVanish : Prop := Base → ∀ (R : Type) [CommRing R] {X : Scheme.{0}} (A B : X.Opens) (F : Shv R) (c : ℤ),
  (∀ n : ℤ, c < n → Subsingleton (H R (sch.obj A) F n)) → (∀ n : ℤ, c < n → Subsingleton (H R (sch.obj B) F n)) →
  (∀ n : ℤ, c - 1 < n → Subsingleton (H R (sch.obj ((A ⊓ B : X.Opens) : Scheme.{0})) F n)) →
  ∀ n : ℤ, c < n → Subsingleton (H R (sch.obj ((A ⊔ B : X.Opens) : Scheme.{0})) F n)
def LeafEmptyVanish : Prop := ∀ (R : Type) [CommRing R] {X : Scheme.{0}} (F : Shv R) (n : ℤ),
  Subsingleton (H R (sch.obj (⊥ : X.Opens)) F n)
end LateralTheory.E.E8
end


