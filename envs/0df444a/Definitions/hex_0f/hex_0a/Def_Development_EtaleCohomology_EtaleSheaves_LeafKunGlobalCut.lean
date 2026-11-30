-- Prove2me | Definitions.hex_0f.hex_0a.Def_Development_EtaleCohomology_EtaleSheaves_LeafKunGlobalCut
-- name    : Development_EtaleCohomology_EtaleSheaves_LeafKunGlobalCut
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T19:38:11.671209+00:00
-- url     : https://prove2.me/theorems/0f0a7305-785b-5da9-8c7b-45252d4fd142
-- title:
--   Leaf Kun Global Cut
-- statement:
--   Definitions and structural lemmas for Leaf Kun Global Cut, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafKunGlobalCut.lean

import Definitions.hex_bb.hex_4e.Def_Development_EtaleCohomology_EtaleSheaves_LeafKunnethCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.LeafKunnethCut
namespace LateralTheory.E.LeafKunGlobalCut
def LeafKunFT : Prop := LateralTheory.E.E8.Base → ∀ (q : ℕ) [NeZero q] (k : Type) [Field k] [IsAlgClosed k], IsUnit (q : k) →
  ∀ {Y : Scheme.{0}} (r : Y ⟶ Spec (CommRingCat.of k)) [IsProper r] [Smooth r] (S : Type) [Fintype S] (deg : S → ℤ) (j : ℤ)
    (b : ∀ s, Ht q (sch.obj Y) (deg s) j), KBasis q S deg j b →
  (∀ (A : Type) [CommRing A], SH A → ∀ s : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of k), KunAt q s r S deg j b) →
  ∀ (B : Type) [CommRing B] (s : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType s],
    KunAt q s r S deg j b
def LeafKunAffine : Prop := LateralTheory.E.E8.Base → ∀ (q : ℕ) [NeZero q] (k : Type) [Field k] [IsAlgClosed k], IsUnit (q : k) →
  ∀ {Y : Scheme.{0}} (r : Y ⟶ Spec (CommRingCat.of k)) [IsProper r] [Smooth r] (S : Type) [Fintype S] (deg : S → ℤ) (j : ℤ)
    (b : ∀ s, Ht q (sch.obj Y) (deg s) j),
  (∀ (B : Type) [CommRing B] (s : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType s],
    KunAt q s r S deg j b) →
  ∀ (B : Type) [CommRing B] (s : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of k)), KunAt q s r S deg j b
def LeafKunQcqs : Prop := LateralTheory.E.E8.Base → ∀ (q : ℕ) [NeZero q] (k : Type) [Field k] [IsAlgClosed k], IsUnit (q : k) →
  ∀ {Y : Scheme.{0}} (r : Y ⟶ Spec (CommRingCat.of k)) [IsProper r] [Smooth r] (S : Type) [Fintype S] (deg : S → ℤ) (j : ℤ)
    (b : ∀ s, Ht q (sch.obj Y) (deg s) j),
  (∀ (B : Type) [CommRing B] (s : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of k)), KunAt q s r S deg j b) →
  ∀ {X : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of k)) [QuasiCompact p] [QuasiSeparated p], KunAt q p r S deg j b
end LateralTheory.E.LeafKunGlobalCut


