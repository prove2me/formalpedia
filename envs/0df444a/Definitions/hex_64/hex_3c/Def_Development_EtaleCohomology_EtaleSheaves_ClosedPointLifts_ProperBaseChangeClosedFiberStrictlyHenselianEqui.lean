-- Prove2me | Definitions.hex_64.hex_3c.Def_Development_EtaleCohomology_EtaleSheaves_ClosedPointLifts_ProperBaseChangeClosedFiberStrictlyHenselianEqui
-- name    : Development_EtaleCohomology_EtaleSheaves_ClosedPointLifts_ProperBaseChangeClosedFiberStrictlyHenselianEqui
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T19:51:12.162449+00:00
-- url     : https://prove2.me/theorems/643c45b2-77c1-5d6a-a020-2b51b1c6d240
-- title:
--   Proper Base Change Closed Fiber Strictly Henselian Equi
-- statement:
--   Definitions and structural lemmas for Proper Base Change Closed Fiber Strictly Henselian Equi, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ClosedPointLifts/ProperBaseChangeClosedFiberStrictlyHenselianEqui.lean

import Definitions.hex_2f.hex_64.Def_Development_EtaleCohomology_EtaleSheaves_SecondDegreeKilling
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
namespace LateralTheory.E.LeafPtWPf
open LateralTheory.E.E4 LateralTheory.E.LeafGhostCut LateralTheory.E.SecondDegreeKilling
def LeafHrelZero : Prop := ∀ (R : Type) [CommRing R] (F : Shv R) {U E : Spc} (f : U ⟶ E), Eqv R f F →
  ∀ n, Subsingleton (Hrel R f F n)
def LeafClosedLift : Prop := ∀ (A : Type) [CommRing A] [IsLocalRing A] {B W : Scheme.{0}} (ι : W ⟶ B) [IsClosedImmersion ι]
  (s : Sp A ⟶ B), (∃ x, s.base x ∈ Set.range ι.base) →
  ∃ w : Spec (CommRingCat.of (IsLocalRing.ResidueField A)) ⟶ W, w ≫ ι = Spec.map (CommRingCat.ofHom (IsLocalRing.residue A)) ≫ s
def ProperBaseChangeClosedFiberStrictlyHenselianEquivalence : Prop := Hyps → ∀ (q : ℕ) [NeZero q] (k : Type) [Field k], IsUnit (q : k) → ∀ (i : ℤ)
  {B W Y : Scheme.{0}} (_ : B ⟶ Sp k) (ι : W ⟶ B) [IsClosedImmersion ι] (p : Y ⟶ B), IsProper p →
  ∀ (A : Type) [CommRing A] [IsLocalRing A] (s : Sp A ⟶ B), SH A →
  ∀ w : Spec (CommRingCat.of (IsLocalRing.ResidueField A)) ⟶ W,
    w ≫ ι = Spec.map (CommRingCat.ofHom (IsLocalRing.residue A)) ≫ s →
  Eqv (ZMod q) (sch.map (prS p ι s)) (tw q i)
end LateralTheory.E.LeafPtWPf


