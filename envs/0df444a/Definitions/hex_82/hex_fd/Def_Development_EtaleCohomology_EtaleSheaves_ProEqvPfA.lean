-- Prove2me | Definitions.hex_82.hex_fd.Def_Development_EtaleCohomology_EtaleSheaves_ProEqvPfA
-- name    : Development_EtaleCohomology_EtaleSheaves_ProEqvPfA
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T19:54:40.715124+00:00
-- url     : https://prove2.me/theorems/82fd6ac8-d44a-53fe-9b4e-28c29e2b4b72
-- title:
--   Pro Eqv Pf A
-- statement:
--   Definitions and structural lemmas for Pro Eqv Pf A, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ProEqvPfA.lean

import Definitions.hex_18.hex_5f.Def_Development_EtaleCohomology_EtaleSheaves_ProEqvPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.CoverCut LateralTheory.E.ProEqvPf
namespace LateralTheory.E.ProEqvPf
def StageB : Prop := Cont → Hyp → ∀ (q : ℕ) (i : ℤ) (A : Type) [CommRing A] [IsLocalRing A], IsUnit (q : A) →
  ∀ {Y : Scheme.{0}} [CompactSpace Y] [QuasiSeparatedSpace Y] (g : Y ⟶ Spec (CommRingCat.of A)) (y : Y) {J : Type}
  [SmallCategory J] [IsCofiltered J] (D : J ⥤ Scheme.{0}) (c : Cone D) (ι : ∀ j, D.obj j ⟶ Y),
  ClopenSys y D c ι → (∀ j, PB q i ((c.π.app j ≫ ι j) ≫ g)) → ∀ n : ℤ,
  ∀ z : Ht q (sch.obj (pullback g (cpt A))) n i, ∃ j, Hit q i n g z (ι j)
end LateralTheory.E.ProEqvPf


