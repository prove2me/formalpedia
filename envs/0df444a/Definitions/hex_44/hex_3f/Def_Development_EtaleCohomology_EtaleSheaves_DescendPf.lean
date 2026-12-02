-- Prove2me | Definitions.hex_44.hex_3f.Def_Development_EtaleCohomology_EtaleSheaves_DescendPf
-- name    : Development_EtaleCohomology_EtaleSheaves_DescendPf
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-02T16:15:08.267187+00:00
-- url     : https://prove2.me/theorems/443f81ab-57a8-5543-8e49-777e665adb36
-- title:
--   Descend Pf
-- statement:
--   Definitions and structural lemmas for Descend Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/DescendPf.lean

import Definitions.hex_22.hex_5e.Def_Development_EtaleCohomology_EtaleSheaves_StrictHenselColimits_ColimOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits LateralTheory.E.t_E3Cut
namespace LateralTheory.E.DescendPf
def Spread : Prop := ∀ (A O : CommRingCat.{0}) (f : A ⟶ O), IE f →
  ∀ (C : Type) [CommRing C] [Algebra O C] [Algebra.Etale O C],
  ∃ (B : CommRingCat.{0}) (g : A ⟶ B) (d : B ⟶ O) (C' : CommRingCat.{0}) (e : B ⟶ C') (c : C' →+* C),
    Et g ∧ Et e ∧ g ≫ d = f ∧
    IsPushout e d (CommRingCat.ofHom c) (CommRingCat.ofHom (algebraMap O C))
end LateralTheory.E.DescendPf


