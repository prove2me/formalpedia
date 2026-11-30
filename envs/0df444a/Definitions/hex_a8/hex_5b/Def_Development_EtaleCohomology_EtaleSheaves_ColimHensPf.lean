-- Prove2me | Definitions.hex_a8.hex_5b.Def_Development_EtaleCohomology_EtaleSheaves_ColimHensPf
-- name    : Development_EtaleCohomology_EtaleSheaves_ColimHensPf
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T19:52:54.313009+00:00
-- url     : https://prove2.me/theorems/a85b06f3-8500-5472-9f75-75f82f0942df
-- title:
--   Colim Hens Pf
-- statement:
--   Definitions and structural lemmas for Colim Hens Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ColimHensPf.lean

import Definitions.hex_dc.hex_54.Def_Development_EtaleCohomology_EtaleSheaves_HensCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits
namespace LateralTheory.E.ColimHensPf
variable {B : Type} [CommRing B] {J : Type} [SmallCategory J] [IsFiltered J] {D : J ⥤ CommRingCat.{0}}
  (β : (Functor.const J).obj (CommRingCat.of B) ⟶ D) {c : Cocone D}
def phi (c : Cocone D) : B →+* c.pt :=
  (c.ι.app (IsFiltered.nonempty (C := J)).some).hom.comp (β.app (IsFiltered.nonempty (C := J)).some).hom
variable (hc : IsColimit c)
include hc
end LateralTheory.E.ColimHensPf
namespace LateralTheory.E.ColimHensPf
open LateralTheory.E.ColimHensPf
end LateralTheory.E.ColimHensPf


