-- Prove2me | Definitions.hex_b2.hex_7f.Def_Development_EtaleCohomology_EtaleSheaves_SysFMPfSys
-- name    : Development_EtaleCohomology_EtaleSheaves_SysFMPfSys
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T20:23:13.237492+00:00
-- url     : https://prove2.me/theorems/b27f5149-f478-5c9b-ba6d-caf13f477db8
-- title:
--   Sys FMPf Sys
-- statement:
--   Definitions and structural lemmas for Sys FMPf Sys, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SysFMPfSys.lean

import Definitions.hex_0e.hex_f1.Def_Development_EtaleCohomology_EtaleSheaves_SysFMPfAlg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.BuildCut LateralTheory.E.SysFMPf LateralTheory.E.SysFMPfAlg
namespace LateralTheory.E.SysFMPfSys
def IdemSec : Prop := ∀ {P : Scheme.{0}} [CompactSpace P] [QuasiSeparatedSpace P] (W : Type) [CommRing W]
  (w : Spec (CommRingCat.of W) ⟶ P), Function.Injective (phi w) ∧ ∀ e : W, IsIdempotentElem e → ∃ s, phi w s = e
end LateralTheory.E.SysFMPfSys


