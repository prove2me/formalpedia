-- Prove2me | Definitions.hex_f3.hex_d4.Def_Development_EtaleCohomology_KummerTheory_SecSHPf
-- name    : Development_EtaleCohomology_KummerTheory_SecSHPf
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T19:30:23.306346+00:00
-- url     : https://prove2.me/theorems/f3d42350-b853-5133-ad0a-98a61e9653b6
-- title:
--   Sec SHPf
-- statement:
--   Definitions and structural lemmas for Sec SHPf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/SecSHPf.lean

import Definitions.hex_b5.hex_78.Def_Development_EtaleCohomology_KummerTheory_TwSecPf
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
namespace LateralTheory.KummerTheory.SecSHPf
def ShSect : Prop := ∀ (A : Type) [CommRing A], SH A → ∀ (Y : Scheme.{0}) (f : Y ⟶ Spec (CommRingCat.of A)),
  Etale f → Surjective f → ∃ s : Spec (CommRingCat.of A) ⟶ Y, s ≫ f = 𝟙 _
end LateralTheory.KummerTheory.SecSHPf
namespace LateralTheory.KummerTheory
end LateralTheory.KummerTheory


