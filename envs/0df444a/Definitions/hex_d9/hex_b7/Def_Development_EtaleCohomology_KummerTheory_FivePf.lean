-- Prove2me | Definitions.hex_d9.hex_b7.Def_Development_EtaleCohomology_KummerTheory_FivePf
-- name    : Development_EtaleCohomology_KummerTheory_FivePf
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T19:21:48.247487+00:00
-- url     : https://prove2.me/theorems/d9b7f9fe-97ee-5a2d-8961-f905dee47790
-- title:
--   Five Pf
-- statement:
--   Definitions and structural lemmas for Five Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/FivePf.lean

import Definitions.hex_05.hex_4e.Def_Development_EtaleCohomology_KummerTheory_ContCut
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
namespace LateralTheory.KummerTheory.FivePf
open LateralTheory.KummerTheory.ContCut
variable {K : Type 1} [Category.{0} K]
variable {J : Type} [SmallCategory J] {D : J ⥤ K}
end LateralTheory.KummerTheory.FivePf


