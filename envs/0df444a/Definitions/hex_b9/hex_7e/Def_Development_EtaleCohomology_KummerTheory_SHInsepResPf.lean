-- Prove2me | Definitions.hex_b9.hex_7e.Def_Development_EtaleCohomology_KummerTheory_SHInsepResPf
-- name    : Development_EtaleCohomology_KummerTheory_SHInsepResPf
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T19:21:37.527566+00:00
-- url     : https://prove2.me/theorems/b97e8f63-aa54-5d16-b9d4-468d7af37194
-- title:
--   SHInsep Res Pf
-- statement:
--   Definitions and structural lemmas for SHInsep Res Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/SHInsepResPf.lean

import Definitions.hex_3c.hex_88.Def_Development_EtaleCohomology_KummerTheory_SHInsepPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open Polynomial
namespace LateralTheory.KummerTheory
section
variable (κ K A : Type) [Field κ] [Field K] [Algebra κ K] [IsPurelyInseparable κ K] [CommRing A]
  [Algebra κ A]
end
end LateralTheory.KummerTheory


