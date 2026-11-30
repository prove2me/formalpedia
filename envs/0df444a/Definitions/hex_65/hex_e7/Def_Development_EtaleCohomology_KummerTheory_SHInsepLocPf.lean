-- Prove2me | Definitions.hex_65.hex_e7.Def_Development_EtaleCohomology_KummerTheory_SHInsepLocPf
-- name    : Development_EtaleCohomology_KummerTheory_SHInsepLocPf
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T19:21:49.451163+00:00
-- url     : https://prove2.me/theorems/65e7a69c-ca59-578f-8644-df6729af6081
-- title:
--   SHInsep Loc Pf
-- statement:
--   Definitions and structural lemmas for SHInsep Loc Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/SHInsepLocPf.lean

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
namespace LateralTheory.KummerTheory
section
variable {κ K : Type} [Field κ] [Field K] [Algebra κ K]
variable [IsPurelyInseparable κ K] {A : Type} [CommRing A] [Algebra κ A]
end
end LateralTheory.KummerTheory


