-- Prove2me | Definitions.hex_57.hex_79.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrimeEqBotOrMaximalIdealOfIsFieldAway
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrimeEqBotOrMaximalIdealOfIsFieldAway
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T04:21:29.404888+00:00
-- url     : https://prove2.me/theorems/57793429-7a63-4d61-8287-8b7dac92dc16
-- title:
--   Prime Eq Bot Or Maximal Ideal Of Is Field Away
-- statement:
--   Definitions and structural lemmas for Prime Eq Bot Or Maximal Ideal Of Is Field Away, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PrimeEqBotOrMaximalIdealOfIsFieldAway.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory
open IsLocalRing
section
variable {B : Type*} [CommRing B] [IsDomain B]
variable [IsNoetherianRing B] [IsLocalRing B]
end
end GlobalTheory


