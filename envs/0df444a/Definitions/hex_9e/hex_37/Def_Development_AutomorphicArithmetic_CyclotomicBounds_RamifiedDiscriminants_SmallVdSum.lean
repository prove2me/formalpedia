-- Prove2me | Definitions.hex_9e.hex_37.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_SmallVdSum
-- name    : Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_SmallVdSum
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T11:40:14.636142+00:00
-- url     : https://prove2.me/theorems/9e3776a8-8030-516c-9518-1c90a3f24296
-- title:
--   Small Vd Sum
-- statement:
--   Definitions and structural lemmas for Small Vd Sum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/RamifiedDiscriminants/SmallVdSum.lean

import Mathlib
import Definitions.hex_d4.hex_85.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_SlopeTestRemainingChoices
import Definitions.hex_5b.hex_b8.Def_Development_AutomorphicArithmetic_CMTraceForms_CmDatumDiscriminantDepthBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.HC


