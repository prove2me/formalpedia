-- Prove2me | Definitions.hex_6d.hex_03.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_LogQdLeRd
-- name    : Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_LogQdLeRd
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-25T03:10:29.678568+00:00
-- url     : https://prove2.me/theorems/6d03b0e2-850a-49bf-8c01-b5b23e57cd7a
-- title:
--   Log Qd Le Rd
-- statement:
--   Definitions and structural lemmas for Log Qd Le Rd, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/RamifiedDiscriminants/LogQdLeRd.lean

import Mathlib
import Definitions.hex_d4.hex_85.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_SlopeTestRemainingChoices
import Definitions.hex_03.hex_ee.Def_Development_AutomorphicArithmetic_FrobeniusLocalisation_RadBounds2
import Definitions.hex_d0.hex_51.Def_Development_AutomorphicArithmetic_FrobeniusLocalisation_RamEq
import Definitions.hex_4b.hex_39.Def_Development_AutomorphicArithmetic_FrobeniusLocalisation_LogRdSum
import Definitions.hex_5c.hex_65.Def_Development_AutomorphicArithmetic_FrobeniusLocalisation_VdTwo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.HF
open NumberField Formalism.HC


