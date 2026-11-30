-- Prove2me | Definitions.hex_d8.hex_0b.Def_Development_AutomorphicArithmetic_ConductorsKronecker_RecSurj
-- name    : Development_AutomorphicArithmetic_ConductorsKronecker_RecSurj
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-25T01:51:09.321923+00:00
-- url     : https://prove2.me/theorems/d80bbf78-4788-4ed2-aeb5-ecab54fe59e0
-- title:
--   Rec Surj
-- statement:
--   Definitions and structural lemmas for Rec Surj, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ConductorsKronecker/RecSurj.lean

import Definitions.hex_47.hex_20.Def_Development_AutomorphicArithmetic_PrimitiveCosets_RecH
import Definitions.hex_c7.hex_f0.Def_Development_AutomorphicArithmetic_PrimitiveCosets_ToEBij
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.Comparison₂ Formalism Formalism.HC Formalism.D5 Formalism.LFunctionChainParameters.characterSumData Formalism.LFunctionChainParameters.LHost NumberField Ideal


