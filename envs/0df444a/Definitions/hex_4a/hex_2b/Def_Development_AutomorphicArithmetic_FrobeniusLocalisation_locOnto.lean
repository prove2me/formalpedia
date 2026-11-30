-- Prove2me | Definitions.hex_4a.hex_2b.Def_Development_AutomorphicArithmetic_FrobeniusLocalisation_locOnto
-- name    : Development_AutomorphicArithmetic_FrobeniusLocalisation_locOnto
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T10:49:32.937167+00:00
-- url     : https://prove2.me/theorems/4a2b8432-52de-442f-8d12-49e4b039b417
-- title:
--   loc Onto
-- statement:
--   Definitions and structural lemmas for loc Onto, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/FrobeniusLocalisation/locOnto.lean

import Definitions.hex_bd.hex_4b.Def_Development_AutomorphicArithmetic_FrobeniusLocalisation_DiffDefs
import Definitions.hex_36.hex_50.Def_Development_AutomorphicArithmetic_FrobeniusLocalisation_LocStab
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.HF
open NumberField Ideal Formalism.HC Formalism.FrobeniusOrbits
open scoped Pointwise


