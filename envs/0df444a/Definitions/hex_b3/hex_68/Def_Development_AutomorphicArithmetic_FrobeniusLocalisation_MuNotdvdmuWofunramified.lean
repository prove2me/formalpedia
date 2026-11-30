-- Prove2me | Definitions.hex_b3.hex_68.Def_Development_AutomorphicArithmetic_FrobeniusLocalisation_MuNotdvdmuWofunramified
-- name    : Development_AutomorphicArithmetic_FrobeniusLocalisation_MuNotdvdmuWofunramified
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-25T10:26:38.057453+00:00
-- url     : https://prove2.me/theorems/b368e581-3197-4e9f-bdad-bea3799906ff
-- title:
--   Mu Notdvdmu Wofunramified
-- statement:
--   Definitions and structural lemmas for Mu Notdvdmu Wofunramified, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/FrobeniusLocalisation/MuNotdvdmuWofunramified.lean

import Definitions.hex_4c.hex_97.Def_Development_AutomorphicArithmetic_FrobeniusLocalisation_MuDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.HF
open NumberField IntermediateField Ideal Formalism.HC Formalism.FrobeniusOrbits
open scoped Pointwise


