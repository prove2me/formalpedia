-- Prove2me | Definitions.hex_a9.hex_fa.Def_GroundTheory_FunctionField_Approximation
-- name    : GroundTheory_FunctionField_Approximation
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T09:17:02.226804+00:00
-- url     : https://prove2.me/theorems/a9fab669-df9c-4f6a-bb1f-0680feedcf30
-- title:
--   Approximation
-- statement:
--   Definitions and structural lemmas for Approximation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/FunctionField/Approximation.lean

import Mathlib
import Definitions.hex_ae.hex_b7.Def_GroundTheory_FunctionField_PlaceDefs
import Definitions.hex_b7.hex_17.Def_GroundTheory_FunctionField_PlaceBasic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.FunctionField
namespace Place
variable {k K : Type*} [Field k] [Field K] [Algebra k K] [IsFunctionField k K]
end Place
end GroundTheory.FunctionField


