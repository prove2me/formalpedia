-- Prove2me | Definitions.hex_0a.hex_a5.Def_GroundTheory_FunctionField_ValuationAevalSubCoeffZeroLe
-- name    : GroundTheory_FunctionField_ValuationAevalSubCoeffZeroLe
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T09:26:59.700723+00:00
-- url     : https://prove2.me/theorems/0aa5cff8-0b17-5d74-97ef-2b0166e2e11a
-- title:
--   Valuation Aeval Sub Coeff Zero Le
-- statement:
--   Definitions and structural lemmas for Valuation Aeval Sub Coeff Zero Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/FunctionField/ValuationAevalSubCoeffZeroLe.lean

import Mathlib
import Definitions.hex_ae.hex_b7.Def_GroundTheory_FunctionField_PlaceDefs
import Definitions.hex_b7.hex_17.Def_GroundTheory_FunctionField_PlaceBasic
import Definitions.hex_a9.hex_fa.Def_GroundTheory_FunctionField_Approximation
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
open Polynomial
variable {k K : Type*} [Field k] [Field K] [Algebra k K]
namespace Place
variable [IsFunctionField k K]
end Place
end GroundTheory.FunctionField


