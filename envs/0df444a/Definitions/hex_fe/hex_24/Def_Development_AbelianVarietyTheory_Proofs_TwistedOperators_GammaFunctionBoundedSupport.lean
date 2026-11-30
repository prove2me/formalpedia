-- Prove2me | Definitions.hex_fe.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GammaFunctionBoundedSupport
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_GammaFunctionBoundedSupport
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T10:05:54.106342+00:00
-- url     : https://prove2.me/theorems/fe24be7b-8422-49e6-a4d3-52b14a9d4a20
-- title:
--   Gamma Function Bounded Support
-- statement:
--   Definitions and structural lemmas for Gamma Function Bounded Support, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GammaFunctionBoundedSupport.lean

import Mathlib
import Definitions.hex_d0.hex_4d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_InverseChamberMap
import Definitions.hex_39.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EpsOfCZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Finset GlobalTheory.Chamber
open scoped InnerProductSpace
noncomputable section
namespace GlobalTheory.Chamber
variable {k : ℕ}
end GlobalTheory.Chamber
end


