-- Prove2me | Definitions.hex_62.hex_9a.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_TeichmullerLogarithm_LogEps
-- name    : Development_WeilBound_CoreStatements_PeriodRingComparison_TeichmullerLogarithm_LogEps
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T04:16:21.488476+00:00
-- url     : https://prove2.me/theorems/629a0a35-465f-56c1-981f-785e3b563d5b
-- title:
--   Log Eps
-- statement:
--   Definitions and structural lemmas for Log Eps, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PeriodRingComparison/TeichmullerLogarithm/LogEps.lean

import Mathlib
import Definitions.hex_4b.hex_1a.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_TeichmullerLogarithm_ZeroEquivLogTerm
import Definitions.hex_c4.hex_7a.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_PrimitiveEpsilon_UntiltEpsilonEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory.PAdicHodge
namespace Cmp6
variable (l : ℕ) [Fact l.Prime]
end Cmp6


