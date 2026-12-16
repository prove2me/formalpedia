-- Prove2me | Definitions.hex_88.hex_ef.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialCollectSteps
-- name    : AdaptiveRefresh_Main_Reduction_SchedulerInitialCollectSteps
-- status  : Definition
-- author  : @diandian
-- created : 2026-12-16T12:06:59.597411+00:00
-- url     : https://prove2.me/theorems/88ef6244-4ff8-5fb5-9fd4-3c3a248ec107
-- title:
--   Tags and keys consumed by the initial report scan
-- statement:
--   Relate the edit decoded from the report to the tag and key used by the initial dispatcher.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram
import Definitions.hex_74.hex_88.Def_AdaptiveRefresh_Main_Reduction_SchedulerPrepassExecution

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1050000
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

private def scanEditTag : PieceEdit → ℕ
  | .remove _ => 0
  | .eraseEdge _ _ => 1
  | .create _ _ _ => 2

private def scanEditKey : PieceEdit → ℕ
  | .remove key | .eraseEdge key _ | .create key _ _ => key

end AdaptiveRefresh.Main.Reduction


