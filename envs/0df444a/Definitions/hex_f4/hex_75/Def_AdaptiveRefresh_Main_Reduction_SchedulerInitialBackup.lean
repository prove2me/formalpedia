-- Prove2me | Definitions.hex_f4.hex_75.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialBackup
-- name    : AdaptiveRefresh_Main_Reduction_SchedulerInitialBackup
-- status  : Definition
-- author  : @diandian
-- created : 2026-12-16T11:40:23.398661+00:00
-- url     : https://prove2.me/theorems/f4755ae3-c4f8-5d60-bbd1-8a4a4fdd4bb7
-- title:
--   Addressing the initial decomposer report and scratch copy
-- statement:
--   Identify the packed natural-memory cells of the original report and of its preserved copy.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1100000
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

private def initialReportCell (bits floor slot i : ℕ) : ℕ :=
  contextAddress bits slot (floor+childDataCell i)

private def initialReportUnitRow (e : Edge) : Edge :=
  {e with weight := 1}

end AdaptiveRefresh.Main.Reduction


