-- Prove2me | Definitions.hex_65.hex_c3.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialFilter
-- name    : AdaptiveRefresh_Main_Reduction_SchedulerInitialFilter
-- status  : Definition
-- author  : @diandian
-- created : 2026-12-16T11:14:39.170129+00:00
-- url     : https://prove2.me/theorems/65c39ee1-8322-5ef5-a946-90bd9c28c480
-- title:
--   Packed row flags and the first-report row write
-- statement:
--   Specify when the initialized scheduler keeps an edge row and which natural-number cells it writes.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 900000
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

def schedulerInitialFlag (s : ArithmeticState) : ℕ :=
  s.nm (contextAddress (s.nr 2) (s.nr 46) (s.nr 56+s.nr 13))

private def writeInitialRow (s : ArithmeticState) : ℕ → ℕ :=
  Function.update
    (Function.update (Function.update s.nm (s.nr 30) (s.nr 13))
      (s.nr 30+s.nr 12) (s.nr 14))
    (s.nr 30+2*s.nr 12) (s.nr 15)

end AdaptiveRefresh.Main.Reduction


