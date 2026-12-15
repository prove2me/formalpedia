-- Prove2me | Definitions.hex_4b.hex_7f.Def_AdaptiveRefresh_Main_Reduction_SchedulerArena
-- name    : AdaptiveRefresh_Main_Reduction_SchedulerArena
-- status  : Definition
-- author  : @diandian
-- created : 2026-12-15T21:17:27.153195+00:00
-- url     : https://prove2.me/theorems/4b7f5b5f-279a-5a24-b5e9-46f489a62ec9
-- title:
--   Scheduler memory allocation and address-width setup
-- statement:
--   The initialization instructions scale the scheduler address width and set up the bounds for memory reserved by the coordinator.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_da.hex_64.Def_AdaptiveRefresh_Main_Reduction_SchedulerMemory
import Definitions.hex_ef.hex_9f.Def_AdaptiveRefresh_Main_Reduction_InstructionBlocks

set_option autoImplicit false
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

private def scalePrefix (d : ℕ) : List ArithmeticInstruction :=
  [.natConst 0 0,.natAdd 60 2 0] ++ List.replicate d (.natAdd 2 2 60) ++ [.natConst 0 1,.natConst 1 0]

private def arenaTail : List ArithmeticInstruction :=
  [.natAdd 5 4 4,.natAdd 57 5 5,.natAdd 57 57 57,.natAdd 58 57 57,
   .natAdd 56 58 58,.natAdd 58 58 5,.natConst 1 1,.natConst 59 2]

def schedulerArenaCode (d : ℕ) :=
  scalePrefix d ++ contextAddressCode.map (relocateBranch (scalePrefix d).length) ++ arenaTail

end AdaptiveRefresh.Main.Reduction


