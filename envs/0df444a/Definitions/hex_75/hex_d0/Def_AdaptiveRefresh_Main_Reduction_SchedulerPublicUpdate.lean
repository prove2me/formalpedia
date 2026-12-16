-- Prove2me | Definitions.hex_75.hex_d0.Def_AdaptiveRefresh_Main_Reduction_SchedulerPublicUpdate
-- name    : AdaptiveRefresh_Main_Reduction_SchedulerPublicUpdate
-- status  : Definition
-- author  : @diandian
-- created : 2026-12-16T07:28:07.260818+00:00
-- url     : https://prove2.me/theorems/75d06f37-4997-5185-a15d-f0954439b269
-- title:
--   Public output and update handler for the unweighted scheduler
-- statement:
--   Publish the completed output, check the delivered update, and select the parked decomposer.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_9f.hex_e8.Def_AdaptiveRefresh_Main_Reduction_SchedulerChildContexts
import Definitions.hex_dd.hex_d8.Def_AdaptiveRefresh_Main_Reduction_SchedulerDecomposerInputs
import Definitions.hex_a6.hex_16.Def_AdaptiveRefresh_Main_Reduction_SchedulerStoreLog
import Definitions.hex_af.hex_d8.Def_AdaptiveRefresh_Main_Reduction_SchedulerDrawLaw
import Definitions.hex_ac.hex_1e.Def_AdaptiveRefresh_Main_Reduction_SchedulerYieldGuards

set_option autoImplicit false
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

def forwardedMessage (add : Bool) (id u v : ℕ) (w : ℝ) : EncodedUpdate :=
  if add then ([0,id,u,v],[w]) else ([1,id],[])

def schedulerPublishCode (base resume : ℕ) (regs : List (Bool × ℕ)) : OnlineProgram :=
  let guard := unweightedUpdateGuard (base+1) (base+9)
  let root : OnlineProgram := [.core (.natConst 1 1)]
  let mount := (schedulerMountCode (base+1+guard.length+root.length) regs).map .core
  let startUpdate := base+1+guard.length+root.length+mount.length
  [.yield] ++ guard ++ root ++ mount ++ decomposerUpdateSetup startUpdate ++ resetStoreLogCode.map .core ++
    [.core (.jump resume)]

/-- Return from a piece after its output change has been committed. The
decomposer's frame is read directly from memory while it is parked. -/
def schedulerContinueFrameCode (dispatch : ℕ) : OnlineProgram :=
  [.core (.natConst 1 1),.core (.jump dispatch)]

end AdaptiveRefresh.Main.Reduction


