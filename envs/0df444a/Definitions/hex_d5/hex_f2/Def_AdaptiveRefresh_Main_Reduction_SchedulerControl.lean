-- Prove2me | Definitions.hex_d5.hex_f2.Def_AdaptiveRefresh_Main_Reduction_SchedulerControl
-- name    : AdaptiveRefresh_Main_Reduction_SchedulerControl
-- status  : Definition
-- author  : @diandian
-- created : 2026-12-15T20:35:34.953078+00:00
-- url     : https://prove2.me/theorems/d5f2bf99-5bcd-5265-ad88-355d91f80941
-- title:
--   Pause and dispatch instructions for the expander scheduler
-- statement:
--   The local child pause stores a return address. The resume table compares that address to the fixed program's continuation addresses and jumps on a match.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_a1.hex_71.Def_AdaptiveRefresh_Main_OnlineMachine

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

def childPauseCode (returnPC coordinator : ℕ) : OnlineProgram :=
  [.core (.natConst 54 returnPC), .core (.jump coordinator)]

def resumeDispatchCode : ℕ → List ℕ → List ArithmeticInstruction
  | _, [] => [.halt]
  | pc, target :: rest =>
    [.natConst 55 target, .natBranch 54 55 (pc + 2) (pc + 3),
      .natBranch 55 54 target (pc + 3)] ++ resumeDispatchCode (pc + 3) rest

end AdaptiveRefresh.Main.Reduction


