-- Prove2me | Definitions.hex_1f.hex_6f.Def_AdaptiveRefresh_Main_Reduction_SchedulerEditDispatch
-- name    : AdaptiveRefresh_Main_Reduction_SchedulerEditDispatch
-- status  : Definition
-- author  : @diandian
-- created : 2026-12-16T07:33:17.34819+00:00
-- url     : https://prove2.me/theorems/1f6fd449-3c6f-5862-897a-e67a1a2b14b5
-- title:
--   Edit decoding and dispatch for a parked decomposition frame
-- statement:
--   Read the parked decomposer's output directly and route its next removal, deletion, or creation.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_37.hex_51.Def_AdaptiveRefresh_Main_Reduction_SchedulerPackedRows
import Definitions.hex_94.hex_20.Def_AdaptiveRefresh_Main_Reduction_PieceBatches
import Definitions.hex_a0.hex_8f.Def_AdaptiveRefresh_Main_Reduction_SchedulerChildInputs

set_option autoImplicit false
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

def contextEditHeaderCode : List ArithmeticInstruction :=
  [.natLoad 13 28,.natAdd 28 28 12,.natLoad 27 28,.natAdd 28 28 12,
   .natLoad 15 28,.natAdd 28 28 12,.natConst 8 2,.natBranch 8 13 8 14,
   .natLoad 10 28,.natAdd 28 28 12,.natLoad 11 28,.natAdd 28 28 12,
   .natAdd 28 28 12,.jump 14]

private def frameAddressSetup : List ArithmeticInstruction :=
  [.natConst 3 1,.natAdd 0 56 3]

private def frameStrideSetup : List ArithmeticInstruction :=
  [.natLoad 60 4,.natConst 8 0,.natAdd 28 4 8,.natConst 0 2]

private def frameCursorFinish : List ArithmeticInstruction :=
  [.natSub 12 4 1,.natAdd 28 28 12]

/-- Open the paused decomposer's frame in place. Register 60 counts the
rows and register 28 points at the first tag. No frame copy is needed. -/
def contextFrameStartCode : List ArithmeticInstruction :=
  let before := frameAddressSetup ++ contextAddressCode.map (relocateBranch 2) ++ frameStrideSetup
  before ++ contextAddressCode.map (relocateBranch before.length) ++ frameCursorFinish

def schedulerEditDispatchCode (base finish remove erase birth : ℕ) : List ArithmeticInstruction :=
  [.natConst 8 0,.natBranch 60 8 finish (base+2)] ++
    contextEditHeaderCode.map (relocateBranch (base+2)) ++
    [.natConst 8 1,.natSub 60 60 8,.natConst 8 0,.natBranch 13 8 remove (base+20),
     .natConst 8 1,.natBranch 13 8 erase (base+22),.natSub 60 60 8,
     .natSub 60 60 10,.natSub 60 60 11,.jump birth]

def childDeletionCode : List ArithmeticInstruction :=
  [.natConst 8 1,.natStore 19 8,.natAdd 9 19 8,.natStore 9 15,
   .natConst 23 2,.natConst 24 0]

end AdaptiveRefresh.Main.Reduction


