-- Prove2me | Definitions.hex_4f.hex_4a.Def_AdaptiveRefresh_Main_Reduction_SchedulerFrameTable
-- name    : AdaptiveRefresh_Main_Reduction_SchedulerFrameTable
-- status  : Definition
-- author  : @diandian
-- created : 2026-12-16T08:17:09.989477+00:00
-- url     : https://prove2.me/theorems/4f4a1091-3591-5a0d-bafb-e47e451a298d
-- title:
--   RAM instruction blocks for scanning and replaying a decomposition frame
-- statement:
--   Store marks for last removals, reopen the frame, and skip edits to pieces retired before replay.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_cb.hex_bd.Def_AdaptiveRefresh_Main_Reduction_SchedulerStartLayout
import Definitions.hex_1f.hex_6f.Def_AdaptiveRefresh_Main_Reduction_SchedulerEditDispatch
import Definitions.hex_cc.hex_ea.Def_AdaptiveRefresh_Main_Reduction_SchedulerDirectory
import Definitions.hex_08.hex_03.Def_AdaptiveRefresh_Main_Reduction_SchedulerLedgerOutput

set_option autoImplicit false
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

private def removalKeyCode : List ArithmeticInstruction := [.natConst 8 0,.natAdd 0 27 8]

private def removalAccessTail (store : Bool) : List ArithmeticInstruction :=
  [.natAdd 4 4 12,.natAdd 4 4 12,if store then .natStore 4 26 else .natLoad 26 4]

def frameRemovalAccessCode (store : Bool) : List ArithmeticInstruction :=
  removalKeyCode ++ ledgerOwnerPointerCode.map (relocateBranch 2) ++ removalAccessTail store

private def skipBirthInput : List ArithmeticInstruction :=
  [.natAdd 0 10 11,.natAdd 8 0 0,.natAdd 0 8 0,.natAdd 0 0 0]

private def skipBirthTail : List ArithmeticInstruction := [.natSub 4 4 1,.natAdd 28 28 4]

def skipBirthPayloadCode : List ArithmeticInstruction :=
  skipBirthInput ++ contextAddressCode.map (relocateBranch 4) ++ skipBirthTail

private def rememberRemaining : List ArithmeticInstruction := [.natConst 8 0,.natAdd 50 60 8]

private def markRemoval (base again retire : ℕ) : List ArithmeticInstruction :=
  [.natConst 8 0,.natAdd 26 50 8] ++
    (frameRemovalAccessCode true).map (relocateBranch (base+2)) ++
    [.natConst 8 0,.natAdd 49 27 8,.natAdd 27 27 27] ++
    (pieceDirectoryCode false).map (relocateBranch (base+26)) ++
    [.natConst 8 0,.natAdd 27 49 8,.natBranch 26 8 again retire]

def schedulerFramePrepassCode (base retire replay : ℕ) : List ArithmeticInstruction :=
  let dispatch := base+2
  let mark := dispatch+26
  let skip := mark+42
  let reopen := skip+16
  rememberRemaining ++ schedulerEditDispatchCode dispatch reopen mark base skip ++
    markRemoval mark base retire ++
    skipBirthPayloadCode.map (relocateBranch skip) ++ [.jump base] ++
    contextFrameStartCode.map (relocateBranch reopen) ++ [.jump replay]

private def replayRemoval (base again : ℕ) : List ArithmeticInstruction :=
  (frameRemovalAccessCode false).map (relocateBranch base) ++
    [.natBranch 26 50 (base+22) again,.natBranch 50 26 (base+23) again,.natConst 26 0] ++
    (frameRemovalAccessCode true).map (relocateBranch (base+24)) ++ [.jump again]

private def replayIfSurvives (base skip handler : ℕ) : List ArithmeticInstruction :=
  (frameRemovalAccessCode false).map (relocateBranch base) ++
    [.natConst 8 0,.natBranch 26 8 handler (base+23),.natBranch 50 26 handler skip]

def schedulerFrameReplayCode (base publish erase birth : ℕ) : List ArithmeticInstruction :=
  let dispatch := base+2
  let clear := dispatch+26
  let guardErase := clear+46
  let guardBirth := guardErase+24
  let skipBirth := guardBirth+24
  rememberRemaining ++ schedulerEditDispatchCode dispatch publish clear guardErase guardBirth ++
    replayRemoval clear base ++ replayIfSurvives guardErase base erase ++
    replayIfSurvives guardBirth skipBirth birth ++
    skipBirthPayloadCode.map (relocateBranch skipBirth) ++ [.jump base]

end AdaptiveRefresh.Main.Reduction


