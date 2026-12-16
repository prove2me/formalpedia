-- Prove2me | Definitions.hex_74.hex_88.Def_AdaptiveRefresh_Main_Reduction_SchedulerPrepassExecution
-- name    : AdaptiveRefresh_Main_Reduction_SchedulerPrepassExecution
-- status  : Definition
-- author  : @diandian
-- created : 2026-12-16T10:08:14.834487+00:00
-- url     : https://prove2.me/theorems/7488da03-8930-57a0-9165-40a74583ee70
-- title:
--   The scheduler frame cursor and initial scan invariant
-- statement:
--   Connect the saved decomposer output and the edit suffix to the RAM frame cursor.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_4f.hex_4a.Def_AdaptiveRefresh_Main_Reduction_SchedulerFrameTable
import Definitions.hex_d4.hex_64.Def_AdaptiveRefresh_Main_Reduction_SchedulerFrameNormalization

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 850000
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

structure SchedulerFrameCursor (entry childPC bits root floor : ℕ) (rows : Graph)
    (edits : List PieceEdit) (s : InteractionState) : Prop where
  pc : s.machine.pc = entry
  live : s.machine.halted = false
  running : s.done = false
  buffer : readOutput (activeChildState s.machine childPC) = rows
  slot : s.machine.nr 1 = root
  width : s.machine.nr 2 = bits
  offset : s.machine.nr 56 = floor
  stride : s.machine.nr 12 = 2*2^bits
  count : s.machine.nr 60 = frameRecordCount edits
  cursor : s.machine.nr 28 = physicalChildCell s.machine (3*(rows.length-frameRecordCount edits)+1)
  decodes : ∃ fuel, decodeEdits fuel (rows.drop (rows.length-frameRecordCount edits)) = some edits

def SchedulerFirstScan (entry childPC bits root floor : ℕ) (rows : Graph)
    (scan : FrameScanState) (edits : List PieceEdit) (s : InteractionState) : Prop :=
  SchedulerFrameCursor entry childPC bits root floor rows edits s ∧
    scan.remaining = frameRecordCount edits ∧ scan.batches = [] ∧
    (∀ key, s.machine.nm (pieceContextAddress s.machine key) = 0) ∧
    ∀ key, s.machine.nm (frameRemovalAddress bits floor key) = scan.ranks key

end AdaptiveRefresh.Main.Reduction


