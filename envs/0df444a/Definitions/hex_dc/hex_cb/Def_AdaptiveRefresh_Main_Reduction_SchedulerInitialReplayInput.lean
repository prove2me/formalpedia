-- Prove2me | Definitions.hex_dc.hex_cb.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReplayInput
-- name    : AdaptiveRefresh_Main_Reduction_SchedulerInitialReplayInput
-- status  : Definition
-- author  : @diandian
-- created : 2026-12-16T13:29:34.548265+00:00
-- url     : https://prove2.me/theorems/dccbe6cb-0a1e-5e1d-a49c-f0068c592cad
-- title:
--   The normalized first report at the replay boundary
-- statement:
--   Record the replay cursor, normalized edits, and the initially empty sampler directory.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_f4.hex_75.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialBackup
import Definitions.hex_9f.hex_be.Def_AdaptiveRefresh_Main_Reduction_SchedulerChildCheckpoints
import Definitions.hex_74.hex_88.Def_AdaptiveRefresh_Main_Reduction_SchedulerPrepassExecution
import Definitions.hex_cb.hex_bd.Def_AdaptiveRefresh_Main_Reduction_SchedulerStartLayout
import Definitions.hex_37.hex_51.Def_AdaptiveRefresh_Main_Reduction_SchedulerPackedRows

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

structure SchedulerInitialReplayInput (entry childPC bits floor : ℕ)
    (pieces : List PieceBatch) (s : InteractionState) : Prop where
  pc : s.machine.pc = entry
  live : s.machine.halted = false
  running : s.done = false
  slot : s.machine.nr 1 = 1
  width : s.machine.nr 2 = bits
  offset : s.machine.nr 56 = floor
  stride : s.machine.nr 12 = 2*2^bits
  count : s.machine.nr 60 = (readOutput (activeChildState s.machine childPC)).length
  cursor : s.machine.nr 28 = physicalChildCell s.machine 1
  report : let rows := readOutput (activeChildState s.machine childPC)
    decodeEdits rows.length rows = some (initialSamplerEdits pieces)
  output : s.machine.nm 0 = 0
  registry : ∀ i, (∀ j, i ≠ 8*j+5) → contextBankView s.machine.nm floor bits 0 i = 0
  unallocated : s.machine.nr 59 = 2

end AdaptiveRefresh.Main.Reduction


