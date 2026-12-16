-- Prove2me | Definitions.hex_3c.hex_f2.Def_AdaptiveRefresh_Main_Reduction_SchedulerPassInvariant
-- name    : AdaptiveRefresh_Main_Reduction_SchedulerPassInvariant
-- status  : Definition
-- author  : @diandian
-- created : 2026-12-16T11:35:11.20833+00:00
-- url     : https://prove2.me/theorems/3cf25a1e-c343-5765-853e-dd34be37fc8e
-- title:
--   Live scheduler state during the two passes of a decomposer frame
-- statement:
--   Tie the physical cursor and removal directory to the logical edit suffix and sampler ledger.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_74.hex_88.Def_AdaptiveRefresh_Main_Reduction_SchedulerPrepassExecution
import Definitions.hex_f5.hex_f2.Def_AdaptiveRefresh_Main_Reduction_SchedulerLedgerInvariant
import Definitions.hex_d4.hex_64.Def_AdaptiveRefresh_Main_Reduction_SchedulerFrameNormalization

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

structure SchedulerPassInvariant (regs : List (Bool × ℕ)) (entry childPC bits root floor : ℕ)
    (rows : Graph) (scan : FrameScanState) (suffix : List PieceEdit) (s : InteractionState) where
  cursor : SchedulerFrameCursor entry childPC bits root floor rows suffix s
  remaining : scan.remaining = frameRecordCount suffix
  table : ∀ key, s.machine.nm (frameRemovalAddress bits floor key) = scan.ranks key
  pieces : SchedulerLiveLedger regs scan.batches s.machine

def SchedulerPassInvariant.relabel_entry {regs : List (Bool × ℕ)}
    {entry nextEntry childPC bits root floor : ℕ} {rows : Graph} {scan : FrameScanState}
    {edits : List PieceEdit} {s : InteractionState}
    (ready : SchedulerPassInvariant regs entry childPC bits root floor rows scan edits s)
    (same : entry = nextEntry) : SchedulerPassInvariant regs nextEntry childPC bits root floor rows scan edits s :=
  ⟨{ready.cursor with pc := ready.cursor.pc.trans same},ready.remaining,ready.table,ready.pieces⟩

end AdaptiveRefresh.Main.Reduction


