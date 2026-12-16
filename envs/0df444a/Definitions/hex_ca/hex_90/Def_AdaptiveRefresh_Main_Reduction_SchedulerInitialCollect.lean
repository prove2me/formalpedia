-- Prove2me | Definitions.hex_ca.hex_90.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialCollect
-- name    : AdaptiveRefresh_Main_Reduction_SchedulerInitialCollect
-- status  : Definition
-- author  : @diandian
-- created : 2026-12-16T12:33:30.879376+00:00
-- url     : https://prove2.me/theorems/ca904e39-d197-5ad4-b3a7-9f8143735197
-- title:
--   The collection invariant for the first decomposer report
-- statement:
--   Connect the report cursor to the live incarnation book and the reserved scratch memory.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_88.hex_ef.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialCollectSteps
import Definitions.hex_f4.hex_75.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialBackup
import Definitions.hex_6d.hex_89.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialNormalization

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1300000
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

open private initialReportCell from Definitions.hex_f4.hex_75.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialBackup

private def initialIncarnation (bits stamp : ℕ) : ℕ := 2^bits-2-stamp

private def initialDirectoryWord (bits : ℕ) (stamp : Option ℕ) : ℕ :=
  (stamp.map (initialIncarnation bits)).getD 0


structure InitialScanMemory (bits floor limit : ℕ) (book : InitialReportBook)
    (bank : ℕ → ℕ) : Prop where
  directory : ∀ key, bank (contextAddress bits (2^bits-2) (floor+key)) =
    initialDirectoryWord bits (book.directory key)
  flags : ∀ stamp, 0 < stamp → stamp ≤ limit → ∀ id,
    bank (contextAddress bits (initialIncarnation bits stamp) (floor+id)) =
      if (book.erased stamp).contains id then 1 else 0

structure InitialCollectCursor (entry childPC bits floor limit : ℕ) (rows : Graph)
    (book : InitialReportBook) (seen suffix : List PieceEdit) (final : List ExpanderPiece)
    (s : InteractionState) : Prop where
  cursor : SchedulerFrameCursor entry childPC bits 1 floor rows suffix s
  processed : book = seen.foldl InitialReportBook.step {}
  capacity : book.next+frameRecordCount suffix ≤ limit+1
  bounds : book.inBounds
  pending : applyPieceEdits (book.recover.map PieceBatch.checkpoint) suffix = some final
  directory : s.machine.nr 52 = 2^bits-2
  generation : s.machine.nr 53 = initialIncarnation bits book.next
  one : s.machine.nr 9 = 1
  backupStart : s.machine.nr 51 = initialReportCell bits floor (2^bits-1) 0
  rootStart : s.machine.nr 54 = initialReportCell bits floor 1 0
  reportLength : s.machine.nr 55 = rows.length
  backup : ∀ i < 3*rows.length+1,
    s.machine.nm (initialReportCell bits floor (2^bits-1) i) = s.machine.nm (initialReportCell bits floor 1 i)
  cells : InitialScanMemory bits floor limit book s.machine.nm

end AdaptiveRefresh.Main.Reduction


