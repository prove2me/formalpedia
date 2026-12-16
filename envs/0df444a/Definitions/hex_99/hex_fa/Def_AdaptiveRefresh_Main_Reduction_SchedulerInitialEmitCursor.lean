-- Prove2me | Definitions.hex_99.hex_fa.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialEmitCursor
-- name    : AdaptiveRefresh_Main_Reduction_SchedulerInitialEmitCursor
-- status  : Definition
-- author  : @diandian
-- created : 2026-12-16T12:45:30.536575+00:00
-- url     : https://prove2.me/theorems/99fa9751-16e9-525c-b53f-887a9122b53d
-- title:
--   The output cursor and packed packets for the initial emission scan
-- statement:
--   Relate the emitted packets and remaining input edits to the normalized first report.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_ca.hex_90.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialCollect
import Definitions.hex_15.hex_29.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialBirthPacket

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1150000
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

open private initialIncarnation from Definitions.hex_ca.hex_90.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialCollect
open private initialDirectoryWord from Definitions.hex_ca.hex_90.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialCollect
open private initialReportCell from Definitions.hex_f4.hex_75.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialBackup
open private initialBirthsFrom from Definitions.hex_6d.hex_89.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialNormalization
open private initialBirthPacket from Definitions.hex_15.hex_29.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialBirthPacket
open private initialReadEdge from Definitions.hex_92.hex_a1.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialEmitFields

def unitRow (e : Edge) : Edge := {e with weight := 1}

private def initialEmitStamp (stamp : ℕ) (edit : PieceEdit) : ℕ :=
  match edit with | .create _ _ _ => stamp+1 | _ => stamp

private def initialEmitChoice (book : InitialReportBook) (stamp : ℕ) : PieceEdit → Option PieceEdit
  | .create key parents edges => book.emitBirth ⟨stamp,newPiece key parents edges⟩
  | _ => none

structure InitialPacket where
  key : ℕ
  labels : Graph
  edges : Graph

def InitialPacket.rows (p : InitialPacket) : Graph :=
  initialBirthPacket p.key p.labels p.edges

def InitialPacket.edit (p : InitialPacket) : PieceEdit :=
  .create p.key (p.labels.map Edge.id) (p.edges.map unitRow)

structure InitialEmitPrefix (bits floor : ℕ) (packets : List InitialPacket)
    (s : ArithmeticState) : Prop where
  count : s.nr 62 = (packets.flatMap InitialPacket.rows).length
  cursor : s.nr 30 = initialReportCell bits floor 1 (3*(packets.flatMap InitialPacket.rows).length+1)
  stored : ∀ i e, (packets.flatMap InitialPacket.rows)[i]? = some e →
    initialReadEdge s.nm (initialReportCell bits floor 1 (3*i+1)) (2*2^bits) = e

structure InitialEmitCursor (entry childPC bits floor limit : ℕ) (rows : Graph)
    (book : InitialReportBook) (stamp : ℕ) (packets : List InitialPacket) (suffix target : List PieceEdit)
    (s : InteractionState) : Prop where
  cursor : SchedulerFrameCursor entry childPC bits (2^bits-1) floor rows suffix s
  memory : InitialScanMemory bits floor limit book s.machine.nm
  written : InitialEmitPrefix bits floor packets s.machine
  progress : packets.map InitialPacket.edit ++ (initialBirthsFrom stamp suffix).filterMap book.emitBirth = target
  generation : s.machine.nr 53 = initialIncarnation bits stamp
  directory : s.machine.nr 52 = 2^bits-2
  rootStart : s.machine.nr 54 = initialReportCell bits floor 1 0
  one : s.machine.nr 9 = 1
  range : 0 < stamp ∧ stamp+frameRecordCount suffix ≤ limit+1
  room : (packets.flatMap InitialPacket.rows).length+frameRecordCount suffix ≤ rows.length

end AdaptiveRefresh.Main.Reduction


