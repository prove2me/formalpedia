-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.scheduler_initial_emit_cursor_specifications
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-16T13:02:23.818218+00:00
-- url     : https://prove2.me/submissions/11dbd2b9-3789-49d6-9241-189baa1e6364

import Definitions.hex_99.hex_fa.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialEmitCursor
import Theorems.hex_f7.hex_15.Thm_AdaptiveRefresh_Main_Reduction_scheduler_child_checkpoint_specifications
import Theorems.hex_6b.hex_dd.Thm_AdaptiveRefresh_Main_Reduction_scheduler_initial_birth_packet_specifications
import Theorems.hex_b4.hex_2a.Thm_AdaptiveRefresh_Main_Reduction_scheduler_prepass_execution_specifications
import Theorems.hex_a4.hex_48.Thm_AdaptiveRefresh_Main_Reduction_scheduler_frame_normalization_specifications
import Theorems.hex_9f.hex_25.Thm_AdaptiveRefresh_Main_Reduction_scheduler_edit_dispatch_specifications
import Theorems.hex_5d.hex_5c.Thm_AdaptiveRefresh_Main_Reduction_scheduler_packed_row_specifications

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
open private initialEmitStamp from Definitions.hex_99.hex_fa.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialEmitCursor
open private initialEmitChoice from Definitions.hex_99.hex_fa.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialEmitCursor

private theorem initialEmitCursorImported_decodeEdits_initialPacket : (∀ (tag dimensions : Edge) (parents edges rest : Graph) (fuel : ℕ)
    (birth : tag.id = 2) (parentCount : dimensions.id = parents.length) (edgeCount : dimensions.u = edges.length),
    decodeEdits (fuel+1) (tag::dimensions::(parents++(edges++rest))) =
      (decodeEdits fuel rest).map (PieceEdit.create tag.u (parents.map Edge.id)
        (edges.map fun e => {e with weight := 1}) :: ·)) :=
  scheduler_child_checkpoint_specifications.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem initialEmitCursorImported_initialTriplet_eq : (∀ {a b : ℕ → ℕ} {dst stride : ℕ}
    (same : ∀ j < 3, a (dst+stride*j) = b (dst+stride*j)),
    initialReadEdge a dst stride = initialReadEdge b dst stride) :=
  scheduler_initial_birth_packet_specifications.1

private theorem initialEmitCursorImported_frameCursor_advance : (∀ {entry childPC bits root floor : ℕ} {rows : Graph}
    {edit : PieceEdit} {rest : List PieceEdit} {s t : InteractionState}
    (atHeader : SchedulerFrameCursor entry childPC bits root floor rows (edit::rest) s)
    (pc : t.machine.pc = entry) (live : t.machine.halted = false) (running : t.done = false)
    (buffer : readOutput (activeChildState t.machine childPC) = rows)
    (slot : t.machine.nr 1 = s.machine.nr 1) (width : t.machine.nr 2 = s.machine.nr 2)
    (offset : t.machine.nr 56 = s.machine.nr 56) (stride : t.machine.nr 12 = s.machine.nr 12)
    (count : t.machine.nr 60 = s.machine.nr 60-pieceEditRecords edit)
    (cursor : t.machine.nr 28 = physicalChildCell s.machine
      (3*(rows.length-frameRecordCount (edit::rest)+pieceEditRecords edit)+1)),
    SchedulerFrameCursor entry childPC bits root floor rows rest t) :=
  scheduler_prepass_execution_specifications.2.2.2.2.2.2.2.2.2.2

private theorem initialEmitCursorImported_frameRecordCount_positive : (∀ (edit : PieceEdit) (rest : List PieceEdit),
    frameRecordCount rest < frameRecordCount (edit :: rest)) :=
  scheduler_frame_normalization_specifications.2.2.2.1

private theorem initialEmitCursorImported_decodeEdits_frame_head : (∀ {fuel : ℕ} {rows : Graph} {edit : PieceEdit} {rest : List PieceEdit}
    (decodes : decodeEdits (fuel+1) rows = some (edit::rest)),
    ∃ tag suffix : Graph,
      rows = tag ++ suffix ∧ decodeEdits fuel suffix = some rest ∧
      match edit with
      | .remove key => ∃ row, tag = [row] ∧ row.id = 0 ∧ row.u = key
      | .eraseEdge key edgeId => ∃ row, tag = [row] ∧ row.id = 1 ∧ row.u = key ∧ row.v = edgeId
      | .create key parents edges =>
          ∃ row dims payload,
            tag = row::dims::payload ∧ row.id = 2 ∧ row.u = key ∧
              payload.length = dims.id+dims.u ∧ parents = (payload.take dims.id).map Edge.id ∧
              edges = ((payload.drop dims.id).take dims.u).map (fun e => {e with weight := 1})) :=
  scheduler_edit_dispatch_specifications.2.2.2.2.2.1

private theorem initialEmitCursorImported_readContextOutput_fields : (∀ (s : ArithmeticState) (pc i : ℕ) {edge : Edge}
    (h : (readOutput (activeChildState s pc))[i]? = some edge),
    s.nm (physicalChildCell s (3*i+1)) = edge.id ∧
      s.nm (physicalChildCell s (3*i+2)) = edge.u ∧
      s.nm (physicalChildCell s (3*i+3)) = edge.v ∧
      s.rm (physicalChildCell s i) = edge.weight) :=
  scheduler_packed_row_specifications.2.2.2.2.2.2.2.2.2.2.1

private theorem initialEmitCursorImported_physicalChildCell_add : (∀ (s : ArithmeticState) (i k : ℕ),
    physicalChildCell s (i+k) = physicalChildCell s i + k*(2*2^s.nr 2)) :=
  scheduler_packed_row_specifications.2.2.2.2.2.2.2.2.2.2.2.1

private theorem initialEmitChoice_cons (book : InitialReportBook) (stamp : ℕ) (edit : PieceEdit) (rest : List PieceEdit) :
    (initialBirthsFrom stamp (edit::rest)).filterMap book.emitBirth =
      (initialEmitChoice book stamp edit).toList ++ (initialBirthsFrom (initialEmitStamp stamp edit) rest).filterMap book.emitBirth := by
  cases edit with
  | remove key => rfl
  | eraseEdge key id => rfl
  | create key parents edges =>
    simp only [initialBirthsFrom,initialEmitStamp,initialEmitChoice,List.filterMap_cons]
    cases book.emitBirth ⟨stamp,newPiece key parents edges⟩ <;> rfl

private theorem initialPackets_decode (packets : List InitialPacket) (fuel : ℕ)
    (enough : packets.length ≤ fuel) :
    decodeEdits fuel (packets.flatMap InitialPacket.rows) = some (packets.map InitialPacket.edit) := by
  induction packets generalizing fuel with
  | nil => cases fuel <;> rfl
  | cons p rest ih =>
    cases fuel with
    | zero => simp at enough
    | succ fuel =>
      have small : rest.length ≤ fuel := by simpa using enough
      simp only [List.flatMap_cons,List.map_cons,InitialPacket.rows,initialBirthPacket,List.cons_append,List.append_assoc]
      rw [initialEmitCursorImported_decodeEdits_initialPacket _ _ _ _ _ _ rfl rfl rfl,ih fuel small]
      rfl

private theorem initialPackets_rows_ge_packets (packets : List InitialPacket) :
    packets.length ≤ (packets.flatMap InitialPacket.rows).length := by
  induction packets with
  | nil => simp
  | cons p ps ih =>
    simp only [List.flatMap_cons,List.length_cons,List.length_append,InitialPacket.rows,initialBirthPacket]
    omega

private theorem InitialEmitPrefix.append {bits floor : ℕ} {packets : List InitialPacket}
    {s t : ArithmeticState} (prior : InitialEmitPrefix bits floor packets s) (packet : InitialPacket)
    (stride : s.nr 12 = 2*2^bits)
    (count : t.nr 62 = s.nr 62+packet.rows.length)
    (cursor : t.nr 30 = s.nr 30+s.nr 12*(3*packet.rows.length))
    (written : ∀ i e, packet.rows[i]? = some e →
      initialReadEdge t.nm (s.nr 30+s.nr 12*(3*i)) (s.nr 12) = e)
    (frame : ∀ a, (∀ j < 3*packet.rows.length, a ≠ s.nr 30+s.nr 12*j) → t.nm a = s.nm a) :
    InitialEmitPrefix bits floor (packets++[packet]) t := by
  let old := packets.flatMap InitialPacket.rows
  have appended : (packets++[packet]).flatMap InitialPacket.rows = old++packet.rows := by simp [old]
  have stridePos : 0 < s.nr 12 := by rw [stride]; positivity
  have cell (i : ℕ) : s.nr 30+s.nr 12*i = initialReportCell bits floor 1 ((3*old.length+1)+i) := by
    rw [prior.cursor,stride]
    simp only [initialReportCell,contextAddress,childDataCell]
    ring
  refine ⟨by rw [count,prior.count,appended,List.length_append],?_,?_⟩
  · rw [appended,cursor,cell,List.length_append]
    congr 1
    omega
  · intro i e hi
    rw [appended] at hi
    by_cases was : i < old.length
    · rw [List.getElem?_append_left was] at hi
      refine (initialEmitCursorImported_initialTriplet_eq (fun j hj => frame _ (fun k hk equal => ?_))).trans (prior.stored i e hi)
      rw [cell] at equal
      have left : initialReportCell bits floor 1 (3*i+1)+(2*2^bits)*j =
          initialReportCell bits floor 1 (3*i+1+j) := by
        simp only [initialReportCell,contextAddress,childDataCell]; ring
      rw [left] at equal
      simp only [initialReportCell,contextAddress] at equal
      have indices := Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 2^bits) (Nat.add_right_cancel equal)
      simp only [childDataCell] at indices
      omega
    · have present : packet.rows[i-old.length]? = some e := by
        rwa [List.getElem?_append_right (by omega)] at hi
      have placed := written (i-old.length) e present
      rw [cell,stride] at placed
      have address : 3*old.length+1+3*(i-old.length) = 3*i+1 := by omega
      rwa [address] at placed

private theorem InitialEmitCursor.advance {entry childPC bits floor limit stamp : ℕ} {rows : Graph}
    {book : InitialReportBook} {packets : List InitialPacket} {edit : PieceEdit} {rest target : List PieceEdit}
    {s t : InteractionState}
    (prior : InitialEmitCursor entry childPC bits floor limit rows book stamp packets (edit::rest) target s)
    (cursor : SchedulerFrameCursor entry childPC bits (2^bits-1) floor rows rest t)
    (packet : Option InitialPacket)
    (decoded : packet.map InitialPacket.edit = initialEmitChoice book stamp edit)
    (size : (packet.toList.flatMap InitialPacket.rows).length ≤ pieceEditRecords edit)
    (written : InitialEmitPrefix bits floor (packets++packet.toList) t.machine)
    (preserved : InitialScanMemory bits floor limit book t.machine.nm)
    (next : t.machine.nr 53 = initialIncarnation bits (initialEmitStamp stamp edit))
    (directory : t.machine.nr 52 = s.machine.nr 52) (root : t.machine.nr 54 = s.machine.nr 54)
    (one : t.machine.nr 9 = s.machine.nr 9) :
    InitialEmitCursor entry childPC bits floor limit rows book (initialEmitStamp stamp edit)
      (packets++packet.toList) rest target t := by
  refine ⟨cursor,preserved,written,?_,next,directory.trans prior.directory,root.trans prior.rootStart,
    one.trans prior.one,?_,?_⟩
  · have maps : packet.toList.map InitialPacket.edit = (packet.map InitialPacket.edit).toList := by
      cases packet <;> rfl
    rw [List.map_append,maps,decoded,List.append_assoc,← initialEmitChoice_cons]
    exact prior.progress
  · have stamps := prior.range
    cases edit <;>
      simp only [initialEmitStamp,frameRecordCount,List.map_cons,List.sum_cons,pieceEditRecords] at * <;> omega
  · have before := prior.room
    simp only [List.flatMap_append,List.length_append,frameRecordCount,List.map_cons,List.sum_cons] at before ⊢
    omega

private theorem InitialEmitCursor.matches_directory {entry childPC bits floor limit stamp : ℕ} {rows : Graph}
    {book : InitialReportBook} {packets : List InitialPacket} {edit : PieceEdit} {rest target : List PieceEdit}
    {s : InteractionState}
    (ready : InitialEmitCursor entry childPC bits floor limit rows book stamp packets (edit::rest) target s)
    (legal : ∀ key assigned, book.directory key = some assigned → 0 < assigned ∧ assigned ≤ limit)
    (space : limit+4 ≤ 2^bits) (key : ℕ) :
    s.machine.nr 53 = s.machine.nm (contextAddress bits (s.machine.nr 52) (floor+key)) ↔
      book.directory key = some stamp := by
  rw [ready.generation,ready.directory,ready.memory.directory]
  have cap : stamp ≤ limit := by
    have positive := initialEmitCursorImported_frameRecordCount_positive edit rest
    have seen := ready.range.2
    omega
  cases found : book.directory key with
  | none =>
    have positive : 0 < initialIncarnation bits stamp := by unfold initialIncarnation; omega
    simp [initialDirectoryWord,show initialIncarnation bits stamp ≠ 0 by omega]
  | some assigned =>
    obtain ⟨_,bounded⟩ := legal key assigned found
    change initialIncarnation bits stamp = initialIncarnation bits assigned ↔ some assigned = some stamp
    simp only [Option.some.injEq,initialIncarnation]
    omega

private theorem InitialEmitCursor.rejoin {entry childPC bits floor limit stamp : ℕ} {rows : Graph}
    {book : InitialReportBook} {packets : List InitialPacket} {edit : PieceEdit} {rest target : List PieceEdit}
    {s t : InteractionState}
    (ready : InitialEmitCursor entry childPC bits floor limit rows book stamp packets (edit::rest) target s)
    (space : limit+4 ≤ 2^bits)
    (pc : t.machine.pc = entry) (live : t.machine.halted = false) (running : t.done = false)
    (count : t.machine.nr 60 = s.machine.nr 60-pieceEditRecords edit)
    (cursor : t.machine.nr 28 = physicalChildCell s.machine
      (3*(rows.length-frameRecordCount (edit::rest)+pieceEditRecords edit)+1))
    (slot : t.machine.nr 1 = s.machine.nr 1) (width : t.machine.nr 2 = s.machine.nr 2)
    (offset : t.machine.nr 56 = s.machine.nr 56) (stride : t.machine.nr 12 = s.machine.nr 12)
    (real : t.machine.rm = s.machine.rm)
    (outside : ∀ ctx < 2^bits, ctx ≠ 1 → ∀ i,
      t.machine.nm (contextAddress bits ctx (floor+i)) = s.machine.nm (contextAddress bits ctx (floor+i)))
    (packet : Option InitialPacket) (decoded : packet.map InitialPacket.edit = initialEmitChoice book stamp edit)
    (size : (packet.toList.flatMap InitialPacket.rows).length ≤ pieceEditRecords edit)
    (written : InitialEmitPrefix bits floor (packets++packet.toList) t.machine)
    (next : t.machine.nr 53 = initialIncarnation bits (initialEmitStamp stamp edit))
    (directory : t.machine.nr 52 = s.machine.nr 52) (root : t.machine.nr 54 = s.machine.nr 54)
    (one : t.machine.nr 9 = s.machine.nr 9) :
    InitialEmitCursor entry childPC bits floor limit rows book (initialEmitStamp stamp edit)
      (packets++packet.toList) rest target t := by
  have readMem (i : ℕ) :
      t.machine.nm (contextAddress bits (2^bits-1) (floor+childDataCell i)) =
        s.machine.nm (contextAddress bits (2^bits-1) (floor+childDataCell i)) := by
    exact outside (2^bits-1) (by omega) (by omega) (childDataCell i)
  have buffer : readOutput (activeChildState t.machine childPC) = rows := by
    rw [← ready.cursor.buffer]
    simp only [readOutput,activeChildState,contextBankView,slot,width,offset,real,
      ready.cursor.slot,ready.cursor.width,ready.cursor.offset,readMem]
  have preserved : InitialScanMemory bits floor limit book t.machine.nm := by
    constructor
    · intro key
      exact (outside (2^bits-2) (by omega) (by omega) key).trans (ready.memory.directory key)
    · intro index pos small id
      have fit : initialIncarnation bits index < 2^bits := by unfold initialIncarnation; omega
      have privateBank : initialIncarnation bits index ≠ 1 := by unfold initialIncarnation; omega
      exact (outside _ fit privateBank id).trans (ready.memory.flags index pos small id)
  exact ready.advance
    (initialEmitCursorImported_frameCursor_advance ready.cursor pc live running buffer slot width offset stride count cursor)
    packet decoded size written preserved next directory root one

private theorem initialEmit_noPacket {entry childPC bits floor limit stamp : ℕ} {rows : Graph}
    {book : InitialReportBook} {packets : List InitialPacket} {edit : PieceEdit} {rest target : List PieceEdit}
    {s t : InteractionState}
    (ready : InitialEmitCursor entry childPC bits floor limit rows book stamp packets (edit::rest) target s)
    (space : limit+4 ≤ 2^bits)
    (choice : initialEmitChoice book stamp edit = none)
    (pc : t.machine.pc = entry) (live : t.machine.halted = false) (running : t.done = false)
    (count : t.machine.nr 60 = s.machine.nr 60-pieceEditRecords edit)
    (cursor : t.machine.nr 28 = physicalChildCell s.machine
      (3*(rows.length-frameRecordCount (edit::rest)+pieceEditRecords edit)+1))
    (preserved : ∀ j ∈ ([1,2,9,12,30,52,54,56,62] : List ℕ), t.machine.nr j = s.machine.nr j)
    (nat : t.machine.nm = s.machine.nm) (real : t.machine.rm = s.machine.rm)
    (next : t.machine.nr 53 = initialIncarnation bits (initialEmitStamp stamp edit)) :
    InitialEmitCursor entry childPC bits floor limit rows book (initialEmitStamp stamp edit) packets rest target t := by
  have written : InitialEmitPrefix bits floor (packets++(none : Option InitialPacket).toList) t.machine := by
    simp only [Option.toList_none,List.append_nil]
    exact ⟨(preserved 62 (by decide)).trans ready.written.count,
      (preserved 30 (by decide)).trans ready.written.cursor,
      fun i e seen => by rw [nat]; exact ready.written.stored i e seen⟩
  have advance := ready.rejoin space pc live running count cursor (preserved 1 (by decide)) (preserved 2 (by decide))
    (preserved 56 (by decide)) (preserved 12 (by decide)) real (by intro ctx _ _ i; rw [nat])
    none choice.symm (by simp) written next (preserved 52 (by decide)) (preserved 54 (by decide)) (preserved 9 (by decide))
  simpa only [Option.toList_none,List.append_nil] using advance

private theorem initialEmit_payload {fuel childPC i key : ℕ} {rows edges : Graph}
    {parents : List ℕ} {rest : List PieceEdit} (s : ArithmeticState)
    (decoded : decodeEdits (fuel+1) (rows.drop i) = some (.create key parents edges::rest))
    (buffer : readOutput (activeChildState s childPC) = rows)
    (cursor : s.nr 28 = physicalChildCell s (3*(i+2)+1))
    (stride : s.nr 12 = 2*2^s.nr 2) :
    ∃ labels : Graph, labels.map Edge.id = parents ∧
      (∀ e ∈ edges, unitRow e = e) ∧
      (∀ j e, (labels++edges)[j]? = some e →
        initialReadEdge s.nm (s.nr 28+s.nr 12*(3*j)) (s.nr 12) = e) := by
  obtain ⟨_,tail,raw,_,head,dims,payload,rfl,_,_,length,parentsEq,edgesEq⟩ :=
    initialEmitCursorImported_decodeEdits_frame_head decoded
  let labels := (payload.take dims.id).map unitRow
  have cut : (payload.drop dims.id).take dims.u = payload.drop dims.id := by
    apply List.take_of_length_le
    rw [List.length_drop,length]
    omega
  have joined : labels++edges = payload.map unitRow := by
    rw [edgesEq,cut]
    change (payload.take dims.id).map unitRow ++ (payload.drop dims.id).map unitRow = payload.map unitRow
    rw [← List.map_append,List.take_append_drop]
  refine ⟨labels,by simp [labels,parentsEq,List.map_map,Function.comp_def,unitRow],?_,?_⟩
  · intro e member
    rw [edgesEq] at member
    obtain ⟨row,_,rfl⟩ := List.mem_map.mp member
    rfl
  · intro j e atIndex
    rw [joined,List.getElem?_map,Option.map_eq_some_iff] at atIndex
    obtain ⟨row,atPayload,rfl⟩ := atIndex
    have within : j < payload.length := (List.getElem?_eq_some_iff.mp atPayload).1
    have rawAt : (readOutput (activeChildState s childPC))[i+2+j]? = some row := by
      rw [buffer,← List.getElem?_drop,← List.drop_drop,raw]
      change (payload++tail)[j]? = some row
      rwa [List.getElem?_append_left within]
    obtain ⟨id,u,v,_⟩ := initialEmitCursorImported_readContextOutput_fields s childPC (i+2+j) rawAt
    have cell (k : ℕ) : physicalChildCell s (3*(i+2+j)+1+k) =
        s.nr 28+s.nr 12*(3*j)+s.nr 12*k := by
      rw [show 3*(i+2+j)+1+k = (3*(i+2)+1)+(3*j+k) by omega,initialEmitCursorImported_physicalChildCell_add,← cursor,stride]
      ring
    have h0 := cell 0
    have h1 := cell 1
    have h2 := cell 2
    simp only [Nat.add_zero,Nat.mul_zero,Nat.mul_one] at h0 h1 h2
    rw [show 3*(i+2+j)+2 = 3*(i+2+j)+1+1 by omega] at u
    rw [show 3*(i+2+j)+3 = 3*(i+2+j)+1+2 by omega] at v
    rw [show 3*(i+2+j)+1 = 3*(i+2+j)+1+0 by omega,h0] at id
    rw [h1] at u
    rw [h2] at v
    rw [initialReadEdge,Nat.mul_comm 2 (s.nr 12),id,u,v]
    rfl

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction
open private initialIncarnation from Definitions.hex_ca.hex_90.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialCollect
open private initialDirectoryWord from Definitions.hex_ca.hex_90.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialCollect
open private initialReportCell from Definitions.hex_f4.hex_75.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialBackup
open private initialBirthsFrom from Definitions.hex_6d.hex_89.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialNormalization
open private initialBirthPacket from Definitions.hex_15.hex_29.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialBirthPacket
open private initialReadEdge from Definitions.hex_92.hex_a1.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialEmitFields
open private initialEmitStamp from Definitions.hex_99.hex_fa.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialEmitCursor
open private initialEmitChoice from Definitions.hex_99.hex_fa.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialEmitCursor

theorem solution :
  (∀ (packets : List InitialPacket) (fuel : ℕ)
    (enough : packets.length ≤ fuel),
    decodeEdits fuel (packets.flatMap InitialPacket.rows) = some (packets.map InitialPacket.edit)) ∧
  (∀ (packets : List InitialPacket),
    packets.length ≤ (packets.flatMap InitialPacket.rows).length) ∧
  (∀ {bits floor : ℕ} {packets : List InitialPacket}
    {s t : ArithmeticState} (prior : InitialEmitPrefix bits floor packets s) (packet : InitialPacket)
    (stride : s.nr 12 = 2*2^bits)
    (count : t.nr 62 = s.nr 62+packet.rows.length)
    (cursor : t.nr 30 = s.nr 30+s.nr 12*(3*packet.rows.length))
    (written : ∀ i e, packet.rows[i]? = some e →
      initialReadEdge t.nm (s.nr 30+s.nr 12*(3*i)) (s.nr 12) = e)
    (frame : ∀ a, (∀ j < 3*packet.rows.length, a ≠ s.nr 30+s.nr 12*j) → t.nm a = s.nm a),
    InitialEmitPrefix bits floor (packets++[packet]) t) ∧
  (∀ {entry childPC bits floor limit stamp : ℕ} {rows : Graph}
    {book : InitialReportBook} {packets : List InitialPacket} {edit : PieceEdit} {rest target : List PieceEdit}
    {s : InteractionState}
    (ready : InitialEmitCursor entry childPC bits floor limit rows book stamp packets (edit::rest) target s)
    (legal : ∀ key assigned, book.directory key = some assigned → 0 < assigned ∧ assigned ≤ limit)
    (space : limit+4 ≤ 2^bits) (key : ℕ),
    s.machine.nr 53 = s.machine.nm (contextAddress bits (s.machine.nr 52) (floor+key)) ↔
      book.directory key = some stamp) ∧
  (∀ {entry childPC bits floor limit stamp : ℕ} {rows : Graph}
    {book : InitialReportBook} {packets : List InitialPacket} {edit : PieceEdit} {rest target : List PieceEdit}
    {s t : InteractionState}
    (ready : InitialEmitCursor entry childPC bits floor limit rows book stamp packets (edit::rest) target s)
    (space : limit+4 ≤ 2^bits)
    (pc : t.machine.pc = entry) (live : t.machine.halted = false) (running : t.done = false)
    (count : t.machine.nr 60 = s.machine.nr 60-pieceEditRecords edit)
    (cursor : t.machine.nr 28 = physicalChildCell s.machine
      (3*(rows.length-frameRecordCount (edit::rest)+pieceEditRecords edit)+1))
    (slot : t.machine.nr 1 = s.machine.nr 1) (width : t.machine.nr 2 = s.machine.nr 2)
    (offset : t.machine.nr 56 = s.machine.nr 56) (stride : t.machine.nr 12 = s.machine.nr 12)
    (real : t.machine.rm = s.machine.rm)
    (outside : ∀ ctx < 2^bits, ctx ≠ 1 → ∀ i,
      t.machine.nm (contextAddress bits ctx (floor+i)) = s.machine.nm (contextAddress bits ctx (floor+i)))
    (packet : Option InitialPacket) (decoded : packet.map InitialPacket.edit = initialEmitChoice book stamp edit)
    (size : (packet.toList.flatMap InitialPacket.rows).length ≤ pieceEditRecords edit)
    (written : InitialEmitPrefix bits floor (packets++packet.toList) t.machine)
    (next : t.machine.nr 53 = initialIncarnation bits (initialEmitStamp stamp edit))
    (directory : t.machine.nr 52 = s.machine.nr 52) (root : t.machine.nr 54 = s.machine.nr 54)
    (one : t.machine.nr 9 = s.machine.nr 9),
    InitialEmitCursor entry childPC bits floor limit rows book (initialEmitStamp stamp edit)
      (packets++packet.toList) rest target t) ∧
  (∀ {entry childPC bits floor limit stamp : ℕ} {rows : Graph}
    {book : InitialReportBook} {packets : List InitialPacket} {edit : PieceEdit} {rest target : List PieceEdit}
    {s t : InteractionState}
    (ready : InitialEmitCursor entry childPC bits floor limit rows book stamp packets (edit::rest) target s)
    (space : limit+4 ≤ 2^bits)
    (choice : initialEmitChoice book stamp edit = none)
    (pc : t.machine.pc = entry) (live : t.machine.halted = false) (running : t.done = false)
    (count : t.machine.nr 60 = s.machine.nr 60-pieceEditRecords edit)
    (cursor : t.machine.nr 28 = physicalChildCell s.machine
      (3*(rows.length-frameRecordCount (edit::rest)+pieceEditRecords edit)+1))
    (preserved : ∀ j ∈ ([1,2,9,12,30,52,54,56,62] : List ℕ), t.machine.nr j = s.machine.nr j)
    (nat : t.machine.nm = s.machine.nm) (real : t.machine.rm = s.machine.rm)
    (next : t.machine.nr 53 = initialIncarnation bits (initialEmitStamp stamp edit)),
    InitialEmitCursor entry childPC bits floor limit rows book (initialEmitStamp stamp edit) packets rest target t) ∧
  (∀ {fuel childPC i key : ℕ} {rows edges : Graph}
    {parents : List ℕ} {rest : List PieceEdit} (s : ArithmeticState)
    (decoded : decodeEdits (fuel+1) (rows.drop i) = some (.create key parents edges::rest))
    (buffer : readOutput (activeChildState s childPC) = rows)
    (cursor : s.nr 28 = physicalChildCell s (3*(i+2)+1))
    (stride : s.nr 12 = 2*2^s.nr 2),
    ∃ labels : Graph, labels.map Edge.id = parents ∧
      (∀ e ∈ edges, unitRow e = e) ∧
      (∀ j e, (labels++edges)[j]? = some e →
        initialReadEdge s.nm (s.nr 28+s.nr 12*(3*j)) (s.nr 12) = e)) :=
  ⟨@initialPackets_decode, @initialPackets_rows_ge_packets, @InitialEmitPrefix.append, @InitialEmitCursor.matches_directory, @InitialEmitCursor.rejoin, @initialEmit_noPacket, @initialEmit_payload⟩

#print axioms solution
