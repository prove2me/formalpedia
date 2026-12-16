-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.scheduler_initial_collect_specifications
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-16T12:37:16.693563+00:00
-- url     : https://prove2.me/submissions/f4f99abb-faa1-4370-b61b-252bad4e369b

import Definitions.hex_ca.hex_90.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialCollect
import Theorems.hex_3d.hex_71.Thm_AdaptiveRefresh_Main_Reduction_scheduler_initial_collect_step_specifications
import Theorems.hex_f3.hex_c1.Thm_AdaptiveRefresh_Main_Reduction_scheduler_initial_storage_specifications
import Theorems.hex_91.hex_61.Thm_AdaptiveRefresh_Main_Reduction_scheduler_initial_normalization_specifications
import Theorems.hex_2e.hex_f8.Thm_AdaptiveRefresh_Main_Reduction_scheduler_initial_backup_specifications
import Theorems.hex_b4.hex_2a.Thm_AdaptiveRefresh_Main_Reduction_scheduler_prepass_execution_specifications
import Theorems.hex_4a.hex_db.Thm_AdaptiveRefresh_Main_Reduction_scheduler_first_replay_specifications
import Theorems.hex_19.hex_79.Thm_AdaptiveRefresh_Main_Reduction_scheduler_memory_kernel_specifications
import Theorems.hex_5d.hex_5c.Thm_AdaptiveRefresh_Main_Reduction_scheduler_packed_row_specifications
import Theorems.hex_a4.hex_48.Thm_AdaptiveRefresh_Main_Reduction_scheduler_frame_normalization_specifications

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1300000
open VehicleRoutingSurvey.Routing

universe bundle_u1 bundle_u2 bundle_u3

namespace AdaptiveRefresh.Main.Reduction

open private initialReportCell from Definitions.hex_f4.hex_75.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialBackup
open private initialIncarnation from Definitions.hex_ca.hex_90.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialCollect
open private initialRemoval from Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram
open private initialErase from Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram
open private initialCreation from Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram
open private initialDirectoryWord from Definitions.hex_ca.hex_90.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialCollect
open private scanEditKey scanEditTag from Definitions.hex_88.hex_ef.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialCollectSteps

private theorem initialCollectImported_initialCreation_online : (∀ (P pre post : OnlineProgram) (again n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = pre++(initialCreation pre.length again).map .core++post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (one : s.machine.nr 9 = 1),
    let ticks := 8*s.machine.nr 2+28
    let address := contextAddress (s.machine.nr 2) (s.machine.nr 52) (s.machine.nr 56+s.machine.nr 27)
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧
      t.machine.pc = again ∧ t.machine.halted = false ∧
      t.machine.nr 28 = s.machine.nr 28+(s.machine.nr 10+s.machine.nr 11)*(3*(2*2^s.machine.nr 2)) ∧
      t.machine.nr 53 = s.machine.nr 53-1 ∧
      t.machine.nm = Function.update s.machine.nm address (s.machine.nr 53) ∧ t.machine.rm = s.machine.rm ∧
      (∀ j, (j = 1 ∨ j = 2 ∨ 8 < j) → j ≠ 28 → j ≠ 48 → j ≠ 53 → t.machine.nr j = s.machine.nr j)) :=
  scheduler_initial_collect_step_specifications.1

private theorem initialCollectImported_initialRemoval_online : (∀ (P pre post : OnlineProgram) (again n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = pre++(initialRemoval pre.length again).map .core++post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false),
    let ticks := 4*s.machine.nr 2+14
    let address := contextAddress (s.machine.nr 2) (s.machine.nr 52) (s.machine.nr 56+s.machine.nr 27)
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧
      t.machine.pc = again ∧ t.machine.halted = false ∧ t.machine.nr 1 = s.machine.nr 1 ∧
      t.machine.nr 2 = s.machine.nr 2 ∧ t.machine.nm = Function.update s.machine.nm address 0 ∧
      t.machine.rm = s.machine.rm ∧ (∀ j, 9 ≤ j → j ≠ 48 → t.machine.nr j = s.machine.nr j)) :=
  scheduler_initial_collect_step_specifications.2.1

private theorem initialCollectImported_initialScan_dispatch : (∀ (P pre post : OnlineProgram)
    (finish remove erase birth childPC bits root floor n m T : ℕ)
    (ε : ℝ) (G rows : Graph) (S : Strategy) (ω : BucketTape)
    (edit : PieceEdit) (rest : List PieceEdit) (s : InteractionState)
    (layout : P = pre++(schedulerEditDispatchCode pre.length finish remove erase birth).map .core++post)
    (ready : SchedulerFrameCursor pre.length childPC bits root floor rows (edit::rest) s),
    let i := rows.length-frameRecordCount (edit::rest)
    let ticks := 2+(if scanEditTag edit = 2 then 14 else 8)+
      (if scanEditTag edit = 0 then 4 else if scanEditTag edit = 1 then 6 else 10)
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧ t.machine.halted = false ∧
    t.machine.pc = (match edit with | .remove _ => remove | .eraseEdge _ _ => erase | .create _ _ _ => birth) ∧
      t.machine.nr 27 = scanEditKey edit ∧ t.machine.nr 60 = s.machine.nr 60-pieceEditRecords edit ∧
      t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧
      (∀ j, j ∉ ([8,10,11,13,15,27,28,60] : List ℕ) → t.machine.nr j = s.machine.nr j) ∧
      (match edit with
       | .remove _ => t.machine.nr 28 = physicalChildCell s.machine (3*(i+1)+1)
       | .eraseEdge _ id => t.machine.nr 15 = id ∧ t.machine.nr 28 = physicalChildCell s.machine (3*(i+1)+1)
       | .create _ labels edges => t.machine.nr 10 = labels.length ∧ t.machine.nr 11 = edges.length ∧
          t.machine.nr 28 = physicalChildCell s.machine (3*(i+2)+1))) :=
  scheduler_initial_collect_step_specifications.2.2.1

private theorem initialCollectImported_initialCollect_finish : (∀ (P pre post : OnlineProgram)
    (finish remove erase birth n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy)
    (ω : BucketTape) (s : InteractionState)
    (layout : P = pre++(schedulerEditDispatchCode pre.length finish remove erase birth).map .core++post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (empty : s.machine.nr 60 = 0),
    (onlineStep P n m 0 T ε G false S ω)^[2] s =
      {s with machine := {s.machine with pc := finish,nr := Function.update s.machine.nr 8 0},work := s.work+2}) :=
  scheduler_initial_collect_step_specifications.2.2.2

private theorem initialCollectImported_initialErase_online : (∀ (P pre post : OnlineProgram) (again n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = pre++(initialErase pre.length again).map .core++post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false),
    let bits := s.machine.nr 2
    let floor := s.machine.nr 56
    let slot := s.machine.nm (contextAddress bits (s.machine.nr 52) (floor+s.machine.nr 27))
    let mark := contextAddress bits slot (floor+s.machine.nr 15)
    let ticks := 8*bits+24
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧
      t.machine.pc = again ∧ t.machine.halted = false ∧
      t.machine.nr 1 = s.machine.nr 1 ∧ t.machine.nr 2 = bits ∧
      t.machine.nm = Function.update s.machine.nm mark 1 ∧ t.machine.rm = s.machine.rm ∧
      (∀ j, 9 ≤ j → j ≠ 48 → t.machine.nr j = s.machine.nr j)) :=
  scheduler_initial_storage_specifications.2.2

private theorem initialCollectImported_checkpoint_advance : (∀ {batches : List PieceBatch} {edit : PieceEdit} {next : List ExpanderPiece}
    (h : applyPieceEdit (batches.map PieceBatch.checkpoint) edit = some next),
    (advancePieceBatches batches edit).map PieceBatch.checkpoint = next) :=
  scheduler_initial_normalization_specifications.1

private theorem initialCollectImported_InitialReportBook_erase_stamp : (∀ {s : InitialReportBook} {key id : ℕ}
    {next : List ExpanderPiece}
    (valid : applyPieceEdit (s.recover.map PieceBatch.checkpoint) (.eraseEdge key id) = some next),
    ∃ stamp, s.directory key = some stamp) :=
  scheduler_initial_normalization_specifications.2.1

private theorem initialCollectImported_InitialReportBook_positive_stamps : (∀ (edits : List PieceEdit),
    let book : InitialReportBook := edits.foldl InitialReportBook.step {}
    0 < book.next ∧ ∀ key stamp, book.directory key = some stamp → 0 < stamp) :=
  scheduler_initial_normalization_specifications.2.2.1

private theorem initialCollectImported_InitialReportBook_step_bounds : (∀ {s : InitialReportBook}
    (h : s.inBounds) (edit : PieceEdit),
    (s.step edit).inBounds) :=
  scheduler_initial_normalization_specifications.2.2.2.1

private theorem initialCollectImported_InitialReportBook_recover_step : (∀ {s : InitialReportBook} {edit : PieceEdit} {next : List ExpanderPiece}
    (bounds : s.inBounds)
    (valid : applyPieceEdit (s.recover.map PieceBatch.checkpoint) edit = some next),
    (s.step edit).recover = advancePieceBatches s.recover edit) :=
  scheduler_initial_normalization_specifications.2.2.2.2.1

private theorem initialCollectImported_initialReport_residue : (∀ (bits slot i : ℕ) (fits : slot < 2^bits),
    contextAddress bits slot i % 2^bits = slot) :=
  scheduler_initial_backup_specifications.2.2.2.1

private theorem initialCollectImported_frameCursor_advance : (∀ {entry childPC bits root floor : ℕ} {rows : Graph}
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

private theorem initialCollectImported_scheduler_consume_edit_frame_with : (∀ {State : Type bundle_u1} {Acc : Type bundle_u2} {Edit : Type bundle_u3} (step : State → State)
    (advance : Acc → Edit → Acc) (invariant : Acc → List Edit → State → Prop)
    (charge : Edit → ℕ)
    (one : ∀ batches edit edits s, invariant batches (edit::edits) s →
      ∃ ticks ≤ charge edit, invariant (advance batches edit) edits (step^[ticks] s))
    (batches : Acc) (edits : List Edit) (s : State)
    (initial : invariant batches edits s),
    ∃ ticks ≤ (edits.map charge).sum,
      invariant (edits.foldl advance batches) [] (step^[ticks] s)) :=
  scheduler_first_replay_specifications.{bundle_u1, bundle_u2, bundle_u3}.1

private theorem initialCollectImported_le_contextAddress : (∀ (bits context address : ℕ),
    address ≤ contextAddress bits context address) :=
  scheduler_memory_kernel_specifications.{0, 0, 0, 0}.1

private theorem initialCollectImported_contextBank_update : (∀ {A : Type bundle_u1} (bank : ℕ → A)
    {bits ctx address other : ℕ} (hctx : ctx < 2 ^ bits) (hOther : other < 2 ^ bits)
    (value : A) (i : ℕ),
    Function.update bank (contextAddress bits ctx address) value (contextAddress bits other i) =
      if other = ctx ∧ i = address then value else bank (contextAddress bits other i)) :=
  scheduler_memory_kernel_specifications.{bundle_u1, 0, 0, 0}.2.2.2.1

private theorem initialCollectImported_physicalChildCell_add : (∀ (s : ArithmeticState) (i k : ℕ),
    physicalChildCell s (i+k) = physicalChildCell s i + k*(2*2^s.nr 2)) :=
  scheduler_packed_row_specifications.2.2.2.2.2.2.2.2.2.2.2.1

private theorem initialCollectImported_frameRecordCount_positive : (∀ (edit : PieceEdit) (rest : List PieceEdit),
    frameRecordCount rest < frameRecordCount (edit :: rest)) :=
  scheduler_frame_normalization_specifications.2.2.2.1

private theorem onlineStep_live_work (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) (ticks : ℕ)
    (running : ((onlineStep P n m b T ε G dec S ω)^[ticks] s).done = false)
    (live : ((onlineStep P n m b T ε G dec S ω)^[ticks] s).machine.halted = false) :
    ((onlineStep P n m b T ε G dec S ω)^[ticks] s).work = s.work+ticks := by
  let f := onlineStep P n m b T ε G dec S ω
  induction ticks with
  | zero => rfl
  | succ k ih =>
    let q := f^[k] s
    rw [Function.iterate_succ_apply'] at running live ⊢
    change (f q).done = false at running
    change (f q).machine.halted = false at live
    have active : ¬ (q.done = true ∨ q.machine.halted = true) := by
      intro stopped
      have stop : f q = q := by simp [f,onlineStep,stopped]
      rw [stop] at running live
      simp [running,live] at stopped
    have runningQ : q.done = false := by cases h : q.done <;> simp_all
    have liveQ : q.machine.halted = false := by cases h : q.machine.halted <;> simp_all
    have increment : (f q).work = q.work+1 := by
      simp only [f,onlineStep,if_neg active]
      cases fetch : P[q.machine.pc]? with
      | none => rfl
      | some op =>
        cases op <;> try rfl
        repeat' first | rfl | split
    change (f q).work = _
    rw [increment,show q.work = s.work+k from ih runningQ liveQ]
    omega

private theorem InitialScanMemory.put {bits floor limit : ℕ} {book : InitialReportBook} {bank : ℕ → ℕ}
    (memory : InitialScanMemory bits floor limit book bank) (space : limit+3 ≤ 2^bits)
    (key : ℕ) (value : Option ℕ) (next : InitialReportBook)
    (dir : next.directory = Function.update book.directory key value)
    (unchanged : next.erased = book.erased) :
    InitialScanMemory bits floor limit next (Function.update bank
      (contextAddress bits (2^bits-2) (floor+key)) (initialDirectoryWord bits value)) := by
  constructor
  · intro other
    have fits : 2^bits-2 < 2^bits := by omega
    rw [initialCollectImported_contextBank_update bank fits fits]
    by_cases eq : other = key
    · simp [eq,dir]
    · simp [eq,dir,memory.directory other]
  · intro stamp positive small id
    have dirFits : 2^bits-2 < 2^bits := by omega
    have flagFits : initialIncarnation bits stamp < 2^bits := by unfold initialIncarnation; omega
    have distinct : initialIncarnation bits stamp ≠ 2^bits-2 := by unfold initialIncarnation; omega
    rw [initialCollectImported_contextBank_update bank dirFits flagFits]
    simp [distinct,unchanged,memory.flags stamp positive small id]

private theorem InitialScanMemory.erase {bits floor limit : ℕ} {book : InitialReportBook} {bank : ℕ → ℕ}
    (memory : InitialScanMemory bits floor limit book bank) (space : limit+3 ≤ 2^bits)
    (key id stamp : ℕ) (found : book.directory key = some stamp)
    (positive : 0 < stamp) (small : stamp ≤ limit) :
    InitialScanMemory bits floor limit (book.step (.eraseEdge key id))
      (Function.update bank (contextAddress bits (initialIncarnation bits stamp) (floor+id)) 1) := by
  have fits : initialIncarnation bits stamp < 2^bits := by unfold initialIncarnation; omega
  have dirFits : 2^bits-2 < 2^bits := by omega
  constructor
  · intro other
    have distinct : 2^bits-2 ≠ initialIncarnation bits stamp := by unfold initialIncarnation; omega
    rw [initialCollectImported_contextBank_update bank fits dirFits]
    simp [distinct,InitialReportBook.step,found,memory.directory other]
  · intro other otherPos otherSmall edge
    have otherFits : initialIncarnation bits other < 2^bits := by unfold initialIncarnation; omega
    rw [initialCollectImported_contextBank_update bank fits otherFits]
    by_cases eq : other = stamp
    · subst other
      by_cases same : edge = id
      · simp [same,InitialReportBook.step,found]
      · simp [same,Ne.symm same,InitialReportBook.step,found,memory.flags stamp positive small edge]
    · have separate : initialIncarnation bits other ≠ initialIncarnation bits stamp := by
        unfold initialIncarnation
        omega
      simp [eq,separate,InitialReportBook.step,found,memory.flags other otherPos otherSmall edge]

private theorem initialCollect_nextBook {book : InitialReportBook} {edit : PieceEdit}
    {rest : List PieceEdit} {final : List ExpanderPiece} (bounds : book.inBounds)
    (pending : applyPieceEdits (book.recover.map PieceBatch.checkpoint) (edit::rest) = some final) :
    (book.step edit).inBounds ∧
    applyPieceEdits ((book.step edit).recover.map PieceBatch.checkpoint) rest = some final := by
  refine ⟨initialCollectImported_InitialReportBook_step_bounds bounds edit,?_⟩
  simp only [applyPieceEdits] at pending
  cases h : applyPieceEdit (book.recover.map PieceBatch.checkpoint) edit with
  | none => simp [h] at pending
  | some next =>
    rw [initialCollectImported_InitialReportBook_recover_step bounds h,initialCollectImported_checkpoint_advance h]
    simpa [h] using pending

private theorem InitialCollectCursor.advance {entry childPC bits floor limit : ℕ} {rows : Graph}
    {book : InitialReportBook} {seen rest : List PieceEdit} {edit : PieceEdit}
    {final : List ExpanderPiece} {s t : InteractionState}
    (before : InitialCollectCursor entry childPC bits floor limit rows book seen (edit::rest) final s)
    (pc : t.machine.pc = entry) (live : t.machine.halted = false) (running : t.done = false)
    (slot : t.machine.nr 1 = s.machine.nr 1) (width : t.machine.nr 2 = s.machine.nr 2)
    (offset : t.machine.nr 56 = s.machine.nr 56) (stride : t.machine.nr 12 = s.machine.nr 12)
    (left : t.machine.nr 60 = s.machine.nr 60-pieceEditRecords edit)
    (cursor : t.machine.nr 28 = physicalChildCell s.machine
      (3*(rows.length-frameRecordCount (edit::rest)+pieceEditRecords edit)+1))
    (addressCtx index value : ℕ) (scratch : addressCtx < 2^bits-1) (privateCtx : addressCtx ≠ 1)
    (rootFits : 1 < 2^bits)
    (written : t.machine.nm = Function.update s.machine.nm (contextAddress bits addressCtx (floor+index)) value)
    (real : t.machine.rm = s.machine.rm) (dir : t.machine.nr 52 = 2^bits-2)
    (generation : t.machine.nr 53 = initialIncarnation bits (book.step edit).next)
    (one : t.machine.nr 9 = 1)
    (backupStart : t.machine.nr 51 = s.machine.nr 51) (rootStart : t.machine.nr 54 = s.machine.nr 54)
    (reportLength : t.machine.nr 55 = s.machine.nr 55)
    (cells : InitialScanMemory bits floor limit (book.step edit) t.machine.nm) :
    InitialCollectCursor entry childPC bits floor limit rows (book.step edit) (seen++[edit]) rest final t := by
  have base := before.cursor
  have rootMem (i : ℕ) :
      contextBankView t.machine.nm floor bits 1 i = contextBankView s.machine.nm floor bits 1 i := by
    rw [written,contextBankView,contextBankView,initialCollectImported_contextBank_update _ (by omega) rootFits]
    simp [Ne.symm privateCtx]
  have saved (i : ℕ) (hi : i < 3*rows.length+1) :
      t.machine.nm (initialReportCell bits floor (2^bits-1) i) = t.machine.nm (initialReportCell bits floor 1 i) := by
    rw [show t.machine.nm (initialReportCell bits floor 1 i) = s.machine.nm (initialReportCell bits floor 1 i)
      from rootMem (childDataCell i),← before.backup i hi,written,initialReportCell,
      initialCollectImported_contextBank_update _ (by omega) (by omega)]
    simp [show 2^bits-1 ≠ addressCtx by omega,initialReportCell]
  have buffer : readOutput (activeChildState t.machine childPC) = rows := by
    rw [← base.buffer]
    have natEq : (activeChildState t.machine childPC).nm = (activeChildState s.machine childPC).nm := by
      funext i
      simpa only [activeChildState,slot,width,offset,base.slot,base.width,base.offset] using rootMem (childDataCell i)
    have realEq : (activeChildState t.machine childPC).rm = (activeChildState s.machine childPC).rm := by
      simp only [activeChildState,slot,width,offset,real]
    simp only [readOutput,natEq,realEq]
  obtain ⟨wellFormed,validRest⟩ := initialCollect_nextBook before.bounds before.pending
  have capacity : (book.step edit).next+frameRecordCount rest ≤ limit+1 := by
    have bound := before.capacity
    cases edit with
    | remove key => simp only [InitialReportBook.step,frameRecordCount,List.map_cons,List.sum_cons,pieceEditRecords] at *; omega
    | eraseEdge key id =>
      cases found : book.directory key <;> simp only [InitialReportBook.step,found,frameRecordCount,
        List.map_cons,List.sum_cons,pieceEditRecords] at * <;> omega
    | create key parents edges =>
      simp only [InitialReportBook.step,frameRecordCount,List.map_cons,List.sum_cons,pieceEditRecords] at *
      omega
  refine ⟨initialCollectImported_frameCursor_advance base pc live running buffer slot width offset stride left cursor,
    ?_,capacity,wellFormed,validRest,dir,generation,one,backupStart.trans before.backupStart,
    rootStart.trans before.rootStart,reportLength.trans before.reportLength,saved,cells⟩
  simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,← before.processed]

private theorem initialCollect_step (P pre post removePre removePost erasePre erasePost birthPre birthPost : OnlineProgram)
    (endScan childPC bits floor limit n m T : ℕ) (ε : ℝ) (G rows : Graph)
    (S : Strategy) (ω : BucketTape) (book : InitialReportBook) (seen rest : List PieceEdit)
    (edit : PieceEdit) (final : List ExpanderPiece) (s : InteractionState)
    (parser : P = pre++(schedulerEditDispatchCode pre.length endScan removePre.length erasePre.length birthPre.length).map .core++post)
    (remove : P = removePre++(initialRemoval removePre.length pre.length).map .core++removePost)
    (erase : P = erasePre++(initialErase erasePre.length pre.length).map .core++erasePost)
    (birth : P = birthPre++(initialCreation birthPre.length pre.length).map .core++birthPost)
    (space : limit+4 ≤ 2^bits)
    (ready : InitialCollectCursor pre.length childPC bits floor limit rows book seen (edit::rest) final s) :
    ∃ ticks ≤ 8*bits+54,
      let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
      t = {s with machine := t.machine,work := s.work+ticks} ∧
      InitialCollectCursor pre.length childPC bits floor limit rows (book.step edit) (seen++[edit]) rest final t ∧
      t.machine.nr 59 = s.machine.nr 59 ∧ t.machine.rm = s.machine.rm ∧
      (∀ a, (a % 2^bits < 2^bits-2-limit ∨ a < floor) → t.machine.nm a = s.machine.nm a) := by
  let run := onlineStep P n m 0 T ε G false S ω
  let i := rows.length-frameRecordCount (edit::rest)
  let parse := 2+(if scanEditTag edit = 2 then 14 else 8)+
    (if scanEditTag edit = 0 then 4 else if scanEditTag edit = 1 then 6 else 10)
  let q := run^[parse] s
  obtain ⟨parsed,qLive,dispatch,key,count,nat,real,control,payload⟩ :=
    initialCollectImported_initialScan_dispatch P pre post endScan removePre.length erasePre.length birthPre.length
      childPC bits 1 floor n m T ε G rows S ω edit rest s parser ready.cursor
  have running : q.done = false := (congrArg InteractionState.done parsed).trans ready.cursor.running
  have qBits : q.machine.nr 2 = bits := (control 2 (by decide)).trans ready.cursor.width
  have qFloor : q.machine.nr 56 = floor := (control 56 (by decide)).trans ready.cursor.offset
  have qDir : q.machine.nr 52 = 2^bits-2 := (control 52 (by decide)).trans ready.directory
  have qGeneration : q.machine.nr 53 = initialIncarnation bits book.next :=
    (control 53 (by decide)).trans ready.generation
  have stampBound : book.next ≤ limit := by
    have more := initialCollectImported_frameRecordCount_positive edit rest
    have bounded := ready.capacity
    omega
  have directoryFits : 2^bits-2 < 2^bits-1 := by omega
  have notRoot : 2^bits-2 ≠ 1 := by omega
  have complete (ticks editedCtx field value : ℕ)
      (cost : ticks+parse ≤ 8*bits+54) (fits : editedCtx < 2^bits-1) (separated : 1 < editedCtx)
      (highCtx : 2^bits-2-limit ≤ editedCtx)
      (status : let t := run^[ticks] q; t = {q with machine := t.machine,work := q.work+ticks})
      (atLoop : (run^[ticks] q).machine.pc = pre.length)
      (alive : (run^[ticks] q).machine.halted = false)
      (keep : ∀ j, j ∈ ([1,2,9,12,51,52,54,55,56,59,60] : List ℕ) →
        (run^[ticks] q).machine.nr j = q.machine.nr j)
      (next : (run^[ticks] q).machine.nr 28 = physicalChildCell s.machine (3*(i+pieceEditRecords edit)+1))
      (updated : (run^[ticks] q).machine.nr 53 = initialIncarnation bits (book.step edit).next)
      (memory : (run^[ticks] q).machine.nm = Function.update s.machine.nm (contextAddress bits editedCtx (floor+field)) value)
      (realBank : (run^[ticks] q).machine.rm = q.machine.rm)
      (maps : InitialScanMemory bits floor limit (book.step edit) (run^[ticks] q).machine.nm) :
      ∃ total ≤ 8*bits+54,
        let t := run^[total] s
        t = {s with machine := t.machine,work := s.work+total} ∧
        InitialCollectCursor pre.length childPC bits floor limit rows (book.step edit) (seen++[edit]) rest final t ∧
        t.machine.nr 59 = s.machine.nr 59 ∧ t.machine.rm = s.machine.rm ∧
        (∀ a, (a % 2^bits < 2^bits-2-limit ∨ a < floor) → t.machine.nm a = s.machine.nm a) := by
    refine ⟨ticks+parse,cost,?_⟩
    dsimp only
    rw [Function.iterate_add_apply]
    refine ⟨?_,ready.advance atLoop alive ((congrArg InteractionState.done status).trans running)
      ((keep 1 (by decide)).trans (control 1 (by decide)))
      ((keep 2 (by decide)).trans (control 2 (by decide)))
      ((keep 56 (by decide)).trans (control 56 (by decide)))
      ((keep 12 (by decide)).trans (control 12 (by decide))) ((keep 60 (by decide)).trans count)
      next editedCtx field value fits (by omega) (by omega) memory (realBank.trans real)
      ((keep 52 (by decide)).trans qDir) updated ((keep 9 (by decide)).trans ((control 9 (by decide)).trans ready.one))
      ((keep 51 (by decide)).trans (control 51 (by decide))) ((keep 54 (by decide)).trans (control 54 (by decide)))
      ((keep 55 (by decide)).trans (control 55 (by decide))) maps,
      (keep 59 (by decide)).trans (control 59 (by decide)),realBank.trans real,?_⟩
    · have parsedStatus : q = {s with machine := q.machine,work := s.work+parse} := parsed
      rw [status]
      have work := congrArg InteractionState.work parsedStatus
      have base : {q with machine := (run^[ticks] q).machine,work := s.work+parse+ticks} =
          {s with machine := (run^[ticks] q).machine,work := s.work+parse+ticks} := by
        generalize (run^[ticks] q).machine = ram
        rw [parsedStatus]
      rw [show q.work = s.work+parse from work,base]
      simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
    · intro a low
      rw [memory]
      apply Function.update_of_ne
      intro same
      rw [same] at low
      rcases low with residue | address
      · rw [initialCollectImported_initialReport_residue _ _ _ (by omega)] at residue
        omega
      · exact (not_lt_of_ge ((Nat.le_add_right floor field).trans (initialCollectImported_le_contextAddress _ _ _))) address
  cases edit with
  | remove name =>
    have ran := initialCollectImported_initialRemoval_online P removePre removePost pre.length n m T ε G S ω q remove dispatch qLive running
    dsimp only at ran
    have nameAt : q.machine.nr 27 = name := key
    rw [qBits,qFloor,qDir,nameAt,nat] at ran
    obtain ⟨status,atLoop,alive,root,width,memory,realBank,keep⟩ := ran
    have maps := ready.cells.put (by omega) name none (book.step (.remove name)) rfl rfl
    change InitialScanMemory bits floor limit (book.step (.remove name))
      (Function.update s.machine.nm (contextAddress bits (2^bits-2) (floor+name)) 0) at maps
    rw [← memory] at maps
    exact complete (4*bits+14) (2^bits-2) name 0 (by dsimp [parse,scanEditTag]; omega)
      directoryFits (by omega) (by omega) status atLoop alive
      (by intro j member; simp at member; rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
          <;> first | exact root | exact width | exact width.trans qBits.symm | exact keep _ (by decide) (by decide))
      ((keep 28 (by decide) (by decide)).trans payload)
      ((keep 53 (by decide) (by decide)).trans qGeneration) memory realBank maps
  | eraseEdge name id =>
    have now : ∃ stamp, book.directory name = some stamp := by
      have task := ready.pending
      simp only [applyPieceEdits] at task
      cases result : applyPieceEdit (book.recover.map PieceBatch.checkpoint) (.eraseEdge name id) with
      | none => simp [result] at task
      | some updated => exact initialCollectImported_InitialReportBook_erase_stamp result
    obtain ⟨stamp,found⟩ := now
    have stampPositive : 0 < stamp := by
      have stamps := initialCollectImported_InitialReportBook_positive_stamps seen
      rw [← ready.processed] at stamps
      exact stamps.2 _ _ found
    have seenStamp := ready.bounds.2.1 name stamp found
    have occupied : stamp ≤ limit := by omega
    have observed : q.machine.nm (contextAddress bits (2^bits-2) (floor+name)) =
        initialIncarnation bits stamp := by
      rw [nat,ready.cells.directory,found]
      rfl
    have ran := initialCollectImported_initialErase_online P erasePre erasePost pre.length n m T ε G S ω q erase dispatch qLive running
    dsimp only at ran
    have nameAt : q.machine.nr 27 = name := key
    rw [qBits,qFloor,qDir,nameAt,payload.1,observed,nat] at ran
    obtain ⟨status,atLoop,alive,root,width,memory,realBank,keep⟩ := ran
    have maps := ready.cells.erase (by omega) name id stamp found stampPositive occupied
    rw [← memory] at maps
    have bounded : initialIncarnation bits stamp < 2^bits-1 := by unfold initialIncarnation; omega
    have different : initialIncarnation bits stamp ≠ 1 := by unfold initialIncarnation; omega
    exact complete (8*bits+24) (initialIncarnation bits stamp) id 1 (by dsimp [parse,scanEditTag]; omega)
      bounded (by unfold initialIncarnation; omega) (by unfold initialIncarnation; omega) status atLoop alive
      (by intro j member; simp at member; rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
          <;> first | exact root | exact width | exact width.trans qBits.symm | exact keep _ (by decide) (by decide))
      ((keep 28 (by decide) (by decide)).trans payload.2)
      (by simpa [InitialReportBook.step,found] using (keep 53 (by decide) (by decide)).trans qGeneration)
      memory realBank maps
  | create name parents edges =>
    have ran := initialCollectImported_initialCreation_online P birthPre birthPost pre.length n m T ε G S ω q birth dispatch qLive running
      ((control 9 (by decide)).trans ready.one)
    dsimp only at ran
    have nameAt : q.machine.nr 27 = name := key
    rw [qBits,qFloor,qDir,nameAt,nat,qGeneration,payload.1,payload.2.1,payload.2.2] at ran
    obtain ⟨status,atLoop,alive,afterPayload,afterBirth,memory,realBank,keep⟩ := ran
    have next : physicalChildCell s.machine (3*(i+2)+1)+
          (parents.length+edges.length)*(3*(2*2^bits)) =
        physicalChildCell s.machine (3*(i+pieceEditRecords (.create name parents edges))+1) := by
      have index : 3*(i+pieceEditRecords (.create name parents edges))+1 =
          (3*(i+2)+1)+3*(parents.length+edges.length) := by simp only [pieceEditRecords]; omega
      calc
        _ = physicalChildCell s.machine (3*(i+2)+1)+(3*(parents.length+edges.length))*(2*2^bits) := by ring
        _ = _ := by rw [← ready.cursor.width,← initialCollectImported_physicalChildCell_add,← index]
    have generation : initialIncarnation bits book.next-1 = initialIncarnation bits (book.step (.create name parents edges)).next := by
      simp [InitialReportBook.step,initialIncarnation]
      omega
    have maps := ready.cells.put (by omega) name (some book.next) (book.step (.create name parents edges)) rfl rfl
    change InitialScanMemory bits floor limit (book.step (.create name parents edges))
      (Function.update s.machine.nm (contextAddress bits (2^bits-2) (floor+name)) (initialIncarnation bits book.next)) at maps
    rw [← memory] at maps
    exact complete (8*bits+28) (2^bits-2) name (initialIncarnation bits book.next)
      (by dsimp [parse,scanEditTag]; omega) directoryFits (by omega) (by omega) status atLoop alive
      (by intro j member; simp at member; rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
          <;> exact keep _ (by decide) (by decide) (by decide) (by decide))
      (afterPayload.trans next) (afterBirth.trans generation) memory realBank maps

private theorem initialCollect_run (P pre post removePre removePost erasePre erasePost birthPre birthPost : OnlineProgram)
    (finish childPC bits floor limit n m T : ℕ) (ε : ℝ) (G rows : Graph)
    (S : Strategy) (ω : BucketTape) (edits : List PieceEdit)
    (final : List ExpanderPiece) (s : InteractionState)
    (parser : P = pre++(schedulerEditDispatchCode pre.length finish removePre.length erasePre.length birthPre.length).map .core++post)
    (remove : P = removePre++(initialRemoval removePre.length pre.length).map .core++removePost)
    (erase : P = erasePre++(initialErase erasePre.length pre.length).map .core++erasePost)
    (birth : P = birthPre++(initialCreation birthPre.length pre.length).map .core++birthPost)
    (space : limit+4 ≤ 2^bits)
    (ready : InitialCollectCursor pre.length childPC bits floor limit rows {} [] edits final s) :
    ∃ ticks ≤ (8*bits+54)*edits.length+2,
      let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
      let book := edits.foldl InitialReportBook.step {}
      t = {s with machine := t.machine,work := s.work+ticks} ∧
      t.machine.pc = finish ∧ t.machine.halted = false ∧
      t.machine.nr 1 = 1 ∧ t.machine.nr 2 = bits ∧ t.machine.nr 56 = floor ∧ t.machine.nr 12 = 2*2^bits ∧
      t.machine.nr 52 = 2^bits-2 ∧ t.machine.nr 53 = initialIncarnation bits book.next ∧
      t.machine.nr 9 = 1 ∧ t.machine.nr 51 = initialReportCell bits floor (2^bits-1) 0 ∧
      t.machine.nr 54 = initialReportCell bits floor 1 0 ∧ t.machine.nr 55 = rows.length ∧
      (∀ i < 3*rows.length+1,
        t.machine.nm (initialReportCell bits floor (2^bits-1) i) = t.machine.nm (initialReportCell bits floor 1 i)) ∧
      InitialScanMemory bits floor limit book t.machine.nm ∧
      book.recover.map PieceBatch.checkpoint = final ∧ book.inBounds ∧ book.next ≤ limit+1 ∧
      t.machine.nr 59 = s.machine.nr 59 ∧ t.machine.rm = s.machine.rm ∧
      (∀ a, (a % 2^bits < 2^bits-2-limit ∨ a < floor) → t.machine.nm a = s.machine.nm a) := by
  let run := onlineStep P n m 0 T ε G false S ω
  let advance (state : InitialReportBook × List PieceEdit) (edit : PieceEdit) :=
    (state.1.step edit,state.2++[edit])
  let Inv (state : InitialReportBook × List PieceEdit) (left : List PieceEdit) (q : InteractionState) :=
    InitialCollectCursor pre.length childPC bits floor limit rows state.1 state.2 left final q ∧
      q = {s with machine := q.machine,work := q.work} ∧
      q.machine.nr 59 = s.machine.nr 59 ∧ q.machine.rm = s.machine.rm ∧
      (∀ a, (a % 2^bits < 2^bits-2-limit ∨ a < floor) → q.machine.nm a = s.machine.nm a)
  have one (state : InitialReportBook × List PieceEdit) (edit : PieceEdit) (rest : List PieceEdit)
      (q : InteractionState) (before : Inv state (edit::rest) q) :
      ∃ ticks ≤ 8*bits+54, Inv (advance state edit) rest (run^[ticks] q) := by
    obtain ⟨ticks,cost,status,next,allocation,real,low⟩ := initialCollect_step P pre post removePre removePost erasePre erasePost
      birthPre birthPost finish childPC bits floor limit n m T ε G rows S ω state.1 state.2 rest edit final q
      parser remove erase birth space before.1
    exact ⟨ticks,cost,next,by rw [status,before.2.1],allocation.trans before.2.2.1,
      real.trans before.2.2.2.1,fun a small => (low a small).trans (before.2.2.2.2 a small)⟩
  obtain ⟨ticks,bound,finished,status,allocation,real,low⟩ := initialCollectImported_scheduler_consume_edit_frame_with run advance Inv
    (fun _ => 8*bits+54) one ({},[]) edits s ⟨ready,rfl,rfl,rfl,fun _ _ => rfl⟩
  let q := run^[ticks] s
  have folded (initial : InitialReportBook × List PieceEdit) (tail : List PieceEdit) :
      (tail.foldl advance initial).1 = tail.foldl InitialReportBook.step initial.1 := by
    induction tail generalizing initial with
    | nil => rfl
    | cons edit rest ih => exact ih (advance initial edit)
  rw [show (edits.foldl advance ({},[])).1 = edits.foldl InitialReportBook.step {} from folded _ _] at finished
  have halt := initialCollectImported_initialCollect_finish P pre post finish removePre.length erasePre.length birthPre.length n m T
    ε G S ω q parser finished.cursor.pc finished.cursor.live finished.cursor.running (by simpa [frameRecordCount] using finished.cursor.count)
  refine ⟨2+ticks,?_,?_⟩
  · have sum (xs : List PieceEdit) : (xs.map fun _ => 8*bits+54).sum = (8*bits+54)*xs.length := by
      induction xs with
      | nil => simp
      | cons x tail ih =>
        rw [List.map_cons,List.sum_cons,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]
    rw [sum] at bound
    omega
  · dsimp only
    rw [Function.iterate_add_apply,halt]
    have pending := finished.pending
    simp only [applyPieceEdits,Option.some.injEq] at pending
    refine ⟨?_,rfl,finished.cursor.live,finished.cursor.slot,finished.cursor.width,finished.cursor.offset,finished.cursor.stride,
      finished.directory,finished.generation,finished.one,finished.backupStart,finished.rootStart,
      finished.reportLength,finished.backup,finished.cells,pending,finished.bounds,
      by simpa [frameRecordCount] using finished.capacity,allocation,real,low⟩
    -- Each recorded segment increments the physical work by its iteration count.
    have work : q.work = s.work+ticks := by
      exact onlineStep_live_work P n m 0 T ε G false S ω s ticks
        finished.cursor.running finished.cursor.live
    have unchanged : q = {s with machine := q.machine,work := q.work} := status
    have total : q.work+2 = s.work+(2+ticks) := by omega
    simp only [total]
    generalize {q.machine with pc := finish,nr := Function.update q.machine.nr 8 0} = ram
    rw [unchanged]

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction
open private initialReportCell from Definitions.hex_f4.hex_75.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialBackup
open private initialIncarnation from Definitions.hex_ca.hex_90.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialCollect
open private initialRemoval from Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram
open private initialErase from Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram
open private initialCreation from Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram

theorem solution :
  ∀ (P pre post removePre removePost erasePre erasePost birthPre birthPost : OnlineProgram)
    (finish childPC bits floor limit n m T : ℕ) (ε : ℝ) (G rows : Graph)
    (S : Strategy) (ω : BucketTape) (edits : List PieceEdit)
    (final : List ExpanderPiece) (s : InteractionState)
    (parser : P = pre++(schedulerEditDispatchCode pre.length finish removePre.length erasePre.length birthPre.length).map .core++post)
    (remove : P = removePre++(initialRemoval removePre.length pre.length).map .core++removePost)
    (erase : P = erasePre++(initialErase erasePre.length pre.length).map .core++erasePost)
    (birth : P = birthPre++(initialCreation birthPre.length pre.length).map .core++birthPost)
    (space : limit+4 ≤ 2^bits)
    (ready : InitialCollectCursor pre.length childPC bits floor limit rows {} [] edits final s),
    ∃ ticks ≤ (8*bits+54)*edits.length+2,
      let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
      let book := edits.foldl InitialReportBook.step {}
      t = {s with machine := t.machine,work := s.work+ticks} ∧
      t.machine.pc = finish ∧ t.machine.halted = false ∧
      t.machine.nr 1 = 1 ∧ t.machine.nr 2 = bits ∧ t.machine.nr 56 = floor ∧ t.machine.nr 12 = 2*2^bits ∧
      t.machine.nr 52 = 2^bits-2 ∧ t.machine.nr 53 = initialIncarnation bits book.next ∧
      t.machine.nr 9 = 1 ∧ t.machine.nr 51 = initialReportCell bits floor (2^bits-1) 0 ∧
      t.machine.nr 54 = initialReportCell bits floor 1 0 ∧ t.machine.nr 55 = rows.length ∧
      (∀ i < 3*rows.length+1,
        t.machine.nm (initialReportCell bits floor (2^bits-1) i) = t.machine.nm (initialReportCell bits floor 1 i)) ∧
      InitialScanMemory bits floor limit book t.machine.nm ∧
      book.recover.map PieceBatch.checkpoint = final ∧ book.inBounds ∧ book.next ≤ limit+1 ∧
      t.machine.nr 59 = s.machine.nr 59 ∧ t.machine.rm = s.machine.rm ∧
      (∀ a, (a % 2^bits < 2^bits-2-limit ∨ a < floor) → t.machine.nm a = s.machine.nm a) :=
  @initialCollect_run

#print axioms solution
