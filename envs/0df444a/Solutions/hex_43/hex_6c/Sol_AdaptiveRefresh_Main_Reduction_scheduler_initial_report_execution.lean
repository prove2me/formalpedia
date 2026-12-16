-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.scheduler_initial_report_execution
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-16T13:33:52.041636+00:00
-- url     : https://prove2.me/submissions/d5645139-d360-4956-ba23-d81dc2d46299

import Definitions.hex_dc.hex_cb.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReplayInput
import Theorems.hex_2e.hex_f8.Thm_AdaptiveRefresh_Main_Reduction_scheduler_initial_backup_specifications
import Theorems.hex_26.hex_45.Thm_AdaptiveRefresh_Main_Reduction_scheduler_initial_collect_specifications
import Theorems.hex_e1.hex_78.Thm_AdaptiveRefresh_Main_Reduction_scheduler_initial_emission_specifications
import Theorems.hex_2c.hex_07.Thm_AdaptiveRefresh_Main_Reduction_scheduler_initial_emit_cursor_specifications
import Theorems.hex_91.hex_61.Thm_AdaptiveRefresh_Main_Reduction_scheduler_initial_normalization_specifications
import Theorems.hex_6b.hex_dd.Thm_AdaptiveRefresh_Main_Reduction_scheduler_initial_birth_packet_specifications
import Theorems.hex_64.hex_21.Thm_AdaptiveRefresh_Main_Reduction_scheduler_initial_emit_field_specifications
import Theorems.hex_d4.hex_81.Thm_AdaptiveRefresh_Main_Reduction_scheduler_initial_restore_specifications
import Theorems.hex_5d.hex_5c.Thm_AdaptiveRefresh_Main_Reduction_scheduler_packed_row_specifications
import Theorems.hex_19.hex_79.Thm_AdaptiveRefresh_Main_Reduction_scheduler_memory_kernel_specifications
import Theorems.hex_5f.hex_4d.Thm_AdaptiveRefresh_Main_Reduction_piece_batch_specifications

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

universe bundle_u1

open private initialReportCell initialReportUnitRow from Definitions.hex_f4.hex_75.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialBackup
open private initialBackup initialRemoval initialErase initialCreation initialOutputSetup emitInitialBirth initialOutputFinish from Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram
open private initialIncarnation initialDirectoryWord from Definitions.hex_ca.hex_90.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialCollect
open private initialBirthsFrom from Definitions.hex_6d.hex_89.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialNormalization
open private initialReadEdge from Definitions.hex_92.hex_a1.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialEmitFields
open private initialBirthPacket from Definitions.hex_15.hex_29.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialBirthPacket

private theorem initialReportCell_stride : (∀ (bits floor slot i : ℕ),
    initialReportCell bits floor slot 0+(2*2^bits)*i = initialReportCell bits floor slot i) :=
  scheduler_initial_backup_specifications.2.2.1

private theorem initialReport_residue : (∀ (bits slot i : ℕ) (fits : slot < 2^bits),
    contextAddress bits slot i % 2^bits = slot) :=
  scheduler_initial_backup_specifications.2.2.2.1

private theorem initialReport_read_shadow : (∀ (s t : ArithmeticState) (childPC scratch : ℕ)
    (sameBits : t.nr 2 = s.nr 2) (sameFloor : t.nr 56 = s.nr 56)
    (root : s.nr 1 = 1) (readSlot : t.nr 1 = scratch)
    (copied : ∀ i < 3*s.nm (initialReportCell (s.nr 2) (s.nr 56) 1 0)+1,
      t.nm (initialReportCell (s.nr 2) (s.nr 56) scratch i) =
        s.nm (initialReportCell (s.nr 2) (s.nr 56) 1 i)),
    (readOutput (activeChildState t childPC)).map initialReportUnitRow =
      (readOutput (activeChildState s childPC)).map initialReportUnitRow) :=
  scheduler_initial_backup_specifications.2.2.2.2.1

private theorem initialBackup_online : (∀ (P pre post : OnlineProgram) (n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = embedCoreBlock pre initialBackup post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (root : s.machine.nr 1 = 1) (width : s.machine.nr 12 = 2*2^s.machine.nr 2)
    (cursor : s.machine.nr 28 = initialReportCell (s.machine.nr 2) (s.machine.nr 56) 1 1)
    (space : 3 ≤ 2^s.machine.nr 2),
    let ticks := 4*s.machine.nr 2+24+7*(3*s.machine.nr 60+1)
    let bits := s.machine.nr 2
    let floor := s.machine.nr 56
    let scratch := 2^bits-1
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧
      t.machine.pc = pre.length+initialBackup.length ∧ t.machine.halted = false ∧
      t.machine.nr 1 = 1 ∧ t.machine.nr 2 = bits ∧ t.machine.nr 12 = s.machine.nr 12 ∧
      t.machine.nr 56 = floor ∧ t.machine.nr 28 = s.machine.nr 28 ∧
      t.machine.nr 52 = scratch-1 ∧ t.machine.nr 53 = scratch-2 ∧ t.machine.nr 55 = s.machine.nr 60 ∧
      (∀ i < 3*s.machine.nr 60+1, t.machine.nm (initialReportCell bits floor scratch i) =
        s.machine.nm (initialReportCell bits floor 1 i)) ∧
      (∀ ctx < 2^bits, ctx ≠ scratch → ∀ i,
        t.machine.nm (contextAddress bits ctx (floor+i)) = s.machine.nm (contextAddress bits ctx (floor+i))) ∧
      t.machine.rm = s.machine.rm ∧
      t.machine.nr 9 = 1 ∧ t.machine.nr 51 = initialReportCell bits floor scratch 0 ∧
      t.machine.nr 54 = initialReportCell bits floor 1 0 ∧
      t.machine.nr 59 = s.machine.nr 59 ∧ t.machine.nr 60 = s.machine.nr 60 ∧
      (∀ a, (∀ i < 3*s.machine.nr 60+1, a ≠ initialReportCell bits floor scratch i) →
        t.machine.nm a = s.machine.nm a)) :=
  scheduler_initial_backup_specifications.2.2.2.2.2.2.2.2

private theorem schedulerInitialScratch_address : (∀ {bits scratch other : ℕ}
    (scratchFits : scratch < 2^bits) (otherFits : other < 2^bits) (distinct : scratch ≠ other)
    (a b : ℕ),
    contextAddress bits scratch a ≠ contextAddress bits other b) :=
  scheduler_initial_backup_specifications.2.1

private theorem firstReport_positiveStamps : (∀ (edits : List PieceEdit),
    let book : InitialReportBook := edits.foldl InitialReportBook.step {}
    0 < book.next ∧ ∀ key stamp, book.directory key = some stamp → 0 < stamp) :=
  scheduler_initial_normalization_specifications.2.2.1

private theorem firstReport_normalizedCorrect : (∀ {edits : List PieceEdit} {final : List ExpanderPiece}
    (valid : applyPieceEdits [] edits = some final),
    normalizedInitialEdits edits = initialSamplerEdits (edits.foldl advancePieceBatches [])) :=
  scheduler_initial_normalization_specifications.2.2.2.2.2.1

private theorem firstReport_birthsCorrect : (∀ (edits : List PieceEdit),
    let book := edits.foldl InitialReportBook.step {}
    (initialBirthsFrom 1 edits).filterMap book.emitBirth = normalizedInitialEdits edits) :=
  scheduler_initial_normalization_specifications.2.2.2.2.2.2

private theorem initialTriplet_eq : (∀ {a b : ℕ → ℕ} {dst stride : ℕ}
    (same : ∀ j < 3, a (dst+stride*j) = b (dst+stride*j)),
    initialReadEdge a dst stride = initialReadEdge b dst stride) :=
  scheduler_initial_birth_packet_specifications.1

private theorem initialPackets_decode : (∀ (packets : List InitialPacket) (fuel : ℕ)
    (enough : packets.length ≤ fuel),
    decodeEdits fuel (packets.flatMap InitialPacket.rows) = some (packets.map InitialPacket.edit)) :=
  scheduler_initial_emit_cursor_specifications.1

private theorem initialPackets_rows_ge_packets : (∀ (packets : List InitialPacket),
    packets.length ≤ (packets.flatMap InitialPacket.rows).length) :=
  scheduler_initial_emit_cursor_specifications.2.1

private theorem initialOutputSetup_online : (∀ (P pre post : OnlineProgram) (n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = embedCoreBlock pre initialOutputSetup post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (one : s.machine.nr 9 = 1),
    let r := Function.update (Function.update (Function.update (Function.update (Function.update (Function.update
      (Function.update s.machine.nr 8 0) 53 (s.machine.nr 52-1)) 60 (s.machine.nr 55))
      28 (s.machine.nr 51+s.machine.nr 12)) 30 (s.machine.nr 54+s.machine.nr 12)) 62 0) 1 (s.machine.nr 52+1)
    (onlineStep P n m 0 T ε G false S ω)^[7] s =
      {s with machine := {s.machine with pc := pre.length+initialOutputSetup.length,nr := r},work := s.work+7}) :=
  scheduler_initial_emit_field_specifications.2.1

private theorem initialOutputFinish_online : (∀ (P pre post : OnlineProgram) (replay n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = pre++(initialOutputFinish replay).map .core++post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false),
    let r := Function.update (Function.update (Function.update (Function.update (Function.update s.machine.nr
      28 (s.machine.nr 54+s.machine.nr 12)) 8 0) 60 (s.machine.nr 62)) 63 1) 1 1
    let q := {s.machine with pc := replay,nr := r,nm := Function.update s.machine.nm (s.machine.nr 54) (s.machine.nr 62)}
    (onlineStep P n m 0 T ε G false S ω)^[7] s = {s with machine := q,work := s.work+7}) :=
  scheduler_initial_restore_specifications.1

private theorem initialReportProof_physicalChildCell_add : (∀ (s : ArithmeticState) (i k : ℕ),
    physicalChildCell s (i+k) = physicalChildCell s i + k*(2*2^s.nr 2)) :=
  scheduler_packed_row_specifications.2.2.2.2.2.2.2.2.2.2.2.1

private theorem initialReportProof_le_contextAddress : (∀ (bits context address : ℕ),
    address ≤ contextAddress bits context address) :=
  scheduler_memory_kernel_specifications.{0, 0, 0, 0}.1

private theorem initialReportProof_contextAddress_injective : (∀ {bits c₁ c₂ a₁ a₂ : ℕ}
    (hc₁ : c₁ < 2 ^ bits) (hc₂ : c₂ < 2 ^ bits)
    (h : contextAddress bits c₁ a₁ = contextAddress bits c₂ a₂),
    c₁ = c₂ ∧ a₁ = a₂) :=
  scheduler_memory_kernel_specifications.{0, 0, 0, 0}.2.1

private theorem initialReportProof_contextBank_update : (∀ {A : Type bundle_u1} (bank : ℕ → A)
    {bits ctx address other : ℕ} (hctx : ctx < 2 ^ bits) (hOther : other < 2 ^ bits)
    (value : A) (i : ℕ),
    Function.update bank (contextAddress bits ctx address) value (contextAddress bits other i) =
      if other = ctx ∧ i = address then value else bank (contextAddress bits other i)) :=
  scheduler_memory_kernel_specifications.{bundle_u1, 0, 0, 0}.2.2.2.1

private theorem initialReportProof_pieceEditRecords_sum_of_decode : (∀ {fuel : ℕ} {rows : Graph} {edits : List PieceEdit}
    (h : decodeEdits fuel rows = some edits),
    (edits.map pieceEditRecords).sum = rows.length) :=
  piece_batch_specifications.2.2.2.2.2.2.2.2.2

private theorem firstReport_decodeUnitRows (fuel : ℕ) (rows : Graph) :
    decodeEdits fuel (rows.map unitRow) = decodeEdits fuel rows := by
  induction fuel generalizing rows with
  | zero => cases rows <;> rfl
  | succ fuel ih =>
    cases rows with
    | nil => rfl
    | cons r rs =>
      cases hid : r.id with
      | zero => simp [decodeEdits,unitRow,hid,ih]
      | succ i =>
        cases i with
        | zero => simp [decodeEdits,unitRow,hid,ih]
        | succ j =>
          cases j with
          | succ j => simp [decodeEdits,unitRow,hid]
          | zero =>
            cases rs with
            | nil => simp [decodeEdits,unitRow,hid]
            | cons dims records =>
              simp only [List.map_cons,decodeEdits,show (unitRow r).id = 2 from hid,hid,
                show (unitRow dims).id = dims.id by rfl,show (unitRow dims).u = dims.u by rfl,
                List.length_map,← List.map_drop,← List.map_take,List.map_map,ih] <;> rfl

private structure InitialReportBlocks (P : OnlineProgram) (entry replay : ℕ) where
  backupPre : OnlineProgram
  backupPost : OnlineProgram
  collectPre : OnlineProgram
  collectPost : OnlineProgram
  removePre : OnlineProgram
  removePost : OnlineProgram
  erasePre : OnlineProgram
  erasePost : OnlineProgram
  createPre : OnlineProgram
  createPost : OnlineProgram
  setupPre : OnlineProgram
  setupPost : OnlineProgram
  emitPre : OnlineProgram
  emitPost : OnlineProgram
  testPre : OnlineProgram
  testPost : OnlineProgram
  finishPre : OnlineProgram
  finishPost : OnlineProgram
  entryPC : backupPre.length = entry
  backup : P = embedCoreBlock backupPre initialBackup backupPost
  collectAfterBackup : collectPre.length = entry+initialBackup.length
  collect : P = collectPre++(schedulerEditDispatchCode collectPre.length setupPre.length
    removePre.length erasePre.length createPre.length).map .core++collectPost
  remove : P = removePre++(initialRemoval removePre.length collectPre.length).map .core++removePost
  erase : P = erasePre++(initialErase erasePre.length collectPre.length).map .core++erasePost
  create : P = createPre++(initialCreation createPre.length collectPre.length).map .core++createPost
  setup : P = embedCoreBlock setupPre initialOutputSetup setupPost
  emitAfterSetup : emitPre.length = setupPre.length+initialOutputSetup.length
  emit : P = emitPre++(schedulerEditDispatchCode emitPre.length finishPre.length emitPre.length
    emitPre.length testPre.length).map .core++emitPost
  test : P = testPre++(emitInitialBirth testPre.length emitPre.length).map .core++testPost
  finish : P = finishPre++(initialOutputFinish replay).map .core++finishPost

private def initialReportBlocks (pre post : OnlineProgram) (replay : ℕ) :
    InitialReportBlocks (pre++(schedulerInitialReportCode pre.length replay).map .core++post) pre.length replay := by
  let backup := (initialBackup.map (relocateBranch pre.length)).map OnlineInstruction.core
  let collectAt := pre.length+backup.length
  let removeAt := collectAt+(schedulerEditDispatchCode 0 0 0 0 0).length
  let remove := (initialRemoval removeAt collectAt).map OnlineInstruction.core
  let eraseAt := removeAt+remove.length
  let erase := (initialErase eraseAt collectAt).map OnlineInstruction.core
  let createAt := eraseAt+erase.length
  let create := (initialCreation createAt collectAt).map OnlineInstruction.core
  let setupAt := createAt+create.length
  let setup := initialOutputSetup.map OnlineInstruction.core
  let emitAt := setupAt+setup.length
  let testAt := emitAt+(schedulerEditDispatchCode 0 0 0 0 0).length
  let test := (emitInitialBirth testAt emitAt).map OnlineInstruction.core
  let finishAt := testAt+test.length
  let collect := (schedulerEditDispatchCode collectAt setupAt removeAt eraseAt createAt).map OnlineInstruction.core
  let emit := (schedulerEditDispatchCode emitAt finishAt emitAt emitAt testAt).map OnlineInstruction.core
  let finish := (initialOutputFinish replay).map OnlineInstruction.core
  let lc := pre++backup
  let lr := lc++collect
  let le := lr++remove
  let lb := le++erase
  let ls := lb++create
  let lo := ls++setup
  let lt := lo++emit
  let lf := lt++test
  have cl : lc.length = collectAt := by simp [lc,collectAt]
  have rl : lr.length = removeAt := by simp [lr,cl,removeAt,collect,schedulerEditDispatchCode]
  have el : le.length = eraseAt := by simp [le,rl,eraseAt]
  have bl : lb.length = createAt := by simp [lb,el,createAt]
  have sl : ls.length = setupAt := by simp [ls,bl,setupAt]
  have ol : lo.length = emitAt := by simp [lo,sl,emitAt]
  have tl : lt.length = testAt := by simp [lt,ol,testAt,emit,schedulerEditDispatchCode]
  have fl : lf.length = finishAt := by simp [lf,tl,finishAt]
  have linearlyPlaced : initialOutputSetup.map (relocateBranch ls.length) = initialOutputSetup := rfl
  have program : pre++(schedulerInitialReportCode pre.length replay).map .core++post =
      pre++backup++collect++remove++erase++create++setup++emit++test++finish++post := by
    simp [schedulerInitialReportCode,backup,collect,remove,erase,create,setup,emit,test,finish,
      collectAt,removeAt,eraseAt,createAt,setupAt,emitAt,testAt,finishAt,List.append_assoc]
  refine ⟨pre,collect++remove++erase++create++setup++emit++test++finish++post,
    lc,remove++erase++create++setup++emit++test++finish++post,
    lr,erase++create++setup++emit++test++finish++post,le,create++setup++emit++test++finish++post,
    lb,setup++emit++test++finish++post,ls,emit++test++finish++post,lo,test++finish++post,lt,finish++post,lf,post,
    rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change _ = pre++backup++(collect++remove++erase++create++setup++emit++test++finish++post)
    simpa only [List.append_assoc] using program
  · simp [cl,collectAt,backup]
  · rw [cl,sl,rl,el,bl]
    change _ = lc++collect++(remove++erase++create++setup++emit++test++finish++post)
    simpa only [lc,List.append_assoc] using program
  · rw [rl,cl]
    change _ = lr++remove++(erase++create++setup++emit++test++finish++post)
    simpa only [lr,lc,List.append_assoc] using program
  · rw [el,cl]
    change _ = le++erase++(create++setup++emit++test++finish++post)
    simpa only [le,lr,lc,List.append_assoc] using program
  · rw [bl,cl]
    change _ = lb++create++(setup++emit++test++finish++post)
    simpa only [lb,le,lr,lc,List.append_assoc] using program
  · simp only [embedCoreBlock,linearlyPlaced]
    change _ = ls++setup++(emit++test++finish++post)
    simpa only [ls,lb,le,lr,lc,List.append_assoc] using program
  · simp [ol,emitAt,sl,setup]
  · rw [ol,fl,tl]
    change _ = lo++emit++(test++finish++post)
    simpa only [lo,ls,lb,le,lr,lc,List.append_assoc] using program
  · rw [tl,ol]
    change _ = lt++test++(finish++post)
    simpa only [lt,lo,ls,lb,le,lr,lc,List.append_assoc] using program
  · change _ = lf++finish++post
    simpa only [lf,lt,lo,ls,lb,le,lr,lc,List.append_assoc] using program

private theorem initialOutput_read (s : ArithmeticState) (rows : Graph) (childPC : ℕ)
    (count : (activeChildState s childPC).nm 0 = rows.length)
    (written : ∀ i e, rows[i]? = some e →
      initialReadEdge s.nm (physicalChildCell s (3*i+1)) (2*2^s.nr 2) = e) :
    (readOutput (activeChildState s childPC)).map unitRow = rows := by
  apply List.ext_getElem?
  intro i
  by_cases inside : i < rows.length
  · let row := rows[i]
    have seen : rows[i]? = some row := List.getElem?_eq_getElem inside
    have rowFields := written i row seen
    rw [seen,readOutput,List.getElem?_map,List.getElem?_map,count,
      List.getElem?_eq_getElem (by simpa using inside)]
    have plus (j : ℕ) : physicalChildCell s (3*i+1)+j*(2*2^s.nr 2) = physicalChildCell s (3*i+1+j) :=
      (initialReportProof_physicalChildCell_add s _ _).symm
    have actual : unitRow ⟨(activeChildState s childPC).nm (3*i+1),
        (activeChildState s childPC).nm (3*i+2),(activeChildState s childPC).nm (3*i+3),
        (activeChildState s childPC).rm i⟩ = row := by
      rw [← rowFields]
      simp [unitRow,initialReadEdge,activeChildState,contextBankView,physicalChildCell,
        contextAddress,childDataCell] <;> (try ring) <;> trivial
    simpa [List.getElem_range] using actual
  · rw [List.getElem?_eq_none (by simp [readOutput,count]; omega),List.getElem?_eq_none (by omega)]

private theorem initialOutputFinish_replay (P pre post : OnlineProgram)
    (replay childPC bits floor limit stamp n m T : ℕ) (ε : ℝ) (G rows : Graph)
    (S : Strategy) (ω : BucketTape) (book : InitialReportBook) (packets : List InitialPacket)
    (pieces : List PieceBatch) (s : InteractionState)
    (layout : P = pre++(initialOutputFinish replay).map .core++post)
    (ready : InitialEmitCursor pre.length childPC bits floor limit rows book stamp packets [] (initialSamplerEdits pieces) s)
    (empty : s.machine.nm 0 = 0) (allocation : s.machine.nr 59 = 2) (fits : 1 < 2^bits)
    (registry : ∀ i, (∀ j, i ≠ 8*j+5) → contextBankView s.machine.nm floor bits 0 i = 0) :
    let t := (onlineStep P n m 0 T ε G false S ω)^[7] s
    SchedulerInitialReplayInput replay childPC bits floor pieces t ∧
      t = {s with machine := t.machine,work := s.work+7} ∧ t.machine.nr 63 = 1 ∧
      t.machine.rm = s.machine.rm ∧
      (∀ a, a ≠ initialReportCell bits floor 1 0 → t.machine.nm a = s.machine.nm a) := by
  have finished := initialOutputFinish_online P pre post replay n m T ε G S ω s layout ready.cursor.pc
    ready.cursor.live ready.cursor.running
  let t := (onlineStep P n m 0 T ε G false S ω)^[7] s
  dsimp only at finished
  change t = _ at finished
  let out := packets.flatMap InitialPacket.rows
  have status : t = {s with machine := t.machine,work := s.work+7} := by rw [finished]
  have slot : t.machine.nr 1 = 1 := by rw [finished]; simp
  have width : t.machine.nr 2 = bits := by rw [finished]; simpa using ready.cursor.width
  have offset : t.machine.nr 56 = floor := by rw [finished]; simpa using ready.cursor.offset
  have mem : t.machine.nm = Function.update s.machine.nm (initialReportCell bits floor 1 0) out.length := by
    rw [finished,ready.rootStart,ready.written.count]
  have control (r : ℕ) (safe : r ∉ ([1,8,28,60,63] : List ℕ)) : t.machine.nr r = s.machine.nr r := by
    rw [finished]
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at safe
    simp [safe.1,safe.2.1,safe.2.2.1,safe.2.2.2.1,safe.2.2.2.2]
  have data (i : ℕ) (e : Edge) (seen : out[i]? = some e) :
      initialReadEdge t.machine.nm (physicalChildCell t.machine (3*i+1)) (2*2^t.machine.nr 2) = e := by
    rw [show physicalChildCell t.machine (3*i+1) = initialReportCell bits floor 1 (3*i+1) by
      simp only [physicalChildCell,initialReportCell,slot,width,offset],width]
    refine (initialTriplet_eq fun j _ => ?_).trans (ready.written.stored i e seen)
    have address : initialReportCell bits floor 1 (3*i+1)+(2*2^bits)*j =
        initialReportCell bits floor 1 (3*i+1+j) := by
      simp only [initialReportCell,contextAddress,childDataCell]; ring
    rw [address,mem]
    apply Function.update_of_ne
    intro eq
    have index := (initialReportProof_contextAddress_injective fits fits eq).2
    simp only [childDataCell] at index
    omega
  have rootCount : (activeChildState t.machine childPC).nm 0 = out.length := by
    simp [activeChildState,contextBankView,slot,width,offset,mem,initialReportCell]
  have readable := initialOutput_read t.machine out childPC rootCount data
  have rawLen : (readOutput (activeChildState t.machine childPC)).length = out.length := by
    simpa only [List.length_map] using congrArg List.length readable
  have packetEdits : packets.map InitialPacket.edit = initialSamplerEdits pieces := by
    simpa only [initialBirthsFrom,List.filterMap_nil,List.append_nil] using ready.progress
  have decoded : let raw := readOutput (activeChildState t.machine childPC)
      decodeEdits raw.length raw = some (initialSamplerEdits pieces) := by
    dsimp only
    rw [← firstReport_decodeUnitRows,readable,rawLen,← packetEdits]
    exact initialPackets_decode packets out.length (initialPackets_rows_ge_packets packets)
  change SchedulerInitialReplayInput replay childPC bits floor pieces t ∧
    t = {s with machine := t.machine,work := s.work+7} ∧ t.machine.nr 63 = 1 ∧ t.machine.rm = s.machine.rm ∧ _
  refine ⟨⟨?_,?_,(congrArg InteractionState.done status).trans ready.cursor.running,slot,width,offset,?_,?_,?_,
    decoded,?_,?_,(control 59 (by decide)).trans allocation⟩,status,?_,by rw [finished],?_⟩
  · rw [finished]
  · rw [finished]; exact ready.cursor.live
  · exact (control 12 (by decide)).trans ready.cursor.stride
  · have writtenCount : t.machine.nr 60 = out.length := by
      have tally : t.machine.nr 60 = s.machine.nr 62 := by rw [finished] <;> rfl
      exact tally.trans ready.written.count
    exact writtenCount.trans rawLen.symm
  · have readCursor : t.machine.nr 28 = s.machine.nr 54+s.machine.nr 12 := by rw [finished]; simp
    rw [readCursor,ready.rootStart,ready.cursor.stride]
    simpa only [physicalChildCell,initialReportCell,width,offset,slot,Nat.mul_one] using initialReportCell_stride bits floor 1 1
  · rw [mem,Function.update_of_ne (show 0 ≠ initialReportCell bits floor 1 0 by
      simp [initialReportCell,contextAddress] <;> omega)]
    exact empty
  · intro i exclude
    rw [mem,contextBankView,initialReportCell,initialReportProof_contextBank_update _ fits (by positivity)]
    simpa [contextBankView] using registry i exclude
  · rw [finished]
    simp
  · intro a other
    rw [mem,Function.update_of_ne other]

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction
open private initialReportCell initialReportUnitRow from Definitions.hex_f4.hex_75.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialBackup
open private initialBackup initialRemoval initialErase initialCreation initialOutputSetup emitInitialBirth initialOutputFinish from Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram
open private initialIncarnation initialDirectoryWord from Definitions.hex_ca.hex_90.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialCollect
open private initialBirthsFrom from Definitions.hex_6d.hex_89.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialNormalization
open private initialReadEdge from Definitions.hex_92.hex_a1.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialEmitFields
open private initialBirthPacket from Definitions.hex_15.hex_29.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialBirthPacket

theorem solution (pre post : OnlineProgram)
    (replay childPC bits floor n m T : ℕ) (ε : ℝ) (G rows : Graph)
    (S : Strategy) (ω : BucketTape) (edits : List PieceEdit) (final : List ExpanderPiece)
    (s : InteractionState)
    (source : SchedulerFrameCursor pre.length childPC bits 1 floor rows edits s)
    (decoded : decodeEdits rows.length rows = some edits)
    (editsValid : applyPieceEdits [] edits = some final)
    (empty : SchedulerEmptyLedger s.machine)
    (space : rows.length+4 ≤ 2^bits) :
    let P := pre++(schedulerInitialReportCode pre.length replay).map .core++post
    let pieces := edits.foldl advancePieceBatches []
    ∃ ticks ≤ 4*bits+24+7*(3*rows.length+1)+((8*bits+54)*edits.length+2)+
        7+((edits.map fun e => (8*bits+60)*pieceEditRecords e).sum+2)+7,
      let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
      SchedulerInitialReplayInput replay childPC bits floor pieces t ∧
      t = {s with machine := t.machine,work := s.work+ticks} ∧ t.machine.nr 63 = 1 ∧
      t.machine.rm = s.machine.rm ∧
      (∀ j < 3*rows.length+1, t.machine.nm (initialReportCell bits floor (2^bits-1) j) =
        s.machine.nm (initialReportCell bits floor 1 j)) ∧
      (∀ j, (∀ i < 3*rows.length+1, j ≠ childDataCell i) →
        t.machine.nm (contextAddress bits 1 (floor+j)) = s.machine.nm (contextAddress bits 1 (floor+j))) ∧
      (∀ ctx < 2^bits-2-rows.length, 2 ≤ ctx → ∀ j,
        contextBankView t.machine.nm floor bits ctx j = 0 ∧
        contextBankView t.machine.rm floor bits ctx j = 0) ∧
      (∀ i < floor, t.machine.nm i = s.machine.nm i ∧ t.machine.rm i = s.machine.rm i) := by
  let P := pre++(schedulerInitialReportCode pre.length replay).map .core++post
  let run := onlineStep P n m 0 T ε G false S ω
  let blocks := initialReportBlocks pre post replay
  let limit := rows.length
  let shadow := 2^bits-1
  let pieces := edits.foldl advancePieceBatches []
  have count : frameRecordCount edits = rows.length := initialReportProof_pieceEditRecords_sum_of_decode decoded
  have sLeft : s.machine.nr 60 = rows.length := source.count.trans count
  have sCursor : s.machine.nr 28 = initialReportCell (s.machine.nr 2) (s.machine.nr 56) 1 1 := by
    simpa [count,physicalChildCell,initialReportCell,source.slot] using source.cursor
  have third : 3 ≤ 2^s.machine.nr 2 := by rw [source.width]; omega
  let backupTicks := 4*bits+24+7*(3*rows.length+1)
  let a := run^[backupTicks] s
  have backup := initialBackup_online P blocks.backupPre blocks.backupPost n m T ε G S ω s blocks.backup
    (source.pc.trans blocks.entryPC.symm) source.live source.running source.slot
    (by rw [source.width]; exact source.stride) sCursor third
  simp only [source.width,sLeft] at backup
  obtain ⟨asame,aPC,aLive,aSlot,aBits,aStride,aFloor,aCursor,aDir,aGen,aCount,saved,aOutside,aReal,
    aOne,aShadow,aRoot,aAllocation,aLeft,aFrame⟩ := backup
  rw [source.offset] at aFloor saved aOutside aShadow aRoot aFrame
  change a = {s with machine := a.machine,work := s.work+backupTicks} at asame
  change a.machine.nr 1 = 1 at aSlot
  change a.machine.nr 2 = bits at aBits
  change a.machine.nr 56 = floor at aFloor
  change a.machine.rm = s.machine.rm at aReal
  have aRunning : a.done = false := (congrArg InteractionState.done asame).trans source.running
  have rootBank (j : ℕ) : a.machine.nm (contextAddress bits 1 (floor+childDataCell j)) =
      s.machine.nm (contextAddress bits 1 (floor+childDataCell j)) := by
    exact aOutside 1 (by omega) (by omega) (childDataCell j)
  have aRows : readOutput (activeChildState a.machine childPC) = rows := by
    rw [← source.buffer]
    simp only [readOutput,rootBank,activeChildState,contextBankView,aSlot,aBits,aFloor,
      source.slot,source.width,source.offset,aReal]
  have aCells : InitialScanMemory bits floor limit {} a.machine.nm := by
    constructor
    · intro key
      rw [aOutside (2^bits-2) (by omega) (by omega)]
      have h := (empty.fresh (2^bits-2) (by rw [source.width]; omega) (by omega) key).1
      simpa [contextBankView,source.width,source.offset,initialDirectoryWord] using h
    · intro stamp positive bounded id
      have lower : 2 ≤ initialIncarnation bits stamp := by unfold initialIncarnation; dsimp [limit] at bounded; omega
      have upper : initialIncarnation bits stamp < 2^bits-1 := by unfold initialIncarnation; omega
      rw [aOutside _ (by omega) (by omega)]
      have h := (empty.fresh (initialIncarnation bits stamp) (by rw [source.width]; omega) lower id).1
      simpa [contextBankView,source.width,source.offset] using h
  have prepared : InitialCollectCursor blocks.collectPre.length childPC bits floor limit rows {} [] edits final a := by
    refine ⟨⟨by rw [blocks.collectAfterBackup,← blocks.entryPC]; exact aPC,aLive,aRunning,aRows,aSlot,aBits,
      aFloor,aStride.trans source.stride,aLeft.trans count.symm,?_,source.decodes⟩,
      rfl,by simp [limit,count,Nat.add_comm],by simp [InitialReportBook.inBounds],
      by simpa [InitialReportBook.recover] using editsValid,?_,?_,aOne,aShadow,aRoot,aCount,?_,aCells⟩
    · rw [aCursor,source.cursor]
      simp [physicalChildCell,aSlot,aBits,aFloor,source.slot,source.width,source.offset]
    · rw [aDir]; omega
    · rw [aGen]; simp [initialIncarnation]; omega
    · intro j hj
      exact (saved j hj).trans (aOutside 1 (by omega) (by omega) (childDataCell j)).symm
  obtain ⟨collectTicks,collectCost,csame,cPC,cLive,cSlot,cBits,cFloor,cStride,cDir,_,cOne,cShadow,cRoot,cLength,
      cSaved,cCells,_,cBounds,cStamps,cAllocation,cReal,cLow⟩ :=
    scheduler_initial_collect_specifications P blocks.collectPre blocks.collectPost blocks.removePre blocks.removePost blocks.erasePre
      blocks.erasePost blocks.createPre blocks.createPost blocks.setupPre.length childPC bits floor limit n m T
      ε G rows S ω edits final a blocks.collect blocks.remove blocks.erase blocks.create space prepared
  let c := run^[collectTicks] a
  let book := edits.foldl InitialReportBook.step {}
  change c = {a with machine := c.machine,work := a.work+collectTicks} at csame
  change c.machine.nr 2 = bits at cBits
  change c.machine.nr 56 = floor at cFloor
  change c.machine.nr 12 = 2*2^bits at cStride
  change c.machine.nr 52 = 2^bits-2 at cDir
  change c.machine.rm = a.machine.rm at cReal
  change c.machine.nr 55 = rows.length at cLength
  change c.machine.nr 51 = initialReportCell bits floor shadow 0 at cShadow
  change c.machine.nr 54 = initialReportCell bits floor 1 0 at cRoot
  change c.machine.nr 59 = a.machine.nr 59 at cAllocation
  change a.machine.nr 59 = s.machine.nr 59 at aAllocation
  have cRunning : c.done = false := (congrArg InteractionState.done csame).trans aRunning
  let e := run^[7] c
  have setup := initialOutputSetup_online P blocks.setupPre blocks.setupPost n m T ε G S ω c
    blocks.setup cPC cLive cRunning cOne
  dsimp only at setup
  change e = _ at setup
  have eMemory : e.machine.nm = c.machine.nm := by rw [setup]
  have eReal : e.machine.rm = c.machine.rm := by rw [setup]
  have ePC : e.machine.pc = blocks.emitPre.length := by rw [setup,blocks.emitAfterSetup]
  have eBits : e.machine.nr 2 = bits := by rw [setup]; simpa using cBits
  have eFloor : e.machine.nr 56 = floor := by rw [setup]; simpa using cFloor
  have eSlot : e.machine.nr 1 = shadow := by rw [setup]; simp [shadow,cDir]; omega
  have eStride : e.machine.nr 12 = 2*2^bits := by
    rw [setup]; simpa using cStride
  have rootLow (i : ℕ) : contextAddress bits 1 i % 2^bits < 2^bits-2-limit := by
    rw [initialReport_residue _ _ _ (by omega)]; dsimp [limit]; omega
  have cOriginal (j : ℕ) : c.machine.nm (initialReportCell bits floor 1 j) =
      s.machine.nm (initialReportCell bits floor 1 j) :=
    (cLow _ (Or.inl (rootLow _))).trans (aOutside 1 (by omega) (by omega) (childDataCell j))
  have eSaved (j : ℕ) (inside : j < 3*s.machine.nm (initialReportCell (s.machine.nr 2) (s.machine.nr 56) 1 0)+1) :
      e.machine.nm (initialReportCell bits floor shadow j) = s.machine.nm (initialReportCell bits floor 1 j) := by
    have len : s.machine.nm (initialReportCell bits floor 1 0) = rows.length := by
      rw [← source.buffer]
      simp [readOutput,activeChildState,contextBankView,initialReportCell,source.slot,source.width,source.offset]
    rw [source.width,source.offset,len] at inside
    rw [eMemory]
    exact (cSaved j inside).trans (cOriginal j)
  let shadowRows := readOutput (activeChildState e.machine childPC)
  have sameRows : shadowRows.map unitRow = rows.map unitRow := by
    rw [← source.buffer]
    exact initialReport_read_shadow s.machine e.machine childPC shadow (eBits.trans source.width.symm)
      (eFloor.trans source.offset.symm) source.slot eSlot (by simpa [source.width,source.offset] using eSaved)
  have sameLength : shadowRows.length = rows.length := by
    simpa only [List.length_map] using congrArg List.length sameRows
  have shadowDecoded : decodeEdits shadowRows.length shadowRows = some edits := by
    rw [← firstReport_decodeUnitRows,sameRows,sameLength,firstReport_decodeUnitRows]
    exact decoded
  have emitReady : InitialEmitCursor blocks.emitPre.length childPC bits floor limit shadowRows book 1 []
      edits (initialSamplerEdits pieces) e := by
    refine ⟨⟨ePC,by rw [setup]; exact cLive,by rw [setup]; exact cRunning,rfl,eSlot,eBits,eFloor,eStride,
      ?_,?_,⟨shadowRows.length,?_⟩⟩,?_,⟨?_,?_,by simp⟩,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [setup]; simp [cLength,count]
    · have readCursor : e.machine.nr 28 = c.machine.nr 51 + c.machine.nr 12 := by rw [setup]; simp
      rw [readCursor,cShadow,cStride,count,sameLength,Nat.sub_self,Nat.mul_zero,Nat.zero_add]
      simpa only [physicalChildCell,initialReportCell,eBits,eFloor,eSlot,Nat.mul_one] using
        initialReportCell_stride bits floor shadow 1
    · simpa [count,sameLength] using shadowDecoded
    · rw [setup]; exact cCells
    · rw [setup]; simp
    · rw [setup]
      simpa [cRoot,cStride] using initialReportCell_stride bits floor 1 1
    · simpa [book,pieces,firstReport_birthsCorrect,firstReport_normalizedCorrect editsValid]
    · rw [setup]; simp [cDir,initialIncarnation] <;> omega
    · rw [setup]; simpa using cDir
    · rw [setup]; simpa using cRoot
    · rw [setup]; simpa using cOne
    · simp [limit,count,Nat.add_comm]
    · simp [count,sameLength]
  have legal (key stamp : ℕ) (found : book.directory key = some stamp) : 0 < stamp ∧ stamp ≤ limit := by
    have positive := (firstReport_positiveStamps edits).2 key stamp found
    have before := cBounds.2.1 key stamp found
    omega
  obtain ⟨emitTicks,emitCost,_,_,fsame,fAllocation,fReal,fFrame,fReady⟩ :=
    scheduler_initial_emission_specifications P blocks.emitPre blocks.emitPost blocks.testPre blocks.testPost blocks.finishPre.length
      childPC bits floor limit n m T ε G shadowRows S ω book edits _ e 1 [] blocks.emit blocks.test space legal emitReady
  let f := run^[emitTicks] e
  change f = {e with machine := f.machine,work := e.work+emitTicks} at fsame
  change f.machine.nr 59 = e.machine.nr 59 at fAllocation
  change f.machine.rm = e.machine.rm at fReal
  have frame (j : ℕ) (outside : ∀ i < 3*rows.length+1, j ≠ initialReportCell bits floor 1 i) :
      f.machine.nm j = c.machine.nm j := by
    exact (fFrame j (by simpa only [sameLength] using outside)).trans (congrFun eMemory j)
  have distinct (ctx j : ℕ) (fits : ctx < 2^bits) (other : ctx ≠ 1) (i : ℕ) :
      contextAddress bits ctx j ≠ initialReportCell bits floor 1 i :=
    schedulerInitialScratch_address fits (by omega) other _ _
  have zeroApart (i : ℕ) : 0 ≠ initialReportCell bits floor 1 i := by
    simpa [contextAddress] using distinct 0 0 (by positivity) (by decide) i
  have fZero : f.machine.nm 0 = 0 :=
    (frame 0 (fun i _ => zeroApart i)).trans
      ((cLow _ (Or.inl (by simp; dsimp [limit]; omega))).trans
        ((aFrame 0 (fun i _ => by simp [initialReportCell,contextAddress,shadow]; omega)).trans empty.count))
  have fBank (j : ℕ) (exclude : ∀ i, j ≠ 8*i+5) : contextBankView f.machine.nm floor bits 0 j = 0 := by
    unfold contextBankView
    rw [frame _ (fun i _ => distinct 0 _ (by positivity) (by decide) i),
      cLow _ (Or.inl (by rw [initialReport_residue _ _ _ (by positivity)]; dsimp [limit]; omega)),
      aOutside 0 (by positivity) (by dsimp [shadow]; omega)]
    simpa [contextBankView,source.offset,source.width] using empty.bank j exclude
  have fNext : f.machine.nr 59 = 2 := by
    rw [fAllocation,setup]
    simpa [cAllocation,aAllocation,empty.allocation]
  obtain ⟨ready,tsame,tag,tReal,tFrame⟩ := initialOutputFinish_replay P blocks.finishPre blocks.finishPost
    replay childPC bits floor limit _ n m T ε G shadowRows S ω book _ pieces f blocks.finish
    fReady fZero fNext (by omega) fBank
  let t := run^[7] f
  change t = {f with machine := t.machine,work := f.work+7} at tsame
  change t.machine.rm = f.machine.rm at tReal
  refine ⟨7+(emitTicks+(7+(collectTicks+backupTicks))),by omega,?_⟩
  simp only [Function.iterate_add_apply]
  refine ⟨ready,?_,tag,?_,?_,?_,?_,?_⟩
  · change t = {s with machine := t.machine,work := s.work+(7+(emitTicks+(7+(collectTicks+backupTicks))))}
    rw [tsame,fsame,setup,csame,asame]
    simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  · exact tReal.trans (fReal.trans (eReal.trans (cReal.trans aReal)))
  · intro j inside
    have original : j < 3*s.machine.nm (initialReportCell (s.machine.nr 2) (s.machine.nr 56) 1 0)+1 := by
      have len : s.machine.nm (initialReportCell bits floor 1 0) = rows.length := by
        rw [← source.buffer]
        simp [readOutput,activeChildState,contextBankView,initialReportCell,source.slot,source.width,source.offset]
      simpa [source.width,source.offset,len] using inside
    have apart := distinct shadow (floor+childDataCell j) (by dsimp [shadow]; omega) (by dsimp [shadow]; omega)
    exact (tFrame _ (apart 0)).trans ((fFrame _ (fun i _ => apart i)).trans (eSaved j original))
  · intro j excluded
    have apart (i : ℕ) (hi : i < 3*rows.length+1) :
        contextAddress bits 1 (floor+j) ≠ initialReportCell bits floor 1 i := by
      intro eq
      exact excluded i hi (Nat.add_left_cancel (initialReportProof_contextAddress_injective (by omega) (by omega) eq).2)
    exact (tFrame _ (apart 0 (by omega))).trans ((frame _ apart).trans
      ((cLow (contextAddress bits 1 (floor+j)) (Or.inl (rootLow (floor+j)))).trans
        (aOutside 1 (by omega) (by omega) j)))
  · intro ctx high child j
    have fits : ctx < 2^bits := by omega
    have original := empty.fresh ctx (by rwa [source.width]) child j
    rw [source.width,source.offset] at original
    have sameKey : ∀ i, contextAddress bits ctx (floor+j) ≠ initialReportCell bits floor 1 i :=
      distinct ctx _ fits (by omega)
    constructor
    · unfold contextBankView
      rw [tFrame _ (sameKey 0),frame _ (fun i _ => sameKey i),
        cLow _ (Or.inl (by rwa [initialReport_residue _ _ _ fits])),aOutside ctx fits (by dsimp [shadow]; omega)]
      exact original.1
    · unfold contextBankView
      rw [tReal,fReal,eReal,cReal,aReal]
      exact original.2
  · intro i below
    have apart (ctx j : ℕ) : i ≠ initialReportCell bits floor ctx j := by
      have bound : floor ≤ initialReportCell bits floor ctx j := by
        unfold initialReportCell
        exact (Nat.le_add_right floor _).trans (initialReportProof_le_contextAddress bits ctx (floor+childDataCell j))
      omega
    refine ⟨(tFrame i (apart 1 0)).trans ((frame i (fun j _ => apart 1 j)).trans
      ((cLow i (.inr below)).trans (aFrame i (fun j _ => apart shadow j)))),?_⟩
    rw [tReal,fReal,eReal,cReal,aReal]

#print axioms solution
