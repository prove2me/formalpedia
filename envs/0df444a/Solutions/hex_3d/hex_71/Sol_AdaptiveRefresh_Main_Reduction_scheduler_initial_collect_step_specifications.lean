-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.scheduler_initial_collect_step_specifications
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-16T12:10:33.532379+00:00
-- url     : https://prove2.me/submissions/aca3b925-b655-4f48-a41b-53b11ae6a3ee

import Definitions.hex_88.hex_ef.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialCollectSteps
import Theorems.hex_f3.hex_c1.Thm_AdaptiveRefresh_Main_Reduction_scheduler_initial_storage_specifications
import Theorems.hex_b4.hex_2a.Thm_AdaptiveRefresh_Main_Reduction_scheduler_prepass_execution_specifications
import Theorems.hex_9f.hex_25.Thm_AdaptiveRefresh_Main_Reduction_scheduler_edit_dispatch_specifications
import Theorems.hex_ae.hex_65.Thm_AdaptiveRefresh_Main_Reduction_scheduler_online_block_specifications
import Theorems.hex_b2.hex_f5.Thm_AdaptiveRefresh_Main_Reduction_child_compiler_specifications
import Theorems.hex_a4.hex_48.Thm_AdaptiveRefresh_Main_Reduction_scheduler_frame_normalization_specifications

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1050000
open VehicleRoutingSurvey.Routing


namespace AdaptiveRefresh.Main.Reduction

open private scanEditTag from Definitions.hex_88.hex_ef.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialCollectSteps
open private scanEditKey from Definitions.hex_88.hex_ef.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialCollectSteps
open private initialCreation from Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram
open private initialRemoval from Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram
open private initialDirectoryWrite from Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram
open private initialDirectoryValue from Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram
open private shiftPC from Definitions.hex_ef.hex_9f.Def_AdaptiveRefresh_Main_Reduction_InstructionBlocks

private theorem initialCollectImported_initialDirectoryWrite_online : (∀ (P pre post : OnlineProgram) (create : Bool)
    (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = pre++(initialDirectoryWrite pre.length create).map .core++post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false),
    let address := contextAddress (s.machine.nr 2) (s.machine.nr 52) (s.machine.nr 56+s.machine.nr 27)
    let ticks := (initialDirectoryValue create).length+4*s.machine.nr 2+12
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧
      t.machine.pc = pre.length+(initialDirectoryWrite pre.length create).length ∧ t.machine.halted = false ∧
      t.machine.nr 1 = s.machine.nr 1 ∧ t.machine.nr 2 = s.machine.nr 2 ∧ t.machine.nr 8 = 0 ∧
      t.machine.nm = Function.update s.machine.nm address (if create then s.machine.nr 53 else 0) ∧
      t.machine.rm = s.machine.rm ∧ (∀ j, 9 ≤ j → j ≠ 48 → t.machine.nr j = s.machine.nr j)) :=
  scheduler_initial_storage_specifications.2.1

private theorem initialCollectImported_schedulerSkipBirth_online : (∀ (P pre post : OnlineProgram) (again n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = embedCoreBlock pre skipBirthPayloadCode (.core (.jump again) :: post))
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false),
    let ticks := 4*s.machine.nr 2+13
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧ t.machine.pc = again ∧ t.machine.halted = false ∧
    t.machine.nr 28 = s.machine.nr 28+(s.machine.nr 10+s.machine.nr 11)*(3*(2*2^s.machine.nr 2)) ∧
    t.machine.nr 60 = s.machine.nr 60 ∧ t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧
    (∀ j, (j = 1 ∨ j = 2 ∨ 8 < j) → j ≠ 28 → t.machine.nr j = s.machine.nr j)) :=
  scheduler_prepass_execution_specifications.2.2.2.2.2.2.1

private theorem initialCollectImported_schedulerEditDispatch_empty : (∀ (pre post : List ArithmeticInstruction)
    (finish remove erase birth : ℕ) (s : ArithmeticState)
    (hp : s.pc = pre.length) (hl : s.halted = false) (empty : s.nr 60 = 0),
    let P := pre ++ schedulerEditDispatchCode pre.length finish remove erase birth ++ post
    (arithmeticStep P)^[2] s = {s with pc := finish,nr := Function.update s.nr 8 0}) :=
  scheduler_edit_dispatch_specifications.2.2.2.1

private theorem initialCollectImported_decodeEdits_frame_at : (∀ {fuel i : ℕ} {rows : Graph} {edit : PieceEdit}
    {rest : List PieceEdit} (decodes : decodeEdits (fuel+1) (rows.drop i) = some (edit::rest)),
    decodeEdits fuel (rows.drop (i+pieceEditRecords edit)) = some rest ∧
      match edit with
      | .remove key => ∃ row, rows[i]? = some row ∧ row.id = 0 ∧ row.u = key
      | .eraseEdge key edgeId => ∃ row, rows[i]? = some row ∧ row.id = 1 ∧
          row.u = key ∧ row.v = edgeId
      | .create key parents edges => ∃ row dims,
          rows[i]? = some row ∧ rows[i+1]? = some dims ∧ row.id = 2 ∧ row.u = key ∧
          dims.id = parents.length ∧ dims.u = edges.length) :=
  scheduler_edit_dispatch_specifications.2.2.2.2.2.2.1

private theorem initialCollectImported_schedulerAbsoluteCore_run : (∀ (leading trailing : OnlineProgram)
    (block : List ArithmeticInstruction) (n m T : ℕ) (ε : ℝ) (G : Graph)
    (S : Strategy) (ω : BucketTape) (s : InteractionState) (ticks : ℕ)
    (running : s.done = false)
    (live : ((arithmeticStep (List.replicate leading.length .halt ++ block))^[ticks]
      s.machine).halted = false),
    let q := (arithmeticStep (List.replicate leading.length .halt ++ block))^[ticks] s.machine
    (onlineStep (leading ++ block.map .core ++ trailing) n m 0 T ε G false S ω)^[ticks] s =
      {s with machine := q, work := s.work + ticks}) :=
  scheduler_online_block_specifications.1

private theorem initialCollectImported_schedulerEditDispatch_online : (∀ (pre post : OnlineProgram) (finish remove erase birth pc i n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (hp : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (more : 0 < s.machine.nr 60) (cursor : s.machine.nr 28 = physicalChildCell s.machine (3*i+1))
    (step : s.machine.nr 12 = 2*2^s.machine.nr 2) {e : Edge}
    (row : (readOutput (activeChildState s.machine pc))[i]? = some e) (tag : e.id ≤ 2)
    (hasBirth : e.id = 2 → ∃ dims, (readOutput (activeChildState s.machine pc))[i+1]? = some dims),
    let code := schedulerEditDispatchCode pre.length finish remove erase birth
    let P := pre ++ code.map OnlineInstruction.core ++ post
    let ticks := 2 + (if e.id = 2 then 14 else 8) + (if e.id = 0 then 4 else if e.id = 1 then 6 else 10)
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine, work := s.work+ticks} ∧
    t.machine.pc = (if e.id = 0 then remove else if e.id = 1 then erase else birth) ∧
    t.machine.halted = false ∧ t.machine.nr 27 = e.u ∧ t.machine.nr 15 = e.v ∧
    t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧
    (e.id < 2 → t.machine.nr 60 = s.machine.nr 60-1 ∧ t.machine.nr 28 = physicalChildCell s.machine (3*(i+1)+1)) ∧
    (∀ dims, (readOutput (activeChildState s.machine pc))[i+1]? = some dims → e.id = 2 →
      t.machine.nr 10 = dims.id ∧ t.machine.nr 11 = dims.u ∧
      t.machine.nr 60 = s.machine.nr 60-2-dims.id-dims.u ∧ t.machine.nr 28 = physicalChildCell s.machine (3*(i+2)+1)) ∧
    (∀ j, j ∉ ([8,10,11,13,15,27,28,60] : List ℕ) → t.machine.nr j = s.machine.nr j)) :=
  scheduler_online_block_specifications.2.2.2.1

private theorem initialCollectImported_onlineStep_core_fetch : (∀ (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (d : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) (op : ArithmeticInstruction)
    (hd : s.done = false) (hh : s.machine.halted = false)
    (hf : P[s.machine.pc]? = some (.core op)),
    onlineStep P n m b T ε G d S ω s = {s with
      machine := arithmeticStep (onlineCoreCode P) s.machine
      work := s.work+1}) :=
  child_compiler_specifications.2.2.2.2.2.2

private theorem initialCollectImported_frameRecordCount_positive : (∀ (edit : PieceEdit) (rest : List PieceEdit),
    frameRecordCount rest < frameRecordCount (edit :: rest)) :=
  scheduler_frame_normalization_specifications.2.2.2.1

private theorem initialCreation_online (P pre post : OnlineProgram) (again n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = pre++(initialCreation pre.length again).map .core++post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (one : s.machine.nr 9 = 1) :
    let ticks := 8*s.machine.nr 2+28
    let address := contextAddress (s.machine.nr 2) (s.machine.nr 52) (s.machine.nr 56+s.machine.nr 27)
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧
      t.machine.pc = again ∧ t.machine.halted = false ∧
      t.machine.nr 28 = s.machine.nr 28+(s.machine.nr 10+s.machine.nr 11)*(3*(2*2^s.machine.nr 2)) ∧
      t.machine.nr 53 = s.machine.nr 53-1 ∧
      t.machine.nm = Function.update s.machine.nm address (s.machine.nr 53) ∧ t.machine.rm = s.machine.rm ∧
      (∀ j, (j = 1 ∨ j = 2 ∨ 8 < j) → j ≠ 28 → j ≠ 48 → j ≠ 53 → t.machine.nr j = s.machine.nr j) := by
  let put := initialDirectoryWrite pre.length true
  let mark := pre++put.map OnlineInstruction.core
  let advance := mark++[.core (.natSub 53 53 9)]
  let rest := .core (.jump again)::post
  let k := 4*s.machine.nr 2+14
  let l := 4*s.machine.nr 2+13
  let run := onlineStep P n m 0 T ε G false S ω
  let q := run^[k] s
  let u : InteractionState := {q with
    machine := {q.machine with
      pc := advance.length
      nr := Function.update q.machine.nr 53 (s.machine.nr 53-1)}
    work := q.work+1}
  have skipLayout : P = embedCoreBlock advance skipBirthPayloadCode rest := by
    simpa [initialCreation,put,mark,advance,rest,embedCoreBlock,List.map_append,List.map_map,Function.comp_def,
      List.append_assoc,Nat.add_assoc] using layout
  have storeLayout : P = pre++put.map .core++([.core (.natSub 53 53 9)]++
      skipBirthPayloadCode.map (fun ins => .core (relocateBranch advance.length ins))++rest) := by
    simpa [advance,mark,embedCoreBlock,List.append_assoc] using skipLayout
  have storeRun := initialCollectImported_initialDirectoryWrite_online P pre _ true n m T ε G S ω s storeLayout pc live running
  dsimp only at storeRun
  have time : (initialDirectoryValue true).length+4*s.machine.nr 2+12 = k := by
    change 2+4*s.machine.nr 2+12 = 4*s.machine.nr 2+14
    omega
  rw [time] at storeRun
  obtain ⟨putStatus,qPc,qLive,slot,bits,_,mem,real,keep⟩ := storeRun
  have qRunning : q.done = false := (congrArg InteractionState.done putStatus).trans running
  have qAlive : q.machine.halted = false := qLive
  have qStamp : q.machine.nr 53 = s.machine.nr 53 := keep 53 (by decide) (by decide)
  have atSubtract : P[q.machine.pc]? = some (.core (.natSub 53 53 9)) := by
    rw [show q.machine.pc = mark.length by simpa [mark,put] using qPc,storeLayout,List.append_assoc]
    simp [mark,List.getElem?_append_right,List.length_append,List.length_map]
  have qOne : q.machine.nr 9 = 1 := (keep 9 (by decide) (by decide)).trans one
  have step : run q = u := by
    rw [show run q = _ from initialCollectImported_onlineStep_core_fetch P n m 0 T ε G false S ω q
      (.natSub 53 53 9) qRunning qLive atSubtract]
    have fetch : (onlineCoreCode P)[q.machine.pc]? = some (.natSub 53 53 9) := by
      rw [onlineCoreCode,List.getElem?_map,atSubtract]; rfl
    have pcAt : q.machine.pc = pre.length+put.length := qPc
    simp only [arithmeticStep,qAlive,Bool.false_eq_true,if_false,fetch]
    simp [u,advance,mark,pcAt,qOne,qStamp,Nat.add_assoc] <;> exact qAlive
  have uWidth : u.machine.nr 2 = s.machine.nr 2 := bits
  have ready := initialCollectImported_schedulerSkipBirth_online P advance post again n m T ε G S ω u skipLayout rfl qLive qRunning
  dsimp only at ready
  rw [uWidth] at ready
  obtain ⟨status,tPC,tLive,cursor,_,afterMem,afterReal,kept⟩ := ready
  have reaches : run^[8*s.machine.nr 2+28] s = run^[l] u := by
    rw [show 8*s.machine.nr 2+28 = l+(k+1) by dsimp [k,l]; omega,Function.iterate_add_apply run]
    have next : run^[k+1] s = u := by rw [Function.iterate_succ_apply']; exact step
    rw [next]
  dsimp only
  rw [reaches]
  refine ⟨?_,tPC,tLive,?_,?_,afterMem.trans mem,afterReal.trans real,?_⟩
  · rw [status]
    have qStatus : q = {s with machine := q.machine,work := s.work+k} := putStatus
    have total : s.work+k+1+l = s.work+(8*s.machine.nr 2+28) := by dsimp [k,l]; omega
    generalize (run^[l] u).machine = ram
    change {q with machine := ram,work := q.work+1+l} = _
    have qWork := congrArg InteractionState.work qStatus
    rw [show q.work = s.work+k from qWork,total]
    rw [qStatus]
  · have h : (run^[l] u).machine.nr 28 = u.machine.nr 28+
        (u.machine.nr 10+u.machine.nr 11)*(3*(2*2^s.machine.nr 2)) := cursor
    change (run^[l] u).machine.nr 28 = _
    rw [h]
    simp only [u,Function.update_of_ne (by decide : (28 : ℕ) ≠ 53),
      Function.update_of_ne (by decide : (10 : ℕ) ≠ 53),Function.update_of_ne (by decide : (11 : ℕ) ≠ 53)]
    rw [show q.machine.nr 28 = s.machine.nr 28 from keep 28 (by decide) (by decide),
        show q.machine.nr 10 = s.machine.nr 10 from keep 10 (by decide) (by decide),
        show q.machine.nr 11 = s.machine.nr 11 from keep 11 (by decide) (by decide)]
  · have h : (run^[l] u).machine.nr 53 = u.machine.nr 53 := kept 53 (by decide) (by decide)
    rw [h]
    simp [u]
  · intro j safe noCursor other noStamp
    refine (kept j safe noCursor).trans ?_
    have unchanged : u.machine.nr j = q.machine.nr j := Function.update_of_ne noStamp _ _
    rw [unchanged]
    rcases safe with rfl|rfl|large
    · exact slot
    · exact bits
    · exact keep j (by omega) other

private theorem initialRemoval_online (P pre post : OnlineProgram) (again n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = pre++(initialRemoval pre.length again).map .core++post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false) :
    let ticks := 4*s.machine.nr 2+14
    let address := contextAddress (s.machine.nr 2) (s.machine.nr 52) (s.machine.nr 56+s.machine.nr 27)
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧
      t.machine.pc = again ∧ t.machine.halted = false ∧ t.machine.nr 1 = s.machine.nr 1 ∧
      t.machine.nr 2 = s.machine.nr 2 ∧ t.machine.nm = Function.update s.machine.nm address 0 ∧
      t.machine.rm = s.machine.rm ∧ (∀ j, 9 ≤ j → j ≠ 48 → t.machine.nr j = s.machine.nr j) := by
  let head := pre++(initialDirectoryWrite pre.length false).map OnlineInstruction.core
  let run := onlineStep P n m 0 T ε G false S ω
  let k := 4*s.machine.nr 2+13
  let q := run^[k] s
  have linked : P = head++(.core (.jump again)::post) := by
    simpa [head,initialRemoval,List.map_append,List.append_assoc] using layout
  have storeRun :=
    initialCollectImported_initialDirectoryWrite_online P pre (.core (.jump again)::post) false n m T ε G S ω s linked pc live running
  dsimp only at storeRun
  have time : (initialDirectoryValue false).length+4*s.machine.nr 2+12 = k := by
    change 1+4*s.machine.nr 2+12 = 4*s.machine.nr 2+13
    omega
  rw [time] at storeRun
  obtain ⟨status,arrived,alive,slot,bits,_,mem,real,kept⟩ := storeRun
  have qRunning : q.done = false := (congrArg InteractionState.done status).trans running
  have fetch : P[q.machine.pc]? = some (.core (.jump again)) := by
    rw [show q.machine.pc = head.length by simpa [head] using arrived,linked]
    simp [List.getElem?_append_right]
  have core : (onlineCoreCode P)[q.machine.pc]? = some (.jump again) := by
    rw [onlineCoreCode,List.getElem?_map,fetch]; rfl
  have step : run q = {q with machine := {q.machine with pc := again},work := q.work+1} := by
    rw [show run q = _ from initialCollectImported_onlineStep_core_fetch P n m 0 T ε G false S ω q (.jump again) qRunning alive fetch]
    have qAlive : q.machine.halted = false := alive
    simp [arithmeticStep,qAlive,core]
  dsimp only
  rw [show 4*s.machine.nr 2+14 = k+1 from rfl,Function.iterate_succ_apply']
  have same : onlineStep P n m 0 T ε G false S ω ((onlineStep P n m 0 T ε G false S ω)^[k] s) = _ := step
  rw [same]
  refine ⟨?_,rfl,alive,slot,bits,mem,real,kept⟩
  rw [show q = _ from status]
  simp [k,Nat.add_assoc]

private theorem initialScan_dispatch (P pre post : OnlineProgram)
    (finish remove erase birth childPC bits root floor n m T : ℕ)
    (ε : ℝ) (G rows : Graph) (S : Strategy) (ω : BucketTape)
    (edit : PieceEdit) (rest : List PieceEdit) (s : InteractionState)
    (layout : P = pre++(schedulerEditDispatchCode pre.length finish remove erase birth).map .core++post)
    (ready : SchedulerFrameCursor pre.length childPC bits root floor rows (edit::rest) s) :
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
          t.machine.nr 28 = physicalChildCell s.machine (3*(i+2)+1)) := by
  let i := rows.length-frameRecordCount (edit::rest)
  have decoded : ∃ fuel, decodeEdits (fuel+1) (rows.drop i) = some (edit::rest) := by
    obtain ⟨fuel,h⟩ := ready.decodes
    cases fuel with
    | zero => cases eq : rows.drop i <;> simp [i,eq,decodeEdits] at h
    | succ fuel => exact ⟨fuel,h⟩
  obtain ⟨fuel,next⟩ := decoded
  have fields := (initialCollectImported_decodeEdits_frame_at next).2
  have stride : s.machine.nr 12 = 2*2^s.machine.nr 2 := by rw [ready.stride,ready.width]
  have count : 0 < s.machine.nr 60 := by rw [ready.count]; exact (Nat.zero_le _).trans_lt (initialCollectImported_frameRecordCount_positive edit rest)
  have parse (e : Edge) (atRow : rows[i]? = some e) (bounded : e.id ≤ 2)
      (dims : e.id = 2 → ∃ d, rows[i+1]? = some d) :=
    initialCollectImported_schedulerEditDispatch_online pre post finish remove erase birth childPC i n m T ε G S ω s
      ready.pc ready.live ready.running count ready.cursor stride (by rwa [ready.buffer]) bounded (by rwa [ready.buffer])
  cases edit with
  | remove key =>
    obtain ⟨e,row,tag,eKey⟩ := fields
    have executed := parse e row (by omega) (by omega)
    dsimp only at executed
    rw [← layout,tag] at executed
    obtain ⟨status,pc,live,keyAt,_,mem,real,short,_,keep⟩ := executed
    exact ⟨status,live,pc,keyAt.trans eKey,(short (by decide)).1,mem,real,keep,(short (by decide)).2⟩
  | eraseEdge key id =>
    obtain ⟨e,row,tag,eKey,edge⟩ := fields
    have executed := parse e row (by omega) (by omega)
    dsimp only at executed
    rw [← layout,tag] at executed
    obtain ⟨status,pc,live,keyAt,idAt,mem,real,short,_,keep⟩ := executed
    exact ⟨status,live,pc,keyAt.trans eKey,(short (by decide)).1,mem,real,keep,
      idAt.trans edge,(short (by decide)).2⟩
  | create key parents edges =>
    obtain ⟨e,d,row,dims,tag,eKey,parentsAt,edgesAt⟩ := fields
    have executed := parse e row (by omega) (fun _ => ⟨d,dims⟩)
    dsimp only at executed
    rw [← layout,tag] at executed
    obtain ⟨status,pc,live,keyAt,_,mem,real,_,long,keep⟩ := executed
    obtain ⟨labelCount,edgeCount,left,cursor⟩ := long d (by rwa [ready.buffer]) rfl
    refine ⟨status,live,pc,keyAt.trans eKey,?_,mem,real,keep,
      labelCount.trans parentsAt,edgeCount.trans edgesAt,cursor⟩
    change ((onlineStep P n m 0 T ε G false S ω)^[26] s).machine.nr 60 = _
    have leftAt : ((onlineStep P n m 0 T ε G false S ω)^[26] s).machine.nr 60 = _ := left
    rw [leftAt,parentsAt,edgesAt,pieceEditRecords]
    omega

private theorem initialCollect_finish (P pre post : OnlineProgram)
    (finish remove erase birth n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy)
    (ω : BucketTape) (s : InteractionState)
    (layout : P = pre++(schedulerEditDispatchCode pre.length finish remove erase birth).map .core++post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (empty : s.machine.nr 60 = 0) :
    (onlineStep P n m 0 T ε G false S ω)^[2] s =
      {s with machine := {s.machine with pc := finish,nr := Function.update s.machine.nr 8 0},work := s.work+2} := by
  let pad := List.replicate pre.length ArithmeticInstruction.halt
  let block := schedulerEditDispatchCode pre.length finish remove erase birth
  have atPad : s.machine.pc = pad.length := by simpa [pad] using pc
  have execute := initialCollectImported_schedulerEditDispatch_empty pad [] finish remove erase birth s.machine atPad live empty
  simp only [pad,List.length_replicate,List.append_nil,block] at execute
  have survives : ((arithmeticStep (pad++block))^[2] s.machine).halted = false := by
    rw [execute]
    exact live
  have online := initialCollectImported_schedulerAbsoluteCore_run pre post block n m T ε G S ω s 2 running survives
  simpa only [← layout,block,pad,execute] using online

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction
open private scanEditTag from Definitions.hex_88.hex_ef.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialCollectSteps
open private scanEditKey from Definitions.hex_88.hex_ef.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialCollectSteps
open private initialCreation from Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram
open private initialRemoval from Definitions.hex_5b.hex_41.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialReportProgram

theorem solution :
  (∀ (P pre post : OnlineProgram) (again n m T : ℕ)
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
      (∀ j, (j = 1 ∨ j = 2 ∨ 8 < j) → j ≠ 28 → j ≠ 48 → j ≠ 53 → t.machine.nr j = s.machine.nr j)) ∧
  (∀ (P pre post : OnlineProgram) (again n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = pre++(initialRemoval pre.length again).map .core++post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false),
    let ticks := 4*s.machine.nr 2+14
    let address := contextAddress (s.machine.nr 2) (s.machine.nr 52) (s.machine.nr 56+s.machine.nr 27)
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧
      t.machine.pc = again ∧ t.machine.halted = false ∧ t.machine.nr 1 = s.machine.nr 1 ∧
      t.machine.nr 2 = s.machine.nr 2 ∧ t.machine.nm = Function.update s.machine.nm address 0 ∧
      t.machine.rm = s.machine.rm ∧ (∀ j, 9 ≤ j → j ≠ 48 → t.machine.nr j = s.machine.nr j)) ∧
  (∀ (P pre post : OnlineProgram)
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
          t.machine.nr 28 = physicalChildCell s.machine (3*(i+2)+1))) ∧
  (∀ (P pre post : OnlineProgram)
    (finish remove erase birth n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy)
    (ω : BucketTape) (s : InteractionState)
    (layout : P = pre++(schedulerEditDispatchCode pre.length finish remove erase birth).map .core++post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (empty : s.machine.nr 60 = 0),
    (onlineStep P n m 0 T ε G false S ω)^[2] s =
      {s with machine := {s.machine with pc := finish,nr := Function.update s.machine.nr 8 0},work := s.work+2}) :=
  ⟨@initialCreation_online, @initialRemoval_online, @initialScan_dispatch, @initialCollect_finish⟩

#print axioms solution
