-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.scheduler_child_compiler_specifications
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-15T23:27:42.341109+00:00
-- url     : https://prove2.me/submissions/c3aec38b-3641-44d7-aaf0-a28262e8c69a

import Definitions.hex_40.hex_8b.Def_AdaptiveRefresh_Main_Reduction_SchedulerCompiler
import Theorems.hex_b2.hex_f5.Thm_AdaptiveRefresh_Main_Reduction_child_compiler_specifications
import Theorems.hex_06.hex_80.Thm_AdaptiveRefresh_Main_Reduction_child_memory_specifications
import Theorems.hex_74.hex_25.Thm_AdaptiveRefresh_Main_Reduction_scheduler_store_log_specifications

set_option autoImplicit false
open VehicleRoutingSurvey.Routing

open private plainHooks contextAccessBlock width blocks childBody returnTargets from Definitions.hex_40.hex_8b.Def_AdaptiveRefresh_Main_Reduction_SchedulerCompiler

namespace AdaptiveRefresh.Main.Reduction

private theorem compilerImported_onlineStep_uniform_fetch : (∀ (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (d : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) (dst : ℕ)
    (hd : s.done = false) (hh : s.machine.halted = false)
    (h : P[s.machine.pc]? = some (.uniform dst)),
    let x := ω s.history.2.2.length
    onlineStep P n m b T ε G d S ω s = {s with
      machine := {s.machine with
        pc := s.machine.pc+1
        rr := Function.update s.machine.rr dst x}
      work := s.work+1
      history := (s.history.1, s.history.2.1, s.history.2.2 ++ [x])}) :=
  child_compiler_specifications.2.2.2.2.2.1

private theorem compilerImported_childContextMemoryCode_online : (∀ (leading trailing : OnlineProgram) (bank store : Bool)
    (address value n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool) (S : Strategy)
    (ω : ℕ → ℝ) (s : InteractionState) (hp : s.machine.pc = leading.length)
    (hd : s.done = false) (hl : s.machine.halted = false)
    (hc : s.machine.nr 1 < 2 ^ s.machine.nr 2),
    let block := childContextMemoryCode bank store address value
    let ticks := 4*s.machine.nr 2+13
    let t := (onlineStep (embedCoreBlock leading block trailing) n m b T ε G dec S ω)^[ticks] s
    t = {s with machine := t.machine, work := s.work+ticks} ∧
    t.machine.pc = leading.length + block.length ∧
    activeChildState t.machine 1 =
      arithmeticStep [childMemoryOp bank store address value] (activeChildState s.machine 0) ∧
    ChildRunFrame s.machine t.machine ∧ t.machine.nr 40 = s.machine.nr 40 ∧
    (∀ i < ticks, let q := (onlineStep (embedCoreBlock leading block trailing) n m b T ε G dec S ω)^[i] s
      leading.length ≤ q.machine.pc ∧ q.machine.pc < leading.length+block.length)) :=
  child_memory_specifications.2.2.2.2.2.2.2.2

private theorem compilerImported_ledgerLogAddress_succ : (∀ (b offset i : ℕ),
    ledgerLogAddress b offset (i+1) = ledgerLogAddress b offset i + 8*2^b) :=
  scheduler_store_log_specifications.1

private theorem compilerImported_ChildLogSegment_single : (∀ {s t : ArithmeticState} (ready : ChildLogConfigured s)
    (bank : Bool) (address : ℕ) (cursor : t.nr 40 = s.nr 40+s.nr 41)
    (written : t.nm (s.nr 40) = 2*address+(if bank then 1 else 0)),
    ChildLogSegment s t [(bank,address)]) :=
  scheduler_store_log_specifications.2.2.2.2.2.2.2.2.1

private theorem compilerImported_ChildLogSegment_empty : (∀ {s t : ArithmeticState}
    (ready : ChildLogConfigured s) (cursor : t.nr 40 = s.nr 40),
    ChildLogSegment s t []) :=
  scheduler_store_log_specifications.2.2.2.2.2.2.2.1

private theorem compilerImported_ChildLogConfigured_preserve : (∀ {s t : ArithmeticState}
    (ready : ChildLogConfigured s) (h : ChildRunFrame s t), ChildLogConfigured t) :=
  scheduler_store_log_specifications.2.2.2.1

private theorem compilerImported_ChildRunFrame_trans : (∀ {s t u : ArithmeticState}
    (a : ChildRunFrame s t) (b : ChildRunFrame t u), ChildRunFrame s u) :=
  child_memory_specifications.2.2.2.2.2.2.1

private theorem compilerImported_appendStoreLog_online : (∀ (pre post : OnlineProgram) (bank : Bool) (address i pc n m b T : ℕ)
    (ε : ℝ) (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (hp : s.machine.pc = pre.length) (hl : s.machine.halted = false) (hd : s.done = false)
    (positive : 0 < s.machine.nr 1) (fits : s.machine.nr 1 < 2^s.machine.nr 2)
    (cursor : s.machine.nr 40 = ledgerLogAddress (s.machine.nr 2) (s.machine.nr 56) i)
    (stride : s.machine.nr 41 = 8*2^s.machine.nr 2),
    let P := embedCoreBlock pre (appendStoreLogCode bank address) post
    let t := (onlineStep P n m b T ε G dec S ω)^[5] s
    t = {s with machine := t.machine,work := s.work+5} ∧
      t.machine.pc = pre.length+5 ∧
      t.machine.nr 40 = ledgerLogAddress (s.machine.nr 2) (s.machine.nr 56) (i+1) ∧
      t.machine.nm = Function.update s.machine.nm (s.machine.nr 40)
        (2*s.machine.nr (childReg address)+(if bank then 1 else 0)) ∧
      activeChildState t.machine pc = activeChildState s.machine pc ∧ ChildRunFrame s.machine t.machine ∧
      (∀ j < 5, let q := (onlineStep P n m b T ε G dec S ω)^[j] s
        pre.length ≤ q.machine.pc ∧ q.machine.pc < pre.length+5)) :=
  scheduler_store_log_specifications.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem compilerImported_childPauseCode_correct {P : OnlineProgram} {n m b T : ℕ} {ε : ℝ}
    {G : Graph} {dec : Bool} {S : Strategy} {ω : ℕ → ℝ} {s : InteractionState}
    {returnPC coordinator : ℕ}
    (hd : s.done = false) (hh : s.machine.halted = false)
    (h0 : P[s.machine.pc]? = some (.core (.natConst 54 returnPC)))
    (h1 : P[s.machine.pc + 1]? = some (.core (.jump coordinator))) :
    (onlineStep P n m b T ε G dec S ω)^[2] s =
      {s with
        machine := {s.machine with pc := coordinator, nr := Function.update s.machine.nr 54 returnPC}
        work := s.work + 2} := by
  simp [Function.iterate_succ_apply', onlineStep, arithmeticStep, List.getElem?_map, hd, hh, h0, h1]

private theorem op_length (entry : ℕ → ℕ) (coordinator pc : ℕ) (op : OnlineInstruction) :
    (schedulerChildOp entry coordinator pc op).length = width op := by
  cases op with
  | core op => cases op <;> simp [width,schedulerChildOp,contextAccessBlock,compileChildOp]
  | _ => simp [width,schedulerChildOp,compileChildOp,childPauseCode,virtualReadCode]

theorem schedulerChildEntry_mono (start : ℕ) (P : OnlineProgram) : Monotone (schedulerChildEntry start P) := by
  intro i j ordered
  have taken : (P.take j).take i = P.take i := by rw [List.take_take,min_eq_left ordered]
  have split := List.take_append_drop i (P.take j)
  rw [taken] at split
  have count := congrArg (fun words : OnlineProgram => (words.map width).sum) split
  simp only [List.map_append,List.sum_append] at count
  unfold schedulerChildEntry
  omega

private theorem blocks_length (entry : ℕ → ℕ) (coord pc : ℕ) (ops : OnlineProgram) :
    (blocks entry coord pc ops).length = (ops.map width).sum := by
  induction ops generalizing pc with
  | nil => simp [blocks]
  | cons op rest ih =>
    simpa [blocks,List.mapIdx_cons,op_length,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
      using congrArg (width op + ·) (ih (pc+1))

theorem compiledSchedulerChild_sentinel (leading : OnlineProgram) (coord : ℕ)
    (P suffix : OnlineProgram) {pc : ℕ} (outside : P.length ≤ pc) :
    (compiledSchedulerChild leading coord P suffix)[schedulerChildEntry leading.length P pc]? =
      some (.core .halt) := by
  simp only [compiledSchedulerChild,schedulerChildEntry,List.take_of_length_le outside]
  rw [List.getElem?_append_left (by simp [blocks_length])]
  rw [List.getElem?_append_right (by simp [blocks_length])]
  simp [blocks_length]

theorem compiledSchedulerChild_block (leading trailing before after : OnlineProgram)
    (coord : ℕ) (op : OnlineInstruction) :
    let P := before ++ op :: after
    let entry := schedulerChildEntry leading.length P
    ∃ left right : OnlineProgram, left.length = entry before.length ∧
      compiledSchedulerChild leading coord P trailing =
        left ++ schedulerChildOp entry coord before.length op ++ right := by
  dsimp only
  let entry := schedulerChildEntry leading.length (before ++ op :: after)
  refine ⟨leading ++ blocks entry coord 0 before,
    blocks entry coord (before.length+1) after ++ [.core .halt] ++ trailing, ?_, ?_⟩
  · simp [blocks_length,schedulerChildEntry]
  · simp [compiledSchedulerChild,blocks,List.mapIdx_append,entry,List.append_assoc,
      Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]

theorem compiledSchedulerChild_memory_step (leading trailing before after : OnlineProgram)
    (coord address value : ℕ) (bank store : Bool) (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) :
    let op := childMemoryOp bank store address value
    let P := before ++ OnlineInstruction.core op :: after
    let entry := schedulerChildEntry leading.length P
    s.machine.pc = entry before.length → s.done = false → s.machine.halted = false →
    s.machine.nr 1 < 2^s.machine.nr 2 → ChildLogConfigured s.machine →
    let ticks := schedulerMemoryTicks (s.machine.nr 2) store
    let t := (onlineStep (compiledSchedulerChild leading coord P trailing) n m b T ε G dec S ω)^[ticks] s
    t = {s with machine := t.machine, work := s.work+ticks} ∧
    t.machine.pc = entry (before.length+1) ∧
    activeChildState t.machine 1 = arithmeticStep [op] (activeChildState s.machine 0) ∧
      ChildRunFrame s.machine t.machine ∧
      ChildLogSegment s.machine t.machine (childStoreAt op (activeChildState s.machine 0)) ∧
      (∀ i < ticks, let q := (onlineStep (compiledSchedulerChild leading coord P trailing) n m b T ε G dec S ω)^[i] s
        entry before.length ≤ q.machine.pc ∧ q.machine.pc < entry (before.length+1)) := by
  dsimp only
  let op := childMemoryOp bank store address value
  let P := before ++ OnlineInstruction.core op :: after
  let entry := schedulerChildEntry leading.length P
  intro hp hd hl hc configured
  obtain ⟨left,right,size,splitAt⟩ := compiledSchedulerChild_block leading trailing before after coord (.core op)
  change left.length = entry before.length at size
  let log := if store then (appendStoreLogCode bank address).map OnlineInstruction.core else []
  let mem := childContextMemoryCode bank store address value
  have emb : compiledSchedulerChild leading coord P trailing = embedCoreBlock left mem (log ++ right) := by
    rw [splitAt]
    cases bank <;> cases store <;> simp [embedCoreBlock,schedulerChildOp,op,childMemoryOp,
      contextAccessBlock,size,entry,P,mem,log,List.append_assoc]
  have step := compilerImported_childContextMemoryCode_online left (log ++ right) bank store address value n m b T ε G dec S ω s
    (hp.trans size.symm) hd hl hc
  dsimp only at step
  rw [← emb] at step
  have next : left.length+mem.length+(if store then 5 else 0) = entry (before.length+1) := by
    rw [size]
    cases bank <;> cases store <;>
      simp [entry,schedulerChildEntry,P,List.take_append,op,childMemoryOp,width,mem,
        schedulerChildOp,contextAccessBlock,appendStoreLogCode,Nat.add_assoc] <;>
      rw [List.take_of_length_le (by simp)]
  cases store
  · obtain ⟨changed,pc,sim,frame,atCursor,within⟩ := step
    refine ⟨changed,pc.trans next,sim,frame,?_,?_⟩
    · cases bank <;> exact compilerImported_ChildLogSegment_empty configured atCursor
    · intro i hi
      change entry before.length ≤ _ ∧ _ < entry (before.length+1)
      rw [← size,← next]
      simpa only [Bool.false_eq_true,if_false,Nat.add_zero,mem] using within i hi
  · let program := compiledSchedulerChild leading coord P trailing
    let pre := embedCoreBlock left mem []
    let f := onlineStep program n m b T ε G dec S ω
    let u := f^[4*s.machine.nr 2+13] s
    obtain ⟨changeState,pc,sim,frame,atCursor,withinMem⟩ := step
    change u = {s with machine := u.machine,work := s.work+(4*s.machine.nr 2+13)} at changeState
    have eq : program = embedCoreBlock pre (appendStoreLogCode bank address) right := by
      change compiledSchedulerChild leading coord P trailing = _
      rw [emb]
      simp [pre,embedCoreBlock,log,List.map_map,Function.comp_def,List.append_assoc]
      intro op hop
      simp only [appendStoreLogCode,List.mem_cons,List.not_mem_nil,or_false] at hop
      rcases hop with rfl|rfl|rfl|rfl|rfl <;> rfl
    change u.machine.pc = left.length+mem.length at pc
    change activeChildState u.machine 1 = _ at sim
    change ChildRunFrame s.machine u.machine at frame
    change u.machine.nr 40 = s.machine.nr 40 at atCursor
    have pos : u.machine.pc = pre.length := pc.trans (by simp [pre,embedCoreBlock])
    have running : u.done = false := (congrArg InteractionState.done changeState).trans hd
    have live : u.machine.halted = false := by
      have h := congrArg ArithmeticState.halted sim
      change u.machine.halted = _ at h
      rw [h]
      cases bank <;> simp [arithmeticStep,childMemoryOp,activeChildState,virtualState,hl]
    have good := compilerImported_ChildLogConfigured_preserve configured frame
    obtain ⟨i,atLog⟩ := good.cursor
    have fits : u.machine.nr 1 < 2^u.machine.nr 2 := by
      rw [frame.control 1 (by simp),frame.control 2 (by simp)]
      exact hc
    have advance := compilerImported_appendStoreLog_online pre right bank address i 1 n m b T ε G dec S ω u
      pos live running good.active fits atLog good.stride
    dsimp only at advance
    rw [← eq] at advance
    obtain ⟨changeLog,afterPC,nextCursor,written,same,logFrame,withinLog⟩ := advance
    have time : schedulerMemoryTicks (s.machine.nr 2) true = 5+(4*s.machine.nr 2+13) := by
      simp [schedulerMemoryTicks]; omega
    rw [time,Function.iterate_add_apply]
    refine ⟨?_,?_,same.trans sim,compilerImported_ChildRunFrame_trans frame logFrame,?_,?_⟩
    · rw [changeLog,changeState]
      simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
    · exact afterPC.trans (by simpa [pre,embedCoreBlock,Nat.add_assoc] using next)
    · let t := f^[5] u
      have nextIndex : t.machine.nr 40 = s.machine.nr 40+s.machine.nr 41 := by
        change t.machine.nr 40 = _ at nextCursor
        rw [nextCursor,compilerImported_ledgerLogAddress_succ,← atLog,← good.stride,
          atCursor,frame.control 41 (by simp)]
      have storedAddress : u.machine.nr (childReg address) = s.machine.nr (childReg address) := by
        have h := congrArg (fun a : ArithmeticState => a.nr address) sim
        change u.machine.nr (childReg address) = _ at h
        rw [h]
        cases bank <;> simp [op,arithmeticStep,childMemoryOp,activeChildState,virtualState,hl]
      have logged : t.machine.nm (s.machine.nr 40) =
          2*s.machine.nr (childReg address)+(if bank then 1 else 0) := by
        change t.machine.nm = _ at written
        rw [written,atCursor,Function.update_self,storedAddress]
      have one := compilerImported_ChildLogSegment_single configured bank (s.machine.nr (childReg address)) nextIndex logged
      cases bank <;> exact one
    · intro j small
      change entry before.length ≤ (f^[j] s).machine.pc ∧ (f^[j] s).machine.pc < entry (before.length+1)
      let mTicks := 4*s.machine.nr 2+13
      by_cases initial : j < mTicks
      · have h := withinMem j initial
        rw [← size,← next]
        exact ⟨h.1,h.2.trans_le (Nat.le_add_right (left.length+mem.length) 5)⟩
      · let k := j-mTicks
        have atTime : j = k+mTicks := by dsimp [k]; omega
        have logTime : k < 5 := by dsimp [k,mTicks] at *; omega
        rw [atTime,Function.iterate_add_apply f k mTicks]
        have h := withinLog k logTime
        have len : pre.length = left.length+mem.length := by simp [pre,embedCoreBlock]
        rw [len] at h
        rw [← size,← next]
        exact ⟨(Nat.le_add_right _ _).trans h.1,h.2⟩

theorem compiledSchedulerChild_yield (leading trailing before after : OnlineProgram)
    (coord n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool) (S : Strategy)
    (ω : ℕ → ℝ) (s : InteractionState) :
    let P := before ++ OnlineInstruction.yield :: after
    let entry := schedulerChildEntry leading.length P
    s.machine.pc = entry before.length → s.done = false → s.machine.halted = false →
    (onlineStep (compiledSchedulerChild leading coord P trailing) n m b T ε G dec S ω)^[2] s =
      {s with
        machine := {s.machine with pc := coord, nr := Function.update s.machine.nr 54 (entry (before.length+1))}
        work := s.work+2} := by
  dsimp only
  intro hp hd hl
  obtain ⟨left,right,size,layout⟩ := compiledSchedulerChild_block leading trailing before after coord .yield
  apply compilerImported_childPauseCode_correct hd hl
  all_goals
    rw [layout,hp,← size]
    simp [schedulerChildOp,childPauseCode,List.append_assoc,List.getElem?_append_right]

theorem schedulerChildEntry_next (start : ℕ) (child : OnlineProgram) {pc coord : ℕ}
    {op : OnlineInstruction} (fetch : child[pc]? = some op) :
    let entry := schedulerChildEntry start child
    entry (pc+1) = entry pc + (schedulerChildOp entry coord pc op).length := by
  obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp fetch
  simp [schedulerChildEntry,List.take_succ_eq_append_getElem lt,eq,op_length,Nat.add_assoc]

theorem compiledSchedulerChild_layout (leading trailing child : OnlineProgram) (coord : ℕ)
    {pc : ℕ} {op : OnlineInstruction} (fetch : child[pc]? = some op) :
    let entry := schedulerChildEntry leading.length child
    ∃ left right : OnlineProgram, left.length = entry pc ∧
      compiledSchedulerChild leading coord child trailing = left ++ schedulerChildOp entry coord pc op ++ right := by
  obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp fetch
  have splitAt : child.take pc ++ op :: child.drop (pc+1) = child := by
    rw [← eq,← List.drop_eq_getElem_cons lt,List.take_append_drop]
  simpa only [splitAt,List.length_take,Nat.min_eq_left lt.le] using
    compiledSchedulerChild_block leading trailing (child.take pc) (child.drop (pc+1)) coord op

theorem compiledSchedulerChild_draw (leading trailing child : OnlineProgram) (coord : ℕ)
    {pc dst : ℕ} (fetch : child[pc]? = some (.uniform dst))
    (n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool) (S : Strategy)
    (ω : ℕ → ℝ) (s : InteractionState) (hd : s.done = false) (hl : s.machine.halted = false)
    (hp : s.machine.pc = schedulerChildEntry leading.length child pc) :
    let x := ω s.history.2.2.length
    onlineStep (compiledSchedulerChild leading coord child trailing) n m b T ε G dec S ω s =
      {s with
        machine := {s.machine with
          pc := schedulerChildEntry leading.length child (pc+1)
          rr := Function.update s.machine.rr (childReg dst) x}
        work := s.work+1
        history := (s.history.1,s.history.2.1,s.history.2.2 ++ [x])} := by
  obtain ⟨left,right,size,layout⟩ := compiledSchedulerChild_layout leading trailing child coord fetch
  have next := schedulerChildEntry_next leading.length child (coord := coord) fetch
  change schedulerChildEntry leading.length child (pc+1) = schedulerChildEntry leading.length child pc+1 at next
  rw [next,← hp]
  apply compilerImported_onlineStep_uniform_fetch _ _ _ _ _ _ _ _ _ _ _ _ hd hl
  rw [layout,hp,← size]
  simp [schedulerChildOp,compileChildOp,List.append_assoc,List.getElem?_append_right]

private theorem bodyLength (start callback : ℕ) (P : OnlineProgram) :
    (childBody start callback P).length = schedulerBodyLength P := by
  simp [childBody,schedulerBodyLength,blocks_length]

private theorem splitBody (before after child : OnlineProgram) (callback : ℕ) :
    compiledSchedulerChild before callback child after =
      before ++ childBody before.length callback child ++ after := by
  simp [compiledSchedulerChild,childBody,List.append_assoc]

theorem schedulerProgram_prefix (front decomposer child coordinator : OnlineProgram)
    (onDecomposition onChild : ℕ) :
    front <+: schedulerProgram front decomposer child coordinator onDecomposition onChild := by
  simp only [schedulerProgram,List.append_assoc]
  exact List.prefix_append _ _

theorem schedulerProgram_decomposer (front decomp child coordinator : OnlineProgram)
    (onDecomposition onChild : ℕ) :
    let childStart := front.length + schedulerBodyLength decomp
    let coordStart := childStart + schedulerBodyLength child
    ∃ suffix : OnlineProgram, schedulerProgram front decomp child coordinator onDecomposition onChild =
      compiledSchedulerChild front (coordStart+onDecomposition) decomp suffix := by
  dsimp only
  let start := front.length + schedulerBodyLength decomp
  refine ⟨childBody start (start+schedulerBodyLength child+onChild) child ++ coordinator,?_⟩
  rw [splitBody]
  simp [schedulerProgram,List.append_assoc,start]

theorem schedulerProgram_child (front decomp child coordinator : OnlineProgram)
    (onDecomposition onChild : ℕ) :
    let childStart := front.length + schedulerBodyLength decomp
    let coordStart := childStart + schedulerBodyLength child
    ∃ leading : OnlineProgram, leading.length = childStart ∧
      schedulerProgram front decomp child coordinator onDecomposition onChild =
        compiledSchedulerChild leading (coordStart+onChild) child coordinator := by
  dsimp only
  refine ⟨front ++ childBody front.length
    (front.length+schedulerBodyLength decomp+schedulerBodyLength child+onDecomposition) decomp,?_,?_⟩
  · simp [bodyLength]
  · rw [splitBody]; simp [schedulerProgram,bodyLength]

theorem schedulerProgram_coordinator_fetch (front decomp child coordinator : OnlineProgram)
    (onDecomposition onChild j : ℕ) :
    let start := front.length+schedulerBodyLength decomp+schedulerBodyLength child
    (schedulerProgram front decomp child coordinator onDecomposition onChild)[start+j]? = coordinator[j]? := by
  dsimp only
  unfold schedulerProgram
  rw [List.getElem?_append_right (by simp [bodyLength]; omega)]
  simp [bodyLength,Nat.add_assoc]
  congr 1
  omega

theorem schedulerProgram_coordinator_split (front decomp child coordinator : OnlineProgram)
    (onDecomposition onChild : ℕ) :
    ∃ pre : OnlineProgram, pre.length = front.length+schedulerBodyLength decomp+schedulerBodyLength child ∧
      schedulerProgram front decomp child coordinator onDecomposition onChild = pre++coordinator := by
  let start := front.length+schedulerBodyLength decomp
  let callback := start+schedulerBodyLength child
  refine ⟨front ++ childBody front.length (callback+onDecomposition) decomp ++
    childBody start (callback+onChild) child,?_,rfl⟩
  simp [bodyLength,Nat.add_assoc]

private theorem firstSortedTarget {entries : List ℕ} {target : ℕ}
    (ordered : entries.Pairwise (· ≤ ·)) (hit : target ∈ entries) :
    ∃ pre post, entries = pre ++ target :: post ∧ ∀ j ∈ pre, j < target := by
  induction entries with
  | nil => simp at hit
  | cons j tail ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp ordered
    by_cases same : j = target
    · subst j
      exact ⟨[],tail,rfl,by simp⟩
    · have inTail : target ∈ tail := by simpa [Ne.symm same] using hit
      obtain ⟨pre,post,eq,smaller⟩ := ih rest inTail
      refine ⟨j::pre,post,congrArg (j::·) eq,?_⟩
      intro i hi
      rcases List.mem_cons.mp hi with rfl|h
      · exact lt_of_le_of_ne (first target inTail) same
      · exact smaller i h

theorem schedulerReturnTargets_complete (front : ℕ) (decomp child : OnlineProgram)
    (slot : Bool) (pc : ℕ)
    (inside : pc ≤ (if slot then child else decomp).length) :
    let start := if slot then front+schedulerBodyLength decomp else front
    let target := schedulerChildEntry start (if slot then child else decomp) pc
    ∃ pre post, schedulerReturnTargets front decomp child = pre ++ target :: post ∧
      ∀ j ∈ pre, j < target := by
  let entries := schedulerReturnTargets front decomp child
  have ordered : entries.Pairwise (· ≤ ·) := by
    simpa [entries,schedulerReturnTargets] using
      (List.pairwise_mergeSort (le := fun x y : ℕ => decide (x ≤ y))
        (fun a b c hab hbc => by simpa using (le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc) : a ≤ c))
        (fun a b => by rcases Nat.le_total a b with h|h <;> simp [h])
        (returnTargets front decomp ++ returnTargets (front+schedulerBodyLength decomp) child))
  apply firstSortedTarget ordered
  cases slot <;> simp only [Bool.false_eq_true,if_false,if_true] at inside ⊢
  · exact List.mem_mergeSort.mpr (List.mem_append_left _
      (List.mem_map.mpr ⟨pc,List.mem_range.mpr (by omega),rfl⟩))
  · exact List.mem_mergeSort.mpr (List.mem_append_right _
      (List.mem_map.mpr ⟨pc,List.mem_range.mpr (by omega),rfl⟩))

theorem schedulerReturnTargets_after_front (front : ℕ) (decomp child : OnlineProgram)
    (address : ℕ) (inTable : address ∈ schedulerReturnTargets front decomp child) :
    front ≤ address := by
  have source := List.mem_mergeSort.mp inTable
  change address ∈ returnTargets front decomp ++ returnTargets (front+schedulerBodyLength decomp) child at source
  rcases List.mem_append.mp source with source|source
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp source
    unfold schedulerChildEntry
    omega
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp source
    unfold schedulerChildEntry
    omega

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction

theorem solution :
  (∀ (start : ℕ) (P : OnlineProgram),
    Monotone (schedulerChildEntry start P)) ∧
  (∀ (leading : OnlineProgram) (coord : ℕ)
    (P suffix : OnlineProgram) {pc : ℕ} (outside : P.length ≤ pc),
    (compiledSchedulerChild leading coord P suffix)[schedulerChildEntry leading.length P pc]? =
      some (.core .halt)) ∧
  (∀ (leading trailing before after : OnlineProgram)
    (coord : ℕ) (op : OnlineInstruction),
    let P := before ++ op :: after
    let entry := schedulerChildEntry leading.length P
    ∃ left right : OnlineProgram, left.length = entry before.length ∧
      compiledSchedulerChild leading coord P trailing =
        left ++ schedulerChildOp entry coord before.length op ++ right) ∧
  (∀ (leading trailing before after : OnlineProgram)
    (coord address value : ℕ) (bank store : Bool) (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState),
    let op := childMemoryOp bank store address value
    let P := before ++ OnlineInstruction.core op :: after
    let entry := schedulerChildEntry leading.length P
    s.machine.pc = entry before.length → s.done = false → s.machine.halted = false →
    s.machine.nr 1 < 2^s.machine.nr 2 → ChildLogConfigured s.machine →
    let ticks := schedulerMemoryTicks (s.machine.nr 2) store
    let t := (onlineStep (compiledSchedulerChild leading coord P trailing) n m b T ε G dec S ω)^[ticks] s
    t = {s with machine := t.machine, work := s.work+ticks} ∧
    t.machine.pc = entry (before.length+1) ∧
    activeChildState t.machine 1 = arithmeticStep [op] (activeChildState s.machine 0) ∧
      ChildRunFrame s.machine t.machine ∧
      ChildLogSegment s.machine t.machine (childStoreAt op (activeChildState s.machine 0)) ∧
      (∀ i < ticks, let q := (onlineStep (compiledSchedulerChild leading coord P trailing) n m b T ε G dec S ω)^[i] s
        entry before.length ≤ q.machine.pc ∧ q.machine.pc < entry (before.length+1))) ∧
  (∀ (leading trailing before after : OnlineProgram)
    (coord n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool) (S : Strategy)
    (ω : ℕ → ℝ) (s : InteractionState),
    let P := before ++ OnlineInstruction.yield :: after
    let entry := schedulerChildEntry leading.length P
    s.machine.pc = entry before.length → s.done = false → s.machine.halted = false →
    (onlineStep (compiledSchedulerChild leading coord P trailing) n m b T ε G dec S ω)^[2] s =
      {s with
        machine := {s.machine with pc := coord, nr := Function.update s.machine.nr 54 (entry (before.length+1))}
        work := s.work+2}) ∧
  (∀ (start : ℕ) (child : OnlineProgram) {pc coord : ℕ}
    {op : OnlineInstruction} (fetch : child[pc]? = some op),
    let entry := schedulerChildEntry start child
    entry (pc+1) = entry pc + (schedulerChildOp entry coord pc op).length) ∧
  (∀ (leading trailing child : OnlineProgram) (coord : ℕ)
    {pc : ℕ} {op : OnlineInstruction} (fetch : child[pc]? = some op),
    let entry := schedulerChildEntry leading.length child
    ∃ left right : OnlineProgram, left.length = entry pc ∧
      compiledSchedulerChild leading coord child trailing = left ++ schedulerChildOp entry coord pc op ++ right) ∧
  (∀ (leading trailing child : OnlineProgram) (coord : ℕ)
    {pc dst : ℕ} (fetch : child[pc]? = some (.uniform dst))
    (n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool) (S : Strategy)
    (ω : ℕ → ℝ) (s : InteractionState) (hd : s.done = false) (hl : s.machine.halted = false)
    (hp : s.machine.pc = schedulerChildEntry leading.length child pc),
    let x := ω s.history.2.2.length
    onlineStep (compiledSchedulerChild leading coord child trailing) n m b T ε G dec S ω s =
      {s with
        machine := {s.machine with
          pc := schedulerChildEntry leading.length child (pc+1)
          rr := Function.update s.machine.rr (childReg dst) x}
        work := s.work+1
        history := (s.history.1,s.history.2.1,s.history.2.2 ++ [x])}) ∧
  (∀ (front decomposer child coordinator : OnlineProgram)
    (onDecomposition onChild : ℕ),
    front <+: schedulerProgram front decomposer child coordinator onDecomposition onChild) ∧
  (∀ (front decomp child coordinator : OnlineProgram)
    (onDecomposition onChild : ℕ),
    let childStart := front.length + schedulerBodyLength decomp
    let coordStart := childStart + schedulerBodyLength child
    ∃ suffix : OnlineProgram, schedulerProgram front decomp child coordinator onDecomposition onChild =
      compiledSchedulerChild front (coordStart+onDecomposition) decomp suffix) ∧
  (∀ (front decomp child coordinator : OnlineProgram)
    (onDecomposition onChild : ℕ),
    let childStart := front.length + schedulerBodyLength decomp
    let coordStart := childStart + schedulerBodyLength child
    ∃ leading : OnlineProgram, leading.length = childStart ∧
      schedulerProgram front decomp child coordinator onDecomposition onChild =
        compiledSchedulerChild leading (coordStart+onChild) child coordinator) ∧
  (∀ (front decomp child coordinator : OnlineProgram)
    (onDecomposition onChild j : ℕ),
    let start := front.length+schedulerBodyLength decomp+schedulerBodyLength child
    (schedulerProgram front decomp child coordinator onDecomposition onChild)[start+j]? = coordinator[j]?) ∧
  (∀ (front decomp child coordinator : OnlineProgram)
    (onDecomposition onChild : ℕ),
    ∃ pre : OnlineProgram, pre.length = front.length+schedulerBodyLength decomp+schedulerBodyLength child ∧
      schedulerProgram front decomp child coordinator onDecomposition onChild = pre++coordinator) ∧
  (∀ (front : ℕ) (decomp child : OnlineProgram)
    (slot : Bool) (pc : ℕ)
    (inside : pc ≤ (if slot then child else decomp).length),
    let start := if slot then front+schedulerBodyLength decomp else front
    let target := schedulerChildEntry start (if slot then child else decomp) pc
    ∃ pre post, schedulerReturnTargets front decomp child = pre ++ target :: post ∧
      ∀ j ∈ pre, j < target) ∧
  (∀ (front : ℕ) (decomp child : OnlineProgram)
    (address : ℕ) (inTable : address ∈ schedulerReturnTargets front decomp child),
    front ≤ address) :=
  ⟨@schedulerChildEntry_mono,
    @compiledSchedulerChild_sentinel,
    @compiledSchedulerChild_block,
    @compiledSchedulerChild_memory_step,
    @compiledSchedulerChild_yield,
    @schedulerChildEntry_next,
    @compiledSchedulerChild_layout,
    @compiledSchedulerChild_draw,
    @schedulerProgram_prefix,
    @schedulerProgram_decomposer,
    @schedulerProgram_child,
    @schedulerProgram_coordinator_fetch,
    @schedulerProgram_coordinator_split,
    @schedulerReturnTargets_complete,
    @schedulerReturnTargets_after_front⟩

#print axioms solution
