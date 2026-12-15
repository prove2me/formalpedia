-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.child_memory_specifications
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-15T21:12:56.062202+00:00
-- url     : https://prove2.me/submissions/ca91afc4-acb3-41c2-b55a-59e64aafde0a

import Definitions.hex_75.hex_ab.Def_AdaptiveRefresh_Main_Reduction_ChildMemory
import Theorems.hex_ed.hex_dc.Thm_AdaptiveRefresh_Main_Reduction_instruction_block_specifications
import Theorems.hex_19.hex_79.Thm_AdaptiveRefresh_Main_Reduction_scheduler_memory_kernel_specifications
import Theorems.hex_b2.hex_f5.Thm_AdaptiveRefresh_Main_Reduction_child_compiler_specifications

set_option autoImplicit false
open VehicleRoutingSurvey.Routing

open private registerLoadTail from Definitions.hex_db.hex_c8.Def_AdaptiveRefresh_Main_Reduction_ChildRegisters
open private shiftPC from Definitions.hex_ef.hex_9f.Def_AdaptiveRefresh_Main_Reduction_InstructionBlocks
open private contextAccess from Definitions.hex_da.hex_64.Def_AdaptiveRefresh_Main_Reduction_SchedulerMemory
open private writtenRegister from Definitions.hex_d9.hex_1d.Def_AdaptiveRefresh_Main_Reduction_ChildCompiler

open private dataPrelude dataTail from Definitions.hex_75.hex_ab.Def_AdaptiveRefresh_Main_Reduction_ChildMemory

universe bundle_u1 bundle_u2 bundle_u3

namespace AdaptiveRefresh.Main.Reduction

theorem imported_contextAddress_injective : (∀ {bits c₁ c₂ a₁ a₂ : ℕ}
    (hc₁ : c₁ < 2 ^ bits) (hc₂ : c₂ < 2 ^ bits)
    (h : contextAddress bits c₁ a₁ = contextAddress bits c₂ a₂),
    c₁ = c₂ ∧ a₁ = a₂) :=
  scheduler_memory_kernel_specifications.{0, 0, 0, 0}.2.1

theorem imported_contextBank_update : (∀ {A : Type bundle_u1} (bank : ℕ → A)
    {bits ctx address other : ℕ} (hctx : ctx < 2 ^ bits) (hOther : other < 2 ^ bits)
    (value : A) (i : ℕ),
    Function.update bank (contextAddress bits ctx address) value (contextAddress bits other i) =
      if other = ctx ∧ i = address then value else bank (contextAddress bits other i)) :=
  scheduler_memory_kernel_specifications.{bundle_u1, 0, 0, 0}.2.2.2.1

theorem imported_contextMemoryCode_correct : (∀ (realBank store : Bool) (s : ArithmeticState)
    (hpc : s.pc = 0) (hh : s.halted = false),
    let a := contextAddress (s.nr 2) (s.nr 1) (s.nr 0)
    let t := (arithmeticStep (contextMemoryCode realBank store))^[4 * s.nr 2 + 7] s
    t.pc = 10 ∧ t.halted = false ∧
      t.nr 7 = (if !realBank && !store then s.nm a else s.nr 7) ∧
      t.rr 7 = (if realBank && !store then s.rm a else s.rr 7) ∧
      t.nm = (if !realBank && store then Function.update s.nm a (s.nr 7) else s.nm) ∧
      t.rm = (if realBank && store then Function.update s.rm a (s.rr 7) else s.rm)) :=
  scheduler_memory_kernel_specifications.{0, 0, 0, 0}.2.2.2.2.2.1

theorem imported_contextBankView_store : (∀ {A : Type bundle_u2} (bank : ℕ → A) (value : A)
    {offset bits context address other : ℕ}
    (hContext : context < 2 ^ bits) (hOther : other < 2 ^ bits),
    contextBankView (Function.update bank (contextAddress bits context (offset + address)) value)
        offset bits other =
      if other = context then Function.update (contextBankView bank offset bits other) address value
      else contextBankView bank offset bits other) :=
  scheduler_memory_kernel_specifications.{0, bundle_u2, 0, 0}.2.2.2.2.2.2.2.2.2.2.2.1

theorem imported_contextBankView_store_prefix : (∀ {A : Type bundle_u3} (bank : ℕ → A) (value : A)
    {offset bits context address i : ℕ} (hi : i < offset),
    Function.update bank (contextAddress bits context (offset + address)) value i = bank i) :=
  scheduler_memory_kernel_specifications.{0, 0, bundle_u3, 0}.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem imported_arithmeticRun_live_prefix : (∀ (block : List ArithmeticInstruction) (s : ArithmeticState)
    (steps : ℕ) (h : ((arithmeticStep block)^[steps] s).halted = false),
    ∀ i ≤ steps, ((arithmeticStep block)^[i] s).halted = false) :=
  instruction_block_specifications.2.2.2.2.2.1

theorem imported_arithmeticRun_live_addresses : (∀ (block : List ArithmeticInstruction) (s : ArithmeticState)
    (steps : ℕ) (h : ((arithmeticStep block)^[steps] s).halted = false),
    ∀ i < steps, ((arithmeticStep block)^[i] s).pc < block.length) :=
  instruction_block_specifications.2.2.2.2.2.2.1

theorem imported_relocateBranch_liveRun : (∀ (leading block trailing : List ArithmeticInstruction)
    (s : ArithmeticState) (steps : ℕ)
    (h : ((arithmeticStep block)^[steps] s).halted = false),
    (arithmeticStep (leading ++ block.map (relocateBranch leading.length) ++ trailing))^[steps]
        (shiftPC leading.length s) =
      shiftPC leading.length ((arithmeticStep block)^[steps] s)) :=
  instruction_block_specifications.2.2.2.2.2.2.2.1

theorem imported_embedCoreBlock_liveRun : (∀ (leading : OnlineProgram) (block : List ArithmeticInstruction)
    (trailing : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (steps : ℕ) (hdone : s.done = false)
    (hlive : ((arithmeticStep block)^[steps] s.machine).halted = false),
    (onlineStep (embedCoreBlock leading block trailing) n m b T ε G dec S ω)^[steps]
        {s with machine := shiftPC leading.length s.machine} =
      {s with
        machine := shiftPC leading.length ((arithmeticStep block)^[steps] s.machine)
        work := s.work + steps}) :=
  instruction_block_specifications.2.2.2.2.2.2.2.2.1

theorem imported_arithmeticRegister_frame : (∀ (program : List ArithmeticInstruction) (field : Bool)
    (reg : ℕ) (h : ∀ op ∈ program, writtenRegister op ≠ some (field,reg))
    (s : ArithmeticState) (ticks : ℕ),
    let u := (arithmeticStep program)^[ticks] s
    if field then u.rr reg = s.rr reg else u.nr reg = s.nr reg) :=
  child_compiler_specifications.2.2.2.2.1

theorem schedulerEmbeddedCore_pc_interval (pre post : OnlineProgram) (block : List ArithmeticInstruction)
    (n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ)
    (s : InteractionState) (ticks : ℕ) (pc : s.machine.pc = pre.length) (running : s.done = false)
    (live : ((arithmeticStep block)^[ticks] {s.machine with pc := 0}).halted = false)
    (i : ℕ) (inside : i < ticks) :
    let q := (onlineStep (embedCoreBlock pre block post) n m b T ε G dec S ω)^[i] s
    pre.length ≤ q.machine.pc ∧ q.machine.pc < pre.length+block.length := by
  let start : InteractionState := {s with machine := {s.machine with pc := 0}}
  have alive := imported_arithmeticRun_live_prefix block start.machine ticks live i inside.le
  have atBlock := imported_arithmeticRun_live_addresses block start.machine ticks live i inside
  have run := imported_embedCoreBlock_liveRun pre block post n m b T ε G dec S ω start i running alive
  have entry : {start with machine := shiftPC pre.length start.machine} = s := by simp [start,shiftPC,← pc]
  dsimp only
  rw [entry] at run
  rw [run]
  change pre.length ≤ pre.length+((arithmeticStep block)^[i] start.machine).pc ∧ _
  exact ⟨Nat.le_add_right _ _,Nat.add_lt_add_left atBlock _⟩

theorem childContextMemoryCode_correct (bank store : Bool) (address value : ℕ) (s : ArithmeticState)
    (pc : s.pc = 0) (live : s.halted = false) :
    let dst := childReg value
    let addr := contextAddress (s.nr 2) (s.nr 1) (s.nr 56+childDataCell (s.nr (childReg address)))
    let t := (arithmeticStep (childContextMemoryCode bank store address value))^[4*s.nr 2+13] s
    t.pc = (childContextMemoryCode bank store address value).length ∧ t.halted = false ∧
    t.nm = (if !bank && store then Function.update s.nm addr (s.nr dst) else s.nm) ∧
    t.rm = (if bank && store then Function.update s.rm addr (s.rr dst) else s.rm) ∧
    (store = false → if bank then t.rr dst = s.rm addr else t.nr dst = s.nm addr) := by
  let p := childContextMemoryCode bank store address value
  let f := arithmeticStep p
  let pre := dataPrelude bank store address value
  let addr := s.nr 56+childDataCell (s.nr (childReg address))
  let ready := f^[pre.length] s
  let a := {ready with pc := 0}
  have raddr : 8 ≤ childReg address := by unfold childReg; omega
  have rval : 8 ≤ childReg value := by unfold childReg; omega
  have setup : ready.pc = pre.length ∧ ready.halted = false ∧ ready.nr 0 = addr ∧
      ready.nr 1 = s.nr 1 ∧ ready.nr 2 = s.nr 2 ∧ ready.nm = s.nm ∧ ready.rm = s.rm ∧
      (store = true → if bank then ready.rr 7 = s.rr (childReg value) else ready.nr 7 = s.nr (childReg value)) := by
    cases bank <;> cases store <;> simp [ready,f,p,pre,childContextMemoryCode,dataPrelude,childDataAddressCode,
      childDataCell,addr,Function.iterate_succ_apply',arithmeticStep,pc,live,childReg,Function.update_apply] <;>
      split_ifs <;> omega
  obtain ⟨rp,rl,r0,r1,r2,rn,rr,src⟩ := setup
  let ticks := 4*s.nr 2+7
  let u := (arithmeticStep (contextMemoryCode bank store))^[ticks] a
  have core := imported_contextMemoryCode_correct bank store a rfl rl
  simp only [show a.nr 0 = addr from r0,show a.nr 1 = s.nr 1 from r1,show a.nr 2 = s.nr 2 from r2,
    show a.nm = s.nm from rn,show a.rm = s.rm from rr] at core
  obtain ⟨up,ul,u7,r7,un,ur⟩ := core
  have enter : shiftPC pre.length a = ready := by simp [shiftPC,a,← rp]
  have run := imported_relocateBranch_liveRun pre (contextMemoryCode bank store) (dataTail bank store value) a ticks ul
  rw [enter] at run
  have time : 4*s.nr 2+13 = (dataTail bank store value).length+(ticks+pre.length) := by
    cases bank <;> cases store <;> simp [ticks,pre,dataTail,dataPrelude,registerLoadTail,childDataAddressCode] <;> omega
  dsimp only
  rw [time,Function.iterate_add_apply,Function.iterate_add_apply]
  change let t := f^[(dataTail bank store value).length] (f^[ticks] ready); _
  dsimp only
  rw [show f^[ticks] ready = shiftPC pre.length u from run]
  change u.pc = 10 at up
  change u.halted = false at ul
  change u.nm = _ at un
  change u.rm = _ at ur
  change u.nr 7 = _ at u7
  change u.rr 7 = _ at r7
  cases bank <;> cases store <;>
    simp [dataTail,dataPrelude,registerLoadTail,pre,childDataAddressCode,f,p,
      childContextMemoryCode,Function.iterate_succ_apply',arithmeticStep,shiftPC,up,ul,
      contextMemoryCode,contextAddressCode,u7,r7,un,ur,addr,childReg] at src ⊢ <;>
      simpa only [a,src]

theorem childContextMemoryCode_register (bank store field : Bool) (address value reg ticks : ℕ)
    (s : ArithmeticState) (safe : reg = 1 ∨ reg = 2 ∨ 8 ≤ reg)
    (dest : field = bank → store = false → reg ≠ childReg value) :
    let t := (arithmeticStep (childContextMemoryCode bank store address value))^[ticks] s
    if field then t.rr reg = s.rr reg else t.nr reg = s.nr reg := by
  apply imported_arithmeticRegister_frame
  intro op hop hw
  have hm := List.mem_map_of_mem (f := writtenRegister) hop
  rw [hw] at hm
  cases bank <;> cases store <;> cases field <;>
    simp [childContextMemoryCode,dataPrelude,dataTail,childDataAddressCode,registerLoadTail,
      contextMemoryCode,contextAddressCode,contextAccess,relocateBranch,writtenRegister] at hm dest <;>
    omega

theorem activeChildState_initial (s : ArithmeticState) (live : s.halted = false)
    (registers : ∀ j, 64 ≤ j → s.nr j = 0 ∧ s.rr j = 0)
    (memory : ∀ i, s.nr 56 ≤ i → s.nm i = 0 ∧ s.rm i = 0) :
    activeChildState s 0 = ({} : ArithmeticState) := by
  have high (j : ℕ) : 64 ≤ childReg j := by simp [childReg]
  have cell (i : ℕ) : s.nr 56 ≤ contextAddress (s.nr 2) (s.nr 1) (s.nr 56+childDataCell i) := by
    have power : 0 < 2^s.nr 2 := by positivity
    have scaled := Nat.le_mul_of_pos_right (s.nr 56+childDataCell i) power
    unfold contextAddress
    omega
  have hn : (fun i => s.nr (childReg i)) = fun _ => 0 := funext fun j => (registers (childReg j) (high j)).1
  have hr : (fun i => s.rr (childReg i)) = fun _ => 0 := funext fun j => (registers (childReg j) (high j)).2
  have hN : (fun i => contextBankView s.nm (s.nr 56) (s.nr 2) (s.nr 1) (childDataCell i)) = fun _ => 0 :=
    funext fun i => (memory _ (cell i)).1
  have hR : (fun i => contextBankView s.rm (s.nr 56) (s.nr 2) (s.nr 1) (childDataCell i)) = fun _ => 0 :=
    funext fun i => (memory _ (cell i)).2
  simp [activeChildState,virtualState,live,hn,hr,hN,hR]

theorem childContextMemoryCode_simulates (bank store : Bool) (address value : ℕ)
    (s : ArithmeticState) (hp : s.pc = 0) (hl : s.halted = false)
    (hc : s.nr 1 < 2 ^ s.nr 2) :
    let t := (arithmeticStep (childContextMemoryCode bank store address value))^[4*s.nr 2+13] s
    activeChildState t 1 = arithmeticStep [childMemoryOp bank store address value] (activeChildState s 0) := by
  let t := (arithmeticStep (childContextMemoryCode bank store address value))^[4*s.nr 2+13] s
  obtain ⟨_, ht, hn, hr, hv⟩ := childContextMemoryCode_correct bank store address value s hp hl
  have frame := fun field reg => childContextMemoryCode_register bank store field address value reg
    (4*s.nr 2+13) s
  have ctrl (j : ℕ) (hj : j = 1 ∨ j = 2 ∨ j = 56) : t.nr j = s.nr j :=
    frame false j (by omega) (by unfold childReg; omega)
  have h1 := ctrl 1 (by simp)
  have h2 := ctrl 2 (by simp)
  have h56 := ctrl 56 (by simp)
  have child (j : ℕ) : 8 ≤ childReg j := by unfold childReg; omega
  have separate {i j : ℕ} (h : i ≠ j) : childReg i ≠ childReg j := by unfold childReg; omega
  have regs (field : Bool) (j : ℕ) (h : field = bank → store = false → j ≠ value) :
      if field then t.rr (childReg j) = s.rr (childReg j) else t.nr (childReg j) = s.nr (childReg j) :=
    frame field _ (Or.inr (Or.inr (child j))) (fun e f => separate (h e f))
  change t.halted = false at ht
  change t.nm = _ at hn
  change t.rm = _ at hr
  change store = false → if bank then t.rr _ = _ else t.nr _ = _ at hv
  change activeChildState t 1 = _
  cases bank <;> cases store <;>
    simp [activeChildState,virtualState,arithmeticStep,childMemoryOp,hl,ht,h1,h2,h56,hn,hr,
      contextBankView,imported_contextBank_update _ hc hc,childDataCell] <;>
    (repeat' apply And.intro) <;> (try funext j) <;>
    simp_all [Function.update_apply,contextBankView,childDataCell] <;>
    first | exact regs false _ (by simp_all) | exact regs true _ (by simp_all) |
      (split_ifs with hj <;> subst_vars <;> simp_all <;>
       first | exact regs false _ (by simp_all) | exact regs true _ (by simp_all) | omega)

theorem ChildRunFrame.parked {s t : ArithmeticState} (f : ChildRunFrame s t)
    (ctx : ℕ) (small : ctx < 2^s.nr 2) (other : ctx ≠ s.nr 1) (live : 0 < ctx) :
    contextBankView t.nm (s.nr 56) (s.nr 2) ctx = contextBankView s.nm (s.nr 56) (s.nr 2) ctx ∧
    contextBankView t.rm (s.nr 56) (s.nr 2) ctx = contextBankView s.rm (s.nr 56) (s.nr 2) ctx :=
  ⟨funext fun i => (f.privateCell ctx small other i (Or.inl (Nat.ne_of_gt live))).1,
   funext fun i => (f.privateCell ctx small other i (Or.inl (Nat.ne_of_gt live))).2⟩

theorem ChildRunFrame.trans {s t u : ArithmeticState} (a : ChildRunFrame s t)
    (b : ChildRunFrame t u) : ChildRunFrame s u := by
  have base := a.control 56 (by simp)
  obtain ⟨old,prev⟩ := a.cursor
  obtain ⟨next,cursor⟩ := b.cursor
  refine ⟨fun j h => (b.control j h).trans (a.control j h),⟨old+next,?_⟩,?_ ,
    fun i h => (b.natCell i (base ▸ h)).trans (a.natCell i h),
    fun i h => (b.realCell i (base ▸ h)).trans (a.realCell i h),?_⟩
  · rw [cursor,prev,a.control 41 (by simp),Nat.add_mul,Nat.add_assoc]
  · intro i live below
    have keep := a.previousLog i live below
    have keep₂ := b.previousLog i
    rw [a.control 1 (by simp),a.control 2 (by simp),base] at keep₂
    exact (keep₂ live (below.trans_le (by omega))).trans keep
  intro ctx small other i quiet
  have first := a.privateCell ctx small other i quiet
  have second := b.privateCell ctx
  rw [base,a.control 2 (by simp),a.control 1 (by simp)] at second
  exact ⟨((second small other i quiet).1).trans first.1,((second small other i quiet).2).trans first.2⟩

theorem ChildRunFrame.of_unchanged_banks {s t : ArithmeticState}
    (ctrl : ∀ j, (j = 1 ∨ j = 2 ∨ 17 ≤ j ∧ j ≤ 30 ∨ 37 ≤ j ∧ j ≤ 38 ∨ j = 40 ∨ j = 41 ∨ 56 ≤ j ∧ j < 64) →
      t.nr j = s.nr j)
    (nat : t.nm = s.nm) (real : t.rm = s.rm) : ChildRunFrame s t :=
  ⟨fun j h => ctrl j (by omega),⟨0,by simp [ctrl 40 (by simp)]⟩,fun _ _ _ => congrFun nat _,
    fun i _ => congrFun nat i,fun i _ => congrFun real i,
    fun _ _ _ _ _ => by rw [nat,real]; exact ⟨rfl,rfl⟩⟩

theorem childContextMemoryCode_online (leading trailing : OnlineProgram) (bank store : Bool)
    (address value n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool) (S : Strategy)
    (ω : ℕ → ℝ) (s : InteractionState) (hp : s.machine.pc = leading.length)
    (hd : s.done = false) (hl : s.machine.halted = false)
    (hc : s.machine.nr 1 < 2 ^ s.machine.nr 2) :
    let block := childContextMemoryCode bank store address value
    let ticks := 4*s.machine.nr 2+13
    let t := (onlineStep (embedCoreBlock leading block trailing) n m b T ε G dec S ω)^[ticks] s
    t = {s with machine := t.machine, work := s.work+ticks} ∧
    t.machine.pc = leading.length + block.length ∧
    activeChildState t.machine 1 =
      arithmeticStep [childMemoryOp bank store address value] (activeChildState s.machine 0) ∧
    ChildRunFrame s.machine t.machine ∧ t.machine.nr 40 = s.machine.nr 40 ∧
    (∀ i < ticks, let q := (onlineStep (embedCoreBlock leading block trailing) n m b T ε G dec S ω)^[i] s
      leading.length ≤ q.machine.pc ∧ q.machine.pc < leading.length+block.length) := by
  let start : InteractionState := {s with machine := {s.machine with pc := 0}}
  let block := childContextMemoryCode bank store address value
  let ticks := 4*s.machine.nr 2+13
  let u := (arithmeticStep block)^[ticks] start.machine
  obtain ⟨pc,live,hn,hr,_⟩ := childContextMemoryCode_correct bank store address value start.machine rfl hl
  have sim := childContextMemoryCode_simulates bank store address value start.machine rfl hl hc
  have run := imported_embedCoreBlock_liveRun leading block trailing n m b T ε G dec S ω start ticks hd live
  have entry : {start with machine := shiftPC leading.length start.machine} = s := by
    simp [start,shiftPC,← hp]
  rw [entry] at run
  dsimp only
  rw [run]
  have cursor : u.nr 40 = s.machine.nr 40 :=
    childContextMemoryCode_register bank store false address value 40 ticks start.machine
      (by omega) (by unfold childReg; omega)
  refine ⟨rfl,congrArg (leading.length + ·) pc,sim,?_,cursor,
    schedulerEmbeddedCore_pc_interval leading trailing block n m b T ε G dec S ω s ticks hp hd live⟩
  constructor
  · intro j h
    exact childContextMemoryCode_register bank store false address value j ticks start.machine
      (by omega) (by unfold childReg; omega)
  · refine ⟨0,?_⟩
    change u.nr 40 = s.machine.nr 40+0*s.machine.nr 41
    simpa only [Nat.zero_mul,Nat.add_zero] using cursor
  · intro i positive _
    change u.nm _ = _
    change u.nm = _ at hn
    have different : contextAddress (s.machine.nr 2) 0 (s.machine.nr 56+8*i+5) ≠
        contextAddress (s.machine.nr 2) (s.machine.nr 1)
          (s.machine.nr 56+childDataCell (s.machine.nr (childReg address))) := by
      intro eq
      have bits : 0 < 2^s.machine.nr 2 := by positivity
      exact (Nat.ne_of_gt positive) (imported_contextAddress_injective bits hc eq).1.symm
    rw [hn]
    cases bank <;> cases store <;> simp [start,Function.update_of_ne different]
  · intro i hi
    change u.nm i = _
    change u.nm = _ at hn
    rw [hn]
    cases bank <;> cases store <;> simp [imported_contextBankView_store_prefix _ _ hi,start]
  · intro i hi
    change u.rm i = _
    change u.rm = _ at hr
    rw [hr]
    cases bank <;> cases store <;> simp [imported_contextBankView_store_prefix _ _ hi,start]
  · intro ctx small other i _
    change contextBankView u.nm _ _ _ i = _ ∧ contextBankView u.rm _ _ _ i = _
    change u.nm = _ at hn
    change u.rm = _ at hr
    rw [hn,hr]
    cases bank <;> cases store <;> simp [start,imported_contextBankView_store _ _ hc small,other]

end AdaptiveRefresh.Main.Reduction

open VehicleRoutingSurvey.Routing AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction

theorem solution :
  (∀ (pre post : OnlineProgram) (block : List ArithmeticInstruction)
    (n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ)
    (s : InteractionState) (ticks : ℕ) (pc : s.machine.pc = pre.length) (running : s.done = false)
    (live : ((arithmeticStep block)^[ticks] {s.machine with pc := 0}).halted = false)
    (i : ℕ) (inside : i < ticks),
    let q := (onlineStep (embedCoreBlock pre block post) n m b T ε G dec S ω)^[i] s
    pre.length ≤ q.machine.pc ∧ q.machine.pc < pre.length+block.length) ∧
  (∀ (bank store : Bool) (address value : ℕ) (s : ArithmeticState)
    (pc : s.pc = 0) (live : s.halted = false),
    let dst := childReg value
    let addr := contextAddress (s.nr 2) (s.nr 1) (s.nr 56+childDataCell (s.nr (childReg address)))
    let t := (arithmeticStep (childContextMemoryCode bank store address value))^[4*s.nr 2+13] s
    t.pc = (childContextMemoryCode bank store address value).length ∧ t.halted = false ∧
    t.nm = (if !bank && store then Function.update s.nm addr (s.nr dst) else s.nm) ∧
    t.rm = (if bank && store then Function.update s.rm addr (s.rr dst) else s.rm) ∧
    (store = false → if bank then t.rr dst = s.rm addr else t.nr dst = s.nm addr)) ∧
  (∀ (bank store field : Bool) (address value reg ticks : ℕ)
    (s : ArithmeticState) (safe : reg = 1 ∨ reg = 2 ∨ 8 ≤ reg)
    (dest : field = bank → store = false → reg ≠ childReg value),
    let t := (arithmeticStep (childContextMemoryCode bank store address value))^[ticks] s
    if field then t.rr reg = s.rr reg else t.nr reg = s.nr reg) ∧
  (∀ (s : ArithmeticState) (live : s.halted = false)
    (registers : ∀ j, 64 ≤ j → s.nr j = 0 ∧ s.rr j = 0)
    (memory : ∀ i, s.nr 56 ≤ i → s.nm i = 0 ∧ s.rm i = 0),
    activeChildState s 0 = ({} : ArithmeticState)) ∧
  (∀ (bank store : Bool) (address value : ℕ)
    (s : ArithmeticState) (hp : s.pc = 0) (hl : s.halted = false)
    (hc : s.nr 1 < 2 ^ s.nr 2),
    let t := (arithmeticStep (childContextMemoryCode bank store address value))^[4*s.nr 2+13] s
    activeChildState t 1 = arithmeticStep [childMemoryOp bank store address value] (activeChildState s 0)) ∧
  (∀ {s t : ArithmeticState} (f : ChildRunFrame s t)
    (ctx : ℕ) (small : ctx < 2^s.nr 2) (other : ctx ≠ s.nr 1) (live : 0 < ctx),
    contextBankView t.nm (s.nr 56) (s.nr 2) ctx = contextBankView s.nm (s.nr 56) (s.nr 2) ctx ∧
    contextBankView t.rm (s.nr 56) (s.nr 2) ctx = contextBankView s.rm (s.nr 56) (s.nr 2) ctx) ∧
  (∀ {s t u : ArithmeticState} (a : ChildRunFrame s t)
    (b : ChildRunFrame t u),
    ChildRunFrame s u) ∧
  (∀ {s t : ArithmeticState}
    (ctrl : ∀ j, (j = 1 ∨ j = 2 ∨ 17 ≤ j ∧ j ≤ 30 ∨ 37 ≤ j ∧ j ≤ 38 ∨ j = 40 ∨ j = 41 ∨ 56 ≤ j ∧ j < 64) →
      t.nr j = s.nr j)
    (nat : t.nm = s.nm) (real : t.rm = s.rm),
    ChildRunFrame s t) ∧
  (∀ (leading trailing : OnlineProgram) (bank store : Bool)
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
  ⟨@schedulerEmbeddedCore_pc_interval,
    @childContextMemoryCode_correct,
    @childContextMemoryCode_register,
    @activeChildState_initial,
    @childContextMemoryCode_simulates,
    @ChildRunFrame.parked,
    @ChildRunFrame.trans,
    @ChildRunFrame.of_unchanged_banks,
    @childContextMemoryCode_online⟩

#print axioms solution
