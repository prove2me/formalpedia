-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.expander_routed_activation
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-13T00:30:59.13817+00:00
-- url     : https://prove2.me/submissions/3d048ec6-ca2c-48d2-89ef-1acc17c519ec

import Definitions.hex_8f.hex_da.Def_AdaptiveRefresh_Main_ExpanderLoopState

set_option autoImplicit false

open MeasureTheory Filter VehicleRoutingSurvey.Routing
open scoped ENNReal BigOperators Topology

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

namespace AdaptiveRefresh.Main.Reduction

theorem contextAddress_injective {bits c₁ c₂ a₁ a₂ : ℕ}
    (hc₁ : c₁ < 2 ^ bits) (hc₂ : c₂ < 2 ^ bits)
    (h : contextAddress bits c₁ a₁ = contextAddress bits c₂ a₂) :
    c₁ = c₂ ∧ a₁ = a₂ := by
  have hmod := congrArg (fun x => x % 2 ^ bits) h
  have hctx : c₁ = c₂ := by
    simpa [contextAddress, Nat.add_mod, Nat.mod_eq_of_lt hc₁, Nat.mod_eq_of_lt hc₂] using hmod
  subst c₂
  have hmul : a₁ * 2 ^ bits = a₂ * 2 ^ bits := Nat.add_right_cancel h
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_right (by positivity) hmul⟩

noncomputable def addressStep (tail : List ArithmeticInstruction) :
    ArithmeticState → ArithmeticState :=
  arithmeticStep (contextAddressCode ++ tail)

def addressReady (s : ArithmeticState) (left acc ctx : ℕ) : Prop :=
  s.pc = 4 ∧ s.halted = false ∧ s.nr 3 = left ∧ s.nr 4 = acc ∧
    s.nr 1 = ctx ∧ s.nr 5 = 0 ∧ s.nr 6 = 1

theorem addressInit (tail : List ArithmeticInstruction) (s : ArithmeticState)
    (hpc : s.pc = 0) (hh : s.halted = false) :
    let t := (addressStep tail)^[4] s
    addressReady t (s.nr 2) (s.nr 0) (s.nr 1) ∧ t.nm = s.nm ∧ t.rm = s.rm ∧
      t.nr 7 = s.nr 7 ∧ t.rr = s.rr := by
  simp [addressReady, addressStep, contextAddressCode, arithmeticStep, hpc, hh,
    Function.iterate_succ_apply']

theorem addressDouble {tail : List ArithmeticInstruction} {s : ArithmeticState} {k acc ctx : ℕ}
    (hs : addressReady s (k + 1) acc ctx) :
    let t := (addressStep tail)^[4] s
    addressReady t k (2 * acc) ctx ∧ t.nm = s.nm ∧ t.rm = s.rm ∧ t.nr 7 = s.nr 7 ∧
      t.rr = s.rr := by
  obtain ⟨hpc, hh, hLeft, hAcc, hCtx, hZero, hOne⟩ := hs
  simp [addressStep, contextAddressCode, addressReady, arithmeticStep, hpc, hh, hLeft, hAcc,
    hCtx, hZero, hOne, Function.iterate_succ_apply']
  omega

theorem addressFinish {tail : List ArithmeticInstruction} {s : ArithmeticState} {acc ctx : ℕ}
    (hs : addressReady s 0 acc ctx) :
    let t := (addressStep tail)^[2] s
    t.pc = 9 ∧ t.halted = false ∧ t.nr 4 = acc + ctx ∧ t.nm = s.nm ∧ t.rm = s.rm ∧
      t.nr 7 = s.nr 7 ∧ t.rr = s.rr := by
  obtain ⟨hpc, hh, hLeft, hAcc, hCtx, hZero, _⟩ := hs
  simp [addressStep, contextAddressCode, arithmeticStep, hpc, hh, hLeft, hAcc, hCtx,
    hZero, Function.iterate_succ_apply']

theorem addressLoop (k : ℕ) {tail : List ArithmeticInstruction}
    {s : ArithmeticState} {acc ctx : ℕ}
    (hs : addressReady s k acc ctx) :
    let t := (addressStep tail)^[4 * k + 2] s
    t.pc = 9 ∧ t.halted = false ∧ t.nr 4 = contextAddress k ctx acc ∧
      t.nm = s.nm ∧ t.rm = s.rm ∧ t.nr 7 = s.nr 7 ∧ t.rr = s.rr := by
  induction k generalizing s acc with
  | zero => simpa [contextAddress] using addressFinish hs
  | succ k ih =>
    let u := (addressStep tail)^[4] s
    obtain ⟨hu, hn, hr, hReg, hReal⟩ := addressDouble (tail := tail) hs
    obtain ⟨hpc, hh, hacc, hnm, hrm, hnr, hrr⟩ := ih (s := u) (acc := 2 * acc) hu
    have htime : 4 * (k + 1) + 2 = (4 * k + 2) + 4 := by omega
    rw [htime, Function.iterate_add_apply]
    refine ⟨hpc, hh, ?_, hnm.trans hn, hrm.trans hr, hnr.trans hReg, hrr.trans hReal⟩
    rw [hacc]
    simp only [contextAddress, pow_succ]
    ring

/-- The address calculation costs four steps per bit of the context
stride and leaves both banks untouched. -/
theorem contextAddressCode_correct (tail : List ArithmeticInstruction)
    (s : ArithmeticState) (hpc : s.pc = 0) (hh : s.halted = false) :
    let t := (arithmeticStep (contextAddressCode ++ tail))^[4 * s.nr 2 + 6] s
    t.pc = 9 ∧ t.halted = false ∧ t.nr 4 = contextAddress (s.nr 2) (s.nr 1) (s.nr 0) ∧
      t.nm = s.nm ∧ t.rm = s.rm ∧ t.nr 7 = s.nr 7 ∧ t.rr = s.rr := by
  let u := (addressStep tail)^[4] s
  obtain ⟨hu, hn, hr, hReg, hReal⟩ := addressInit tail s hpc hh
  obtain ⟨ht, hth, hAddr, hnm, hrm, hnr, hrr⟩ := addressLoop (s.nr 2) (s := u) hu
  change let t := (addressStep tail)^[4 * s.nr 2 + 6] s; _
  have htime : 4 * s.nr 2 + 6 = (4 * s.nr 2 + 2) + 4 := by omega
  rw [htime, Function.iterate_add_apply]
  exact ⟨ht, hth, hAddr, hnm.trans hn, hrm.trans hr, hnr.trans hReg, hrr.trans hReal⟩

/-- A physical store updates precisely the addressed cell in the selected
context and leaves the other contexts' views unchanged. -/
theorem contextBank_update {A : Type*} (bank : ℕ → A)
    {bits ctx address other : ℕ} (hctx : ctx < 2 ^ bits) (hOther : other < 2 ^ bits)
    (value : A) (i : ℕ) :
    Function.update bank (contextAddress bits ctx address) value (contextAddress bits other i) =
      if other = ctx ∧ i = address then value else bank (contextAddress bits other i) := by
  by_cases h : other = ctx ∧ i = address
  · obtain ⟨rfl, rfl⟩ := h
    simp
  · rw [if_neg h, Function.update_of_ne]
    exact fun heq => h (contextAddress_injective hOther hctx heq)

theorem addressStep_frame (s : ArithmeticState) (reg : ℕ)
    (hr : reg < 3 ∨ 7 ≤ reg) :
    (addressStep [] s).nr reg = s.nr reg ∧ (addressStep [] s).rr = s.rr := by
  have h3 : reg ≠ 3 := by omega
  have h4 : reg ≠ 4 := by omega
  have h5 : reg ≠ 5 := by omega
  have h6 : reg ≠ 6 := by omega
  by_cases hh : s.halted = true
  · simp [addressStep, arithmeticStep, hh]
  · cases hi : contextAddressCode[s.pc]? with
    | none => simp [addressStep, arithmeticStep, hh, hi]
    | some step =>
      have hm := List.mem_of_getElem? hi
      simp only [contextAddressCode, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp [addressStep, arithmeticStep, hh, hi, h3, h4, h5, h6]

theorem contextAddressCode_registers (s : ArithmeticState) (steps reg : ℕ)
    (hr : reg < 3 ∨ 7 ≤ reg) :
    let t := (arithmeticStep contextAddressCode)^[steps] s
    t.nr reg = s.nr reg ∧ t.rr = s.rr := by
  change let t := (addressStep [])^[steps] s; _
  induction steps with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    change ((addressStep [])^[k + 1] s).nr reg = s.nr reg ∧
      ((addressStep [])^[k + 1] s).rr = s.rr
    rw [Function.iterate_succ_apply']
    obtain ⟨hn, hReal⟩ := addressStep_frame ((addressStep [])^[k] s) reg hr
    exact ⟨hn.trans ih.1, hReal.trans ih.2⟩

theorem contextMemoryCode_access (realBank store : Bool) (u : ArithmeticState)
    (hpc : u.pc = 9) (hh : u.halted = false) :
    let t := arithmeticStep (contextMemoryCode realBank store) u
    t.pc = 10 ∧ t.halted = false ∧
      t.nr 7 = (if !realBank && !store then u.nm (u.nr 4) else u.nr 7) ∧
      t.rr 7 = (if realBank && !store then u.rm (u.nr 4) else u.rr 7) ∧
      t.nm = (if !realBank && store then Function.update u.nm (u.nr 4) (u.nr 7) else u.nm) ∧
      t.rm = (if realBank && store then Function.update u.rm (u.nr 4) (u.rr 7) else u.rm) := by
  cases realBank <;> cases store <;>
    simp [arithmeticStep, contextMemoryCode, contextAccess, contextAddressCode, hpc, hh]

theorem contextMemoryCode_correct (realBank store : Bool) (s : ArithmeticState)
    (hpc : s.pc = 0) (hh : s.halted = false) :
    let a := contextAddress (s.nr 2) (s.nr 1) (s.nr 0)
    let t := (arithmeticStep (contextMemoryCode realBank store))^[4 * s.nr 2 + 7] s
    t.pc = 10 ∧ t.halted = false ∧
      t.nr 7 = (if !realBank && !store then s.nm a else s.nr 7) ∧
      t.rr 7 = (if realBank && !store then s.rm a else s.rr 7) ∧
      t.nm = (if !realBank && store then Function.update s.nm a (s.nr 7) else s.nm) ∧
      t.rm = (if realBank && store then Function.update s.rm a (s.rr 7) else s.rm) := by
  let a := contextAddress (s.nr 2) (s.nr 1) (s.nr 0)
  let u := (arithmeticStep (contextMemoryCode realBank store))^[4 * s.nr 2 + 6] s
  obtain ⟨hpc', hh', ha, hn, hr, hReg, hReal⟩ :=
    contextAddressCode_correct [contextAccess realBank store] s hpc hh
  change u.pc = 9 at hpc'
  change u.halted = false at hh'
  change u.nr 4 = a at ha
  change u.nm = s.nm at hn
  change u.rm = s.rm at hr
  change u.nr 7 = s.nr 7 at hReg
  change u.rr = s.rr at hReal
  have htime : 4 * s.nr 2 + 7 = (4 * s.nr 2 + 6) + 1 := by omega
  rw [htime, Function.iterate_succ_apply']
  have hAccess := contextMemoryCode_access realBank store u hpc' hh'
  simpa only [ha, hn, hr, hReg, hReal] using hAccess

theorem capacity_lt_two_pow_bits (capacity : ℕ) : capacity < 2 ^ capacityBits capacity := by
  by_cases h : capacity = 0
  · simp [h, capacityBits]
  · exact (Nat.log2_lt h).mp (by simp [capacityBits, h])

theorem contextBankView_store {A : Type*} (bank : ℕ → A) (value : A)
    {offset bits context address other : ℕ}
    (hContext : context < 2 ^ bits) (hOther : other < 2 ^ bits) :
    contextBankView (Function.update bank (contextAddress bits context (offset + address)) value)
        offset bits other =
      if other = context then Function.update (contextBankView bank offset bits other) address value
      else contextBankView bank offset bits other := by
  funext i
  simp only [contextBankView, contextBank_update bank hContext hOther value, Nat.add_left_cancel_iff]
  by_cases h : other = context <;> simp [h, Function.update_apply, contextBankView]

theorem contextBankView_store_prefix {A : Type*} (bank : ℕ → A) (value : A)
    {offset bits context address i : ℕ} (hi : i < offset) :
    Function.update bank (contextAddress bits context (offset + address)) value i = bank i := by
  apply Function.update_of_ne
  have hpow : 1 ≤ (2 : ℕ) ^ bits := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hLow : offset ≤ contextAddress bits context (offset + address) := by
    unfold contextAddress
    have := Nat.mul_le_mul_left (offset + address) hpow
    omega
  omega

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

def shiftPC (base : ℕ) (s : ArithmeticState) : ArithmeticState :=
  {s with pc := base + s.pc}

theorem relocateBranch_step (leading block trailing : List ArithmeticInstruction) (s : ArithmeticState)
    (hpc : s.pc < block.length) :
    arithmeticStep (leading ++ block.map (relocateBranch leading.length) ++ trailing)
        (shiftPC leading.length s) =
      shiftPC leading.length (arithmeticStep block s) := by
  have hGet : (leading ++ block.map (relocateBranch leading.length) ++ trailing)[leading.length + s.pc]? =
      some (relocateBranch leading.length block[s.pc]) := by
    rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
    rw [List.getElem?_append_left (by simpa), List.getElem?_map, List.getElem?_eq_getElem hpc]
    rfl
  simp only [List.append_assoc] at hGet
  by_cases h : s.halted = true
  · simp [arithmeticStep, shiftPC, h]
  · have hh : s.halted = false := Bool.eq_false_iff.mpr h
    have hCore := List.getElem?_eq_getElem hpc
    generalize hOp : block[s.pc] = op at hGet hCore
    cases op <;> simp [arithmeticStep, shiftPC, hh, hGet, hCore, relocateBranch, Nat.add_assoc] <;>
      split <;> simp_all

/-- Relocation preserves the exact number of arithmetic steps up to the
first exit from the block. The exit program counter is relocated too. -/
theorem relocateBranch_run (leading block trailing : List ArithmeticInstruction) (s : ArithmeticState)
    (steps : ℕ) (hpc : ∀ i < steps, ((arithmeticStep block)^[i] s).pc < block.length) :
    (arithmeticStep (leading ++ block.map (relocateBranch leading.length) ++ trailing))^[steps]
        (shiftPC leading.length s) =
      shiftPC leading.length ((arithmeticStep block)^[steps] s) := by
  induction steps with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    rw [ih (fun j hj => hpc j (hj.trans (Nat.lt_succ_self i)))]
    exact relocateBranch_step leading block trailing _ (hpc i (Nat.lt_succ_self i))

theorem embeddedCore_step (leading : OnlineProgram) (block : List ArithmeticInstruction)
    (trailing : OnlineProgram) (decode : OnlineInstruction → ArithmeticInstruction)
    (hDecode : ∀ op, decode (.core op) = op) (s : ArithmeticState) (hpc : s.pc < block.length) :
    arithmeticStep ((embedCoreBlock leading block trailing).map decode)
        (shiftPC leading.length s) =
      shiftPC leading.length (arithmeticStep block s) := by
  have hMap : (embedCoreBlock leading block trailing).map decode =
      leading.map decode ++ block.map (relocateBranch leading.length) ++ trailing.map decode := by
    simp [embedCoreBlock, List.map_map, Function.comp_def, hDecode]
  rw [hMap]
  simpa only [List.length_map] using
    relocateBranch_step (leading.map decode) block (trailing.map decode) s hpc

theorem embedCoreBlock_step (leading : OnlineProgram) (block : List ArithmeticInstruction)
    (trailing : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (decremental : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (hdone : s.done = false) (hhalt : s.machine.halted = false)
    (hpc : s.machine.pc < block.length) :
    onlineStep (embedCoreBlock leading block trailing) n m b T ε G decremental S ω
      {s with machine := shiftPC leading.length s.machine} =
        {s with
          machine := shiftPC leading.length (arithmeticStep block s.machine)
          work := s.work + 1} := by
  have hGet : (embedCoreBlock leading block trailing)[leading.length + s.machine.pc]? =
      some (.core (relocateBranch leading.length block[s.machine.pc])) := by
    rw [embedCoreBlock, List.append_assoc, List.getElem?_append_right (by omega),
      Nat.add_sub_cancel_left, List.getElem?_append_left (by simpa), List.getElem?_map,
      List.getElem?_eq_getElem hpc]
    rfl
  unfold onlineStep
  simp only [shiftPC, hdone, hhalt, Bool.false_eq_true, or_self, if_false, hGet]
  congr 1
  have hState : ({
      pc := leading.length + s.machine.pc
      nr := s.machine.nr
      rr := s.machine.rr
      nm := s.machine.nm
      rm := s.machine.rm} : ArithmeticState) = shiftPC leading.length s.machine := by
    simp [shiftPC, hhalt]
  rw [hState]
  exact embeddedCore_step leading block trailing _ (fun _ => rfl) s.machine hpc

/-- The mission counts one unit of work per relocated core instruction.
The input graph, transcript, and output history are preserved by the block. -/
theorem embedCoreBlock_run (leading : OnlineProgram) (block : List ArithmeticInstruction)
    (trailing : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (decremental : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (steps : ℕ) (hdone : s.done = false)
    (hpc : ∀ i < steps, ((arithmeticStep block)^[i] s.machine).pc < block.length)
    (hhalt : ∀ i < steps, ((arithmeticStep block)^[i] s.machine).halted = false) :
    (onlineStep (embedCoreBlock leading block trailing) n m b T ε G decremental S ω)^[steps]
      {s with machine := shiftPC leading.length s.machine} =
        {s with
          machine := shiftPC leading.length ((arithmeticStep block)^[steps] s.machine)
          work := s.work + steps} := by
  induction steps with
  | zero => simp
  | succ steps ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    rw [ih (fun j hj => hpc j (hj.trans (Nat.lt_succ_self steps)))
      (fun j hj => hhalt j (hj.trans (Nat.lt_succ_self steps)))]
    exact embedCoreBlock_step leading block trailing n m b T ε G decremental S ω
      {s with machine := (arithmeticStep block)^[steps] s.machine, work := s.work + steps}
      hdone (hhalt steps (Nat.lt_succ_self steps)) (hpc steps (Nat.lt_succ_self steps))

theorem arithmeticRun_halted (block : List ArithmeticInstruction) (s : ArithmeticState)
    (hh : s.halted = true) (k : ℕ) : (arithmeticStep block)^[k] s = s := by
  induction k with
  | zero => rfl
  | succ k ih => simp [Function.iterate_succ_apply', ih, arithmeticStep, hh]

theorem arithmeticRun_live_prefix (block : List ArithmeticInstruction) (s : ArithmeticState)
    (steps : ℕ) (h : ((arithmeticStep block)^[steps] s).halted = false) :
    ∀ i ≤ steps, ((arithmeticStep block)^[i] s).halted = false := by
  intro i hi
  cases hflag : ((arithmeticStep block)^[i] s).halted with
  | false => rfl
  | true =>
    rw [← Nat.sub_add_cancel hi, Function.iterate_add_apply,
      arithmeticRun_halted _ _ hflag] at h
    simp [hflag] at h

theorem arithmeticRun_live_addresses (block : List ArithmeticInstruction) (s : ArithmeticState)
    (steps : ℕ) (h : ((arithmeticStep block)^[steps] s).halted = false) :
    ∀ i < steps, ((arithmeticStep block)^[i] s).pc < block.length := by
  have hprefix := arithmeticRun_live_prefix block s steps h
  intro i hi
  by_contra! hout
  have hnext := hprefix (i+1) hi
  rw [Function.iterate_succ_apply'] at hnext
  simp [arithmeticStep, hprefix i hi.le, List.getElem?_eq_none hout] at hnext

theorem relocateBranch_liveRun (leading block trailing : List ArithmeticInstruction)
    (s : ArithmeticState) (steps : ℕ)
    (h : ((arithmeticStep block)^[steps] s).halted = false) :
    (arithmeticStep (leading ++ block.map (relocateBranch leading.length) ++ trailing))^[steps]
        (shiftPC leading.length s) =
      shiftPC leading.length ((arithmeticStep block)^[steps] s) :=
  relocateBranch_run leading block trailing s steps (arithmeticRun_live_addresses block s steps h)

/-- A certified live final state suffices to embed the whole block.
Leaving the local instruction list earlier would have halted the machine. -/
theorem embedCoreBlock_liveRun (leading : OnlineProgram) (block : List ArithmeticInstruction)
    (trailing : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (steps : ℕ) (hdone : s.done = false)
    (hlive : ((arithmeticStep block)^[steps] s.machine).halted = false) :
    (onlineStep (embedCoreBlock leading block trailing) n m b T ε G dec S ω)^[steps]
        {s with machine := shiftPC leading.length s.machine} =
      {s with
        machine := shiftPC leading.length ((arithmeticStep block)^[steps] s.machine)
        work := s.work + steps} := by
  have hprefix := arithmeticRun_live_prefix block s.machine steps hlive
  apply embedCoreBlock_run _ _ _ _ _ _ _ _ _ _ _ _ _ _ hdone
  · exact arithmeticRun_live_addresses block s.machine steps hlive
  · exact fun i hi => hprefix i hi.le

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

def childMemoryOp (realField store : Bool) (address value : ℕ) : ArithmeticInstruction :=
  match realField, store with
  | false, false => .natLoad value address
  | false, true => .natStore address value
  | true, false => .realLoad value address
  | true, true => .realStore address value

theorem virtualReadCode_correct (realField : Bool) (base len dst address : ℕ)
    (s : ArithmeticState) (hpc : s.pc = 0) (hh : s.halted = false) :
    let i := s.nr (childReg address)
    let inside := i < s.nr len
    let f := (arithmeticStep (virtualReadCode realField 0 base len dst address))^[if inside then 4 else 2] s
    f.pc = 5 ∧ f.halted = false ∧ f.nm = s.nm ∧ f.rm = s.rm ∧
      (if realField then f.rr (childReg dst) = (if inside then s.rm (s.nr base + i) else 0)
       else f.nr (childReg dst) = (if inside then s.nm (s.nr base + i) else 0)) := by
  dsimp only
  by_cases h : s.nr (childReg address) < s.nr len
  · have h' := not_le.mpr h
    cases realField <;> simp [h,h',virtualReadCode,Function.iterate_succ_apply',arithmeticStep,hpc,hh]
  · have h' := le_of_not_gt h
    cases realField <;> simp [h,h',virtualReadCode,Function.iterate_succ_apply',arithmeticStep,hpc,hh]

theorem virtualReadCode_registers (field : Bool) (base len dst address : ℕ)
    (s : ArithmeticState) (hpc : s.pc = 0) (hh : s.halted = false) :
    let cost := if s.nr (childReg address) < s.nr len then 4 else 2
    let u := (arithmeticStep (virtualReadCode field 0 base len dst address))^[cost] s
    (∀ j < 64, j ≠ 31 → u.nr j = s.nr j) ∧ (∀ j < 64, u.rr j = s.rr j) := by
  have hbranch : s.nr len ≤ s.nr (childReg address) ↔ ¬s.nr (childReg address) < s.nr len := by omega
  constructor
  · intro j hj h31
    have hj' : j ≠ childReg dst := by unfold childReg; omega
    by_cases hi : s.nr (childReg address) < s.nr len <;> cases field <;>
      simp [hi,hbranch,virtualReadCode,Function.iterate_succ_apply',arithmeticStep,hpc,hh,
        Function.update_of_ne h31,Function.update_of_ne hj']
  · intro j hj
    have hj' : j ≠ childReg dst := by unfold childReg; omega
    by_cases hi : s.nr (childReg address) < s.nr len <;> cases field <;>
      simp [hi,hbranch,virtualReadCode,Function.iterate_succ_apply',arithmeticStep,hpc,hh,
        Function.update_of_ne hj']

/-- A virtual input read modifies only the selected child register in the
projected state. This includes reads at and beyond the payload length. -/
theorem virtualReadCode_simulates (field : Bool) (base len dst address pc : ℕ)
    (s : ArithmeticState) (hp : s.pc = 0) (hh : s.halted = false) :
    let i := s.nr (childReg address)
    let valid := i < s.nr len
    let u := (arithmeticStep (virtualReadCode field 0 base len dst address))^[if valid then 4 else 2] s
    let q := virtualState s (pc+1)
    virtualState u (pc+1) =
      if field then {q with rr := Function.update q.rr dst (if valid then s.rm (s.nr base+i) else 0)}
      else {q with nr := Function.update q.nr dst (if valid then s.nm (s.nr base+i) else 0)} := by
  have h16 (r : ℕ) : (16 : ℕ) ≠ 64+r := by omega
  have h31 (r : ℕ) : 64+r ≠ 31 := by omega
  dsimp only
  by_cases hin : s.nr (childReg address) < s.nr len <;>
    have hbranch : (s.nr len ≤ s.nr (childReg address)) ↔ ¬s.nr (childReg address) < s.nr len := by omega
  all_goals
    unfold childReg at hin hbranch
    cases field <;>
      simp [virtualReadCode, virtualState, hin, hbranch, Function.iterate_succ_apply',
        arithmeticStep, hp, hh, Function.update_apply, childReg, h16, h31] <;>
      funext i <;> simp [Function.update_apply]

theorem virtualReadCode_relocate (field : Bool) (start base len dst address : ℕ) :
    (virtualReadCode field 0 base len dst address).map (relocateBranch start) =
      virtualReadCode field start base len dst address := by
  cases field <;> rfl

/-- A read from any of the four virtual arrays has the advertised cost
and changes only the selected child register. -/
theorem embeddedVirtualRead_simulates (leading trailing : OnlineProgram) (field : Bool)
    (base len dst address pc : ℕ) (n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool)
    (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (hp : s.machine.pc = leading.length) (hh : s.machine.halted = false) (hd : s.done = false) :
    let i := s.machine.nr (childReg address)
    let inside := i < s.machine.nr len
    let cost := if inside then 4 else 2
    let u := (onlineStep (leading ++ (virtualReadCode field leading.length base len dst address).map .core ++ trailing)
      n m b T ε G dec S ω)^[cost] s
    let q := virtualState s.machine (pc+1)
    u.machine.pc = leading.length+5 ∧ u.work = s.work+cost ∧
    u.machine.nm = s.machine.nm ∧ u.machine.rm = s.machine.rm ∧ u.history = s.history ∧
    u.G = s.G ∧ u.message = s.message ∧ u.outputs = s.outputs ∧ u.done = false ∧
    (virtualState u.machine (pc+1) =
      if field then
        {q with
          rr := Function.update q.rr dst (if inside then s.machine.rm (s.machine.nr base+i) else 0)}
      else
        {q with
          nr := Function.update q.nr dst (if inside then s.machine.nm (s.machine.nr base+i) else 0)}) ∧
    (∀ j < 64, j ≠ 31 → u.machine.nr j = s.machine.nr j) ∧
    (∀ j < 64, u.machine.rr j = s.machine.rr j) := by
  let ops := virtualReadCode field 0 base len dst address
  let cost := if s.machine.nr (childReg address) < s.machine.nr len then 4 else 2
  let localState := {s with machine := {s.machine with pc := 0}}
  let localResult := (arithmeticStep ops)^[cost] localState.machine
  obtain ⟨hpc,hl,hn,hr,_⟩ := virtualReadCode_correct field base len dst address localState.machine rfl hh
  obtain ⟨hnr,hrr⟩ := virtualReadCode_registers field base len dst address localState.machine rfl hh
  have hsim := virtualReadCode_simulates field base len dst address pc localState.machine rfl hh
  have run := embedCoreBlock_liveRun leading ops trailing n m b T ε G dec S ω localState cost hd hl
  have hembed : embedCoreBlock leading ops trailing =
      leading ++ (virtualReadCode field leading.length base len dst address).map .core ++ trailing := by
    unfold embedCoreBlock
    change leading ++ ops.map (fun op => .core (relocateBranch leading.length op)) ++ trailing = _
    rw [← virtualReadCode_relocate, List.map_map]
    all_goals rfl
  rw [hembed] at run
  change _^[cost] {s with machine := {s.machine with pc := leading.length+0}} =
    {s with
      machine := {localResult with pc := leading.length+localResult.pc}
      work := s.work+cost} at run
  have hstart : {s with machine := {s.machine with pc := leading.length+0}} = s := by
    rw [Nat.add_zero, ← hp]
  rw [hstart] at run
  dsimp only
  rw [run]
  refine ⟨?_,rfl,hn,hr,rfl,rfl,rfl,rfl,hd,hsim,hnr,hrr⟩
  change leading.length+localResult.pc = leading.length+5
  rw [hpc]

theorem arithmeticRegister_frame (program : List ArithmeticInstruction) (field : Bool)
    (reg : ℕ) (h : ∀ op ∈ program, writtenRegister op ≠ some (field,reg))
    (s : ArithmeticState) (ticks : ℕ) :
    let u := (arithmeticStep program)^[ticks] s
    if field then u.rr reg = s.rr reg else u.nr reg = s.nr reg := by
  have hStep (a : ArithmeticState) :
      if field then (arithmeticStep program a).rr reg = a.rr reg
      else (arithmeticStep program a).nr reg = a.nr reg := by
    by_cases hh : a.halted = true
    · cases field <;> simp [arithmeticStep,hh]
    have hh' : a.halted = false := Bool.eq_false_iff.mpr hh
    cases hp : program[a.pc]? with
    | none => cases field <;> simp [arithmeticStep,hh',hp]
    | some op =>
      have hOp := h op (List.mem_of_getElem? hp)
      cases field <;> cases op <;>
        simp [writtenRegister,arithmeticStep,hh',hp,Function.update_apply] at hOp ⊢ <;>
        intro he <;> exact (hOp he.symm).elim
  induction ticks with
  | zero => cases field <;> rfl
  | succ ticks ih =>
    have hNext := hStep ((arithmeticStep program)^[ticks] s)
    cases field <;>
      simp only [Bool.false_eq_true,if_false,if_true,Function.iterate_succ_apply'] at hNext ih ⊢ <;>
      exact hNext.trans ih

theorem onlineStep_uniform_fetch (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (d : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) (dst : ℕ)
    (hd : s.done = false) (hh : s.machine.halted = false)
    (h : P[s.machine.pc]? = some (.uniform dst)) :
    let x := ω s.history.2.2.length
    onlineStep P n m b T ε G d S ω s = {s with
      machine := {s.machine with
        pc := s.machine.pc+1
        rr := Function.update s.machine.rr dst x}
      work := s.work+1
      history := (s.history.1, s.history.2.1, s.history.2.2 ++ [x])} := by
  simp [onlineStep, hd, hh, h]

def onlineCoreCode (P : OnlineProgram) : List ArithmeticInstruction :=
  P.map fun op => match op with
    | .core instruction => instruction
    | _ => .halt

theorem onlineStep_core_fetch (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (d : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) (op : ArithmeticInstruction)
    (hd : s.done = false) (hh : s.machine.halted = false)
    (hf : P[s.machine.pc]? = some (.core op)) :
    onlineStep P n m b T ε G d S ω s = {s with
      machine := arithmeticStep (onlineCoreCode P) s.machine
      work := s.work+1} := by
  simp [onlineStep, onlineCoreCode, hd, hh, hf]
  congr 1

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open MeasureTheory Filter

open scoped Topology

namespace AdaptiveRefresh.Main.Reduction

/-- Replacing the tape after the draws consumed by a single step preserves
the entire state, including the adaptive strategy's response at a yield. -/
theorem onlineStep_visibleTape (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω ν : ℕ → ℝ) (s : InteractionState) :
    let f := onlineStep P n m b T ε G dec S
    s.history.2.2.length ≤ (f ω s).history.2.2.length ∧
      ((∀ i < (f ω s).history.2.2.length, ω i = ν i) → f ω s = f ν s) := by
  classical
  dsimp only
  by_cases inactive : s.done = true ∨ s.machine.halted = true
  · simp [onlineStep, inactive]
  · simp only [onlineStep, if_neg inactive]
    cases he : P[s.machine.pc]? with
    | none => exact ⟨le_rfl, fun _ => rfl⟩
    | some op =>
      cases op with
      | uniform dst =>
        simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add]
        refine ⟨by omega, fun h => ?_⟩
        rw [h s.history.2.2.length (by omega)]
      | yield =>
        dsimp only
        split
        · exact ⟨le_rfl, fun _ => rfl⟩
        · split <;> exact ⟨le_rfl, fun _ => rfl⟩
      | _ => exact ⟨le_rfl, fun _ => rfl⟩

theorem onlineStep_draws (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) :
    let l := s.history.2.2
    let l' := (onlineStep P n m b T ε G dec S ω s).history.2.2
    l' = l ∨ l' = l ++ [ω l.length] := by
  classical
  by_cases inactive : s.done = true ∨ s.machine.halted = true
  · simp [onlineStep, inactive]
  · simp only [onlineStep, if_neg inactive]
    cases he : P[s.machine.pc]? with
    | none => exact Or.inl rfl
    | some op =>
      cases op with
      | uniform => exact Or.inr rfl
      | yield =>
        dsimp only
        split
        · exact Or.inl rfl
        · split <;> exact Or.inl rfl
      | _ => exact Or.inl rfl

theorem onlineStep_yield_outputs (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (hd : s.done = false) (hh : s.machine.halted = false)
    (hfetch : P[s.machine.pc]? = some .yield) :
    (onlineStep P n m b T ε G dec S ω s).outputs =
      s.outputs ++ [⟨s.G,readOutput s.machine,s.work+1⟩] := by
  simp only [onlineStep,hd,hh,Bool.false_eq_true,or_self,if_false,hfetch]
  split
  · rfl
  · split <;> rfl

theorem onlineStep_outputs_prefix (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) :
    s.outputs <+: (onlineStep P n m b T ε G dec S ω s).outputs := by
  classical
  by_cases inactive : s.done = true ∨ s.machine.halted = true
  · simp [onlineStep,inactive]
  · simp only [onlineStep,if_neg inactive]
    cases hf : P[s.machine.pc]? with
    | none => simp
    | some op =>
      cases op <;> simp
      split
      · simp
      · split <;> simp

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

/-- An ordinary child load or store addresses the odd cells of its own
context. The even cells containing suspended registers stay separate. -/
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
  have core := contextMemoryCode_correct bank store a rfl rl
  simp only [show a.nr 0 = addr from r0,show a.nr 1 = s.nr 1 from r1,show a.nr 2 = s.nr 2 from r2,
    show a.nm = s.nm from rn,show a.rm = s.rm from rr] at core
  obtain ⟨up,ul,u7,r7,un,ur⟩ := core
  have enter : shiftPC pre.length a = ready := by simp [shiftPC,a,← rp]
  have run := relocateBranch_liveRun pre (contextMemoryCode bank store) (dataTail bank store value) a ticks ul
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

/-- Preserve the scheduler controls and every active child register except
the destination of a load in the selected bank. -/
theorem childContextMemoryCode_register (bank store field : Bool) (address value reg ticks : ℕ)
    (s : ArithmeticState) (safe : reg = 1 ∨ reg = 2 ∨ 8 ≤ reg)
    (dest : field = bank → store = false → reg ≠ childReg value) :
    let t := (arithmeticStep (childContextMemoryCode bank store address value))^[ticks] s
    if field then t.rr reg = s.rr reg else t.nr reg = s.nr reg := by
  apply arithmeticRegister_frame
  intro op hop hw
  have hm := List.mem_map_of_mem (f := writtenRegister) hop
  rw [hw] at hm
  cases bank <;> cases store <;> cases field <;>
    simp [childContextMemoryCode,dataPrelude,dataTail,childDataAddressCode,registerLoadTail,
      contextMemoryCode,contextAddressCode,contextAccess,relocateBranch,writtenRegister] at hm dest <;>
    omega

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
      contextBankView,contextBank_update _ hc hc,childDataCell] <;>
    (repeat' apply And.intro) <;> (try funext j) <;>
    simp_all [Function.update_apply,contextBankView,childDataCell] <;>
    first | exact regs false _ (by simp_all) | exact regs true _ (by simp_all) |
      (split_ifs with hj <;> subst_vars <;> simp_all <;>
       first | exact regs false _ (by simp_all) | exact regs true _ (by simp_all) | omega)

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
    (ctrl : ∀ j, (j = 1 ∨ j = 2 ∨ 17 ≤ j ∧ j ≤ 30 ∨ j = 40 ∨ j = 41 ∨ 56 ≤ j ∧ j < 64) →
      t.nr j = s.nr j)
    (nat : t.nm = s.nm) (real : t.rm = s.rm) : ChildRunFrame s t :=
  ⟨fun j h => ctrl j (by omega),⟨0,by simp [ctrl 40 (by simp)]⟩,fun _ _ _ => congrFun nat _,
    fun i _ => congrFun nat i,fun i _ => congrFun real i,
    fun _ _ _ _ _ => by rw [nat,real]; exact ⟨rfl,rfl⟩⟩

/-- Execute a translated child memory instruction inside the running parent.
Only physical work and the machine change. The strategy sees no intermediate
output or random draw. -/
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
    ChildRunFrame s.machine t.machine ∧ t.machine.nr 40 = s.machine.nr 40 := by
  let start : InteractionState := {s with machine := {s.machine with pc := 0}}
  let block := childContextMemoryCode bank store address value
  let ticks := 4*s.machine.nr 2+13
  let u := (arithmeticStep block)^[ticks] start.machine
  obtain ⟨pc,live,hn,hr,_⟩ := childContextMemoryCode_correct bank store address value start.machine rfl hl
  have sim := childContextMemoryCode_simulates bank store address value start.machine rfl hl hc
  have run := embedCoreBlock_liveRun leading block trailing n m b T ε G dec S ω start ticks hd live
  have entry : {start with machine := shiftPC leading.length start.machine} = s := by
    simp [start,shiftPC,← hp]
  rw [entry] at run
  dsimp only
  rw [run]
  have cursor : u.nr 40 = s.machine.nr 40 :=
    childContextMemoryCode_register bank store false address value 40 ticks start.machine
      (by omega) (by unfold childReg; omega)
  refine ⟨rfl,congrArg (leading.length + ·) pc,sim,?_,cursor⟩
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
      exact (Nat.ne_of_gt positive) (contextAddress_injective bits hc eq).1.symm
    rw [hn]
    cases bank <;> cases store <;> simp [start,Function.update_of_ne different]
  · intro i hi
    change u.nm i = _
    change u.nm = _ at hn
    rw [hn]
    cases bank <;> cases store <;> simp [contextBankView_store_prefix _ _ hi,start]
  · intro i hi
    change u.rm i = _
    change u.rm = _ at hr
    rw [hr]
    cases bank <;> cases store <;> simp [contextBankView_store_prefix _ _ hi,start]
  · intro ctx small other i _
    change contextBankView u.nm _ _ _ i = _ ∧ contextBankView u.rm _ _ _ i = _
    change u.nm = _ at hn
    change u.rm = _ at hr
    rw [hn,hr]
    cases bank <;> cases store <;> simp [start,contextBankView_store _ _ hc small,other]

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

theorem ledger_address_outside_io {b offset logical : ℕ} (above : offset ≤ logical) :
    offset ≤ contextAddress b 0 logical := by
  have one : 1 ≤ 2^b := Nat.one_le_iff_ne_zero.mpr (by positivity)
  simpa [contextAddress] using above.trans (Nat.le_mul_of_pos_right logical (by omega : 0 < 2^b))

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

theorem ledgerLogAddress_succ (b offset i : ℕ) :
    ledgerLogAddress b offset (i+1) = ledgerLogAddress b offset i + 8*2^b := by
  unfold ledgerLogAddress contextAddress
  ring

theorem ledgerLogAddress_injective (b offset : ℕ) : Function.Injective (ledgerLogAddress b offset) := by
  intro i j eq
  have pos : 0 < 2^b := by positivity
  have h := (contextAddress_injective pos pos eq).2
  omega

theorem ChildLogConfigured.preserve {s t : ArithmeticState}
    (ready : ChildLogConfigured s) (h : ChildRunFrame s t) : ChildLogConfigured t := by
  obtain ⟨i,base⟩ := ready.cursor
  obtain ⟨j,advance⟩ := h.cursor
  refine ⟨by simpa [h.control 1 (by simp)] using ready.active,
    by simpa [h.control 2 (by simp),h.control 41 (by simp)] using ready.stride,⟨i+j,?_⟩⟩
  rw [advance,base,ready.stride,h.control 2 (by simp),h.control 56 (by simp)]
  unfold ledgerLogAddress contextAddress
  ring

theorem ChildLogSegment.empty {s t : ArithmeticState} (ready : ChildLogConfigured s)
    (cursor : t.nr 40 = s.nr 40) : ChildLogSegment s t [] := by
  obtain ⟨i,first⟩ := ready.cursor
  refine ⟨i,first,by simpa using cursor.trans first,?_⟩
  intro j
  exact Fin.elim0 j

theorem ChildLogSegment.single {s t : ArithmeticState} (ready : ChildLogConfigured s)
    (bank : Bool) (address : ℕ) (cursor : t.nr 40 = s.nr 40+s.nr 41)
    (written : t.nm (s.nr 40) = 2*address+(if bank then 1 else 0)) :
    ChildLogSegment s t [(bank,address)] := by
  obtain ⟨i,first⟩ := ready.cursor
  refine ⟨i,first,?_ ,?_⟩
  · rw [cursor,first,ready.stride]
    exact (ledgerLogAddress_succ (s.nr 2) (s.nr 56) i).symm
  · intro j
    have val : j.val = 0 := by have h : j.val < 1 := j.isLt; omega
    simpa [encodeLoggedStore,val,← first] using written

theorem ChildLogSegment.append {s t u : ArithmeticState} {old new : List (Bool × ℕ)}
    (left : ChildLogSegment s t old) (right : ChildLogSegment t u new)
    (frame : ChildRunFrame s t) (later : ChildRunFrame t u) (ready : ChildLogConfigured s) :
    ChildLogSegment s u (old ++ new) := by
  obtain ⟨begin,start,paused,first⟩ := left
  obtain ⟨next,after,finish,last⟩ := right
  have bits := frame.control 2 (by simp)
  have offset := frame.control 56 (by simp)
  have whereNext : next = begin+old.length := by
    rw [bits,offset,paused] at after
    exact (ledgerLogAddress_injective _ _ after).symm
  subst next
  refine ⟨begin,start,by simpa only [bits,offset,List.length_append,Nat.add_assoc] using finish,?_⟩
  intro i
  change u.nm (ledgerLogAddress (s.nr 2) (s.nr 56) (begin+i.val)) =
    encodeLoggedStore ((old ++ new)[i.val]'i.isLt)
  by_cases previous : i.val < old.length
  · rw [List.getElem_append_left previous]
    have beforeCursor : ledgerLogAddress (s.nr 2) (s.nr 56) (begin+i.val) < t.nr 40 := by
      rw [paused]
      unfold ledgerLogAddress contextAddress
      have positive : 0 < 2^s.nr 2 := by positivity
      simpa only [Nat.add_zero] using
        (Nat.mul_lt_mul_of_pos_right (by omega : s.nr 56+8*(begin+i.val)+5 <
          s.nr 56+8*(begin+old.length)+5) positive)
    have keep := later.previousLog (begin+i.val)
    rw [bits,offset,frame.control 1 (by simp)] at keep
    exact (keep ready.active beforeCursor).trans (first ⟨i.val,previous⟩)
  · have index : i.val-old.length < new.length := by
      have hi := i.isLt
      have len : (old ++ new).length = old.length + new.length := List.length_append
      omega
    have hit := last ⟨i.val-old.length,index⟩
    change u.nm (ledgerLogAddress (t.nr 2) (t.nr 56) (begin+old.length+(i.val-old.length))) = _ at hit
    rw [bits,offset,show begin+old.length+(i.val-old.length)=begin+i.val by omega] at hit
    rw [List.getElem_append_right (Nat.le_of_not_gt previous)]
    exact hit

theorem appendStoreLog_correct (s : ArithmeticState) (bank : Bool) (address i : ℕ)
    (hp : s.pc = 0) (hl : s.halted = false)
    (cursor : s.nr 40 = ledgerLogAddress (s.nr 2) (s.nr 56) i)
    (stride : s.nr 41 = 8*2^s.nr 2) :
    let t := (arithmeticStep (appendStoreLogCode bank address))^[5] s
    t.pc = 5 ∧ t.halted = false ∧ t.nr 40 = ledgerLogAddress (s.nr 2) (s.nr 56) (i+1) ∧
      t.nm = Function.update s.nm (s.nr 40) (2*s.nr (childReg address)+(if bank then 1 else 0)) ∧
      t.rm = s.rm ∧ t.rr = s.rr ∧
      (∀ j, j ≠ 40 → j ≠ 42 → j ≠ 43 → t.nr j = s.nr j) := by
  simp [appendStoreLogCode,Function.iterate_succ_apply',arithmeticStep,hp,hl,
    cursor,stride,ledgerLogAddress_succ,Nat.two_mul]
  intro j c p b
  simp [c,p,b]

theorem ledgerLogAddress_disjoint_active {b offset i ctx cell : ℕ}
    (positive : 0 < ctx) (fits : ctx < 2^b) :
    ledgerLogAddress b offset i ≠ contextAddress b ctx (offset+cell) := by
  intro eq
  have zeroFit : 0 < 2^b := by positivity
  exact (Nat.ne_of_gt positive) (contextAddress_injective zeroFit fits eq).1.symm

theorem appendStoreLog_activeChild (s : ArithmeticState) (bank : Bool) (address i pc : ℕ)
    (hp : s.pc = 0) (hl : s.halted = false)
    (positive : 0 < s.nr 1) (fits : s.nr 1 < 2^s.nr 2)
    (cursor : s.nr 40 = ledgerLogAddress (s.nr 2) (s.nr 56) i)
    (stride : s.nr 41 = 8*2^s.nr 2) :
    let t := (arithmeticStep (appendStoreLogCode bank address))^[5] s
    activeChildState t pc = activeChildState s pc := by
  let t := (arithmeticStep (appendStoreLogCode bank address))^[5] s
  obtain ⟨_,live,_,nat,real,rr,registers⟩ := appendStoreLog_correct s bank address i hp hl cursor stride
  have keep (j : ℕ) (h : j = 1 ∨ j = 2 ∨ 56 ≤ j) : t.nr j = s.nr j :=
    registers j (by omega) (by omega) (by omega)
  change t.nm = _ at nat
  change t.rm = s.rm at real
  change t.rr = s.rr at rr
  change t.halted = false at live
  have regs : (fun j => t.nr (childReg j)) = fun j => s.nr (childReg j) := by
    funext j
    apply keep
    exact Or.inr (Or.inr (by unfold childReg; omega))
  have cell (j : ℕ) :
      Function.update s.nm (s.nr 40) (2*s.nr (childReg address)+(if bank then 1 else 0))
        (contextAddress (s.nr 2) (s.nr 1) (s.nr 56+childDataCell j)) =
      s.nm (contextAddress (s.nr 2) (s.nr 1) (s.nr 56+childDataCell j)) := by
    rw [cursor,Function.update_of_ne (Ne.symm (ledgerLogAddress_disjoint_active positive fits))]
  change activeChildState t pc = activeChildState s pc
  simp [activeChildState,virtualState,regs,rr,nat,real,live,hl,keep 1 (by simp),keep 2 (by simp),
    keep 56 (by omega),contextBankView,cell]

theorem appendStoreLog_frame (s : ArithmeticState) (bank : Bool) (address i : ℕ)
    (hp : s.pc = 0) (hl : s.halted = false)
    (cursor : s.nr 40 = ledgerLogAddress (s.nr 2) (s.nr 56) i)
    (stride : s.nr 41 = 8*2^s.nr 2) :
    ChildRunFrame s ((arithmeticStep (appendStoreLogCode bank address))^[5] s) := by
  let t := (arithmeticStep (appendStoreLogCode bank address))^[5] s
  obtain ⟨_,_,_,nat,real,_,regs⟩ := appendStoreLog_correct s bank address i hp hl cursor stride
  change t.nm = _ at nat
  change t.rm = s.rm at real
  have cursorStep : t.nr 40 = s.nr 40+s.nr 41 := by
    have h := (appendStoreLog_correct s bank address i hp hl cursor stride).2.2.1
    change t.nr 40 = _ at h
    rw [h,cursor,stride,ledgerLogAddress_succ]
  refine ⟨fun j h => regs j (by omega) (by omega) (by omega),
    ⟨1,by change t.nr 40 = s.nr 40+1*s.nr 41; rw [Nat.one_mul,cursorStep]⟩,
    ?_,?_,fun _ _ => congrFun real _,?_⟩
  · intro i _ below
    change t.nm _ = _
    rw [nat,Function.update_of_ne (Nat.ne_of_lt below)]
  · intro a inside
    have out : s.nr 56 ≤ s.nr 40 := by
      rw [cursor]
      exact ledger_address_outside_io (by omega)
    rw [nat,Function.update_of_ne (by omega : a ≠ s.nr 40)]
  · intro ctx small _ cell quiet
    have ne : contextAddress (s.nr 2) ctx (s.nr 56+cell) ≠ s.nr 40 := by
      intro eq
      rw [cursor] at eq
      have pos : 0 < 2^s.nr 2 := by positivity
      have h := contextAddress_injective small pos eq
      rcases quiet with live | reserved
      · exact live h.1
      · exact reserved i (by
          have loc : s.nr 56+cell = s.nr 56+8*i+5 := h.2
          omega)
    change t.nm _ = s.nm _ ∧ t.rm _ = s.rm _
    exact ⟨by rw [nat,Function.update_of_ne ne],by rw [real]⟩

/-- Introduce one log entry between ordinary online instructions. The
physical step count changes, while the child's own state stays the same. -/
theorem appendStoreLog_online (pre post : OnlineProgram) (bank : Bool) (address i pc n m b T : ℕ)
    (ε : ℝ) (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (hp : s.machine.pc = pre.length) (hl : s.machine.halted = false) (hd : s.done = false)
    (positive : 0 < s.machine.nr 1) (fits : s.machine.nr 1 < 2^s.machine.nr 2)
    (cursor : s.machine.nr 40 = ledgerLogAddress (s.machine.nr 2) (s.machine.nr 56) i)
    (stride : s.machine.nr 41 = 8*2^s.machine.nr 2) :
    let P := embedCoreBlock pre (appendStoreLogCode bank address) post
    let t := (onlineStep P n m b T ε G dec S ω)^[5] s
    t = {s with machine := t.machine,work := s.work+5} ∧
      t.machine.pc = pre.length+5 ∧
      t.machine.nr 40 = ledgerLogAddress (s.machine.nr 2) (s.machine.nr 56) (i+1) ∧
      t.machine.nm = Function.update s.machine.nm (s.machine.nr 40)
        (2*s.machine.nr (childReg address)+(if bank then 1 else 0)) ∧
      activeChildState t.machine pc = activeChildState s.machine pc ∧ ChildRunFrame s.machine t.machine := by
  let init := {s with machine := {s.machine with pc := 0}}
  let out := (arithmeticStep (appendStoreLogCode bank address))^[5] init.machine
  obtain ⟨pos,live,next,mem,_,_,_⟩ := appendStoreLog_correct init.machine bank address i rfl hl cursor stride
  have restored := appendStoreLog_activeChild init.machine bank address i pc rfl hl positive fits cursor stride
  have frame := appendStoreLog_frame init.machine bank address i rfl hl cursor stride
  have run := embedCoreBlock_liveRun pre (appendStoreLogCode bank address) post n m b T ε G dec S ω init 5 hd live
  have enter : {init with machine := shiftPC pre.length init.machine} = s := by
    simp [init,shiftPC,← hp]
  rw [enter] at run
  dsimp only
  rw [run]
  change out.pc = 5 at pos
  exact ⟨rfl,congrArg (pre.length+·) pos,next,mem,restored,
    ⟨frame.control,frame.cursor,frame.previousLog,frame.natCell,frame.realCell,frame.privateCell⟩⟩

theorem ChildStoreTrace.append {s t u : ArithmeticState} {first second : List (Bool × ℕ)}
    (left : ChildStoreTrace s first t) (right : ChildStoreTrace t second u) :
    ChildStoreTrace s (first ++ second) u := by
  induction left with
  | nil => exact right
  | noStore hn hr _ ih => exact .noStore hn hr (ih right)
  | natural a v hn hr _ ih => exact .natural a v hn hr (ih right)
  | real a v hn hr _ ih => exact .real a v hn hr (ih right)

def childStoreAt (op : ArithmeticInstruction) (s : ArithmeticState) : List (Bool × ℕ) :=
  match op with
  | .natStore addr _ => [(false,s.nr addr)]
  | .realStore addr _ => [(true,s.nr addr)]
  | _ => []

theorem ChildStoreTrace.for_arithmetic_step (code : List ArithmeticInstruction)
    (s : ArithmeticState) (op : ArithmeticInstruction)
    (live : s.halted = false) (fetch : code[s.pc]? = some op) :
    ChildStoreTrace s (childStoreAt op s) (arithmeticStep code s) := by
  let t := arithmeticStep code s
  change ChildStoreTrace s (childStoreAt op s) t
  cases op with
  | natStore addr value =>
    exact .natural (s.nr addr) (s.nr value) (by simp [t,arithmeticStep,live,fetch])
      (by simp [t,arithmeticStep,live,fetch]) (.nil t)
  | realStore addr value =>
    exact .real (s.nr addr) (s.rr value) (by simp [t,arithmeticStep,live,fetch])
      (by simp [t,arithmeticStep,live,fetch]) (.nil t)
  | _ =>
    exact .noStore (by simp [t,arithmeticStep,live,fetch]) (by simp [t,arithmeticStep,live,fetch]) (.nil t)

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

theorem childPauseCode_correct {P : OnlineProgram} {n m b T : ℕ} {ε : ℝ}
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

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

def schedulerMemoryTicks (bits : ℕ) (store : Bool) : ℕ :=
  4*bits+13+(if store then 5 else 0)

theorem op_length (entry : ℕ → ℕ) (coordinator pc : ℕ) (op : OnlineInstruction) :
    (schedulerChildOp entry coordinator pc op).length = width op := by
  cases op with
  | core op => cases op <;> simp [width,schedulerChildOp,contextAccessBlock,compileChildOp]
  | _ => simp [width,schedulerChildOp,compileChildOp,childPauseCode,virtualReadCode]

theorem blocks_length (entry : ℕ → ℕ) (coord pc : ℕ) (ops : OnlineProgram) :
    (blocks entry coord pc ops).length = (ops.map width).sum := by
  induction ops generalizing pc with
  | nil => simp [blocks]
  | cons op rest ih =>
    simpa [blocks,List.mapIdx_cons,op_length,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
      using congrArg (width op + ·) (ih (pc+1))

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
      ChildLogSegment s.machine t.machine (childStoreAt op (activeChildState s.machine 0)) := by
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
  have step := childContextMemoryCode_online left (log ++ right) bank store address value n m b T ε G dec S ω s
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
  · obtain ⟨changed,pc,sim,frame,atCursor⟩ := step
    refine ⟨changed,pc.trans next,sim,frame,?_⟩
    cases bank <;> exact ChildLogSegment.empty configured atCursor
  · let program := compiledSchedulerChild leading coord P trailing
    let pre := embedCoreBlock left mem []
    let f := onlineStep program n m b T ε G dec S ω
    let u := f^[4*s.machine.nr 2+13] s
    obtain ⟨changeState,pc,sim,frame,atCursor⟩ := step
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
    have good := configured.preserve frame
    obtain ⟨i,atLog⟩ := good.cursor
    have fits : u.machine.nr 1 < 2^u.machine.nr 2 := by
      rw [frame.control 1 (by simp),frame.control 2 (by simp)]
      exact hc
    have advance := appendStoreLog_online pre right bank address i 1 n m b T ε G dec S ω u
      pos live running good.active fits atLog good.stride
    dsimp only at advance
    rw [← eq] at advance
    obtain ⟨changeLog,afterPC,nextCursor,written,same,logFrame⟩ := advance
    have time : schedulerMemoryTicks (s.machine.nr 2) true = 5+(4*s.machine.nr 2+13) := by
      simp [schedulerMemoryTicks]; omega
    rw [time,Function.iterate_add_apply]
    refine ⟨?_,?_,same.trans sim,frame.trans logFrame,?_⟩
    · rw [changeLog,changeState]
      simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
    · exact afterPC.trans (by simpa [pre,embedCoreBlock,Nat.add_assoc] using next)
    · let t := f^[5] u
      have nextIndex : t.machine.nr 40 = s.machine.nr 40+s.machine.nr 41 := by
        change t.machine.nr 40 = _ at nextCursor
        rw [nextCursor,ledgerLogAddress_succ,← atLog,← good.stride,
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
      have one := ChildLogSegment.single configured bank (s.machine.nr (childReg address)) nextIndex logged
      cases bank <;> exact one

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
  apply childPauseCode_correct hd hl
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

/-- A child draw consumes exactly the next parent tape cell, including
when earlier cells were consumed by other children. -/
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
  apply onlineStep_uniform_fetch _ _ _ _ _ _ _ _ _ _ _ _ hd hl
  rw [layout,hp,← size]
  simp [schedulerChildOp,compileChildOp,List.append_assoc,List.getElem?_append_right]

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

/-- A one-instruction core block updates the active child's registers and
translates its branch target, preserving the parent's memory and history. -/
theorem compiledSchedulerChild_core (leading trailing child : OnlineProgram) (coord pc : ℕ)
    (op phys : ArithmeticInstruction) (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (fetch : child[pc]? = some (.core op)) (hd : s.done = false) (hl : s.machine.halted = false)
    (log : ChildLogConfigured s.machine) :
    let entry := schedulerChildEntry leading.length child
    s.machine.pc = entry pc → schedulerChildOp entry coord pc (.core op) = [.core phys] →
    let dest := arithmeticStep (onlineCoreCode child) (activeChildState s.machine pc)
    let t := onlineStep (compiledSchedulerChild leading coord child trailing) n m b T ε G dec S ω s
    t = {s with machine := t.machine, work := s.work+1} ∧
      t.machine.pc = entry dest.pc ∧ activeChildState t.machine dest.pc = dest ∧
      ChildRunFrame s.machine t.machine ∧
      ChildLogSegment s.machine t.machine (childStoreAt op (activeChildState s.machine pc)) := by
  dsimp only
  intro hp block
  let entry := schedulerChildEntry leading.length child
  let P := compiledSchedulerChild leading coord child trailing
  have physical : P[s.machine.pc]? = some (.core phys) := by
    obtain ⟨left,right,size,layout⟩ := compiledSchedulerChild_layout leading trailing child coord fetch
    change (compiledSchedulerChild leading coord child trailing)[s.machine.pc]? = _
    rw [layout,block,hp,← size]
    simp [List.append_assoc,List.getElem?_append_right]
  have childCore : (onlineCoreCode child)[pc]? = some op := by simp [onlineCoreCode,fetch]
  have parentCore : (onlineCoreCode P)[s.machine.pc]? = some phys := by simp [onlineCoreCode,physical]
  have next := schedulerChildEntry_next leading.length child (coord := coord) fetch
  dsimp only at next
  rw [block,← hp] at next
  rw [onlineStep_core_fetch P n m b T ε G dec S ω s phys hd hl physical]
  refine ⟨rfl,?_⟩
  have one := congrArg List.length block
  cases op <;>
    try (first | change 16 = 1 at one | change 21 = 1 at one; contradiction)
  all_goals
    simp [schedulerChildOp,compileChildOp,contextAccessBlock,childContextMemoryCode] at block <;>
    try subst phys
  all_goals
    refine ⟨?_,?_,?_,?_⟩
  all_goals
    try (apply ChildRunFrame.of_unchanged_banks
         · intro j hj
           have ne (r : ℕ) : j ≠ childReg r := by unfold childReg; omega
           simp [arithmeticStep,hl,parentCore,Function.update_apply,ne]
         · simp [arithmeticStep,hl,parentCore]
         · simp [arithmeticStep,hl,parentCore])
  all_goals
    try (apply ChildLogSegment.empty log
         have ne (r : ℕ) : 40 ≠ childReg r := by unfold childReg; omega
         simp [arithmeticStep,hl,parentCore,Function.update_apply,ne] <;> split <;> rfl)
  all_goals
    simp [arithmeticStep,activeChildState,virtualState,hl,parentCore,childCore,
      Function.update_apply,childReg,← hp,next] <;>
      (try funext j) <;> (try split_ifs) <;> simp_all <;>
      first | omega | (funext j; simp [Function.update_apply])

theorem memoryStep_shift (bank store : Bool) (addr value pc : ℕ)
    (code : List ArithmeticInstruction) (s : ArithmeticState) (hl : s.halted = false)
    (fetch : code[pc]? = some (childMemoryOp bank store addr value)) :
    let op := childMemoryOp bank store addr value
    arithmeticStep code (activeChildState s pc) =
      {arithmeticStep [op] (activeChildState s 0) with pc := pc+1} := by
  cases bank <;> cases store <;> simp [activeChildState,virtualState,arithmeticStep,hl,fetch,childMemoryOp]

theorem memoryAtPC (leading trailing child : OnlineProgram) (coord pc addr value : ℕ)
    (bank store : Bool) (n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool) (S : Strategy)
    (ω : ℕ → ℝ) (s : InteractionState)
    (fetch : child[pc]? = some (.core (childMemoryOp bank store addr value)))
    (hp : s.machine.pc = schedulerChildEntry leading.length child pc)
    (hd : s.done = false) (hl : s.machine.halted = false) (hc : s.machine.nr 1 < 2^s.machine.nr 2)
    (log : ChildLogConfigured s.machine) :
    let ticks := schedulerMemoryTicks (s.machine.nr 2) store
    let t := (onlineStep (compiledSchedulerChild leading coord child trailing) n m b T ε G dec S ω)^[ticks] s
    let c := arithmeticStep (onlineCoreCode child) (activeChildState s.machine pc)
    t = {s with machine := t.machine, work := s.work+ticks} ∧
      t.machine.pc = schedulerChildEntry leading.length child c.pc ∧ activeChildState t.machine c.pc = c ∧
      ChildRunFrame s.machine t.machine ∧
      ChildLogSegment s.machine t.machine (childStoreAt (childMemoryOp bank store addr value)
        (activeChildState s.machine pc)) := by
  obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp fetch
  have layout : child.take pc ++ OnlineInstruction.core (childMemoryOp bank store addr value) ::
      child.drop (pc+1) = child := by rw [← eq,← List.drop_eq_getElem_cons lt,List.take_append_drop]
  have step := compiledSchedulerChild_memory_step leading trailing (child.take pc) (child.drop (pc+1))
    coord addr value bank store n m b T ε G dec S ω s
  dsimp only at step
  rw [layout,List.length_take,Nat.min_eq_left lt.le] at step
  obtain ⟨pres,pos,sim,frame,entries⟩ := step hp hd hl hc log
  have shifted := memoryStep_shift bank store addr value pc (onlineCoreCode child) s.machine hl
    (by simp [onlineCoreCode,fetch])
  dsimp only
  rw [shifted]
  refine ⟨pres,pos,congrArg (fun q : ArithmeticState => {q with pc := pc+1}) sim,frame,?_⟩
  cases bank <;> cases store <;> exact entries

/-- Every child arithmetic instruction runs within the same logarithmic
time bound, including arbitrary branches and accesses to child memory. -/
theorem compiledSchedulerChild_arithmetic (leading trailing child : OnlineProgram) (coord pc : ℕ)
    (op : ArithmeticInstruction) (n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool) (S : Strategy)
    (ω : ℕ → ℝ) (s : InteractionState) (fetch : child[pc]? = some (.core op))
    (hp : s.machine.pc = schedulerChildEntry leading.length child pc) (hd : s.done = false)
    (hl : s.machine.halted = false) (hc : s.machine.nr 1 < 2^s.machine.nr 2)
    (log : ChildLogConfigured s.machine) :
    ∃ ticks ≤ 4*s.machine.nr 2+18,
      let t := (onlineStep (compiledSchedulerChild leading coord child trailing) n m b T ε G dec S ω)^[ticks] s
      let c := arithmeticStep (onlineCoreCode child) (activeChildState s.machine pc)
      t = {s with machine := t.machine, work := s.work+ticks} ∧
        t.machine.pc = schedulerChildEntry leading.length child c.pc ∧ activeChildState t.machine c.pc = c ∧
        ChildRunFrame s.machine t.machine ∧
        ChildLogSegment s.machine t.machine (childStoreAt op (activeChildState s.machine pc)) := by
  have single (phys : ArithmeticInstruction)
      (one : schedulerChildOp (schedulerChildEntry leading.length child) coord pc (.core op) = [.core phys]) := 
    compiledSchedulerChild_core leading trailing child coord pc op phys n m b T ε G dec S ω s fetch hd hl log hp one
  cases op
  all_goals first
    | (refine ⟨1,by omega,?_⟩; exact single _ rfl)
    | (refine ⟨_,?_,memoryAtPC _ _ _ _ _ _ _ false false _ _ _ _ _ _ _ _ _ _ fetch hp hd hl hc log⟩
       simp [schedulerMemoryTicks] <;> omega)
    | (refine ⟨_,?_,memoryAtPC _ _ _ _ _ _ _ false true _ _ _ _ _ _ _ _ _ _ fetch hp hd hl hc log⟩
       simp [schedulerMemoryTicks])
    | (refine ⟨_,?_,memoryAtPC _ _ _ _ _ _ _ true false _ _ _ _ _ _ _ _ _ _ fetch hp hd hl hc log⟩
       simp [schedulerMemoryTicks] <;> omega)
    | (refine ⟨_,?_,memoryAtPC _ _ _ _ _ _ _ true true _ _ _ _ _ _ _ _ _ _ fetch hp hd hl hc log⟩
       simp [schedulerMemoryTicks])

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

def childInputOp (update bank : Bool) (dst addr : ℕ) : OnlineInstruction :=
  match update, bank with
  | false, false => .inputNat dst addr
  | false, true => .inputReal dst addr
  | true, false => .updateNat dst addr
  | true, true => .updateReal dst addr

def childInputBase (update bank : Bool) := if update then (if bank then 20 else 19) else (if bank then 18 else 17)

def readChildArray (s : ArithmeticState) (pc : ℕ) (update bank : Bool) (dst addr : ℕ) :=
  let q := activeChildState s pc
  let base := childInputBase update bank
  let i := s.nr (childReg addr)
  if bank then {q with rr := Function.update q.rr dst (if i < s.nr (base+4) then s.rm (s.nr base+i) else 0)}
  else {q with nr := Function.update q.nr dst (if i < s.nr (base+4) then s.nm (s.nr base+i) else 0)}

theorem compiledSchedulerChild_read (leading trailing child : OnlineProgram) (coord pc dst addr : ℕ)
    (update bank : Bool) (n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool)
    (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (fetch : child[pc]? = some (childInputOp update bank dst addr)) (hd : s.done = false)
    (hl : s.machine.halted = false) (hp : s.machine.pc = schedulerChildEntry leading.length child pc) :
    let base := childInputBase update bank
    let cost := if s.machine.nr (childReg addr) < s.machine.nr (base+4) then 4 else 2
    let t := (onlineStep (compiledSchedulerChild leading coord child trailing) n m b T ε G dec S ω)^[cost] s
    t.machine.pc = schedulerChildEntry leading.length child (pc+1) ∧
      t = {s with machine := t.machine, work := s.work+cost} ∧
      activeChildState t.machine (pc+1) = readChildArray s.machine (pc+1) update bank dst addr ∧
      ChildRunFrame s.machine t.machine ∧ t.machine.nr 40 = s.machine.nr 40 := by
  let entry := schedulerChildEntry leading.length child
  let base := childInputBase update bank
  let cost := if s.machine.nr (childReg addr) < s.machine.nr (base+4) then 4 else 2
  let t := (onlineStep (compiledSchedulerChild leading coord child trailing) n m b T ε G dec S ω)^[cost] s
  obtain ⟨left,right,size,layout⟩ := compiledSchedulerChild_layout leading trailing child coord fetch
  have eq : compiledSchedulerChild leading coord child trailing =
      left ++ (virtualReadCode bank left.length base (base+4) dst addr).map .core ++ right := by
    rw [layout,size]
    cases update <;> cases bank <;> rfl
  have step := embeddedVirtualRead_simulates left right bank base (base+4) dst addr pc n m b T ε G
    dec S ω s (hp.trans size.symm) hl hd
  dsimp only at step
  rw [← eq] at step
  obtain ⟨pos,w,nat,real,hist,g,msg,outs,done,virt,reg,_⟩ := step
  change t.machine.pc = _ at pos
  have next := schedulerChildEntry_next leading.length child (coord := coord) fetch
  have width : (schedulerChildOp entry coord pc (childInputOp update bank dst addr)).length = 5 := by
    cases update <;> cases bank <;> rfl
  change entry (pc+1) = entry pc + _ at next
  rw [width] at next
  refine ⟨pos.trans ((congrArg (·+5) size).trans next.symm),?_,?_,?_,reg 40 (by decide) (by decide)⟩
  · change t = {s with machine := t.machine, work := s.work+cost}
    change InteractionState.mk t.machine t.G t.message t.history t.outputs t.work t.done = _
    exact congrArg (fun q : InteractionState => q) (by
      congr 1
      all_goals first | exact g | exact msg | exact hist | exact outs | exact w | exact done.trans hd.symm)
  · change activeChildState t.machine (pc+1) = _
    change t.machine.nm = _ at nat
    change t.machine.rm = _ at real
    change virtualState t.machine (pc+1) = _ at virt
    have h1 : t.machine.nr 1 = s.machine.nr 1 := reg 1 (by decide) (by decide)
    have h2 : t.machine.nr 2 = s.machine.nr 2 := reg 2 (by decide) (by decide)
    have h56 : t.machine.nr 56 = s.machine.nr 56 := reg 56 (by decide) (by decide)
    unfold activeChildState readChildArray
    rw [virt,nat,real,h1,h2,h56]
    cases bank <;> rfl
  · exact ChildRunFrame.of_unchanged_banks (fun j hj => reg j (by omega) (by omega)) nat real

theorem ChildArray.read {α : Type*} {mem : ℕ → α} {base len : ℕ} {values : List α}
    (a : ChildArray mem base len values) (i : ℕ) (zero : α) :
    (if i < len then mem (base+i) else zero) = values[i]?.getD zero := by
  rw [a.length_eq]
  by_cases hi : i < values.length
  · simp [hi,a.cells i hi]
  · simp [hi,List.getElem?_eq_none (Nat.le_of_not_gt hi)]

theorem ChildInputArrays.preserve {s t : ArithmeticState} {n m : ℕ} {η : ℝ} {G : Graph}
    {msg : EncodedUpdate} (a : ChildInputArrays s n m η G msg) (f : ChildRunFrame s t) :
    ChildInputArrays t n m η G msg := by
  have base (j : ℕ) (h : 17 ≤ j ∧ j ≤ 24) := f.control j (by omega)
  have bound := f.control 56 (by simp)
  have keep {α : Type} {old new : ℕ → α} {j : ℕ} {xs : List α}
      (hj : 17 ≤ j ∧ j ≤ 20) (cells : ∀ i < s.nr 56, new i = old i)
      (ok : ChildArray old (s.nr j) (s.nr (j+4)) xs) :
      ChildArray new (t.nr j) (t.nr (j+4)) xs := by
    rw [base j (by omega),base (j+4) (by omega)]
    refine ⟨ok.length_eq,fun i hi => ?_⟩
    rw [cells _ (by have := a.reserved j hj.1 hj.2; rw [ok.length_eq] at this; omega)]
    exact ok.cells i hi
  refine ⟨keep (j := 17) (by decide) f.natCell a.initN,keep (j := 18) (by decide) f.realCell a.initR,
    keep (j := 19) (by decide) f.natCell a.updateN,keep (j := 20) (by decide) f.realCell a.updateR,?_⟩
  intro j lo hi
  rw [base j (by omega),base (j+4) (by omega),bound]
  exact a.reserved j lo hi

theorem compiledSchedulerChild_input_step (leading trailing child : OnlineProgram)
    (coord pc dst addr : ℕ) (update bank : Bool)
    (n m b T cn cm cb cT : ℕ) (ε η : ℝ) (G childG : Graph) (dec childDec : Bool)
    (S childS : Strategy) (ω childTape : ℕ → ℝ) (s ch : InteractionState)
    (fetch : child[pc]? = some (childInputOp update bank dst addr))
    (hd : s.done = false) (hl : s.machine.halted = false)
    (hp : s.machine.pc = schedulerChildEntry leading.length child pc)
    (alive : ch.done = false) (mach : ch.machine = activeChildState s.machine pc)
    (inputs : ChildInputArrays s.machine cn cm η childG ch.message) :
    ∃ ticks ≤ 4,
      let t := (onlineStep (compiledSchedulerChild leading coord child trailing) n m b T ε G dec S ω)^[ticks] s
      let c := onlineStep child cn cm cb cT η childG childDec childS childTape ch
      t = {s with machine := t.machine, work := s.work+ticks} ∧
      t.machine.pc = schedulerChildEntry leading.length child c.machine.pc ∧
      activeChildState t.machine c.machine.pc = c.machine ∧ ChildRunFrame s.machine t.machine ∧
      t.machine.nr 40 = s.machine.nr 40 := by
  let i := s.machine.nr (childReg addr)
  let ticks := if i < s.machine.nr (childInputBase update bank+4) then 4 else 2
  obtain ⟨pos,pres,sim,frame,cursor⟩ := compiledSchedulerChild_read leading trailing child coord pc dst addr update bank
    n m b T ε G dec S ω s fetch hd hl hp
  refine ⟨ticks,by dsimp [ticks]; split <;> decide,pres,?_⟩
  have srcpc : ch.machine.pc = pc := by rw [mach]; rfl
  have srclive : ch.machine.halted = false := by rw [mach]; exact hl
  have srcaddr : ch.machine.nr addr = i := by rw [mach]; rfl
  cases update <;> cases bank <;>
    simp only [onlineStep,alive,srclive,Bool.false_eq_true,or_self,if_false,srcpc,fetch,childInputOp]
  all_goals
    refine ⟨pos,sim.trans ?_,frame,cursor⟩
    simp only [readChildArray,childInputBase,Bool.false_eq_true,if_false,if_true,Nat.reduceAdd,
      srcaddr,i,inputs.initN.read (s.machine.nr (childReg addr)) 0,inputs.initR.read (s.machine.nr (childReg addr)) 0,
      inputs.updateN.read (s.machine.nr (childReg addr)) 0,inputs.updateR.read (s.machine.nr (childReg addr)) 0,
      mach,activeChildState,virtualState,hl]

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

def schedulerInstructionStores (op : OnlineInstruction) (s : ArithmeticState) : List (Bool × ℕ) :=
  match op with
  | .core ins => childStoreAt ins s
  | _ => []

/-- The child runs until it asks the coordinator to publish a checkpoint.
Every intervening instruction simulates the standalone child. Only draws
are appended to the outer random history. -/
theorem compiledSchedulerChild_step (leading trailing child : OnlineProgram)
    (coord n m b T cn cm cb cT : ℕ) (ε η : ℝ) (G childG : Graph) (dec childDec : Bool)
    (S childS : Strategy) (ω childTape : ℕ → ℝ) (s ch : InteractionState)
    (hd : s.done = false) (hl : s.machine.halted = false) (alive : ch.done = false)
    (hp : s.machine.pc = schedulerChildEntry leading.length child ch.machine.pc)
    (mach : ch.machine = activeChildState s.machine ch.machine.pc)
    (inputs : ChildInputArrays s.machine cn cm η childG ch.message)
    (hc : s.machine.nr 1 < 2^s.machine.nr 2) (log : ChildLogConfigured s.machine) (op : OnlineInstruction)
    (fetch : child[ch.machine.pc]? = some op) (ordinary : op ≠ .yield)
    (draw : ∀ dst, op = .uniform dst → ω s.history.2.2.length = childTape ch.history.2.2.length) :
    ∃ ticks ≤ 4*s.machine.nr 2+18,
      let t := (onlineStep (compiledSchedulerChild leading coord child trailing) n m b T ε G dec S ω)^[ticks] s
      let c := onlineStep child cn cm cb cT η childG childDec childS childTape ch
      let history := match op with
        | .uniform _ => (s.history.1,s.history.2.1,s.history.2.2 ++ [ω s.history.2.2.length])
        | _ => s.history
      t = {s with machine := t.machine, work := s.work+ticks, history := history} ∧
        t.machine.pc = schedulerChildEntry leading.length child c.machine.pc ∧
      activeChildState t.machine c.machine.pc = c.machine ∧ ChildRunFrame s.machine t.machine ∧
      ChildLogSegment s.machine t.machine (schedulerInstructionStores op ch.machine) ∧
      (∀ dst, op = .uniform dst → ticks = 1) := by
  have childLive : ch.machine.halted = false := congrArg ArithmeticState.halted mach |>.trans hl
  have read (upd bank : Bool) (dst addr : ℕ) (he : op = childInputOp upd bank dst addr) := 
    compiledSchedulerChild_input_step leading trailing child coord ch.machine.pc dst addr upd bank
      n m b T cn cm cb cT ε η G childG dec childDec S childS ω childTape s ch (fetch.trans (congrArg some he))
      hd hl hp alive mach inputs
  cases op with
  | yield => contradiction
  | core ins =>
    obtain ⟨ticks,cost,pres,pos,sim,frame,entries⟩ := compiledSchedulerChild_arithmetic leading trailing child coord
      ch.machine.pc ins n m b T ε G dec S ω s fetch hp hd hl hc log
    refine ⟨ticks,cost,pres,?_⟩
    rw [onlineStep_core_fetch child cn cm cb cT η childG childDec childS childTape ch ins alive childLive fetch]
    have deterministic : ∀ dst, OnlineInstruction.core ins = .uniform dst → ticks = 1 := by
      intro _ invalid
      cases invalid
    simpa only [← mach,schedulerInstructionStores] using
      And.intro pos (And.intro sim (And.intro frame (And.intro entries deterministic)))
  | uniform dst =>
    refine ⟨1,by omega,?_⟩
    dsimp only
    rw [Function.iterate_one,compiledSchedulerChild_draw leading trailing child coord fetch _ _ _ _ _ _ _ _ _ _ hd hl hp,
      onlineStep_uniform_fetch child cn cm cb cT η childG childDec childS childTape ch dst alive childLive fetch]
    have virtual := congrArg (fun q : ArithmeticState => {q with
      pc := ch.machine.pc+1
      rr := Function.update q.rr dst (childTape ch.history.2.2.length)}) mach
    refine ⟨rfl,rfl,?_,ChildRunFrame.of_unchanged_banks (fun _ _ => rfl) rfl rfl,ChildLogSegment.empty log rfl,
      fun _ _ => rfl⟩
    rw [virtual]
    simp [activeChildState,virtualState,childReg,Function.update_apply,draw dst rfl]
    funext i
    simp [Function.update_apply]
  | inputNat dst a =>
    obtain ⟨k,h,p,pos,sim,frame,cursor⟩ := read false false dst a rfl
    exact ⟨k,by omega,p,pos,sim,frame,ChildLogSegment.empty log cursor,by intro _ h; cases h⟩
  | inputReal dst a =>
    obtain ⟨k,h,p,pos,sim,frame,cursor⟩ := read false true dst a rfl
    exact ⟨k,by omega,p,pos,sim,frame,ChildLogSegment.empty log cursor,by intro _ h; cases h⟩
  | updateNat dst a =>
    obtain ⟨k,h,p,pos,sim,frame,cursor⟩ := read true false dst a rfl
    exact ⟨k,by omega,p,pos,sim,frame,ChildLogSegment.empty log cursor,by intro _ h; cases h⟩
  | updateReal dst a =>
    obtain ⟨k,h,p,pos,sim,frame,cursor⟩ := read true true dst a rfl
    exact ⟨k,by omega,p,pos,sim,frame,ChildLogSegment.empty log cursor,by intro _ h; cases h⟩

theorem schedulerInstructionTrace (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) (op : OnlineInstruction)
    (hd : s.done = false) (hl : s.machine.halted = false) (fetch : P[s.machine.pc]? = some op)
    (ordinary : op ≠ .yield) :
    ChildStoreTrace s.machine (schedulerInstructionStores op s.machine)
      (onlineStep P n m b T ε G dec S ω s).machine := by
  cases op with
  | yield => exact (ordinary rfl).elim
  | core ins =>
    rw [onlineStep_core_fetch P n m b T ε G dec S ω s ins hd hl fetch]
    apply ChildStoreTrace.for_arithmetic_step _ _ _ hl
    simp [onlineCoreCode,fetch]
  | _ =>
    let t := (onlineStep P n m b T ε G dec S ω s).machine
    exact .noStore (by simp [t,onlineStep,hd,hl,fetch]) (by simp [t,onlineStep,hd,hl,fetch]) (.nil t)

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open Filter

open scoped Topology

namespace AdaptiveRefresh.Main.Reduction

variable {Slot State : Type*} [DecidableEq Slot]

theorem schedulerDrawCount_mono (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) :
    Monotone (fun ticks =>
      ((onlineStep P n m b T ε G dec S ω)^[ticks] s).history.2.2.length) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [Function.iterate_succ_apply']
  rcases onlineStep_draws P n m b T ε G dec S ω
    ((onlineStep P n m b T ε G dec S ω)^[k] s) with stays|grows
  · rw [stays]
  · rw [grows,List.length_append]
    omega

/-- A block whose endpoints record the same number of draws contains
only deterministic transitions. In particular its scratch work does
not select any tape at intermediate instruction addresses. -/
theorem noDraw_of_equal_count (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) (ticks : ℕ)
    (same : ((onlineStep P n m b T ε G dec S ω)^[ticks] s).history.2.2.length = s.history.2.2.length) :
    ∀ i < ticks, (onlineStep P n m b T ε G dec S ω)^[i] s ∉ schedulerDrawStates P := by
  let f := onlineStep P n m b T ε G dec S ω
  have mono := schedulerDrawCount_mono P n m b T ε G dec S ω s
  change (f^[ticks] s).history.2.2.length = s.history.2.2.length at same
  intro i hi draw
  let u := f^[i] s
  obtain ⟨running,live,r,fetch⟩ := draw
  change u.done = false at running
  change u.machine.halted = false at live
  change P[u.machine.pc]? = some (.uniform r) at fetch
  have increases : (f^[i+1] s).history.2.2.length = u.history.2.2.length+1 := by
    rw [Function.iterate_succ_apply']
    change (f u).history.2.2.length = _
    simp [f,onlineStep,running,live,fetch]
  have before : s.history.2.2.length ≤ u.history.2.2.length := mono (Nat.zero_le i)
  have after : (f^[i+1] s).history.2.2.length ≤ (f^[ticks] s).history.2.2.length := mono hi
  omega

/-- While a child is active, compare it with a parent tape whose tail is
that child's remaining stream. Only the cells consumed before suspension
need to agree with the real parent tape. -/
def schedulerSegmentTape (outer child : ℕ → ℝ) (start index : ℕ) (i : ℕ) : ℝ :=
  if i < start then outer i else child (index+(i-start))

theorem schedulerSegmentTape_tail (outer child : ℕ → ℝ) (start index i : ℕ) :
    schedulerSegmentTape outer child start index (start+i) = child (index+i) := by
  simp [schedulerSegmentTape]

theorem schedulerSegment_replay (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (dec : Bool) (S : Strategy) (outer child : ℕ → ℝ) (s : InteractionState) (index ticks : ℕ) :
    let start := s.history.2.2.length
    let tape := schedulerSegmentTape outer child start index
    let run := onlineStep P n m b T ε G dec S
    let finish := ((run tape)^[ticks] s).history.2.2.length
    (∀ i, start+i < finish → outer (start+i) = child (index+i)) →
      (run outer)^[ticks] s = (run tape)^[ticks] s := by
  let start := s.history.2.2.length
  let tape := schedulerSegmentTape outer child start index
  let run := onlineStep P n m b T ε G dec S
  change (∀ i, start+i < ((run tape)^[ticks] s).history.2.2.length → _) → _
  induction ticks with
  | zero => intro _; rfl
  | succ k ih =>
    let v := (run tape)^[k] s
    have step := onlineStep_visibleTape P n m b T ε G dec S tape outer v
    intro agree
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    have cells (i : ℕ) (hi : start+i < (run tape v).history.2.2.length) :
        outer (start+i) = child (index+i) := agree i (by simpa [v,Function.iterate_succ_apply'] using hi)
    rw [ih (fun i hi => cells i (hi.trans_le step.1))]
    apply (step.2 ?_).symm
    intro j hj
    by_cases early : j < start
    · simp [tape,schedulerSegmentTape,early]
    · have splitAt : start+(j-start) = j := by omega
      simpa [tape,schedulerSegmentTape,early,splitAt] using
        (cells (j-start) (by rw [splitAt]; exact hj)).symm

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

/-- The active context agrees with the standalone child down to its next
input and tape cell. A child runs without interleaving up to the next yield. -/
structure ChildReady (entry : ℕ → ℕ) (n m : ℕ) (η : ℝ) (G : Graph)
    (ω childTape : ℕ → ℝ) (s ch : InteractionState) : Prop where
  pc : s.machine.pc = entry ch.machine.pc
  machine : ch.machine = activeChildState s.machine ch.machine.pc
  inputs : ChildInputArrays s.machine n m η G ch.message
  fits : s.machine.nr 1 < 2^s.machine.nr 2
  log : ChildLogConfigured s.machine
  running : s.done = false
  tape : ∀ i, ω (s.history.2.2.length+i) = childTape (ch.history.2.2.length+i)

def newDraws (op : OnlineInstruction) (draw : ℝ) : List ℝ :=
  match op with | .uniform _ => [draw] | _ => []

theorem childFields (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) (op : OnlineInstruction)
    (hd : s.done = false) (hl : s.machine.halted = false) (fetch : P[s.machine.pc]? = some op)
    (ordinary : op ≠ .yield) :
    let t := onlineStep P n m b T ε G dec S ω s
    t.message = s.message ∧ t.history.2.2 = s.history.2.2 ++ newDraws op (ω s.history.2.2.length) := by
  cases op <;> simp_all [onlineStep,newDraws]

theorem compiledSchedulerChild_run (leading trailing child : OnlineProgram)
    (coord n m b T cn cm cb cT : ℕ) (ε η : ℝ) (G childG : Graph) (dec childDec : Bool)
    (S childS : Strategy) (ω childTape : ℕ → ℝ) (s ch : InteractionState)
    (ready : ChildReady (schedulerChildEntry leading.length child) cn cm η childG ω childTape s ch)
    (k : ℕ) :
    let f := onlineStep (compiledSchedulerChild leading coord child trailing) n m b T ε G dec S ω
    let g := onlineStep child cn cm cb cT η childG childDec childS childTape
    (∀ i < k, let c := g^[i] ch
      c.done = false ∧ c.machine.halted = false ∧ ∃ op, child[c.machine.pc]? = some op ∧ op ≠ .yield) →
    ∃ ticks ≤ k*(4*s.machine.nr 2+18), ∃ stores, let t := f^[ticks] s
      ChildReady (schedulerChildEntry leading.length child) cn cm η childG ω childTape t (g^[k] ch) ∧
      ChildRunFrame s.machine t.machine ∧ t.work = s.work+ticks ∧ t.outputs = s.outputs ∧
      t.G = s.G ∧ t.message = s.message ∧ t.history.1 = s.history.1 ∧ t.history.2.1 = s.history.2.1 ∧
      t.history.2.2.length + ch.history.2.2.length = s.history.2.2.length + (g^[k] ch).history.2.2.length ∧
      ChildLogSegment s.machine t.machine stores ∧ ChildStoreTrace ch.machine stores (g^[k] ch).machine ∧
      stores.length ≤ k ∧
      (∀ i < ticks, f^[i] s ∈ schedulerDrawStates (compiledSchedulerChild leading coord child trailing) →
        (f^[i] s).machine.nr 1 = s.machine.nr 1) := by
  let f := onlineStep (compiledSchedulerChild leading coord child trailing) n m b T ε G dec S ω
  let g := onlineStep child cn cm cb cT η childG childDec childS childTape
  dsimp only
  induction k with
  | zero =>
    intro _
    exact ⟨0,by simp,[],ready,ChildRunFrame.of_unchanged_banks (fun _ _ => rfl) rfl rfl,
      rfl,rfl,rfl,rfl,rfl,rfl,rfl,ChildLogSegment.empty ready.log rfl,.nil ch.machine,by simp,
      by intro i hi; omega⟩
  | succ k ih =>
    intro steps
    obtain ⟨ticks,cost,stores,r,frame,work,outs,graph,msg,nats,reals,counts,logged,trace,storeCount,slotOnly⟩ :=
      ih (fun i hi => steps i (by omega))
    let u := f^[ticks] s
    let v := g^[k] ch
    obtain ⟨vd,vh,op,fetch,ordinary⟩ := steps k (by omega)
    have ul : u.machine.halted = false := (congrArg ArithmeticState.halted r.machine).symm.trans vh
    have sameDraw := r.tape 0
    simp only [Nat.add_zero] at sameDraw
    change ω u.history.2.2.length = childTape v.history.2.2.length at sameDraw
    obtain ⟨dt,bound,changeU,pos,sim,kept,marked,drawTick⟩ := compiledSchedulerChild_step leading trailing child coord
      n m b T cn cm cb cT ε η G childG dec childDec S childS ω childTape u v r.running ul vd r.pc r.machine
      r.inputs r.fits r.log op fetch ordinary (fun _ _ => sameDraw)
    let u' := f^[dt] u
    let v' := g v
    obtain ⟨vm,vr⟩ := childFields child cn cm cb cT η childG childDec childS childTape v op vd vh fetch ordinary
    have bits := frame.control 2 (by simp)
    change u.machine.nr 2 = s.machine.nr 2 at bits
    change dt ≤ 4*u.machine.nr 2+18 at bound
    rw [bits] at bound
    refine ⟨dt+ticks,by rw [Nat.succ_mul]; omega,stores ++ schedulerInstructionStores op v.machine,?_⟩
    rw [Function.iterate_add_apply,Function.iterate_succ_apply']
    change ChildReady _ _ _ _ _ _ _ u' v' ∧ _
    have changed : u' = {u with
      machine := u'.machine
      work := u.work+dt
      history := (u.history.1,u.history.2.1,u.history.2.2 ++ newDraws op (ω u.history.2.2.length))} := by
      cases op <;> simpa only [newDraws,List.append_nil] using changeU
    have sameHistory := congrArg (fun z : InteractionState => z.history) changed
    have run := (congrArg InteractionState.done changed).trans r.running
    refine ⟨⟨pos,sim.symm,?_,?_,r.log.preserve kept,run,?_⟩,frame.trans kept,?_,?_,?_,?_,?_,?_,?_,
      logged.append marked frame kept ready.log,?_,?_,?_⟩
    · change ChildInputArrays u'.machine _ _ _ _ v'.message
      rw [show v'.message = v.message from vm]
      exact r.inputs.preserve kept
    · rw [kept.control 1 (by simp),kept.control 2 (by simp)]
      exact r.fits
    · intro i
      change ω (u'.history.2.2.length+i) = childTape (v'.history.2.2.length+i)
      rw [sameHistory,show v'.history.2.2 = _ from vr]
      simp only [List.length_append,sameDraw,Nat.add_assoc]
      apply r.tape
    · change u'.work = _
      rw [show u'.work = u.work+dt from congrArg InteractionState.work changed,work]
      omega
    · exact (congrArg InteractionState.outputs changed).trans outs
    · exact (congrArg InteractionState.G changed).trans graph
    · exact (congrArg InteractionState.message changed).trans msg
    · exact (congrArg (fun z : History => z.1) sameHistory).trans nats
    · exact (congrArg (fun z : History => z.2.1) sameHistory).trans reals
    · change u'.history.2.2.length + ch.history.2.2.length = s.history.2.2.length + v'.history.2.2.length
      change u.history.2.2.length + _ = _ + v.history.2.2.length at counts
      rw [sameHistory,show v'.history.2.2 = _ from vr]
      simp only [List.length_append,sameDraw]
      omega
    · exact trace.append (schedulerInstructionTrace child cn cm cb cT η childG childDec childS childTape
        v op vd vh fetch ordinary)
    · have one : (schedulerInstructionStores op v.machine).length ≤ 1 := by
        cases op with
        | core ins => cases ins <;> simp [schedulerInstructionStores,childStoreAt]
        | _ => simp [schedulerInstructionStores]
      simp only [List.length_append]
      omega
    · intro i hi selected
      by_cases old : i < ticks
      · exact slotOnly i old selected
      · let j := i-ticks
        have time : i = j+ticks := by dsimp [j]; omega
        have within : j < dt := by omega
        rw [time,Function.iterate_add_apply] at selected ⊢
        by_cases random : ∃ dst, op = .uniform dst
        · obtain ⟨dst,uniform⟩ := random
          have steps := drawTick dst uniform
          have jzero : j = 0 := by omega
          simpa [jzero] using frame.control 1 (by simp)
        · have unchanged : u'.history.2.2.length = u.history.2.2.length := by
            have empty : newDraws op (ω u.history.2.2.length) = [] := by
              cases op with
              | uniform dst => exact (random ⟨dst,rfl⟩).elim
              | _ => rfl
            rw [sameHistory,empty,List.append_nil]
          exact (noDraw_of_equal_count (compiledSchedulerChild leading coord child trailing) n m b T ε G
            dec S ω u dt unchanged j within selected).elim

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

theorem deliver_empty_message (n m b : ℕ) (dec : Bool) (G : Graph) :
    deliver n m b dec G ([], []) = none := by simp [deliver]

theorem pausedYield_visible_frame {P : OnlineProgram} {n m b T : ℕ} {ε : ℝ}
    {G : Graph} {dec : Bool} {ω : ℕ → ℝ} {s : InteractionState}
    (hd : s.done = false) (hh : s.machine.halted = false)
    (hYield : P[s.machine.pc]? = some .yield) :
    let paused := pausedYield P n m b T ε G dec ω s
    paused.outputs = s.outputs ++ [⟨s.G, readOutput s.machine, s.work + 1⟩] ∧
      paused.G = s.G ∧ paused.work = s.work + 1 ∧ paused.done = true ∧
      paused.history.2.2 = s.history.2.2 := by
  simp [pausedYield, onlineStep, hd, hh, hYield, deliver_empty_message]

theorem step_eq_without_new_output {P : OnlineProgram} {n m b T : ℕ} {ε : ℝ}
    {G : Graph} {dec : Bool} {S : Strategy} {ω : ℕ → ℝ} {s : InteractionState}
    (hNo : (onlineStep P n m b T ε G dec S ω s).outputs.length ≤ s.outputs.length) :
    pausedYield P n m b T ε G dec ω s = onlineStep P n m b T ε G dec S ω s := by
  by_cases hStop : s.done = true ∨ s.machine.halted = true
  · simp [pausedYield, onlineStep, hStop]
  · cases hGet : P[s.machine.pc]? with
    | none => simp [pausedYield, onlineStep, hStop, hGet]
    | some op =>
      cases op <;> try simp [pausedYield, onlineStep, hStop, hGet]
      simp only [onlineStep, if_neg hStop, hGet] at hNo
      split at hNo
      · simp at hNo
      · split at hNo <;> simp at hNo

theorem new_output_is_live_yield {P : OnlineProgram} {n m b T : ℕ} {ε : ℝ}
    {G : Graph} {dec : Bool} {S : Strategy} {ω : ℕ → ℝ} {s : InteractionState}
    (hNew : s.outputs.length < (onlineStep P n m b T ε G dec S ω s).outputs.length) :
    s.done = false ∧ s.machine.halted = false ∧ P[s.machine.pc]? = some .yield := by
  have hStop : ¬(s.done = true ∨ s.machine.halted = true) := by
    intro h
    simp [onlineStep, h] at hNew
  refine ⟨Bool.eq_false_iff.mpr (fun h => hStop (Or.inl h)),
    Bool.eq_false_iff.mpr (fun h => hStop (Or.inr h)), ?_⟩
  cases hGet : P[s.machine.pc]? with
  | none => simp [onlineStep, hStop, hGet] at hNew
  | some op =>
    cases op <;> simp [onlineStep, hStop, hGet] at hNew ⊢

/-- If the original live child has a next output, running it with a paused
yield reaches the very same instruction without consulting its strategy. -/
theorem scheduler_reaches_next_yield {P : OnlineProgram} {n m b T : ℕ} {ε : ℝ}
    {G : Graph} {dec : Bool} {S : Strategy} {ω : ℕ → ℝ} {s : InteractionState}
    (hEventually : ∃ t : ℕ, s.outputs.length <
      ((onlineStep P n m b T ε G dec S ω)^[t] s).outputs.length) :
    ∃ k : ℕ,
      let before := (onlineStep P n m b T ε G dec S ω)^[k] s
      let paused := (pausedYield P n m b T ε G dec ω)^[k + 1] s
      before.outputs = s.outputs ∧ before.done = false ∧ before.machine.halted = false ∧
      P[before.machine.pc]? = some .yield ∧
      paused = pausedYield P n m b T ε G dec ω before ∧
      ∀ i < k, let c := (onlineStep P n m b T ε G dec S ω)^[i] s
        c.done = false ∧ c.machine.halted = false ∧ ∃ op, P[c.machine.pc]? = some op ∧ op ≠ .yield := by
  classical
  let f := onlineStep P n m b T ε G dec S ω
  let g := pausedYield P n m b T ε G dec ω
  let t := Nat.find hEventually
  have hLarge : s.outputs.length < (f^[t] s).outputs.length := Nat.find_spec hEventually
  have hNonzero : t ≠ 0 := by
    intro h
    simp [h] at hLarge
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hNonzero
  have hBefore (i : ℕ) (hi : i ≤ k) : (f^[i] s).outputs.length ≤ s.outputs.length :=
    le_of_not_gt (Nat.find_min hEventually (by omega : i < t))
  have hPrefix (i : ℕ) : s.outputs <+: (f^[i] s).outputs := by
    induction i with
    | zero => exact List.prefix_rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (onlineStep_outputs_prefix P n m b T ε G dec S ω _)
  have hUnchanged (i : ℕ) (hi : i ≤ k) : (f^[i] s).outputs = s.outputs :=
    (List.IsPrefix.eq_of_length_le (hPrefix i) (hBefore i hi)).symm
  have hSame (i : ℕ) (hi : i ≤ k) : g^[i] s = f^[i] s := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega)]
      apply step_eq_without_new_output
      change (f (f^[i] s)).outputs.length ≤ (f^[i] s).outputs.length
      rw [← Function.iterate_succ_apply' (f := f) i s,
        hUnchanged (i + 1) hi, hUnchanged i (by omega)]
  rw [hk, Function.iterate_succ_apply'] at hLarge
  have hNew : (f^[k] s).outputs.length < (f (f^[k] s)).outputs.length := by
    rwa [hUnchanged k le_rfl]
  obtain ⟨hd, hh, hGet⟩ := new_output_is_live_yield hNew
  refine ⟨k, hUnchanged k le_rfl, hd, hh, hGet, ?_, ?_⟩
  · change g^[k + 1] s = g (f^[k] s)
    rw [Function.iterate_succ_apply', hSame k le_rfl]
  · have active (i : ℕ) (hi : i ≤ k) : (f^[i] s).done = false ∧ (f^[i] s).machine.halted = false := by
      by_contra! bad
      have stop : (f^[i] s).done = true ∨ (f^[i] s).machine.halted = true := by
        cases h₁ : (f^[i] s).done <;> cases h₂ : (f^[i] s).machine.halted <;> simp_all
      have fixed : f (f^[i] s) = f^[i] s := by simp [f,onlineStep,stop]
      have frozen : f^[k] s = f^[i] s := by
        conv_lhs => rw [← Nat.sub_add_cancel hi,Function.iterate_add_apply]
        exact Function.iterate_fixed fixed _
      rw [← frozen,hd,hh] at stop
      simp at stop
    intro i hi
    obtain ⟨did,live⟩ := active i hi.le
    refine ⟨did,live,?_⟩
    cases fetch : P[(f^[i] s).machine.pc]? with
    | none =>
      have stops : (f^[i+1] s).machine.halted = true := by
        rw [Function.iterate_succ_apply']; simp [f,onlineStep,did,live,fetch]
      rw [(active (i+1) hi).2] at stops
      contradiction
    | some op =>
      refine ⟨op,rfl,?_⟩
      rintro rfl
      have out := onlineStep_yield_outputs P n m b T ε G dec S ω _ did live fetch
      change (f (f^[i] s)).outputs = _ at out
      rw [← Function.iterate_succ_apply' (f := f) i s,hUnchanged (i+1) hi,hUnchanged i hi.le] at out
      have impossible := congrArg List.length out
      simp at impossible

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open MeasureTheory

open scoped ENNReal

namespace AdaptiveRefresh.Main.Reduction

theorem popActivationTape_update {k : ℕ} (j : Fin (k+1)) (tapes : Fin (k+1) → BucketTape) :
    popActivationTape j tapes = (tapes j 0,Function.update tapes j (shiftBucketTape (tapes j))) := by
  unfold popActivationTape
  change (tapes j 0,_) = (tapes j 0,_)
  congr 1
  apply (separateActivationTape j).injective
  rw [MeasurableEquiv.apply_symm_apply]
  apply Prod.ext
  · change shiftBucketTape (tapes j) = Function.update tapes j (shiftBucketTape (tapes j)) j
    simp
  · funext i
    change tapes (j.succAbove i) = Function.update tapes j (shiftBucketTape (tapes j)) (j.succAbove i)
    rw [Function.update_of_ne (j.succAbove_ne i)]

/-- During one activation all draws come from its own stream. The
routed machine agrees with the single-stream execution throughout it. -/
theorem optionalScheduler_single_slot {State : Type*} {k : ℕ}
    (draw : Set State) (advance : State → ℝ → State) (select : State → Fin (k+1))
    (state : State) (tapes : Fin (k+1) → BucketTape) (j : Fin (k+1)) (ticks : ℕ) :
    let single := optionalSchedulerDraw draw advance
      (fun (_ : State) (stream : BucketTape) => (stream 0,shiftBucketTape stream))
    let routed := optionalSchedulerDraw draw advance (fun s => popActivationTape (select s))
    (∀ i < ticks, let s := ((single^[i]) (state,tapes j)).1
      s ∈ draw → select s = j) →
    (routed^[ticks]) (state,tapes) =
      (((single^[ticks]) (state,tapes j)).1,Function.update tapes j ((single^[ticks]) (state,tapes j)).2) := by
  classical
  let single := optionalSchedulerDraw draw advance
    (fun (_ : State) (stream : BucketTape) => (stream 0,shiftBucketTape stream))
  let routed := optionalSchedulerDraw draw advance (fun s => popActivationTape (select s))
  dsimp only
  induction ticks with
  | zero =>
    intro _
    change (state,tapes) = (state,Function.update tapes j (tapes j))
    simp
  | succ t ih =>
    intro inside
    let p := (single^[t]) (state,tapes j)
    have agree := ih (fun i hi => inside i (by omega))
    change (routed^[t]) (state,tapes) = (p.1,Function.update tapes j p.2) at agree
    change (routed^[t+1]) (state,tapes) = _
    change _ = (((single^[t+1]) (state,tapes j)).1,Function.update tapes j ((single^[t+1]) (state,tapes j)).2)
    rw [Function.iterate_succ_apply' routed,Function.iterate_succ_apply' single,agree]
    change routed (p.1,Function.update tapes j p.2) =
      ((single p).1,Function.update tapes j (single p).2)
    by_cases draws : p.1 ∈ draw
    · have here : select p.1 = j := inside t (by omega) draws
      simp [routed,single,optionalSchedulerDraw,draws,here,popActivationTape_update,Function.update_idem]
    · simp [routed,single,optionalSchedulerDraw,draws]

/-- The single-tape schedule reads exactly the tape cells consumed by
the actual RAM, including across deterministic coordinator instructions. -/
theorem schedulerSequential_from (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (dec : Bool) (S : Strategy) (ω : BucketTape) (start : InteractionState) (ticks : ℕ) :
    let advance s x := onlineStep P n m b T ε G dec S (fun _ => x) s
    let pop (_ : InteractionState) (tape : BucketTape) := (tape 0,fun i => tape (i+1))
    let s := (onlineStep P n m b T ε G dec S ω)^[ticks] start
    (optionalSchedulerDraw (schedulerDrawStates P) advance pop)^[ticks]
      (start,fun i => ω (start.history.2.2.length+i)) = (s,fun i => ω (s.history.2.2.length+i)) := by
  classical
  dsimp only
  induction ticks with
  | zero => rfl
  | succ k ih =>
    let s := (onlineStep P n m b T ε G dec S ω)^[k] start
    let t := onlineStep P n m b T ε G dec S ω s
    rw [Function.iterate_succ_apply',ih]
    rw [show (onlineStep P n m b T ε G dec S ω)^[k+1] start = t by
      simp only [t,s,Function.iterate_succ_apply']]
    change optionalSchedulerDraw (schedulerDrawStates P)
      (fun u x => onlineStep P n m b T ε G dec S (fun _ => x) u)
      (fun _ (tape : BucketTape) => (tape 0,fun i => tape (i+1)))
      (s,fun i => ω (s.history.2.2.length+i)) = (t,fun i => ω (t.history.2.2.length+i))
    by_cases hd : s.done = true
    · simp [optionalSchedulerDraw,schedulerDrawStates,t,onlineStep,hd]
    by_cases hl : s.machine.halted = true
    · simp [optionalSchedulerDraw,schedulerDrawStates,t,onlineStep,hl]
    have d : s.done = false := Bool.eq_false_iff.mpr hd
    have live : s.machine.halted = false := Bool.eq_false_iff.mpr hl
    cases fetch : P[s.machine.pc]? with
    | none => simp [optionalSchedulerDraw,schedulerDrawStates,t,onlineStep,hd,hl,fetch]
    | some op =>
      cases op <;> simp [optionalSchedulerDraw,schedulerDrawStates,t,onlineStep,
        hd,hl,d,live,fetch,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] <;>
        split <;> (try split) <;> simp

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open MeasureTheory VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

noncomputable section

end

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open MeasureTheory

namespace AdaptiveRefresh.Main.Reduction

noncomputable section

theorem schedulerRouted_from_single (slots : ℕ) (P : OnlineProgram) (n m b T : ℕ)
    (ε : ℝ) (G : Graph) (dec : Bool) (S : Strategy) (s : InteractionState)
    (tapes : Fin (slots+1) → BucketTape) (ω : BucketTape) (ticks : ℕ)
    (stream : tapes (schedulerActiveSlot slots s) = fun i => ω (s.history.2.2.length+i))
    (only : ∀ i < ticks,
      let u := (onlineStep P n m b T ε G dec S ω)^[i] s
      u ∈ schedulerDrawStates P → u.machine.nr 1 = s.machine.nr 1) :
    let advance u x := onlineStep P n m b T ε G dec S (fun _ => x) u
    let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
      (fun u => popActivationTape (schedulerActiveSlot slots u))
    let t := (onlineStep P n m b T ε G dec S ω)^[ticks] s
    (routed^[ticks]) (s,tapes) =
      (t,Function.update tapes (schedulerActiveSlot slots s) (fun i => ω (t.history.2.2.length+i))) := by
  let advance u x := onlineStep P n m b T ε G dec S (fun _ => x) u
  let j := schedulerActiveSlot slots s
  let single := optionalSchedulerDraw (schedulerDrawStates P) advance
    (fun (_ : InteractionState) (tape : BucketTape) => (tape 0,shiftBucketTape tape))
  have perStep (i : ℕ) :
      (single^[i]) (s,tapes j) =
        ((onlineStep P n m b T ε G dec S ω)^[i] s,
          fun r => ω (((onlineStep P n m b T ε G dec S ω)^[i] s).history.2.2.length+r)) := by
    rw [stream]
    exact schedulerSequential_from P n m b T ε G dec S ω s i
  have fixed (i : ℕ) (hi : i < ticks) :
      let p := ((single^[i]) (s,tapes j)).1
      p ∈ schedulerDrawStates P → schedulerActiveSlot slots p = j := by
    rw [perStep i]
    dsimp only
    intro draws
    change _ = schedulerActiveSlot slots s
    simp [schedulerActiveSlot,only i hi draws]
  have main := optionalScheduler_single_slot (schedulerDrawStates P) advance (schedulerActiveSlot slots)
    s tapes j ticks fixed
  change _ = (((single^[ticks]) (s,tapes j)).1,Function.update tapes j ((single^[ticks]) (s,tapes j)).2) at main
  rw [perStep ticks] at main
  exact main

end

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

set_option maxHeartbeats 1400000

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

theorem onlineStep_live_work (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (dec : Bool) (S : Strategy) (ω : BucketTape) (s : InteractionState) (ticks : ℕ)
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

/-- Run a child to its next reported graph. The parent reaches its
coordinator with the graph still readable and the continuation saved.
The child checkpoint is private until the parent publishes its own. -/
theorem compiledSchedulerChild_checkpoint_state (leading trailing child : OnlineProgram)
    (coord n m b T cn cm cb cT : ℕ) (ε η : ℝ) (G childG : Graph) (dec childDec : Bool)
    (S childS : Strategy) (ω childTape : ℕ → ℝ) (s ch : InteractionState)
    (ready : ChildReady (schedulerChildEntry leading.length child) cn cm η childG ω childTape s ch)
    (more : ∃ i, ch.outputs.length <
      ((onlineStep child cn cm cb cT η childG childDec childS childTape)^[i] ch).outputs.length) :
    ∃ k ticks, ticks ≤ k*(4*s.machine.nr 2+18)+2 ∧ ∃ stores,
      let v := (onlineStep child cn cm cb cT η childG childDec childS childTape)^[k] ch
      let paused := pausedYield child cn cm cb cT η childG childDec childTape v
      let t := (onlineStep (compiledSchedulerChild leading coord child trailing) n m b T ε G dec S ω)^[ticks] s
      t.machine.pc = coord ∧ t.machine.nr 54 = schedulerChildEntry leading.length child (v.machine.pc+1) ∧
      t.work = s.work+ticks ∧ t.outputs = s.outputs ∧ t.G = s.G ∧ t.message = s.message ∧
      t.history.1 = s.history.1 ∧ t.history.2.1 = s.history.2.1 ∧
      paused.outputs = ch.outputs ++ [⟨v.G,readOutput (activeChildState t.machine v.machine.pc),v.work+1⟩] ∧
      activeChildState t.machine (v.machine.pc+1) = paused.machine ∧ ChildRunFrame s.machine t.machine ∧
      t.history.2.2.length + ch.history.2.2.length = s.history.2.2.length + v.history.2.2.length ∧
      v.done = false ∧ v.machine.halted = false ∧ child[v.machine.pc]? = some .yield ∧
      v.outputs = ch.outputs ∧ ChildLogSegment s.machine t.machine stores ∧
      ChildStoreTrace ch.machine stores v.machine ∧ stores.length ≤ k ∧
      t.done = false ∧ t.machine.halted = false ∧
      (∀ i < ticks, (onlineStep (compiledSchedulerChild leading coord child trailing)
        n m b T ε G dec S ω)^[i] s ∈ schedulerDrawStates (compiledSchedulerChild leading coord child trailing) →
        ((onlineStep (compiledSchedulerChild leading coord child trailing) n m b T ε G dec S ω)^[i] s).machine.nr 1 =
          s.machine.nr 1) := by
  let f := onlineStep (compiledSchedulerChild leading coord child trailing) n m b T ε G dec S ω
  let g := onlineStep child cn cm cb cT η childG childDec childS childTape
  obtain ⟨k,prev,vd,vh,fetch,_,steps⟩ := scheduler_reaches_next_yield more
  obtain ⟨ticks,cost,stores,r,frame,work,outs,graph,msg,nats,reals,counts,logged,trace,storeCount,slotOnly⟩ :=
    compiledSchedulerChild_run leading trailing child
    coord n m b T cn cm cb cT ε η G childG dec childDec S childS ω childTape s ch ready k steps
  let v := g^[k] ch
  let u := f^[ticks] s
  let pc := v.machine.pc
  change v.done = false at vd
  change v.machine.halted = false at vh
  change child[v.machine.pc]? = some .yield at fetch
  have live : u.machine.halted = false := (congrArg ArithmeticState.halted r.machine).symm.trans vh
  obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp fetch
  change child[pc] = _ at eq
  have decomposition : child.take pc ++ OnlineInstruction.yield :: child.drop (pc+1) = child := by
    rw [← eq,← List.drop_eq_getElem_cons lt,List.take_append_drop]
  have jump := compiledSchedulerChild_yield leading trailing (child.take pc) (child.drop (pc+1))
    coord n m b T ε G dec S ω u
  dsimp only at jump
  rw [decomposition,List.length_take,Nat.min_eq_left lt.le] at jump
  have jumped := jump r.pc r.running live
  let t := f^[2] u
  have shadow (j : ℕ) : activeChildState t.machine j = activeChildState u.machine j := by
    dsimp only [t,f]
    rw [jumped]
    simp [activeChildState,virtualState,Function.update_apply,childReg]
    funext i
    simp [show 64+i ≠ 54 by omega]
  have paused := pausedYield_visible_frame (n := cn) (m := cm) (b := cb) (T := cT) (ε := η)
    (G := childG) (dec := childDec) (ω := childTape) vd vh fetch
  have jumpFrame : ChildRunFrame u.machine t.machine := by
    change ChildRunFrame u.machine (f^[2] u).machine
    dsimp only [f]
    rw [jumped]
    refine ChildRunFrame.of_unchanged_banks ?_ rfl rfl
    intro j hj
    change Function.update u.machine.nr 54 _ j = u.machine.nr j
    exact Function.update_of_ne (by omega) _ _
  have logAtEnd : ChildLogSegment s.machine t.machine stores := by
    have cursor : t.machine.nr 40 = u.machine.nr 40 := by
      change (f^[2] u).machine.nr 40 = u.machine.nr 40
      dsimp only [f]
      simp only [jumped,Function.update_of_ne (by decide : (40 : ℕ) ≠ 54)]
    have coordLog : ChildLogSegment u.machine t.machine [] := ChildLogSegment.empty r.log cursor
    simpa only [List.append_nil] using logged.append coordLog frame jumpFrame ready.log
  refine ⟨k,2+ticks,by omega,stores,?_⟩
  dsimp only
  rw [Function.iterate_add_apply]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,frame.trans jumpFrame,?_,vd,vh,fetch,prev,logAtEnd,trace,storeCount,?_,?_,?_⟩
  · exact congrArg (fun z : InteractionState => z.machine.pc) jumped
  · simpa using congrArg (fun z : InteractionState => z.machine.nr 54) jumped
  · change t.work = _
    rw [show t.work = u.work+2 from congrArg InteractionState.work jumped,work]
    omega
  · exact (congrArg InteractionState.outputs jumped).trans outs
  · exact (congrArg InteractionState.G jumped).trans graph
  · exact (congrArg InteractionState.message jumped).trans msg
  · exact (congrArg (fun z : InteractionState => z.history.1) jumped).trans nats
  · exact (congrArg (fun z : InteractionState => z.history.2.1) jumped).trans reals
  · rw [paused.1,prev,shadow,← r.machine]
  · have machine : (pausedYield child cn cm cb cT η childG childDec childTape v).machine =
        {v.machine with pc := pc+1} := by
      simp [pausedYield,onlineStep,vd,vh,fetch,pc,deliver_empty_message]
    rw [machine,shadow]
    exact congrArg (fun q : ArithmeticState => {q with pc := pc+1}) r.machine.symm
  · exact (congrArg (fun z : InteractionState => z.history.2.2.length + ch.history.2.2.length) jumped).trans counts
  · exact (congrArg InteractionState.done jumped).trans r.running
  · exact (congrArg (fun z : InteractionState => z.machine.halted) jumped).trans live
  · intro i hi marked
    by_cases before : i < ticks
    · exact slotOnly i before marked
    · let j := i-ticks
      have time : i = j+ticks := by dsimp [j]; omega
      have remain : j < 2 := by omega
      have quiet : t.history.2.2.length = u.history.2.2.length := by
        change (f^[2] u).history.2.2.length = u.history.2.2.length
        dsimp only [f]
        simp only [jumped]
      rw [time,Function.iterate_add_apply] at marked
      exact (noDraw_of_equal_count (compiledSchedulerChild leading coord child trailing) n m b T ε G
        dec S ω u 2 quiet j remain marked).elim

theorem scheduler_routed_checkpoint_state (leading trailing child : OnlineProgram)
    (coord n m b T cn cm cb cT : ℕ) (ε η : ℝ) (G childG : Graph) (dec childDec : Bool)
    (S childS : Strategy) (outer childTape : ℕ → ℝ) (s ch : InteractionState)
    (pc : s.machine.pc = schedulerChildEntry leading.length child ch.machine.pc)
    (machine : ch.machine = activeChildState s.machine ch.machine.pc)
    (inputs : ChildInputArrays s.machine cn cm η childG ch.message)
    (fits : s.machine.nr 1 < 2^s.machine.nr 2) (log : ChildLogConfigured s.machine)
    (running : s.done = false)
    (more : ∃ i, ch.outputs.length <
      ((onlineStep child cn cm cb cT η childG childDec childS childTape)^[i] ch).outputs.length) :
    ∃ k ticks, ticks ≤ k*(4*s.machine.nr 2+18)+2 ∧ ∃ stores,
      let v := (onlineStep child cn cm cb cT η childG childDec childS childTape)^[k] ch
      let paused := pausedYield child cn cm cb cT η childG childDec childTape v
      let P := compiledSchedulerChild leading coord child trailing
      (∀ i, ch.history.2.2.length+i < v.history.2.2.length →
        outer (s.history.2.2.length+i) = childTape (ch.history.2.2.length+i)) →
      let t := (onlineStep P n m b T ε G dec S outer)^[ticks] s
      t.machine.pc = coord ∧ t.machine.nr 54 = schedulerChildEntry leading.length child (v.machine.pc+1) ∧
      t.work = s.work+ticks ∧ t.outputs = s.outputs ∧ t.G = s.G ∧ t.message = s.message ∧
      t.history.1 = s.history.1 ∧ t.history.2.1 = s.history.2.1 ∧
      paused.outputs = ch.outputs ++ [⟨v.G,readOutput (activeChildState t.machine v.machine.pc),v.work+1⟩] ∧
      activeChildState t.machine (v.machine.pc+1) = paused.machine ∧ ChildRunFrame s.machine t.machine ∧
      t.history.2.2.length + ch.history.2.2.length = s.history.2.2.length + v.history.2.2.length ∧
      v.done = false ∧ v.machine.halted = false ∧ child[v.machine.pc]? = some .yield ∧
      v.outputs = ch.outputs ∧ ChildLogSegment s.machine t.machine stores ∧
      ChildStoreTrace ch.machine stores v.machine ∧ stores.length ≤ k ∧
      t.done = false ∧ t.machine.halted = false ∧
      (∀ i < ticks, (onlineStep P n m b T ε G dec S outer)^[i] s ∈ schedulerDrawStates P →
        ((onlineStep P n m b T ε G dec S outer)^[i] s).machine.nr 1 = s.machine.nr 1) := by
  let tape := schedulerSegmentTape outer childTape s.history.2.2.length ch.history.2.2.length
  have ready : ChildReady (schedulerChildEntry leading.length child) cn cm η childG tape childTape s ch :=
    ⟨pc,machine,inputs,fits,log,running,schedulerSegmentTape_tail outer childTape _ _⟩
  obtain ⟨k,ticks,bound,stores,verified⟩ := compiledSchedulerChild_checkpoint_state leading trailing child
    coord n m b T cn cm cb cT ε η G childG dec childDec S childS tape childTape s ch ready more
  refine ⟨k,ticks,bound,stores,?_⟩
  dsimp only at verified ⊢
  intro agree
  obtain ⟨pc',resume,work,outs,graph,msg,nats,reals,output,paused,frame,counts,live,alive,yield,prior,stored,trace,
    count,tRunning,tLive,slotOnly⟩ := verified
  let P := compiledSchedulerChild leading coord child trailing
  let stitched := onlineStep P n m b T ε G dec S tape
  let visible := onlineStep P n m b T ε G dec S outer
  have stateEq (j : ℕ) (hj : j ≤ ticks) : visible^[j] s = stitched^[j] s := by
    apply schedulerSegment_replay P n m b T ε G dec S outer childTape s ch.history.2.2.length j
    intro i hi
    apply agree
    change s.history.2.2.length+i < (stitched^[j] s).history.2.2.length at hi
    have more := schedulerDrawCount_mono P n m b T ε G dec S tape s hj
    change (stitched^[j] s).history.2.2.length ≤ (stitched^[ticks] s).history.2.2.length at more
    change (stitched^[ticks] s).history.2.2.length + _ = _ at counts
    omega
  rw [show visible^[ticks] s = _ from stateEq ticks le_rfl]
  refine ⟨pc',resume,work,outs,graph,msg,nats,reals,output,paused,frame,counts,live,alive,yield,prior,stored,trace,count,
    tRunning,tLive,?_⟩
  intro i hi active
  rw [show visible^[i] s = _ from stateEq i hi.le] at active ⊢
  exact slotOnly i hi active

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

/-- Run one mounted context in the experiment with independent slot
tapes. The physical machine reaches the private checkpoint and only
that context's unread tape changes. -/
theorem expander_routed_activation (slots : ℕ) (leading trailing child : OnlineProgram)
    (coord n m T cn cm cT : ℕ) (ε η : ℝ) (G childG : Graph) (dec childDec : Bool)
    (S childS : Strategy) (s ch : InteractionState) (tapes : Fin (slots+1) → BucketTape)
    (childTape : BucketTape)
    (pc : s.machine.pc = schedulerChildEntry leading.length child ch.machine.pc)
    (machine : ch.machine = activeChildState s.machine ch.machine.pc)
    (inputs : ChildInputArrays s.machine cn cm η childG ch.message)
    (fits : s.machine.nr 1 < 2^s.machine.nr 2) (log : ChildLogConfigured s.machine)
    (running : s.done = false)
    (tape : tapes (schedulerActiveSlot slots s) = fun i => childTape (ch.history.2.2.length+i))
    (more : ∃ i, ch.outputs.length <
      ((onlineStep child cn cm 0 cT η childG childDec childS childTape)^[i] ch).outputs.length) :
    ∃ k ticks, ticks ≤ k*(4*s.machine.nr 2+18)+2 ∧ ∃ stores,
      let v := (onlineStep child cn cm 0 cT η childG childDec childS childTape)^[k] ch
      let paused := pausedYield child cn cm 0 cT η childG childDec childTape v
      let P := compiledSchedulerChild leading coord child trailing
      let advance u x := onlineStep P n m 0 T ε G dec S (fun _ => x) u
      let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
        (fun u => popActivationTape (schedulerActiveSlot slots u))
      let t := ((routed^[ticks]) (s,tapes)).1
      t.machine.pc = coord ∧ t.machine.nr 54 = schedulerChildEntry leading.length child (v.machine.pc+1) ∧
      t.work = s.work+ticks ∧ t.outputs = s.outputs ∧ t.G = s.G ∧ t.message = s.message ∧
      t.history.1 = s.history.1 ∧ t.history.2.1 = s.history.2.1 ∧
      paused.outputs = ch.outputs ++ [⟨v.G,readOutput (activeChildState t.machine v.machine.pc),v.work+1⟩] ∧
      activeChildState t.machine (v.machine.pc+1) = paused.machine ∧ ChildRunFrame s.machine t.machine ∧
      ChildLogSegment s.machine t.machine stores ∧ ChildStoreTrace ch.machine stores v.machine ∧ stores.length ≤ k ∧
      v.done = false ∧ v.machine.halted = false ∧ child[v.machine.pc]? = some .yield ∧
      v.outputs = ch.outputs ∧ v.work = ch.work+k ∧
      t.done = false ∧ t.machine.halted = false ∧
      ((routed^[ticks]) (s,tapes)).2 =
        Function.update tapes (schedulerActiveSlot slots s) (fun i => childTape (v.history.2.2.length+i)) ∧
      t.history.2.2.length + ch.history.2.2.length = s.history.2.2.length + v.history.2.2.length ∧
      ∀ i < ticks, let u := ((routed^[i]) (s, tapes)).1
        u ∈ schedulerDrawStates P → schedulerActiveSlot slots u = schedulerActiveSlot slots s := by
  let outer := schedulerSegmentTape (fun _ => 0) childTape s.history.2.2.length ch.history.2.2.length
  obtain ⟨k,ticks,bound,stores,ready⟩ := scheduler_routed_checkpoint_state leading trailing child
    coord n m 0 T cn cm 0 cT ε η G childG dec childDec S childS outer childTape s ch pc machine
    inputs fits log running more
  have visible (i : ℕ) : outer (s.history.2.2.length+i) = childTape (ch.history.2.2.length+i) :=
    schedulerSegmentTape_tail (fun _ => 0) childTape _ _ i
  dsimp only at ready
  obtain ⟨pos,resume,work,outputs,graph,msg,histN,histR,snapshot,view,frame,counts,vRunning,vLive,vFetch,vPrevious,logCells,
    storeTrace,storeCount,tRunning,tLive,ownDraw⟩ := ready (fun i _ => visible i)
  let P := compiledSchedulerChild leading coord child trailing
  let t := (onlineStep P n m 0 T ε G dec S outer)^[ticks] s
  let v := (onlineStep child cn cm 0 cT η childG childDec childS childTape)^[k] ch
  have stream : tapes (schedulerActiveSlot slots s) = fun i => outer (s.history.2.2.length+i) := by
    rw [tape]
    exact funext fun i => (visible i).symm
  have run := schedulerRouted_from_single slots P n m 0 T ε G dec S s tapes outer ticks stream ownDraw
  refine ⟨k,ticks,bound,stores,?_⟩
  dsimp only
  rw [run]
  have spent := onlineStep_live_work child cn cm 0 cT η childG childDec childS childTape ch k vRunning vLive
  refine ⟨pos,resume,work,outputs,graph,msg,histN,histR,snapshot,view,frame,logCells,storeTrace,storeCount,
    vRunning,vLive,vFetch,vPrevious,spent,tRunning,tLive,?_,counts,?_⟩
  · have localMonotone := schedulerDrawCount_mono child cn cm 0 cT η childG childDec childS childTape ch
      (Nat.zero_le k)
    change ch.history.2.2.length ≤ v.history.2.2.length at localMonotone
    change t.history.2.2.length+ch.history.2.2.length = s.history.2.2.length+v.history.2.2.length at counts
    change Function.update tapes (schedulerActiveSlot slots s) (fun i => outer (t.history.2.2.length+i)) =
      Function.update tapes (schedulerActiveSlot slots s) (fun i => childTape (v.history.2.2.length+i))
    apply congrArg (Function.update tapes (schedulerActiveSlot slots s))
    funext i
    have here : t.history.2.2.length+i =
        s.history.2.2.length+(t.history.2.2.length-s.history.2.2.length+i) := by omega
    rw [here,visible]
    congr 1
    omega
  · intro i hi
    have through := schedulerRouted_from_single slots P n m 0 T ε G dec S s tapes outer i stream
      (fun j hj => ownDraw j (hj.trans hi))
    dsimp only at through
    rw [through]
    intro reads
    have active := ownDraw i hi reads
    unfold schedulerActiveSlot
    rw [active]

end AdaptiveRefresh.Main.Reduction

theorem solution : type_of% @AdaptiveRefresh.Main.Reduction.expander_routed_activation :=
  @AdaptiveRefresh.Main.Reduction.expander_routed_activation
