-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.expanderLoop_initialFresh
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-13T00:41:39.000806+00:00
-- url     : https://prove2.me/submissions/2357e557-a7d3-4448-9474-5b33c354b381

import Definitions.hex_8f.hex_da.Def_AdaptiveRefresh_Main_ExpanderLoopState

set_option autoImplicit false

open MeasureTheory Filter VehicleRoutingSurvey.Routing
open scoped ENNReal BigOperators Topology

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

namespace AdaptiveRefresh.Main.Reduction

theorem storeLogArenaCode_length : storeLogArenaCode.length = 28 := rfl

end AdaptiveRefresh.Main.Reduction

namespace AdaptiveRefresh.Main.Reduction

def onlineCoreCode (P : OnlineProgram) : List ArithmeticInstruction :=
  P.map fun op => match op with
    | .core instruction => instruction
    | _ => .halt

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

theorem expanderInitialDispatch_correct (exactEntry denseEntry n m T : ℕ)
    (eps : ℝ) (G : Graph) (S : Strategy) (tape : BucketTape) (trailing : OnlineProgram) :
    let t := interaction (expanderInitialDispatch exactEntry denseEntry ++ trailing) n m 0 T eps G true S tape 10
    t.machine.pc = (if G.length ≤ n then exactEntry else denseEntry) ∧
      t.machine.nr 25 = m ∧ t.machine.nr 60 = G.length ∧
      t.machine.nr 61 = G.length ∧ t.machine.nr 62 = n ∧ t.machine.rr 0 = eps ∧
      t.machine.nm = (fun _ => 0) ∧ t.machine.rm = (fun _ => 0) ∧
      t.G = G ∧ t.work = 10 ∧ t.outputs = [] ∧ t.done = false ∧ t.machine.halted = false ∧
      t.history = ([], [], []) ∧ (∀ j ≥ 64, t.machine.nr j = 0 ∧ t.machine.rr j = 0) := by
  simp [interaction, expanderInitialDispatch, Function.iterate_succ_apply', onlineStep,
    arithmeticStep, onlineCoreCode, List.getElem?_map, initialNatInput, initialRealInput,
    Function.update_apply]
  intro j hj
  simp [show j ≠ 61 by omega, show j ≠ 8 by omega, show j ≠ 60 by omega,
    show j ≠ 25 by omega, show j ≠ 62 by omega, show j ≠ 0 by omega]

end AdaptiveRefresh.Main.Reduction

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

def capacityCounter (s : ArithmeticState) (capacity exponent : ℕ) (accuracy : ℝ) : Prop :=
  s.pc = 5 ∧ s.halted = false ∧ s.nr 0 = capacity ∧ s.nr 1 = 2 ^ exponent ∧
    s.nr 2 = exponent ∧ s.nr 3 = 1 ∧ s.rr 1 = 1 ∧ s.rr 2 = exponent ∧ s.rr 0 = accuracy

theorem capacityBits_init (s : ArithmeticState) (hpc : s.pc = 0)
    (hh : s.halted = false) :
    capacityCounter ((arithmeticStep capacityBitsCode)^[5] s) (s.nr 0) 0 (s.rr 0) := by
  simp [capacityCounter, capacityBitsCode, arithmeticStep, hpc, hh, Function.iterate_succ_apply']

theorem capacityBits_double {s : ArithmeticState} {m j : ℕ} {accuracy : ℝ}
    (hs : capacityCounter s m j accuracy) (hle : 2 ^ j ≤ m) :
    capacityCounter ((arithmeticStep capacityBitsCode)^[5] s) m (j + 1) accuracy := by
  obtain ⟨hpc, hh, hM, hp, hexp, hu, hru, hrexp, hAccuracy⟩ := hs
  simp [capacityCounter, capacityBitsCode, arithmeticStep, hpc, hh, hM, hp, hexp, hu,
    hru, hrexp, hAccuracy, hle, pow_succ, Function.iterate_succ_apply']
  omega

theorem capacityBits_count (s : ArithmeticState) (hpc : s.pc = 0)
    (hh : s.halted = false) (j : ℕ) (hj : j ≤ capacityBits (s.nr 0)) :
    capacityCounter ((arithmeticStep capacityBitsCode)^[5 * j + 5] s) (s.nr 0) j (s.rr 0) := by
  induction j with
  | zero => simpa using capacityBits_init s hpc hh
  | succ j ih =>
    have hM : s.nr 0 ≠ 0 := by
      intro hz
      simp [capacityBits, hz] at hj
    have hleLog : j ≤ (s.nr 0).log2 := by
      simpa [capacityBits, hM] using hj
    have hle := (Nat.le_log2 hM).mp hleLog
    have htime : 5 * (j + 1) + 5 = 5 + (5 * j + 5) := by omega
    rw [htime, Function.iterate_add_apply]
    exact capacityBits_double (ih (Nat.le_of_succ_le hj)) hle

theorem capacityBitsCode_correct (s : ArithmeticState) (hpc : s.pc = 0) (hh : s.halted = false) :
    let b := capacityBits (s.nr 0)
    let t := (arithmeticStep capacityBitsCode)^[5 * b + 6] s
    t.pc = 10 ∧ t.halted = false ∧ t.nr 2 = b ∧ t.rr 2 = (b : ℝ) ∧ t.rr 0 = s.rr 0 := by
  let b := capacityBits (s.nr 0)
  let u := (arithmeticStep capacityBitsCode)^[5 * b + 5] s
  have hu : capacityCounter u (s.nr 0) b (s.rr 0) := capacityBits_count s hpc hh b le_rfl
  obtain ⟨hpc', hh', hM, hp, hexp, _, _, hr, hAccuracy⟩ := hu
  have hn : ¬2 ^ b ≤ s.nr 0 := not_le.mpr (capacity_lt_two_pow_bits _)
  have htime : 5 * b + 6 = (5 * b + 5) + 1 := by omega
  have hRun : (arithmeticStep capacityBitsCode)^[5 * b + 6] s =
      arithmeticStep capacityBitsCode u := by
    rw [htime, Function.iterate_succ_apply']
  have hExit (v : ArithmeticState)
      (hvpc : v.pc = 5) (hvh : v.halted = false) (hBranch : ¬v.nr 1 ≤ v.nr 0) :
      let t := arithmeticStep capacityBitsCode v
      t.pc = 10 ∧ t.halted = false ∧ t.nr 2 = v.nr 2 ∧ t.rr 2 = v.rr 2 ∧
        t.rr 0 = v.rr 0 := by
    simp [arithmeticStep, capacityBitsCode, hvpc, hvh, hBranch]
  have hBranch : ¬u.nr 1 ≤ u.nr 0 := by simpa only [hp, hM] using hn
  change ((arithmeticStep capacityBitsCode)^[5 * b + 6] s).pc = 10 ∧
    ((arithmeticStep capacityBitsCode)^[5 * b + 6] s).halted = false ∧
    ((arithmeticStep capacityBitsCode)^[5 * b + 6] s).nr 2 = b ∧
    ((arithmeticStep capacityBitsCode)^[5 * b + 6] s).rr 2 = (b : ℝ) ∧
    ((arithmeticStep capacityBitsCode)^[5 * b + 6] s).rr 0 = s.rr 0
  rw [hRun]
  simpa only [hexp, hr, hAccuracy] using hExit u hpc' hh' hBranch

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

open MeasureTheory Filter

open scoped Topology

namespace AdaptiveRefresh.Main.Reduction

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

theorem replayIndex_spec (isMatch : History → ℕ → Prop) (h : History)
    (hit : ∃ j, isMatch h j) : isMatch h (replayIndex isMatch h) := by
  classical
  exact (Nat.find_spec (replayHit_exists isMatch h)).elim id (fun hf => (hf.2 hit).elim)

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

theorem interaction_after_inactive (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ)
    (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) {i j : ℕ} (hij : i ≤ j)
    (hinactive : (interaction P n m b T ε G dec S ω i).done = true ∨
      (interaction P n m b T ε G dec S ω i).machine.halted = true) :
    interaction P n m b T ε G dec S ω j = interaction P n m b T ε G dec S ω i := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j _ ih =>
    unfold interaction
    rw [Function.iterate_succ_apply']
    change onlineStep P n m b T ε G dec S ω (interaction P n m b T ε G dec S ω j) = _
    rw [ih]
    change onlineStep P n m b T ε G dec S ω (interaction P n m b T ε G dec S ω i) =
      interaction P n m b T ε G dec S ω i
    simp [onlineStep,hinactive]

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

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

theorem storeLogArena_correct (s : ArithmeticState) (hp : s.pc = 0) (hl : s.halted = false) :
    let t := (arithmeticStep storeLogArenaCode)^[2*(4*s.nr 2+6)+10] s
    t.pc = 28 ∧ t.halted = false ∧ t.nr 1 = s.nr 1 ∧ t.nr 2 = s.nr 2 ∧ t.nr 56 = s.nr 56 ∧
      t.nr 38 = ledgerLogAddress (s.nr 2) (s.nr 56) 0 ∧ t.nr 40 = t.nr 38 ∧
      t.nr 41 = 8*2^s.nr 2 ∧ t.nm = s.nm ∧ t.rm = s.rm ∧ t.rr = s.rr := by
  let f := arithmeticStep storeLogArenaCode
  let ticks := 4*s.nr 2+6
  let front : List ArithmeticInstruction := [.natConst 0 1]
  let tail := logPointerSetup ++ contextAddressCode.map (relocateBranch 16) ++
    [.natSub 38 4 1] ++ resetStoreLogCode
  let u : ArithmeticState := {s with pc := 0,nr := Function.update s.nr 0 1}
  have first : f s = shiftPC 1 u := by
    simp [f,storeLogArenaCode,u,shiftPC,arithmeticStep,hp,hl]
  let v := (arithmeticStep contextAddressCode)^[ticks] u
  obtain ⟨pos,live,addr,nat,real,_,rr⟩ := contextAddressCode_correct [] u rfl hl
  simp only [List.append_nil,show u.nr 2 = s.nr 2 by simp [u]] at pos live addr nat real rr
  change v.pc = 9 at pos
  change v.halted = false at live
  have regs (j : ℕ) (h : j = 1 ∨ j = 2 ∨ 7 ≤ j) : v.nr j = s.nr j := by
    have h0 : j ≠ 0 := by omega
    simpa [u,h0] using (contextAddressCode_registers u ticks j (by omega)).1
  have physical : v.nr 4 = 2^s.nr 2+s.nr 1 := by
    change v.nr 4 = _ at addr
    rw [addr]
    simp [u,contextAddress]
  have calcStride := relocateBranch_liveRun front contextAddressCode tail u ticks live
  change f^[ticks] (shiftPC 1 u) = shiftPC 1 v at calcStride
  let w : ArithmeticState := {v with
    pc := 0
    nr := Function.update (Function.update v.nr 41 (8*2^s.nr 2)) 0 (s.nr 56+5)}
  have setup : f^[6] (shiftPC 1 v) = shiftPC 16 w := by
    have stride : v.nr 4 - v.nr 1 = 2^s.nr 2 := by rw [physical,regs 1 (by simp),Nat.add_sub_cancel]
    have g0 : storeLogArenaCode[10]? = some (.natSub 41 4 1) := rfl
    have g1 : storeLogArenaCode[11]? = some (.natAdd 41 41 41) := rfl
    have g2 : storeLogArenaCode[12]? = some (.natAdd 41 41 41) := rfl
    have g3 : storeLogArenaCode[13]? = some (.natAdd 41 41 41) := rfl
    have g4 : storeLogArenaCode[14]? = some (.natConst 0 5) := rfl
    have g5 : storeLogArenaCode[15]? = some (.natAdd 0 56 0) := rfl
    simp [f,w,shiftPC,arithmeticStep,Function.iterate_succ_apply',
      pos,live,stride,regs 56 (by omega),g0,g1,g2,g3,g4,g5]
    funext j
    by_cases h0 : j = 0 <;> by_cases h41 : j = 41 <;> simp [h0,h41] <;> ring
  let before := front ++ contextAddressCode.map (relocateBranch 1) ++ logPointerSetup
  let after : List ArithmeticInstruction := [.natSub 38 4 1] ++ resetStoreLogCode
  let z := (arithmeticStep contextAddressCode)^[ticks] w
  have wb : w.nr 2 = s.nr 2 := by simp [w,regs 2 (by simp)]
  obtain ⟨pz,lz,az,nz,rz,_,rrz⟩ := contextAddressCode_correct [] w rfl live
  simp only [List.append_nil,wb] at pz lz az nz rz rrz
  change z.pc = 9 at pz
  change z.halted = false at lz
  have stored (j : ℕ) (safe : j < 3 ∨ 7 ≤ j) : z.nr j = w.nr j := by
    simpa only [wb] using (contextAddressCode_registers w (4*w.nr 2+6) j safe).1
  have value : z.nr 4-z.nr 1 = ledgerLogAddress (s.nr 2) (s.nr 56) 0 := by
    have h : z.nr 4 = contextAddress (s.nr 2) (w.nr 1) (w.nr 0) := az
    rw [h,stored 1 (by omega)]
    simp [ledgerLogAddress,w,contextAddress]
  have calcPointer := relocateBranch_liveRun before contextAddressCode after w ticks lz
  change f^[ticks] (shiftPC 16 w) = shiftPC 16 z at calcPointer
  let destination := ledgerLogAddress (s.nr 2) (s.nr 56) 0
  have finish : f^[3] (shiftPC 16 z) = {z with
      pc := 28
      nr := Function.update (Function.update (Function.update z.nr 38 destination) 8 0) 40 destination} := by
    have g0 : storeLogArenaCode[25]? = some (.natSub 38 4 1) := rfl
    have g1 : storeLogArenaCode[26]? = some (.natConst 8 0) := rfl
    have g2 : storeLogArenaCode[27]? = some (.natAdd 40 38 8) := rfl
    simp [f,arithmeticStep,shiftPC,pz,lz,Function.iterate_succ_apply',value,destination,g0,g1,g2]
  change let t := f^[2*ticks+10] s; _
  dsimp only
  rw [show 2*ticks+10 = 3+(ticks+(6+(ticks+1))) by omega,
    Function.iterate_add_apply f 3 (ticks+(6+(ticks+1))),
    Function.iterate_add_apply f ticks (6+(ticks+1)),Function.iterate_add_apply f 6 (ticks+1),
    Function.iterate_add_apply f ticks 1,Function.iterate_one,first,calcStride,setup,calcPointer,finish]
  refine ⟨rfl,lz,?_,?_,?_,by simp [destination],by simp,?_,nz.trans nat,rz.trans real,rrz.trans rr⟩ <;>
    simp [w,stored,regs]

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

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

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

theorem ChildArray.ofFn_eq {α : Type*} {mem : ℕ → α} {base len : ℕ} {values : List α}
    (a : ChildArray mem base len values) :
    List.ofFn (fun i : Fin len => mem (base+i.val)) = values := by
  apply List.ext_getElem
  · simpa only [List.length_ofFn] using a.length_eq
  · intro i _ hi
    simpa only [List.getElem_ofFn] using a.cells i hi

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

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

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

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

def unreadActivationTapes {k : ℕ} (tapes : Fin (k+1) → BucketTape) (seen : Fin (k+1) → ℕ) :
    Fin (k+1) → BucketTape := fun j i => tapes j (seen j+i)

/-- The counter model used for transcript replay is the same execution
as the unread-stream model used for the probability bound. -/
theorem routedReadRun_tape_view {State : Type*} {k : ℕ} (draw : Set State)
    (advance : State → ℝ → State) (select : State → Fin (k+1)) (tapes : Fin (k+1) → BucketTape)
    (state : State) (seen : Fin (k+1) → ℕ) (ticks : ℕ) :
    let routed := optionalSchedulerDraw draw advance (fun s => popActivationTape (select s))
    let q := (routedReadStep draw select advance tapes)^[ticks] (state,seen)
    (routed^[ticks]) (state,unreadActivationTapes tapes seen) =
      (q.1,unreadActivationTapes tapes q.2) := by
  classical
  let routed := optionalSchedulerDraw draw advance (fun s => popActivationTape (select s))
  let fromCounters (p : State × (Fin (k+1) → ℕ)) := (p.1,unreadActivationTapes tapes p.2)
  let counter := routedReadStep draw select advance tapes
  have step (p : State × (Fin (k+1) → ℕ)) : routed (fromCounters p) = fromCounters (counter p) := by
    by_cases active : p.1 ∈ draw
    · simp [routed,fromCounters,counter,routedReadStep,optionalSchedulerDraw,active,popActivationTape_update,
        routedTapeStep,unreadActivationTapes,shiftBucketTape]
      funext j i
      by_cases same : j = select p.1 <;>
        simp [unreadActivationTapes,shiftBucketTape,Function.update_apply,same,
          Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]
    · simp [routed,fromCounters,counter,routedReadStep,optionalSchedulerDraw,active]
  change (routed^[ticks]) (fromCounters (state,seen)) = fromCounters ((counter^[ticks]) (state,seen))
  induction ticks with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply' routed,Function.iterate_succ_apply' counter,ih,step]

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

theorem noStore_run (P : List ArithmeticInstruction) (s : ArithmeticState) (ticks : ℕ)
    (safe : ∀ op ∈ P, (∀ a v, op ≠ .natStore a v) ∧ (∀ a v, op ≠ .realStore a v)) :
    let t := (arithmeticStep P)^[ticks] s
    t.nm = s.nm ∧ t.rm = s.rm := by
  induction ticks with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    let q := (arithmeticStep P)^[k] s
    have once : (arithmeticStep P q).nm = q.nm ∧ (arithmeticStep P q).rm = q.rm := by
      by_cases stopped : q.halted = true
      · simp [arithmeticStep,stopped]
      · cases h : P[q.pc]? with
        | none => simp [arithmeticStep,stopped,h]
        | some op =>
          have allowed := safe op (List.mem_of_getElem? h)
          cases op <;> simp_all [arithmeticStep] <;> split <;> simp
    dsimp only at ih ⊢
    rw [Function.iterate_succ_apply']
    exact ⟨once.1.trans ih.1,once.2.trans ih.2⟩

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

/-- A compiled child occupies its logical end address plus one halt
sentinel. This is independent of the callback target. -/
theorem expanderCompiledChild_length (leading trailing child : OnlineProgram) (callback : ℕ) :
    (compiledSchedulerChild leading callback child trailing).length =
      schedulerChildEntry leading.length child child.length + 1 + trailing.length := by
  simp [compiledSchedulerChild, schedulerChildEntry, blocks_length, Nat.add_assoc]
  omega

theorem bootstrap_prefix (pre seed child middle next body : OnlineProgram)
    (D q K entry callback finish stop : ℕ) :
    ∃ suffix, compiledSchedulerChild
      (compiledSchedulerChild (compiledSchedulerChild
        (expanderDenseBootstrap pre [] D q K entry ++ seed) callback child []) finish middle [])
      stop next body = expanderDenseBootstrap pre suffix D q K entry := by
  let L := expanderDenseBootstrap pre [] D q K entry ++ seed
  let A := compiledSchedulerChild L callback child []
  let B := compiledSchedulerChild A finish middle []
  let rest := seed ++ blocks (schedulerChildEntry L.length child) callback 0 child ++ [.core .halt] ++
    blocks (schedulerChildEntry A.length middle) finish 0 middle ++ [.core .halt] ++
    blocks (schedulerChildEntry B.length next) stop 0 next ++ [.core .halt] ++ body
  refine ⟨rest, ?_⟩
  simp only [rest, B, A, L, compiledSchedulerChild, expanderDenseBootstrap, List.append_nil, List.append_assoc]

theorem expanderCoordinator_bootLayout (D q samplingK : ℕ) :
    let addresses := expanderCoordinatorAddresses D q samplingK
    ∃ suffix, expanderCoordinatorProgram D q samplingK =
      expanderDenseBootstrap (expanderInitialDispatch 10 10) suffix D q samplingK addresses.initialization := by
  dsimp only
  unfold expanderCoordinatorAddresses expanderCoordinatorProgram expanderCoordinatorAssembly
  dsimp only
  apply bootstrap_prefix

theorem bootstrap_starts_with (pre suffix : OnlineProgram) (D q K entry : ℕ) :
    ∃ rest, expanderDenseBootstrap pre suffix D q K entry = pre ++ rest := by
  let code := expanderDensePrologueCode D q
  let rest := (code.map fun op => OnlineInstruction.core (relocateBranch pre.length op)) ++
    schedulerBootCode (pre.length + code.length) K entry ++ suffix
  refine ⟨rest, ?_⟩
  simp only [rest, code, expanderDenseBootstrap, embedCoreBlock,
    List.append_nil, List.append_assoc, List.length_append, List.length_map]

theorem expanderCoordinator_initial (D q samplingK n m T : ℕ) (eps : ℝ)
    (G : Graph) (S : Strategy) (tape : BucketTape) :
    let t := interaction (expanderCoordinatorProgram D q samplingK) n m 0 T eps G true S tape 10
    t.machine.pc = 10 ∧ t.machine.nr 25 = m ∧ t.machine.nr 60 = G.length ∧
      t.machine.nr 61 = G.length ∧ t.machine.nr 62 = n ∧ t.machine.rr 0 = eps ∧
      t.machine.nm = (fun _ => 0) ∧ t.machine.rm = (fun _ => 0) ∧
      t.G = G ∧ t.work = 10 ∧ t.outputs = [] ∧ t.done = false ∧ t.machine.halted = false ∧
      t.history = ([], [], []) ∧ (∀ j ≥ 64, t.machine.nr j = 0 ∧ t.machine.rr j = 0) := by
  obtain ⟨suffix, hLayout⟩ := expanderCoordinator_bootLayout D q samplingK
  obtain ⟨tail, hBoot⟩ := bootstrap_starts_with (expanderInitialDispatch 10 10) suffix D q samplingK
    (expanderCoordinatorAddresses D q samplingK).initialization
  have hPrefix : expanderCoordinatorProgram D q samplingK = expanderInitialDispatch 10 10 ++ tail :=
    hLayout.trans hBoot
  dsimp only
  rw [hPrefix]
  simpa only [ite_self] using expanderInitialDispatch_correct 10 10 n m T eps G S tape tail

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open MeasureTheory VehicleRoutingSurvey.Routing

open scoped ENNReal

namespace AdaptiveRefresh.Main.Reduction

noncomputable section

theorem schedulerBirthWords_of_arrays {s : InteractionState} {n m : ℕ} {η : ℝ} {G : Graph} {msg : EncodedUpdate}
    (ready : ChildInputArrays s.machine n m η G msg) :
    schedulerBirthWords s = initialNatInput n m G := ready.initN.ofFn_eq

end

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

/-- Those phase tapes observed through read counters produce the same
parent state as the routed tape execution used in the probability bound. -/
theorem expanderBirthState_eq_routed {slots : ℕ} (P : OnlineProgram) (n m T : ℕ)
    (eps : ℝ) (G : Graph) (S : Strategy) (tapes : Fin (slots + 1) → BucketTape) (ticks : ℕ) :
    let advance s x := onlineStep P n m 0 T eps G true S (fun _ => x) s
    let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
      (fun s => popActivationTape (schedulerActiveSlot slots s))
    (expanderBirthState P n m T eps G S tapes ticks).1 = (routed^[ticks] ({G := G}, tapes)).1 := by
  have h := routedReadRun_tape_view (schedulerDrawStates P)
    (fun s x => onlineStep P n m 0 T eps G true S (fun _ => x) s)
    (schedulerActiveSlot slots) tapes {G := G} (fun _ => 0) ticks
  have hEmpty : unreadActivationTapes tapes (fun _ => 0) = tapes := by
    funext j i
    simp [unreadActivationTapes]
  dsimp only at h
  rw [hEmpty] at h
  exact (congrArg Prod.fst h).symm

/-- A witness at the first entry suffices. Later visits to the same
compiled address need no separate analysis. -/
theorem expanderBirthData_first {slots : ℕ} (P : OnlineProgram) (n m T entry : ℕ)
    (eps : ℝ) (G : Graph) (S : Strategy) (slot : Fin (slots + 1))
    (tapes : Fin (slots + 1) → BucketTape) (time : ℕ)
    (hHit : expanderBirthHit entry slot (expanderBirthState P n m T eps G S tapes time))
    (hBefore : ∀ i < time, ¬ expanderBirthHit entry slot (expanderBirthState P n m T eps G S tapes i)) :
    expanderBirthData P n m T entry eps G S slot tapes =
      (true, schedulerBirthWords (expanderBirthState P n m T eps G S tapes time).1) := by
  classical
  let hist : History := ([], [], [])
  let hit (_ : History) t := expanderBirthHit entry slot (expanderBirthState P n m T eps G S tapes t)
  let selected := replayIndex hit hist
  have hSelected : hit hist selected := replayIndex_spec hit hist ⟨time, hHit⟩
  have hLE : selected ≤ time := by
    change Nat.find (replayHit_exists hit hist) ≤ time
    exact Nat.find_min' _ (Or.inl hHit)
  have hTime : selected = time := by
    apply hLE.antisymm
    exact Nat.le_of_not_gt fun h => hBefore selected h hSelected
  change (if hit hist selected then
    (true, schedulerBirthWords (expanderBirthState P n m T eps G S tapes selected).1)
    else (false, [])) = _
  rw [if_pos hSelected, hTime]

/-- At the first fresh entry the verified input buffers supply the
precise birth words used in the conditional probability theorem. -/
theorem expanderBirthData_first_arrays {slots : ℕ} (P : OnlineProgram) (n m T entry : ℕ)
    (eps eta : ℝ) (G birth : Graph) (S : Strategy) (slot : Fin (slots + 1))
    (tapes : Fin (slots + 1) → BucketTape) (time : ℕ)
    (hHit : expanderBirthHit entry slot (expanderBirthState P n m T eps G S tapes time))
    (hBefore : ∀ i < time, ¬ expanderBirthHit entry slot (expanderBirthState P n m T eps G S tapes i))
    (hInput : ChildInputArrays (expanderBirthState P n m T eps G S tapes time).1.machine
      n birth.length eta birth ([], [])) :
    expanderBirthData P n m T entry eps G S slot tapes = (true, initialNatInput n birth.length birth) := by
  rw [expanderBirthData_first P n m T entry eps G S slot tapes time hHit hBefore]
  rw [schedulerBirthWords_of_arrays hInput]

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

theorem expanderAccuracyCode_correct (D q : ℕ) (s : ArithmeticState)
    (hp : s.pc = 0) (hh : s.halted = false) :
    let code := expanderAccuracyCode D q
    let t := (arithmeticStep code)^[code.length] s
    t.pc = code.length ∧ t.halted = false ∧ t.rr 1 = phaseAccuracy D q (s.rr 2 + 1) (s.rr 1) ∧
      t.nr = s.nr ∧ t.nm = s.nm ∧ t.rm = s.rm := by
  let count := 8 + 2 * q
  let setup : List ArithmeticInstruction := [.realConst 3 (D : ℚ), .realConst 4 1, .realAdd 2 2 4]
  let loop := List.replicate count (ArithmeticInstruction.realMul 3 3 2)
  let last : List ArithmeticInstruction := [.realDiv 1 1 3]
  let code := expanderAccuracyCode D q
  let step := arithmeticStep code
  let boot := step^[3] s
  have hCode : code = setup ++ loop ++ last := rfl
  have hLoopEnd : (setup ++ loop).length = 3 + count := by simp [setup, loop] <;> omega
  have hLength : code.length = 3 + count + 1 := by
    rw [hCode, List.length_append, hLoopEnd]
    rfl
  have hBoot : boot.pc = 3 ∧ boot.halted = false ∧ boot.rr 1 = s.rr 1 ∧
      boot.rr 2 = s.rr 2 + 1 ∧ boot.rr 3 = D ∧
      boot.nr = s.nr ∧ boot.nm = s.nm ∧ boot.rm = s.rm := by
    simp [boot, step, hCode, setup, arithmeticStep, hp, hh,
      Function.iterate_succ_apply']
  have hPower (k : ℕ) (hk : k ≤ count) :
      let t := step^[k] boot
      t.pc = 3 + k ∧ t.halted = false ∧ t.rr 1 = s.rr 1 ∧
      t.rr 2 = s.rr 2 + 1 ∧ t.rr 3 = (D : ℝ) * (s.rr 2 + 1) ^ k ∧
      t.nr = s.nr ∧ t.nm = s.nm ∧ t.rm = s.rm := by
    induction k with
    | zero => simpa using hBoot
    | succ k ih =>
      obtain ⟨pc, active, eps, scale, product, nr, nm, rm⟩ := ih (by omega)
      let t := step^[k] boot
      change t.pc = _ at pc
      change t.halted = _ at active
      change t.rr 1 = _ at eps
      change t.rr 2 = _ at scale
      change t.rr 3 = _ at product
      change t.nr = _ at nr
      change t.nm = _ at nm
      change t.rm = _ at rm
      have hAt : code[t.pc]? = some (.realMul 3 3 2) := by
        rw [pc, hCode, List.getElem?_append_left (by simp [setup, loop]; omega),
          List.getElem?_append_right (by simp [setup])]
        have hIndex : 3 + k - setup.length = k := by simp [setup]
        simp [hIndex, loop, show k < count by omega]
      rw [Function.iterate_succ_apply']
      have hStep : step t = { t with
          pc := t.pc + 1
          rr := Function.update t.rr 3 (t.rr 3 * t.rr 2) } := by
        simp [step, arithmeticStep, hAt, active]
      change (step t).pc = _ ∧ _
      rw [hStep]
      simp [pc, active, eps, scale, product, nr, nm, rm, pow_succ, mul_assoc, Nat.add_assoc]
  let t := step^[count] boot
  obtain ⟨pc, active, eps, scale, product, nr, nm, rm⟩ := hPower count le_rfl
  change t.pc = _ at pc
  change t.halted = _ at active
  change t.rr 1 = _ at eps
  change t.rr 3 = _ at product
  change t.nr = _ at nr
  change t.nm = _ at nm
  change t.rm = _ at rm
  have hAt : code[t.pc]? = some (.realDiv 1 1 3) := by
    rw [pc, hCode, List.getElem?_append_right (by simp [hLoopEnd]), hLoopEnd, Nat.sub_self]
    rfl
  have hIter : step^[code.length] s = step t := by
    rw [hLength, Nat.add_comm 3 count, Function.iterate_succ_apply', Function.iterate_add_apply]
  change (step^[code.length] s).pc = code.length ∧ _
  rw [hIter]
  have hStep : step t = { t with
      pc := t.pc + 1
      rr := Function.update t.rr 1 (t.rr 1 / t.rr 3) } := by
    simp [step, arithmeticStep, hAt, active]
  rw [hStep]
  simp [pc, active, eps, product, nr, nm, rm, hLength, phaseAccuracy, count]

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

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

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

theorem expanderAccuracyForBoot_correct (D q : ℕ) (s : ArithmeticState)
    (hPC : s.pc = 0) (hLive : s.halted = false) :
    let P := expanderAccuracyForBootCode D q
    let t := (arithmeticStep P)^[P.length] s
    t.pc = P.length ∧ t.halted = false ∧ t.rr 1 = phaseAccuracy D q (s.rr 2 + 1) (s.rr 0) ∧
      t.rr 6 = phaseAccuracy D q (s.rr 2 + 1) (s.rr 0) ∧ t.rr 2 = s.rr 2 ∧
      t.nr = s.nr ∧ t.nm = s.nm ∧ t.rm = s.rm := by
  let block := expanderAccuracyCode D q
  let P := expanderAccuracyForBootCode D q
  let step := arithmeticStep P
  let boot := step^[3] s
  have hBoot : boot.pc = 3 ∧ boot.halted = false ∧ boot.rr 1 = s.rr 0 ∧ boot.rr 2 = s.rr 2 ∧
      boot.rr 5 = 0 ∧ boot.rr 7 = s.rr 2 ∧ boot.nr = s.nr ∧ boot.nm = s.nm ∧ boot.rm = s.rm := by
    simp [boot, step, P, expanderAccuracyForBootCode, bootAccuracyInput,
      Function.iterate_succ_apply', arithmeticStep, hPC, hLive]
  obtain ⟨hStart, hBootLive, hEps, hScale, hZero, hSaved, hNr, hNm, hRm⟩ := hBoot
  let reset := {boot with pc := 0}
  have hPlaced : shiftPC 3 reset = boot := by simp [shiftPC, reset, ← hStart]
  let u := (arithmeticStep block)^[block.length] reset
  have hCore := expanderAccuracyCode_correct D q reset rfl hBootLive
  change u.pc = block.length ∧ u.halted = false ∧
    u.rr 1 = phaseAccuracy D q (boot.rr 2 + 1) (boot.rr 1) ∧
    u.nr = boot.nr ∧ u.nm = boot.nm ∧ u.rm = boot.rm at hCore
  obtain ⟨hAt, hCoreLive, hAccuracy, hUNr, hUNm, hURm⟩ := hCore
  rw [hScale, hEps] at hAccuracy
  have hBlock : step^[block.length] boot = shiftPC 3 u := by
    have h := relocateBranch_liveRun bootAccuracyInput block bootAccuracyOutput reset block.length hCoreLive
    simpa only [bootAccuracyInput, List.length_cons, List.length_nil, Nat.reduceAdd, hPlaced,
      P, step, block, u, expanderAccuracyForBootCode] using h
  have keeps (r : ℕ) (hr : r = 5 ∨ r = 7) : u.rr r = boot.rr r := by
    apply arithmeticRegister_frame block true r _ reset block.length
    intro op hOp hWritten
    have hMap := List.mem_map_of_mem (f := writtenRegister) hOp
    rw [hWritten] at hMap
    simp [block, expanderAccuracyCode, writtenRegister, List.map_replicate] at hMap
    omega
  have hAt' : (shiftPC 3 u).pc = 3 + block.length := congrArg (3 + ·) hAt
  have hLive' : (shiftPC 3 u).halted = false := hCoreLive
  let left := bootAccuracyInput ++ block.map (relocateBranch 3)
  have hLayout : P = left ++ bootAccuracyOutput := rfl
  have hLeft : left.length = 3 + block.length := by simp [left, bootAccuracyInput] <;> omega
  have hFirst : P[3 + block.length]? = some (.realAdd 6 1 5) := by
    rw [hLayout, ← hLeft, List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl
  have hSecond : P[3 + block.length + 1]? = some (.realAdd 2 7 5) := by
    rw [hLayout, ← hLeft, List.getElem?_append_right (by omega)]
    simp [bootAccuracyOutput]
  have hLength : P.length = 2 + (block.length + 3) := by
    simp [P, expanderAccuracyForBootCode, bootAccuracyInput, bootAccuracyOutput, block] <;> omega
  have hTail :
      let t := step^[2] (shiftPC 3 u)
      t.pc = P.length ∧ t.halted = false ∧ t.rr 1 = phaseAccuracy D q (s.rr 2 + 1) (s.rr 0) ∧
        t.rr 6 = phaseAccuracy D q (s.rr 2 + 1) (s.rr 0) ∧ t.rr 2 = s.rr 2 ∧
        t.nr = s.nr ∧ t.nm = s.nm ∧ t.rm = s.rm := by
    have hPos : 3 + u.pc = 3 + block.length := hAt'
    simp [step, Function.iterate_succ_apply', arithmeticStep, shiftPC, hFirst, hSecond, hPos, hCoreLive,
      hLength, hAccuracy, keeps 5 (by decide), keeps 7 (by decide), hZero, hSaved,
      hUNr, hUNm, hURm, hNr, hNm, hRm] <;> omega
  change let t := step^[P.length] s; _
  dsimp only
  rw [hLength, Function.iterate_add_apply step 2 _, Function.iterate_add_apply step block.length 3,
    show step^[3] s = boot from rfl, hBlock]
  simpa only [hLength] using hTail

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

theorem expanderCapacityForBoot_correct (s : ArithmeticState) (m : ℕ)
    (hPC : s.pc = 0) (hLive : s.halted = false) (hM : s.nr 25 = m) :
    let bits := capacityBits (max 2 m)
    let t := (arithmeticStep expanderCapacityForBootCode)^[5 * bits + 10] s
    t.pc = 16 ∧ t.halted = false ∧ t.nr 2 = bits ∧ t.rr 2 = (bits : ℝ) ∧ t.rr 0 = s.rr 0 ∧
      (∀ j, j ∉ ([0, 1, 2, 3, 8] : List ℕ) → t.nr j = s.nr j) ∧
      t.nm = s.nm ∧ t.rm = s.rm := by
  let P := expanderCapacityForBootCode
  let step := arithmeticStep P
  let setup := step^[4] s
  let reset := {setup with pc := 0}
  have hSetup : setup.pc = 6 ∧ setup.halted = false ∧ setup.nr 0 = max 2 m ∧ setup.rr 0 = s.rr 0 := by
    by_cases small : m ≤ 2 <;>
      simp [setup, step, P, expanderCapacityForBootCode, bootCapacityInput, arithmeticStep, max_eq_left, max_eq_right, hM, small,
      Function.iterate_succ_apply', hPC, hLive] <;> omega
  obtain ⟨hAt, hActive, hM', hEps⟩ := hSetup
  have hStart : shiftPC 6 reset = setup := by simp [shiftPC, reset, ← hAt]
  have hCap := capacityBitsCode_correct reset rfl hActive
  have hInput : reset.nr 0 = max 2 m := hM'
  dsimp only at hCap
  rw [hInput] at hCap
  obtain ⟨hExit, hSafe, hBits, hBitsReal, hEps'⟩ := hCap
  let cap := (arithmeticStep capacityBitsCode)^[5 * capacityBits (max 2 m) + 6] reset
  have hBlock : step^[5 * capacityBits (max 2 m) + 6] setup = shiftPC 6 cap := by
    have h := relocateBranch_liveRun bootCapacityInput capacityBitsCode [] reset (5 * capacityBits (max 2 m) + 6) hSafe
    simpa only [step, P, expanderCapacityForBootCode, bootCapacityInput, List.length_cons, List.length_nil,
      Nat.zero_add, Nat.reduceAdd, List.append_nil, cap, hStart] using h
  have hWhole : step^[5 * capacityBits (max 2 m) + 10] s = shiftPC 6 cap := by
    rw [show 5 * capacityBits (max 2 m) + 10 = (5 * capacityBits (max 2 m) + 6) + 4 by omega,
      Function.iterate_add_apply, show step^[4] s = setup from rfl, hBlock]
  change let t := step^[5 * capacityBits (max 2 m) + 10] s; _
  dsimp only
  refine ⟨by rw [hWhole]; exact congrArg (6 + ·) hExit, by rwa [hWhole],
    by rwa [hWhole], by rwa [hWhole], ?_, ?_, ?_⟩
  · rw [hWhole]
    exact hEps'.trans hEps
  · intro j hj
    apply arithmeticRegister_frame P false j _ s (5 * capacityBits (max 2 m) + 10)
    intro op hOp hWritten
    have hMap := List.mem_map_of_mem (f := writtenRegister) hOp
    rw [hWritten] at hMap
    simp [P, expanderCapacityForBootCode, bootCapacityInput, capacityBitsCode,
      relocateBranch, writtenRegister] at hMap hj
    tauto
  · exact noStore_run P s (5 * capacityBits (max 2 m) + 10) (by
      intro op ho
      simp [P, expanderCapacityForBootCode, bootCapacityInput, capacityBitsCode, relocateBranch] at ho
      rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

theorem expanderDenseSpaceCode_correct (s : ArithmeticState) (n m : ℕ)
    (hPC : s.pc = 0) (hLive : s.halted = false) (hN : s.nr 62 = n) (hM : s.nr 25 = m) :
    let t := (arithmeticStep expanderDenseSpaceCode)^[16] s
    t.pc = 16 ∧ t.halted = false ∧ t.nr 1 = 1 ∧ t.nr 2 = s.nr 2 ∧
      t.nr 57 = 3 * m + 1 ∧ t.nr 58 = 3 * m + 2 ∧
      t.nr 56 = t.nr 58 + childInputCells n m ∧
      t.nr 37 = s.nr 2 + 2 ∧ t.nr 36 = 2 * (3 * s.nr 61) + 1 ∧
      t.nr 25 = m ∧ t.nr 60 = s.nr 60 ∧ t.nr 61 = s.nr 61 ∧ t.nr 62 = n ∧
      t.nm = s.nm ∧ t.rm = s.rm ∧ t.rr = s.rr := by
  simp [expanderDenseSpaceCode, arithmeticStep, Function.iterate_succ_apply', hPC, hLive,
    hN, hM, childInputCells] <;> omega

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

theorem expanderDensePrologue_high (D q ticks j : ℕ) (s : ArithmeticState) (hj : 64 ≤ j) :
    let t := (arithmeticStep (expanderDensePrologueCode D q))^[ticks] s
    t.nr j = s.nr j ∧ t.rr j = s.rr j := by
  have relocate (base : ℕ) (op : ArithmeticInstruction) :
      writtenRegister (relocateBranch base op) = writtenRegister op := by cases op <;> rfl
  have noHigh (bank : Bool) :
      ∀ op ∈ expanderDensePrologueCode D q, writtenRegister op ≠ some (bank, j) := by
    have hLoop : ∀ op ∈ List.replicate (8 + 2 * q) (.realMul 3 3 2 : ArithmeticInstruction),
        writtenRegister op ≠ some (bank, j) := by
      intro op hOp
      rw [(List.mem_replicate.mp hOp).2]
      simp [writtenRegister, show 3 ≠ j by omega]
    simp only [expanderDensePrologueCode, denseParameterPrefix, expanderCapacityForBootCode, bootCapacityInput,
      expanderAccuracyForBootCode, bootAccuracyInput, bootAccuracyOutput, expanderAccuracyCode,
      expanderDenseSpaceCode, capacityBitsCode, List.forall_mem_append, List.forall_mem_map, relocate, hLoop]
    simp [writtenRegister] <;> omega
  exact ⟨arithmeticRegister_frame _ false j (noHigh false) s ticks,
    arithmeticRegister_frame _ true j (noHigh true) s ticks⟩

theorem expanderDensePrologue_correct (D q n m : ℕ) (s : ArithmeticState)
    (hPC : s.pc = 0) (hLive : s.halted = false) (hN : s.nr 62 = n) (hM : s.nr 25 = m) :
    let capBits := capacityBits (max 2 m)
    let ticks := 16 + ((expanderAccuracyForBootCode D q).length + (5 * capBits + 10))
    let t := (arithmeticStep (expanderDensePrologueCode D q))^[ticks] s
    t.pc = (expanderDensePrologueCode D q).length ∧ t.halted = false ∧
      t.nr 1 = 1 ∧ t.nr 2 = capBits ∧ t.rr 2 = (capBits : ℝ) ∧
      t.rr 6 = phaseAccuracy D q (2 + ((max 2 m).log2 : ℝ)) (s.rr 0) ∧
      t.nr 56 = t.nr 58 + childInputCells n m ∧ t.nr 57 = 3 * m + 1 ∧ t.nr 58 = 3 * m + 2 ∧
      t.nr 60 = s.nr 60 ∧ t.nr 61 = s.nr 61 ∧ t.nr 62 = n ∧
      t.nm = s.nm ∧ t.rm = s.rm := by
  let P := expanderDensePrologueCode D q
  let first := expanderCapacityForBootCode
  let second := expanderAccuracyForBootCode D q
  let leading := denseParameterPrefix D q
  let suffix := expanderDenseSpaceCode.map (relocateBranch leading.length)
  let f := arithmeticStep P
  let a := (arithmeticStep first)^[5 * capacityBits (max 2 m) + 10] s
  obtain ⟨hAPC, hAlive, hABits, hAReal, hRel, hAFrame, hAN, hAR⟩ :=
    expanderCapacityForBoot_correct s m hPC hLive hM
  have firstLen : first.length = 16 := rfl
  have firstCode : first.map (relocateBranch 0) = first := rfl
  have hShiftZero (t : ArithmeticState) : shiftPC 0 t = t := by simp [shiftPC]
  have hFirst : f^[5 * capacityBits (max 2 m) + 10] s = a := by
    have run := relocateBranch_liveRun [] first (second.map (relocateBranch 16) ++ suffix)
      s (5 * capacityBits (max 2 m) + 10) hAlive
    simpa only [P, expanderDensePrologueCode, leading, denseParameterPrefix, f, first, second,
      List.length_nil, List.nil_append, List.append_assoc, firstCode, hShiftZero, suffix, a] using run
  let resetA := {a with pc := 0}
  have hResetA : shiftPC 16 resetA = a := by
    change a.pc = 16 at hAPC
    simp [shiftPC, resetA, ← hAPC]
  let u := (arithmeticStep second)^[second.length] resetA
  obtain ⟨hUPC, hULive, _, hEta, hUBits, hUNr, hUN, hUR⟩ :=
    expanderAccuracyForBoot_correct D q resetA rfl hAlive
  have hSecond : f^[second.length] a = shiftPC 16 u := by
    have run := relocateBranch_liveRun first second suffix resetA second.length hULive
    simpa only [P, expanderDensePrologueCode, leading, denseParameterPrefix, f, first, second,
      List.append_assoc, firstLen, hResetA, suffix, u] using run
  let resetU := {u with pc := 0}
  have prefixLen : leading.length = 16 + second.length := by
    change (first ++ second.map (relocateBranch 16)).length = _
    rw [List.length_append, List.length_map, firstLen]
  have hResetU : shiftPC leading.length resetU = shiftPC 16 u := by
    change u.pc = second.length at hUPC
    simp [shiftPC, resetU, prefixLen, hUPC]
  have hURaw : u.nr = a.nr := hUNr
  have hFields (j : ℕ) (hj : j ∉ ([0, 1, 2, 3, 8] : List ℕ)) : u.nr j = s.nr j := by
    rw [hURaw]
    exact hAFrame j hj
  have hN' : resetU.nr 62 = n := (hFields 62 (by decide)).trans hN
  have hM' : resetU.nr 25 = m := (hFields 25 (by decide)).trans hM
  let v := (arithmeticStep expanderDenseSpaceCode)^[16] resetU
  obtain ⟨hVPC, hVLive, hVSlot, hVBits, hRealTemp, hInput, hVBase, _, _, _, hVCurr, hVStart,
    hVN, hVNat, hVReal, hVReg⟩ := expanderDenseSpaceCode_correct resetU n m rfl hULive hN' hM'
  have hThird : f^[16] (shiftPC 16 u) = shiftPC leading.length v := by
    have run := relocateBranch_liveRun leading expanderDenseSpaceCode [] resetU 16 hVLive
    simpa only [P, expanderDensePrologueCode, leading, f, List.append_nil, hResetU, v] using run
  have hScale : (capacityBits (max 2 m) : ℝ) + 1 = 2 + ((max 2 m).log2 : ℝ) := by
    simp [capacityBits, show max 2 m ≠ 0 by omega, Nat.cast_add] <;> ring
  have hEta' : u.rr 6 = phaseAccuracy D q (2 + ((max 2 m).log2 : ℝ)) (s.rr 0) := by
    change u.rr 6 = phaseAccuracy D q (a.rr 2 + 1) (a.rr 0) at hEta
    rw [show a.rr 2 = (capacityBits (max 2 m) : ℝ) from hAReal, show a.rr 0 = s.rr 0 from hRel, hScale] at hEta
    exact hEta
  dsimp only
  rw [Function.iterate_add_apply f 16 _, Function.iterate_add_apply f second.length _, hFirst, hSecond, hThird]
  refine ⟨?_, hVLive, hVSlot, ?_, ?_, ?_, hVBase, hRealTemp, hInput, ?_, ?_, hVN, ?_, ?_⟩
  · change leading.length + v.pc = P.length
    rw [show v.pc = 16 from hVPC]
    simp [P, expanderDensePrologueCode, leading, expanderDenseSpaceCode]
  · exact hVBits.trans ((congrFun hURaw 2).trans hABits)
  · exact (congrFun hVReg 2).trans (hUBits.trans hAReal)
  · exact (congrFun hVReg 6).trans hEta'
  · exact hVCurr.trans (hFields 60 (by decide))
  · exact hVStart.trans (hFields 61 (by decide))
  · exact hVNat.trans (hUN.trans hAN)
  · exact hVReal.trans (hUR.trans hAR)

end AdaptiveRefresh.Main.Reduction

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main

def exactOutputHead (i : ℕ) : ℕ := i + i + i + 1

theorem exactOutputHead_eq (i : ℕ) : exactOutputHead i = 3 * i + 1 := by
  unfold exactOutputHead
  omega

end AdaptiveRefresh.Main

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main

def inputEdgeField (n m : ℕ) (G : Graph) (i field : ℕ) : ℕ :=
  ((initialNatInput n m G)[exactOutputHead i + 2 + field]?).getD 0

theorem edge_field_cells (G : Graph) (i : ℕ) :
    let cells := G.flatMap (fun e => [e.id, e.u, e.v])
    cells[3*i]? = G[i]?.map Edge.id ∧
      cells[3*i+1]? = G[i]?.map Edge.u ∧
      cells[3*i+2]? = G[i]?.map Edge.v := by
  induction G generalizing i with
  | nil => simp
  | cons e es ih =>
    cases i with
    | zero => simp
    | succ i =>
      have h0 : 3*(i+1) = (3*i).succ.succ.succ := by omega
      have h1 : 3*(i+1)+1 = (3*i+1).succ.succ.succ := by omega
      have h2 : 3*(i+1)+2 = (3*i+2).succ.succ.succ := by omega
      simpa [h0,h1,h2] using ih i

theorem exactInputEdgeFields (n m : ℕ) (G : Graph) (i : Fin G.length) :
    inputEdgeField n m G i.val 0 = G[i].id ∧
    inputEdgeField n m G i.val 1 = G[i].u ∧
    inputEdgeField n m G i.val 2 = G[i].v := by
  obtain ⟨h0,h1,h2⟩ := edge_field_cells G i.val
  have ha₀ : exactOutputHead i.val + 2 + 0 = (3*i.val).succ.succ.succ := by simp [exactOutputHead_eq]
  have ha₁ : exactOutputHead i.val + 2 + 1 = (3*i.val+1).succ.succ.succ := by simp [exactOutputHead_eq]
  have ha₂ : exactOutputHead i.val + 2 + 2 = (3*i.val+2).succ.succ.succ := by simp [exactOutputHead_eq]
  simp [inputEdgeField, initialNatInput, ha₀, ha₁, ha₂, h0,h1,h2,
    List.getElem?_eq_getElem i.isLt]

end AdaptiveRefresh.Main

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

open scoped BigOperators

namespace AdaptiveRefresh.Main.Reduction

/-- The two branches read the same packed initial graph representation. -/
theorem weighted_input_fields (n m : ℕ) (ε : ℝ) (G : Graph) (i : Fin G.length) :
    let ns := initialNatInput n m G
    let rs := initialRealInput ε G
    ns[3*i.val+3]?.getD 0 = G[i].id ∧ ns[3*i.val+4]?.getD 0 = G[i].u ∧
    ns[3*i.val+5]?.getD 0 = G[i].v ∧ rs[i.val+1]?.getD 0 = G[i].weight := by
  obtain ⟨hid,hu,hv⟩ := exactInputEdgeFields n m G i
  simp only [inputEdgeField, exactOutputHead_eq] at hid hu hv
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [Nat.add_zero, Nat.add_assoc] using hid
  · simpa only [Nat.add_assoc] using hu
  · simpa only [Nat.add_assoc] using hv
  · simp [initialRealInput]

theorem weighted_initialNatInput_length (n m : ℕ) (G : Graph) :
    (initialNatInput n m G).length = 3*G.length+3 := by
  have fields : (G.flatMap (fun e => [e.id,e.u,e.v])).length = 3*G.length := by
    induction G with
    | nil => rfl
    | cons e rest ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]
      omega
  simp [initialNatInput, fields]

/-- The actual input arrays agree with the initial encoding used by the child. -/
def VirtualInitialBuffer (s : ArithmeticState) (n m : ℕ) (δ : ℝ) (G : Graph) : Prop :=
  s.nr 21 = (initialNatInput n m G).length ∧ s.nr 22 = (initialRealInput δ G).length ∧
  (∀ i < s.nr 21, s.nm (s.nr 17+i) = (initialNatInput n m G)[i]?.getD 0) ∧
  (∀ i < s.nr 22, s.rm (s.nr 18+i) = (initialRealInput δ G)[i]?.getD 0)

theorem virtualInitialBuffer_of_rows (s : ArithmeticState) (n m : ℕ) (δ : ℝ) (G : Graph)
    (hnLen : s.nr 21 = 3*G.length+3) (hrLen : s.nr 22 = G.length+1)
    (hn : s.nm (s.nr 17) = n) (hm : s.nm (s.nr 17+1) = m)
    (hg : s.nm (s.nr 17+2) = G.length) (hδ : s.rm (s.nr 18) = δ)
    (hrow : ∀ j : Fin G.length,
      s.nm (s.nr 17+(3*j.val+3)) = G[j].id ∧
      s.nm (s.nr 17+(3*j.val+4)) = G[j].u ∧
      s.nm (s.nr 17+(3*j.val+5)) = G[j].v ∧
      s.rm (s.nr 18+(j.val+1)) = G[j].weight) :
    VirtualInitialBuffer s n m δ G := by
  refine ⟨hnLen.trans (weighted_initialNatInput_length n m G).symm, ?_, ?_, ?_⟩
  · simpa [initialRealInput, Nat.add_comm] using hrLen
  · intro i hi
    rw [hnLen] at hi
    by_cases hsmall : i < 3
    · have hcases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases hcases with rfl | rfl | rfl <;> simp [initialNatInput,hn,hm,hg]
    · let j : Fin G.length := ⟨(i-3)/3, by omega⟩
      obtain ⟨nid,nu,nv,rw⟩ := weighted_input_fields n m δ G j
      obtain ⟨mid,mu,mv,mw⟩ := hrow j
      have hc : i = 3*j.val+3 ∨ i = 3*j.val+4 ∨ i = 3*j.val+5 := by
        change i = 3*((i-3)/3)+3 ∨ i = 3*((i-3)/3)+4 ∨ i = 3*((i-3)/3)+5
        omega
      rcases hc with he | he | he
      · exact (congrArg (fun a => s.nm (s.nr 17+a)) he).trans
          (mid.trans (nid.symm.trans (congrArg (fun a => (initialNatInput n m G)[a]?.getD 0) he.symm)))
      · exact (congrArg (fun a => s.nm (s.nr 17+a)) he).trans
          (mu.trans (nu.symm.trans (congrArg (fun a => (initialNatInput n m G)[a]?.getD 0) he.symm)))
      · exact (congrArg (fun a => s.nm (s.nr 17+a)) he).trans
          (mv.trans (nv.symm.trans (congrArg (fun a => (initialNatInput n m G)[a]?.getD 0) he.symm)))
  · intro i hi
    rw [hrLen] at hi
    by_cases hzero : i = 0
    · subst i
      simpa [initialRealInput] using hδ
    · let j : Fin G.length := ⟨i-1, by omega⟩
      have he : i = j.val+1 := by change i = i-1+1; omega
      exact (congrArg (fun a => s.rm (s.nr 18+a)) he).trans
        ((hrow j).2.2.2.trans ((weighted_input_fields n m δ G j).2.2.2.symm.trans
          (congrArg (fun a => (initialRealInput δ G)[a]?.getD 0) he.symm)))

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

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

/-- The completed birth record can be passed directly to the checkpoint
simulator. Its update arrays are empty until the first deletion. -/
theorem childBirthArrays (s : ArithmeticState) (n m : ℕ) (η : ℝ) (G : Graph)
    (hnLen : s.nr 21 = 3*G.length+3) (hrLen : s.nr 22 = G.length+1)
    (hn : s.nm (s.nr 17) = n) (hm : s.nm (s.nr 17+1) = m)
    (hg : s.nm (s.nr 17+2) = G.length) (hη : s.rm (s.nr 18) = η)
    (rows : ∀ j : Fin G.length,
      s.nm (s.nr 17+(3*j.val+3)) = G[j].id ∧
      s.nm (s.nr 17+(3*j.val+4)) = G[j].u ∧
      s.nm (s.nr 17+(3*j.val+5)) = G[j].v ∧ s.rm (s.nr 18+(j.val+1)) = G[j].weight)
    (emptyN : s.nr 23 = 0) (emptyR : s.nr 24 = 0)
    (space : ∀ j, 17 ≤ j → j ≤ 20 → s.nr j + s.nr (j+4) ≤ s.nr 56) :
    ChildInputArrays s n m η G ([],[]) := by
  obtain ⟨nl,rl,ncells,rcells⟩ := virtualInitialBuffer_of_rows s n m η G hnLen hrLen hn hm hg hη rows
  refine ⟨⟨nl,?_⟩,⟨rl,?_⟩,⟨emptyN,?_⟩,⟨emptyR,?_⟩,space⟩
  · intro i hi
    simpa [List.getElem?_eq_getElem hi] using ncells i (nl.symm ▸ hi)
  · intro i hi
    simpa [List.getElem?_eq_getElem hi] using rcells i (rl.symm ▸ hi)
  all_goals intro i hi; simp at hi

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

/-- The source and destination pointers advance together. The scheduler
writes only the target interval and never consults the outer strategy. -/
theorem copyDecomposerNat_correct (pre post : OnlineProgram) (update : Bool)
    (n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ)
    (s : InteractionState) (count : ℕ) (hp : s.machine.pc = pre.length)
    (hl : s.machine.halted = false) (hd : s.done = false)
    (remaining : s.machine.nr 11 = count) (zero : s.machine.nr 8 = 0) (one : s.machine.nr 9 = 1) :
    let P := pre ++ copyDecomposerNatCode pre.length update ++ post
    let t := (onlineStep P n m b T ε G dec S ω)^[7*count+1] s
    let source := if update then s.message.1 else initialNatInput n m G
    let start := s.machine.nr 10
    let dst := s.machine.nr 12
    t = {s with machine := t.machine, work := s.work+7*count+1} ∧
      t.machine.pc = pre.length+7 ∧ t.machine.halted = false ∧ t.machine.rm = s.machine.rm ∧
      t.machine.rr = s.machine.rr ∧
      (∀ j, j ≠ 10 → j ≠ 11 → j ≠ 12 → j ≠ 13 → t.machine.nr j = s.machine.nr j) ∧
      ∀ i, t.machine.nm i =
        if dst ≤ i ∧ i < dst+count then source[start+(i-dst)]?.getD 0 else s.machine.nm i := by
  let base := pre.length
  let P := pre ++ copyDecomposerNatCode base update ++ post
  let f := onlineStep P n m b T ε G dec S ω
  have fetched (i : ℕ) (hi : i < 7) :
      P[base+i]? = (copyDecomposerNatCode base update)[i]? := by
    dsimp only [P,base]
    rw [List.append_assoc,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
      List.getElem?_append_left (by simpa [copyDecomposerNatCode] using hi)]
  induction count generalizing s with
  | zero =>
    have step : f s = {s with machine := {s.machine with pc := base+7},work := s.work+1} := by
      have get := fetched 0 (by decide)
      simp [f,onlineStep,arithmeticStep,List.getElem?_map,hd,hl,hp,
        show P[pre.length]? = _ from get,copyDecomposerNatCode,remaining,zero]
    dsimp only
    rw [show 7*0+1 = 1 by decide,Function.iterate_one,show onlineStep _ n m b T ε G dec S ω s = f s from rfl,step]
    simp [base,hl,show ∀ i, ¬(s.machine.nr 12 ≤ i ∧ i < s.machine.nr 12) from fun i => by omega]
  | succ count ih =>
    let input := if update then s.message.1 else initialNatInput n m G
    let value := input[s.machine.nr 10]?.getD 0
    let u : InteractionState := {s with work := s.work+7, machine := {s.machine with
      pc := base
      nr := Function.update (Function.update (Function.update (Function.update s.machine.nr 13 value)
        10 (s.machine.nr 10+1)) 12 (s.machine.nr 12+1)) 11 count
      nm := Function.update s.machine.nm (s.machine.nr 12) value}}
    have steps : f^[7] s = u := by
      have g0 := fetched 0 (by decide); have g1 := fetched 1 (by decide)
      have g2 := fetched 2 (by decide); have g3 := fetched 3 (by decide)
      have g4 := fetched 4 (by decide); have g5 := fetched 5 (by decide); have g6 := fetched 6 (by decide)
      simp only [Nat.add_zero] at g0
      cases update <;> simp [f,u,input,value,copyDecomposerNatCode,Function.iterate_succ_apply',
        onlineStep,arithmeticStep,List.getElem?_map,hd,hl,hp,show pre.length = base from rfl,
        g0,g1,g2,g3,g4,g5,g6,remaining,zero,one,Nat.add_assoc]
    have tail := ih u rfl hl hd (by simp [u]) (by simpa [u] using zero) (by simpa [u] using one)
    dsimp only at tail ⊢
    rw [show 7*(count+1)+1 = (7*count+1)+7 by omega,Function.iterate_add_apply,
      show f^[7] s = u from steps]
    obtain ⟨eq,pos,live,rm,rr,regs,mem⟩ := tail
    refine ⟨?_,pos,live,rm,rr,?_,?_⟩
    · rw [eq]
      simp [u,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] <;> omega
    · intro j a hb c d
      exact (regs j a hb c d).trans (by simp [u,a,hb,c,d])
    · intro i
      rw [mem]
      by_cases atStart : i = s.machine.nr 12
      · subst i
        simp [u,value,input]
      · have inside : s.machine.nr 12+1 ≤ i ∧ i < s.machine.nr 12+1+count ↔
            s.machine.nr 12 ≤ i ∧ i < s.machine.nr 12+(count+1) := by omega
        have ix : s.machine.nr 12+1 ≤ i →
            s.machine.nr 10+1+(i-(s.machine.nr 12+1)) = s.machine.nr 10+(i-s.machine.nr 12) := by omega
        simp only [u,Function.update_self,Function.update_of_ne (by decide : (12 : ℕ) ≠ 11),
          Function.update_of_ne (by decide : (10 : ℕ) ≠ 11),
          Function.update_of_ne (by decide : (10 : ℕ) ≠ 12),inside,Function.update_of_ne atStart]
        by_cases h : s.machine.nr 12 ≤ i ∧ i < s.machine.nr 12+(count+1)
        · rw [if_pos h,if_pos h,ix (by omega)]
        · rw [if_neg h,if_neg h]

theorem writeUnitWeights_correct (pre post : OnlineProgram)
    (n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ)
    (s : InteractionState) (count : ℕ) (hp : s.machine.pc = pre.length)
    (hl : s.machine.halted = false) (hd : s.done = false)
    (left : s.machine.nr 11 = count) (hz : s.machine.nr 8 = 0)
    (ho : s.machine.nr 9 = 1) (unit : s.machine.rr 13 = 1) :
    let P := pre ++ writeUnitWeights pre.length ++ post
    let t := (onlineStep P n m b T ε G dec S ω)^[5*count+1] s
    let dst := s.machine.nr 12
    t = {s with machine := t.machine,work := s.work+5*count+1} ∧
      t.machine.pc = pre.length+5 ∧ t.machine.halted = false ∧
      t.machine.nm = s.machine.nm ∧ t.machine.rr = s.machine.rr ∧
      (∀ j, j ≠ 11 → j ≠ 12 → t.machine.nr j = s.machine.nr j) ∧
      ∀ i, t.machine.rm i = if dst ≤ i ∧ i < dst+count then 1 else s.machine.rm i := by
  let P := pre ++ writeUnitWeights pre.length ++ post
  let f := onlineStep P n m b T ε G dec S ω
  have fetched (i : ℕ) (hi : i < 5) : P[pre.length+i]? = (writeUnitWeights pre.length)[i]? := by
    dsimp only [P]
    rw [List.append_assoc,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
      List.getElem?_append_left (by simpa [writeUnitWeights] using hi)]
  have g0 := fetched 0 (by decide)
  simp only [Nat.add_zero] at g0
  induction count generalizing s with
  | zero =>
    change let t := f^[1] s; _
    simp [f,onlineStep,arithmeticStep,List.getElem?_map,hd,hl,hp,g0,writeUnitWeights,left,hz,
      show ∀ i, ¬(s.machine.nr 12 ≤ i ∧ i < s.machine.nr 12) from fun i => by omega]
  | succ count ih =>
    let u : InteractionState := {s with work := s.work+5, machine := {s.machine with
      pc := pre.length
      nr := Function.update (Function.update s.machine.nr 12 (s.machine.nr 12+1)) 11 count
      rm := Function.update s.machine.rm (s.machine.nr 12) 1}}
    have steps : f^[5] s = u := by
      have g1 := fetched 1 (by decide); have g2 := fetched 2 (by decide)
      have g3 := fetched 3 (by decide); have g4 := fetched 4 (by decide)
      simp [f,u,writeUnitWeights,Function.iterate_succ_apply',onlineStep,arithmeticStep,List.getElem?_map,
        hd,hl,hp,g0,g1,g2,g3,g4,left,hz,ho,unit,Nat.add_assoc]
    have tail := ih u rfl hl hd (by simp [u]) (by simpa [u] using hz) (by simpa [u] using ho) unit
    dsimp only at tail ⊢
    rw [show 5*(count+1)+1 = (5*count+1)+5 by omega,Function.iterate_add_apply,
      show f^[5] s = u from steps]
    obtain ⟨eq,pos,live,nm,rr,regs,mem⟩ := tail
    refine ⟨?_,pos,live,nm,rr,?_,?_⟩
    · rw [eq]
      simp [u,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] <;> omega
    · intro j a c
      exact (regs j a c).trans (by simp [u,a,c])
    · intro i
      rw [mem]
      by_cases atStart : i = s.machine.nr 12
      · subst i
        simp [u]
      · have inside : s.machine.nr 12+1 ≤ i ∧ i < s.machine.nr 12+1+count ↔
            s.machine.nr 12 ≤ i ∧ i < s.machine.nr 12+(count+1) := by omega
        simp only [u,Function.update_of_ne (by decide : (12 : ℕ) ≠ 11),Function.update_self,
          inside,Function.update_of_ne atStart]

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

open VehicleRoutingSurvey.Routing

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

open VehicleRoutingSurvey.Routing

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

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

theorem samplingStrengthCode_correct (s : ArithmeticState) (K bits : ℕ)
    (hp : s.pc = 0) (hl : s.halted = false) (hb : s.rr 2 = (bits : ℝ)) :
    let t := (arithmeticStep (samplingStrengthCode K))^[4] s
    t.pc = 4 ∧ t.halted = false ∧ t.rr 62 = (10000*(K*bits^2) : ℕ) ∧ t.rr 63 = 0 ∧
      t.nr = s.nr ∧ t.nm = s.nm ∧ t.rm = s.rm := by
  simp [samplingStrengthCode,arithmeticStep,Function.iterate_succ_apply',hp,hl,hb] <;> ring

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

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

theorem schedulerBootCode_length (base K entry : ℕ) : (schedulerBootCode base K entry).length = 80 := by
  simp [schedulerBootCode,samplingStrengthCode,coreAt,storeLogArenaCode_length,decomposerInputSetup,
    decomposerDimensions,allocateChildInputCode,copyDecomposerNatCode,writeUnitWeights]

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open MeasureTheory

open scoped ENNReal

namespace AdaptiveRefresh.Main.Reduction

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

set_option maxHeartbeats 800000

set_option maxHeartbeats 650000 in
theorem checkedAllocator (s : ArithmeticState) (hp : s.pc = 0) (hl : s.halted = false) :
    let a := s.nr 58
    let L := s.nr 10
    let E := s.nr 11
    let t := (arithmeticStep allocateChildInputCode)^[20] s
    t.pc = 20 ∧ t.halted = false ∧ t.nr 17 = a ∧ t.nr 18 = a ∧
      t.nr 19 = a+(3+3*E) ∧ t.nr 20 = t.nr 19 ∧ t.nr 21 = 3+3*E ∧ t.nr 22 = 1+E ∧
      t.nr 23 = 0 ∧ t.nr 24 = 0 ∧ t.nr 58 = a+childInputCells L E ∧
      t.nm = Function.update (Function.update (Function.update s.nm a L) (a+1) (s.nr 14)) (a+2) E ∧
      t.rm = Function.update s.rm a (s.rr 14) ∧ t.rr = s.rr ∧
      t.nr 8 = 0 ∧ t.nr 9 = 1 ∧
      (∀ j, j = 1 ∨ j = 2 ∨ 25 ≤ j ∧ j ≠ 58 → t.nr j = s.nr j) := by
  simp [allocateChildInputCode,Function.iterate_succ_apply',arithmeticStep,hp,hl,childInputCells,
    Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  repeat' apply And.intro
  all_goals try omega
  all_goals try rw [show 1 + (1 + s.nr 58) = 2 + s.nr 58 by omega]
  intro j lower ne
  simp (disch := omega) [Function.update_apply,ne]

theorem checkedDimensions (pre post : OnlineProgram)
    (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (hp : s.machine.pc = pre.length) (hl : s.machine.halted = false) (hd : s.done = false) :
    let P := pre ++ decomposerDimensions ++ post
    let t := (onlineStep P n m 0 T ε G false S ω)^[9] s
    t = {s with machine := t.machine,work := s.work+9} ∧ t.machine.pc = pre.length+9 ∧
      t.machine.halted = false ∧ t.machine.nr 10 = n ∧ t.machine.nr 11 = G.length ∧
      t.machine.nr 14 = m ∧ t.machine.rr 14 = s.machine.rr 6 ∧
      t.machine.nm = s.machine.nm ∧
      t.machine.rm = Function.update s.machine.rm (s.machine.nr 57) (s.machine.rr 7) ∧
      (∀ j, j ∉ [8,9,10,11,14] → t.machine.nr j = s.machine.nr j) ∧
      (∀ j, j ≠ 8 → j ≠ 14 → t.machine.rr j = s.machine.rr j) := by
  let P := pre ++ decomposerDimensions ++ post
  have get (i : ℕ) (hi : i < 9) : P[pre.length+i]? = decomposerDimensions[i]? := by
    unfold P
    rw [List.append_assoc,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
      List.getElem?_append_left (by simpa [decomposerDimensions] using hi)]
  have g0 := get 0 (by decide); have g1 := get 1 (by decide); have g2 := get 2 (by decide)
  have g3 := get 3 (by decide); have g4 := get 4 (by decide); have g5 := get 5 (by decide)
  have g6 := get 6 (by decide); have g7 := get 7 (by decide); have g8 := get 8 (by decide)
  simp only [Nat.add_zero] at g0
  change let t := (onlineStep P n m 0 T ε G false S ω)^[9] s; _
  simp [decomposerDimensions,Function.iterate_succ_apply',onlineStep,arithmeticStep,List.getElem?_map,
    hd,hl,hp,g0,g1,g2,g3,g4,g5,g6,g7,g8,initialNatInput,Nat.add_assoc]
  constructor
  · intro j absent
    simp_all [Function.update_apply]
  · intro j h8 h14
    simp [h8,h14]

set_option maxHeartbeats 450000 in
/-- The root input buffer has the original vertex labels and edge IDs,
unit weights, and the decomposition tolerance in its real header. -/
theorem decomposerInputSetup_correct (pre post : OnlineProgram) (n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (openRun : s.done = false)
    (unit : UnweightedInput G) (space : s.machine.nr 58+childInputCells n G.length ≤ s.machine.nr 56) :
    let P := pre ++ decomposerInputSetup pre.length ++ post
    let ticks := 37+26*G.length
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧ t.machine.halted = false ∧
    t.machine.pc = pre.length+(decomposerInputSetup pre.length).length ∧
    ChildInputArrays t.machine n m (s.machine.rr 6) G ([],[]) ∧
    t.machine.nr 58 = s.machine.nr 58+childInputCells n G.length ∧
    (∀ j, j = 1 ∨ j = 2 ∨ 25 ≤ j ∧ j ≠ 58 → t.machine.nr j = s.machine.nr j) ∧
    (∀ j, 15 ≤ j → t.machine.rr j = s.machine.rr j) ∧
    (∀ i, i < s.machine.nr 58 ∨ t.machine.nr 58 ≤ i → t.machine.nm i = s.machine.nm i) ∧
    (∀ i, (i < s.machine.nr 58 ∨ t.machine.nr 58 ≤ i) → i ≠ s.machine.nr 57 →
      t.machine.rm i = s.machine.rm i) := by
  let ns : List ArithmeticInstruction := [.natConst 10 3,.natAdd 12 17 10,.natSub 11 21 10]
  let rs : List ArithmeticInstruction := [.natAdd 12 18 9,.natSub 11 22 9,.realConst 13 1]
  let dpre := pre ++ decomposerDimensions
  let aCode := allocateChildInputCode ++ ns
  let npre := embedCoreBlock dpre aCode []
  let ncopy := copyDecomposerNatCode npre.length false
  let rpre := npre ++ ncopy
  let wpre := embedCoreBlock rpre rs []
  let wcopy := writeUnitWeights wpre.length
  let P := pre ++ decomposerInputSetup pre.length ++ post
  let f := onlineStep P n m 0 T ε G false S ω
  have npreLen : npre.length = pre.length+32 := by
    simp [npre,embedCoreBlock,dpre,aCode,ns,decomposerDimensions,allocateChildInputCode] <;> omega
  have wpreLen : wpre.length = pre.length+42 := by
    simp [wpre,embedCoreBlock,rpre,ncopy,npreLen,copyDecomposerNatCode,rs] <;> omega
  have shape : P = wpre ++ wcopy ++ post := by
    simp [P,decomposerInputSetup,wpre,wcopy,rpre,ncopy,npre,npreLen,wpreLen,embedCoreBlock,dpre,
      aCode,ns,rs,decomposerDimensions,allocateChildInputCode,copyDecomposerNatCode,writeUnitWeights,
      relocateBranch,List.append_assoc,Nat.add_assoc]
  let dpost := (aCode.map (fun op => OnlineInstruction.core (relocateBranch dpre.length op))) ++
    ncopy ++ rs.map OnlineInstruction.core ++ wcopy ++ post
  have dshape : P = pre ++ decomposerDimensions ++ dpost := by
    rw [shape]
    simp [wpre,rpre,npre,dpre,dpost,embedCoreBlock,rs,relocateBranch,List.append_assoc]
  let d := f^[9] s
  have dims := checkedDimensions pre dpost n m T ε G S ω s pc live openRun
  dsimp only at dims
  rw [← dshape] at dims
  obtain ⟨stateD,pcD,liveD,nD,edgesD,capD,accD,natD,realD,keepD,keepDRR⟩ := dims
  change d = {s with machine := d.machine,work := s.work+9} at stateD
  change d.machine.pc = pre.length+9 at pcD
  have atAlloc : d.machine.pc = dpre.length := by simpa [dpre,decomposerDimensions] using pcD
  have hdD : d.done = false := by change d.done = false; rw [stateD]; exact openRun
  let q : InteractionState := {d with machine := {d.machine with pc := 0}}
  let a := s.machine.nr 58
  let e := G.length
  let natHead := Function.update (Function.update (Function.update d.machine.nm a n) (a+1) m) (a+2) e
  have cursorD : d.machine.nr 58 = a := keepD 58 (by decide)
  have reservedD : d.machine.nr 56 = s.machine.nr 56 := keepD 56 (by decide)
  let u := (arithmeticStep allocateChildInputCode)^[20] q.machine
  obtain ⟨pcU,liveU,nBase,rBase,upN,upR,nLen,rLen,mLen,wLen,cursorU,natU,realU,rrU,zeroU,oneU,keepU⟩ :=
    checkedAllocator q.machine rfl liveD
  change u.pc = 20 at pcU
  change u.halted = false at liveU
  change d.machine.nr 10 = n at nD
  change d.machine.nr 11 = e at edgesD
  change d.machine.nr 14 = m at capD
  change d.machine.rr 14 = s.machine.rr 6 at accD
  change u.nr 17 = d.machine.nr 58 at nBase
  change u.nr 18 = d.machine.nr 58 at rBase
  change u.nr 19 = d.machine.nr 58+(3+3*d.machine.nr 11) at upN
  change u.nr 20 = u.nr 19 at upR
  change u.nr 21 = 3+3*d.machine.nr 11 at nLen
  change u.nr 22 = 1+d.machine.nr 11 at rLen
  change u.nr 23 = 0 at mLen
  change u.nr 24 = 0 at wLen
  change u.nr 8 = 0 at zeroU
  change u.nr 9 = 1 at oneU
  change u.nr 58 = d.machine.nr 58+childInputCells (d.machine.nr 10) (d.machine.nr 11) at cursorU
  change u.nm = Function.update (Function.update (Function.update d.machine.nm (d.machine.nr 58)
    (d.machine.nr 10)) (d.machine.nr 58+1) (d.machine.nr 14)) (d.machine.nr 58+2) (d.machine.nr 11) at natU
  change u.rm = Function.update d.machine.rm (d.machine.nr 58) (d.machine.rr 14) at realU
  rw [cursorD] at nBase rBase upN cursorU natU realU
  rw [edgesD] at upN nLen rLen cursorU natU
  rw [nD] at cursorU natU
  rw [capD] at natU
  rw [accD] at realU
  let v := (arithmeticStep aCode)^[23] q.machine
  have aRun : (arithmeticStep aCode)^[20] q.machine = u := by
    simpa only [aCode,shiftPC,List.nil_append,List.length_nil,Nat.zero_add,
      show allocateChildInputCode.map (relocateBranch 0) = allocateChildInputCode from rfl] using
      relocateBranch_liveRun [] allocateChildInputCode ns q.machine 20 liveU
  let naturalRegisters := Function.update (Function.update (Function.update u.nr 10 3) 12 (a+3)) 11 (3*e)
  have vShape : v = {u with pc := 23,nr := naturalRegisters} := by
    have fetch0 : aCode[20]? = some (.natConst 10 3) := rfl
    have fetch1 : aCode[21]? = some (.natAdd 12 17 10) := rfl
    have fetch2 : aCode[22]? = some (.natSub 11 21 10) := rfl
    change (arithmeticStep aCode)^[23] q.machine = _
    rw [show (23 : ℕ) = 3+20 by decide,Function.iterate_add_apply,aRun]
    simp [naturalRegisters,Function.iterate_succ_apply',arithmeticStep,pcU,liveU,fetch0,fetch1,fetch2,nBase,nLen] <;> omega
  let aPost := ncopy ++ rs.map OnlineInstruction.core ++ wcopy ++ post
  have compilerShape : embedCoreBlock dpre aCode aPost = P := by
    rw [dshape]
    simp [embedCoreBlock,dpre,aPost,dpost,List.append_assoc]
  have vLive : v.halted = false := by rw [vShape]; exact liveU
  have aExec := embedCoreBlock_liveRun dpre aCode aPost n m 0 T ε G false S ω q 23 hdD vLive
  rw [compilerShape,show ({q with machine := shiftPC dpre.length q.machine} : InteractionState) = d by
    simp [q,shiftPC,← atAlloc]] at aExec
  let v' : InteractionState := {q with machine := shiftPC dpre.length v,work := d.work+23}
  have atNat : v'.machine.pc = npre.length := by
    simp [v',vShape,shiftPC,npreLen,dpre,decomposerDimensions]
  have naturalRun := copyDecomposerNat_correct npre (rs.map OnlineInstruction.core ++ wcopy ++ post)
    false n m 0 T ε G false S ω v' (3*e) atNat vLive hdD
    (by simp [v',vShape,naturalRegisters,shiftPC]) (by simp [v',vShape,naturalRegisters,shiftPC,zeroU])
    (by simp [v',vShape,naturalRegisters,shiftPC,oneU])
  dsimp only at naturalRun
  have nshape : npre ++ ncopy ++ (rs.map OnlineInstruction.core ++ wcopy ++ post) = P := by
    rw [shape]
    simp [wpre,rpre,embedCoreBlock,rs,relocateBranch,List.append_assoc]
  rw [show npre ++ copyDecomposerNatCode npre.length false ++ _ = P from nshape] at naturalRun
  let mid := f^[7*(3*e)+1] v'
  obtain ⟨midState,midPc,midLive,midReal,midRR,midReg,midNat⟩ := naturalRun
  change mid = {v' with machine := mid.machine,work := v'.work+7*(3*e)+1} at midState
  change mid.machine.pc = npre.length+7 at midPc
  change mid.machine.halted = false at midLive
  change mid.machine.rm = v.rm at midReal
  rw [vShape] at midReal
  change mid.machine.rm = u.rm at midReal
  have midRegisters (j : ℕ) (safe : j ≤ 9 ∨ 14 ≤ j) : mid.machine.nr j = u.nr j := by
    exact (midReg j (by omega) (by omega) (by omega) (by omega)).trans
      (by simp [v',vShape,naturalRegisters,shiftPC,Function.update_of_ne (by omega : j ≠ 10),
        Function.update_of_ne (by omega : j ≠ 11),Function.update_of_ne (by omega : j ≠ 12)])
  have constant (j : ℕ) (h : j = 8 ∨ j = 9) : mid.machine.nr j = u.nr j := midRegisters j (by omega)
  let ready : InteractionState := {mid with work := mid.work+3,machine := {mid.machine with
    pc := wpre.length
    nr := Function.update (Function.update mid.machine.nr 12 (a+1)) 11 e
    rr := Function.update mid.machine.rr 13 1}}
  have move : f^[3] mid = ready := by
    have g0 : P[rpre.length]? = some (.core (.natAdd 12 18 9)) := by
      rw [shape]; simp [wpre,embedCoreBlock,rs,relocateBranch,List.append_assoc,List.getElem?_append_right]
    have g1 : P[rpre.length+1]? = some (.core (.natSub 11 22 9)) := by
      rw [shape]; simp [wpre,embedCoreBlock,rs,relocateBranch,List.append_assoc,List.getElem?_append_right]
    have g2 : P[rpre.length+2]? = some (.core (.realConst 13 1)) := by
      rw [shape]; simp [wpre,embedCoreBlock,rs,relocateBranch,List.append_assoc,List.getElem?_append_right]
    have hpc : mid.machine.pc = rpre.length := by simpa [rpre,ncopy,copyDecomposerNatCode] using midPc
    have hd : mid.done = false := by change mid.done = false; rw [midState]; exact hdD
    simp [f,ready,Function.iterate_succ_apply',onlineStep,arithmeticStep,midLive,hd,hpc,g0,g1,g2,
      midRegisters 18 (by decide),midRegisters 22 (by decide),rBase,rLen,constant 9 (by simp),
      oneU,wpre,embedCoreBlock,rs,List.getElem?_map,Nat.add_assoc]
  have finish := writeUnitWeights_correct wpre post n m 0 T ε G false S ω ready e rfl midLive
    (by change mid.done = false; rw [midState]; exact hdD) (by simp [ready])
    (by change mid.machine.nr 8 = 0; exact (constant 8 (by simp)).trans zeroU)
    (by change mid.machine.nr 9 = 1; exact (constant 9 (by simp)).trans oneU)
    (by simp [ready])
  dsimp only at finish
  rw [← shape] at finish
  let t := f^[5*e+1] ready
  obtain ⟨endState,endPc,endLive,endNat,endRR,endReg,endReal⟩ := finish
  change t = {ready with machine := t.machine,work := ready.work+5*e+1} at endState
  change t.machine.pc = wpre.length+5 at endPc
  change t.machine.halted = false at endLive
  have splitTime : 37+26*e = (5*e+1)+(3+((7*(3*e)+1)+(23+9))) := by omega
  change let t := f^[37+26*e] s; _
  dsimp only
  rw [splitTime,Function.iterate_add_apply,Function.iterate_add_apply f 3,
    Function.iterate_add_apply f (7*(3*e)+1),Function.iterate_add_apply f 23,aExec,move]
  change t = _ ∧ t.machine.halted = false ∧ _
  have keep (j : ℕ) (hj : j ≤ 9 ∨ 14 ≤ j) : t.machine.nr j = u.nr j := by
    exact (endReg j (by omega) (by omega)).trans (by
      simp [ready,midRegisters j hj,Function.update_of_ne (by omega : j ≠ 11),
        Function.update_of_ne (by omega : j ≠ 12)])
  have nat (i : ℕ) : t.machine.nm i =
      if a+3 ≤ i ∧ i < a+3+3*e then (initialNatInput n m G)[3+(i-(a+3))]?.getD 0 else natHead i := by
    rw [endNat]
    have values := midNat i
    change mid.machine.nm i = _ at values
    change mid.machine.nm i = _
    simpa [v',vShape,naturalRegisters,shiftPC,natHead,natU] using values
  have real (i : ℕ) : t.machine.rm i =
      if a+1 ≤ i ∧ i < a+1+e then 1 else Function.update d.machine.rm a (s.machine.rr 6) i := by
    have values := endReal i
    change t.machine.rm i = _ at values
    simpa only [ready,midReal,realU,Function.update_self,Function.update_of_ne (by decide : (12 : ℕ) ≠ 11)] using values
  have endCursor : t.machine.nr 58 = a+childInputCells n e := (keep 58 (by decide)).trans cursorU
  have frameNaturals (j : ℕ) (safe : j = 1 ∨ j = 2 ∨ 25 ≤ j ∧ j ≠ 58) : t.machine.nr j = s.machine.nr j :=
    (keep j (by omega)).trans ((keepU j safe).trans (keepD j (by simp; omega)))
  have frameReals (j : ℕ) (safe : 15 ≤ j) : t.machine.rr j = s.machine.rr j := by
    change t.machine.rr = ready.machine.rr at endRR
    change mid.machine.rr = v.rr at midRR
    change u.rr = d.machine.rr at rrU
    rw [vShape] at midRR
    rw [endRR]
    change Function.update mid.machine.rr 13 1 j = _
    rw [Function.update_of_ne (by omega : j ≠ 13),midRR,rrU]
    exact keepDRR j (by omega) (by omega)
  have beyond : a+3+3*e ≤ a+childInputCells n e := by unfold childInputCells; omega
  have frameNatMem (i : ℕ) (outside : i < a ∨ t.machine.nr 58 ≤ i) : t.machine.nm i = s.machine.nm i := by
    rw [endCursor] at outside
    change d.machine.nm = s.machine.nm at natD
    rw [nat,if_neg (by omega)]
    simp (disch := omega) only [natHead,natD,Function.update_of_ne]
  have frameRealMem (i : ℕ) (outside : i < a ∨ t.machine.nr 58 ≤ i) (metadata : i ≠ s.machine.nr 57) :
      t.machine.rm i = s.machine.rm i := by
    rw [endCursor] at outside
    change d.machine.rm = Function.update s.machine.rm (s.machine.nr 57) (s.machine.rr 7) at realD
    rw [real,if_neg (by omega),Function.update_of_ne (by omega : i ≠ a),realD,Function.update_of_ne metadata]
  refine ⟨?_,endLive,?_,?_,endCursor,frameNaturals,frameReals,frameNatMem,frameRealMem⟩
  · rw [endState]
    change {mid with machine := t.machine,work := mid.work+3+5*e+1} = _
    rw [midState]
    change {d with machine := t.machine,work := d.work+23+7*(3*e)+1+3+5*e+1} = _
    rw [stateD]
    congr 1 <;> simp <;> omega
  · rw [endPc,wpreLen]
    simp [decomposerInputSetup,decomposerDimensions,allocateChildInputCode,copyDecomposerNatCode,writeUnitWeights] <;> omega
  change ChildInputArrays t.machine n m (s.machine.rr 6) G ([],[])
  refine childBirthArrays t.machine n m (s.machine.rr 6) G ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [keep 21 (by decide),nLen]
    change 3+3*e = 3*e+3
    omega
  · rw [keep 22 (by decide),rLen]
    change 1+e = e+1
    omega
  · rw [keep 17 (by decide),nBase,nat,if_neg (by omega)]
    simp [natHead,Function.update_of_ne (by omega : a ≠ a+1),Function.update_of_ne (by omega : a ≠ a+2)]
  · rw [keep 17 (by decide),nBase,nat,if_neg (by omega)]
    simp [natHead,Function.update_of_ne (by omega : a+1 ≠ a+2)]
  · rw [keep 17 (by decide),nBase,nat,if_neg (by omega)]
    simp [natHead,e]
  · rw [keep 18 (by decide),rBase,real,if_neg (by omega)]
    simp
  · intro j
    obtain ⟨id,labelU,labelV,_⟩ := weighted_input_fields n m (s.machine.rr 6) G j
    have jlt : j.val < e := j.isLt
    have one : G[j].weight = 1 := unit _ (List.getElem_mem _)
    have nb : t.machine.nr 17 = a := (keep 17 (by decide)).trans nBase
    have rb : t.machine.nr 18 = a := (keep 18 (by decide)).trans rBase
    refine ⟨(congrArg (fun x => t.machine.nm (x+(3*j.val+3))) nb).trans ?_,
      (congrArg (fun x => t.machine.nm (x+(3*j.val+4))) nb).trans ?_,
      (congrArg (fun x => t.machine.nm (x+(3*j.val+5))) nb).trans ?_,
      (congrArg (fun x => t.machine.rm (x+(j.val+1))) rb).trans ?_⟩
    · rw [nat,if_pos (by omega),show 3+(a+(3*j.val+3)-(a+3)) = 3*j.val+3 by omega]
      exact id
    · rw [nat,if_pos (by omega),show 3+(a+(3*j.val+4)-(a+3)) = 3*j.val+4 by omega]
      exact labelU
    · rw [nat,if_pos (by omega),show 3+(a+(3*j.val+5)-(a+3)) = 3*j.val+5 by omega]
      exact labelV
    · rw [real,if_pos (by omega),one]
  · exact (keep 23 (by decide)).trans mLen
  · exact (keep 24 (by decide)).trans wLen
  · intro j lo hi
    have r56 : u.nr 56 = s.machine.nr 56 := (keepU 56 (by decide)).trans reservedD
    rw [keep j (by omega),keep (j+4) (by omega),keep 56 (by decide),r56]
    change a+childInputCells n e ≤ _ at space
    interval_cases j <;> simp [nBase,rBase,upN,upR,nLen,rLen,mLen,wLen] <;>
      unfold childInputCells at space <;> omega

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

theorem storeLogArena_full (s : ArithmeticState) (hp : s.pc = 0) (hl : s.halted = false) :
    let t := (arithmeticStep storeLogArenaCode)^[2*(4*s.nr 2+6)+10] s
    t.pc = 28 ∧ t.halted = false ∧ t.nr 1 = s.nr 1 ∧ t.nr 2 = s.nr 2 ∧ t.nr 56 = s.nr 56 ∧
      t.nr 38 = ledgerLogAddress (s.nr 2) (s.nr 56) 0 ∧ t.nr 40 = t.nr 38 ∧
      t.nr 41 = 8*2^s.nr 2 ∧ t.nm = s.nm ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
      (∀ j, 42 ≤ j → t.nr j = s.nr j) := by
  let f := arithmeticStep storeLogArenaCode
  let ticks := 4*s.nr 2+6
  let front : List ArithmeticInstruction := [.natConst 0 1]
  let tail := logPointerSetup ++ contextAddressCode.map (relocateBranch 16) ++
    [.natSub 38 4 1] ++ resetStoreLogCode
  let u : ArithmeticState := {s with pc := 0,nr := Function.update s.nr 0 1}
  have first : f s = shiftPC 1 u := by
    simp [f,storeLogArenaCode,u,shiftPC,arithmeticStep,hp,hl]
  let v := (arithmeticStep contextAddressCode)^[ticks] u
  obtain ⟨pos,live,addr,nat,real,_,rr⟩ := contextAddressCode_correct [] u rfl hl
  simp only [List.append_nil,show u.nr 2 = s.nr 2 by simp [u]] at pos live addr nat real rr
  change v.pc = 9 at pos
  change v.halted = false at live
  have regs (j : ℕ) (h : j = 1 ∨ j = 2 ∨ 7 ≤ j) : v.nr j = s.nr j := by
    have h0 : j ≠ 0 := by omega
    simpa [u,h0] using (contextAddressCode_registers u ticks j (by omega)).1
  have physical : v.nr 4 = 2^s.nr 2+s.nr 1 := by
    change v.nr 4 = _ at addr
    rw [addr]
    simp [u,contextAddress]
  have calcStride := relocateBranch_liveRun front contextAddressCode tail u ticks live
  change f^[ticks] (shiftPC 1 u) = shiftPC 1 v at calcStride
  let w : ArithmeticState := {v with
    pc := 0
    nr := Function.update (Function.update v.nr 41 (8*2^s.nr 2)) 0 (s.nr 56+5)}
  have setup : f^[6] (shiftPC 1 v) = shiftPC 16 w := by
    have stride : v.nr 4 - v.nr 1 = 2^s.nr 2 := by rw [physical,regs 1 (by simp),Nat.add_sub_cancel]
    have g0 : storeLogArenaCode[10]? = some (.natSub 41 4 1) := rfl
    have g1 : storeLogArenaCode[11]? = some (.natAdd 41 41 41) := rfl
    have g2 : storeLogArenaCode[12]? = some (.natAdd 41 41 41) := rfl
    have g3 : storeLogArenaCode[13]? = some (.natAdd 41 41 41) := rfl
    have g4 : storeLogArenaCode[14]? = some (.natConst 0 5) := rfl
    have g5 : storeLogArenaCode[15]? = some (.natAdd 0 56 0) := rfl
    simp [f,w,shiftPC,arithmeticStep,Function.iterate_succ_apply',
      pos,live,stride,regs 56 (by omega),g0,g1,g2,g3,g4,g5]
    funext j
    by_cases h0 : j = 0 <;> by_cases h41 : j = 41 <;> simp [h0,h41] <;> ring
  let before := front ++ contextAddressCode.map (relocateBranch 1) ++ logPointerSetup
  let after : List ArithmeticInstruction := [.natSub 38 4 1] ++ resetStoreLogCode
  let z := (arithmeticStep contextAddressCode)^[ticks] w
  have wb : w.nr 2 = s.nr 2 := by simp [w,regs 2 (by simp)]
  obtain ⟨pz,lz,az,nz,rz,_,rrz⟩ := contextAddressCode_correct [] w rfl live
  simp only [List.append_nil,wb] at pz lz az nz rz rrz
  change z.pc = 9 at pz
  change z.halted = false at lz
  have stored (j : ℕ) (safe : j < 3 ∨ 7 ≤ j) : z.nr j = w.nr j := by
    simpa only [wb] using (contextAddressCode_registers w (4*w.nr 2+6) j safe).1
  have value : z.nr 4-z.nr 1 = ledgerLogAddress (s.nr 2) (s.nr 56) 0 := by
    have h : z.nr 4 = contextAddress (s.nr 2) (w.nr 1) (w.nr 0) := az
    rw [h,stored 1 (by omega)]
    simp [ledgerLogAddress,w,contextAddress]
  have calcPointer := relocateBranch_liveRun before contextAddressCode after w ticks lz
  change f^[ticks] (shiftPC 16 w) = shiftPC 16 z at calcPointer
  let destination := ledgerLogAddress (s.nr 2) (s.nr 56) 0
  have finish : f^[3] (shiftPC 16 z) = {z with
      pc := 28
      nr := Function.update (Function.update (Function.update z.nr 38 destination) 8 0) 40 destination} := by
    have g0 : storeLogArenaCode[25]? = some (.natSub 38 4 1) := rfl
    have g1 : storeLogArenaCode[26]? = some (.natConst 8 0) := rfl
    have g2 : storeLogArenaCode[27]? = some (.natAdd 40 38 8) := rfl
    simp [f,arithmeticStep,shiftPC,pz,lz,Function.iterate_succ_apply',value,destination,g0,g1,g2]
  change let t := f^[2*ticks+10] s; _
  dsimp only
  rw [show 2*ticks+10 = 3+(ticks+(6+(ticks+1))) by omega,
    Function.iterate_add_apply f 3 (ticks+(6+(ticks+1))),
    Function.iterate_add_apply f ticks (6+(ticks+1)),Function.iterate_add_apply f 6 (ticks+1),
    Function.iterate_add_apply f ticks 1,Function.iterate_one,first,calcStride,setup,calcPointer,finish]
  refine ⟨rfl,lz,?_,?_,?_,by simp [destination],by simp,?_,nz.trans nat,rz.trans real,rrz.trans rr,?_⟩
  · simp [w,stored,regs]
  · simp [w,stored,regs]
  · simp [w,stored,regs]
  · simp [w,stored,regs]
  · intro j hj
    simp only [Function.update_of_ne (by omega : j ≠ 38),Function.update_of_ne (by omega : j ≠ 8),
      Function.update_of_ne (by omega : j ≠ 40),stored j (by omega)]
    simp [w,Function.update_of_ne (by omega : j ≠ 41),Function.update_of_ne (by omega : j ≠ 0),regs j (by omega)]

/-- The boot prologue computes the shared sampling strength and leaves
the store log empty before copying the decomposer's input. -/
theorem schedulerBoot_prologue_ready (pre post : OnlineProgram) (samplingK entry bits n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (hBits : s.machine.rr 2 = (bits : ℝ)) (active : 0 < s.machine.nr 1) :
    let P := pre ++ schedulerBootCode pre.length samplingK entry ++ post
    let ticks := 4+(2*(4*s.machine.nr 2+6)+10)
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧ t.machine.halted = false ∧
      t.machine.pc = pre.length+32 ∧ ChildLogConfigured t.machine ∧ t.machine.nr 40 = t.machine.nr 38 ∧
      t.machine.rr 62 = (10000*(samplingK*bits^2) : ℕ) ∧ t.machine.rr 63 = 0 ∧
      t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧
      (∀ j, j = 1 ∨ j = 2 ∨ 42 ≤ j → t.machine.nr j = s.machine.nr j) ∧
      (∀ j, j ≤ 59 ∨ 64 ≤ j → t.machine.rr j = s.machine.rr j) := by
  let start := samplingStrengthCode samplingK
  let front := embedCoreBlock pre start []
  let rest := decomposerInputSetup (pre.length+32) ++ [.core (.jump entry)] ++ post
  let P := pre ++ schedulerBootCode pre.length samplingK entry ++ post
  let f := onlineStep P n m 0 T ε G false S ω
  let ticks := 2*(4*s.machine.nr 2+6)+10
  have located : front.length = pre.length+4 := by simp [front,embedCoreBlock,start,samplingStrengthCode]
  have program : P = embedCoreBlock front storeLogArenaCode rest := by
    simp [P,schedulerBootCode,coreAt,front,embedCoreBlock,start,rest,samplingStrengthCode,relocateBranch,
      storeLogArenaCode_length,List.append_assoc,Nat.add_assoc]
  have firstShape : P = embedCoreBlock pre start (coreAt front.length storeLogArenaCode ++ rest) := by
    rw [program]
    simp [front,coreAt,embedCoreBlock,List.append_assoc]
  let q : InteractionState := {s with machine := {s.machine with pc := 0}}
  let u := (arithmeticStep start)^[4] q.machine
  obtain ⟨uPC,uLive,strength,zero,holdNatural,uNat,uReal⟩ :=
    samplingStrengthCode_correct q.machine samplingK bits rfl live hBits
  have first := embedCoreBlock_liveRun pre start (coreAt front.length storeLogArenaCode ++ rest)
    n m 0 T ε G false S ω q 4 running uLive
  have startQ : ({q with machine := shiftPC pre.length q.machine} : InteractionState) = s := by simp [q,shiftPC,← pc]
  rw [← firstShape,startQ] at first
  let ready : InteractionState := {q with machine := {u with pc := 0},work := s.work+4}
  have mount : ({ready with machine := shiftPC front.length ready.machine} : InteractionState) =
      {q with machine := shiftPC pre.length u,work := q.work+4} := by
    change u.pc = 4 at uPC
    simp [ready,q,shiftPC,located,uPC]
  have holdReal (j : ℕ) (h : j ≤ 59 ∨ 64 ≤ j) : u.rr j = s.machine.rr j := by
    have h60 : j ≠ 60 := by omega
    have h61 : j ≠ 61 := by omega
    have h62 : j ≠ 62 := by omega
    have h63 : j ≠ 63 := by omega
    simp [u,start,samplingStrengthCode,q,arithmeticStep,Function.iterate_succ_apply',live,h60,h61,h62,h63]
  let v := (arithmeticStep storeLogArenaCode)^[ticks] ready.machine
  have log := storeLogArena_full ready.machine rfl uLive
  have ready2 : ready.machine.nr 2 = s.machine.nr 2 := congrFun holdNatural 2
  dsimp only at log
  rw [ready2] at log
  obtain ⟨vPC,vLive,vSlot,vBits,vFloor,logAddress,empty,vStride,nat,real,rr,naturalFrame⟩ := log
  have second := embedCoreBlock_liveRun front storeLogArenaCode rest n m 0 T ε G false S ω ready ticks running vLive
  rw [← program,mount] at second
  have unchanged (j : ℕ) (safe : j = 1 ∨ j = 2 ∨ 42 ≤ j) : v.nr j = s.machine.nr j := by
    have h : v.nr j = u.nr j := by
      rcases safe with rfl | rfl | above
      · exact vSlot
      · exact vBits.trans (congrFun holdNatural 2).symm
      · exact naturalFrame j above
    exact h.trans (congrFun holdNatural j)
  change let t := f^[4+ticks] s; _
  dsimp only
  rw [Nat.add_comm 4 ticks,Function.iterate_add_apply,first,second]
  have well : ChildLogConfigured (shiftPC front.length v) := by
    refine ⟨by simpa only [shiftPC,unchanged 1 (by decide)] using active,?_,⟨0,?_⟩⟩
    · change v.nr 41 = 8*2^v.nr 2
      rw [unchanged 2 (by decide)]
      exact vStride
    · change v.nr 40 = ledgerLogAddress (v.nr 2) (v.nr 56) 0
      rw [empty,logAddress,vBits,vFloor]
  refine ⟨?_,vLive,?_,well,empty,?_,?_,nat.trans uNat,real.trans uReal,unchanged,?_⟩
  · simp [ready,q,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  · change front.length+v.pc = pre.length+32
    rw [located,vPC]
  · exact (congrFun rr 62).trans strength
  · exact (congrFun rr 63).trans zero
  · intro j safe
    exact (congrFun rr j).trans (holdReal j safe)

set_option maxHeartbeats 750000 in
/-- The concrete boot enters the decomposer with its initial arrays
loaded and the log ready for the first compiled activation. -/
theorem schedulerBoot_ready (pre post : OnlineProgram) (samplingK entry bits n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (hBits : s.machine.rr 2 = (bits : ℝ)) (active : 0 < s.machine.nr 1) (unit : UnweightedInput G)
    (room : s.machine.nr 58+childInputCells n G.length ≤ s.machine.nr 56) :
    let P := pre ++ schedulerBootCode pre.length samplingK entry ++ post
    let ticks := 64+8*s.machine.nr 2+26*G.length
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧ t.machine.halted = false ∧ t.machine.pc = entry ∧
      ChildInputArrays t.machine n m (s.machine.rr 6) G ([],[]) ∧
      ChildLogConfigured t.machine ∧ t.machine.nr 40 = t.machine.nr 38 ∧
      t.machine.nr 58 = s.machine.nr 58+childInputCells n G.length ∧
      t.machine.rr 62 = (10000*(samplingK*bits^2) : ℕ) ∧ t.machine.rr 63 = 0 ∧
      (∀ j, j = 1 ∨ j = 2 ∨ 42 ≤ j ∧ j ≠ 58 → t.machine.nr j = s.machine.nr j) ∧
      (∀ j, 64 ≤ j → t.machine.rr j = s.machine.rr j) ∧
      (∀ i, i < s.machine.nr 58 ∨ t.machine.nr 58 ≤ i → t.machine.nm i = s.machine.nm i) ∧
      (∀ i, (i < s.machine.nr 58 ∨ t.machine.nr 58 ≤ i) → i ≠ s.machine.nr 57 →
        t.machine.rm i = s.machine.rm i) := by
  let start := (samplingStrengthCode samplingK).map OnlineInstruction.core
  let front := pre ++ start ++ coreAt (pre.length+start.length) storeLogArenaCode
  let branch : OnlineProgram := [.core (.jump entry)]
  let P := pre ++ schedulerBootCode pre.length samplingK entry ++ post
  let f := onlineStep P n m 0 T ε G false S ω
  let prefixTime := 4+(2*(4*s.machine.nr 2+6)+10)
  let copyTime := 37+26*G.length
  have frontLength : front.length = pre.length+32 := by
    simp [front,start,coreAt,samplingStrengthCode,storeLogArenaCode_length,Nat.add_assoc]
  have layout : P = front ++ decomposerInputSetup front.length ++ (branch ++ post) := by
    simp [P,schedulerBootCode,front,start,branch,samplingStrengthCode,List.append_assoc,Nat.add_assoc,Nat.add_comm] <;>
      congr 1 <;> omega
  let q := f^[prefixTime] s
  obtain ⟨qState,qLive,qPC,log,empty,strength,zero,qNat,qReal,qNReg,qRReg⟩ :=
    schedulerBoot_prologue_ready pre post samplingK entry bits n m T ε G S ω s pc live running hBits active
  change q = {s with machine := q.machine,work := s.work+prefixTime} at qState
  have qRun : q.done = false := by rw [qState]; exact running
  have qPos : q.machine.pc = front.length := qPC.trans frontLength.symm
  have qRoom : q.machine.nr 58+childInputCells n G.length ≤ q.machine.nr 56 := by
    rw [qNReg 58 (by decide),qNReg 56 (by decide)]
    exact room
  have result := decomposerInputSetup_correct front (branch ++ post) n m T ε G S ω q qPos qLive qRun unit qRoom
  dsimp only at result
  rw [← layout] at result
  let u := f^[copyTime] q
  obtain ⟨uState,uLive,uPC,inputs,cursor,uNReg,uRReg,uNat,uReal⟩ := result
  change u = {q with machine := u.machine,work := q.work+copyTime} at uState
  change u.machine.halted = false at uLive
  change u.machine.pc = front.length+(decomposerInputSetup front.length).length at uPC
  have uRun : u.done = false := by rw [uState]; exact qRun
  have fetch : P[u.machine.pc]? = some (.core (.jump entry)) := by
    rw [uPC,layout,List.append_assoc,List.getElem?_append_right (by simp),Nat.add_sub_cancel_left,
      List.getElem?_append_right (Nat.le_refl _),Nat.sub_self] <;> rfl
  have jump : f u = {u with machine := {u.machine with pc := entry},work := u.work+1} := by
    simp [f,onlineStep,arithmeticStep,List.getElem?_map,fetch,uRun,uLive]
  let t : InteractionState := {u with machine := {u.machine with pc := entry},work := u.work+1}
  have time : 64+8*s.machine.nr 2+26*G.length = 1+(copyTime+prefixTime) := by
    dsimp [prefixTime,copyTime]
    omega
  have execution : f^[64+8*s.machine.nr 2+26*G.length] s = t := by
    rw [time,Function.iterate_add_apply,Function.iterate_add_apply f copyTime,Function.iterate_one]
    exact jump
  change let t := f^[64+8*s.machine.nr 2+26*G.length] s; _
  dsimp only
  rw [execution]
  change t = _ ∧ t.machine.halted = false ∧ _
  have accuracy : q.machine.rr 6 = s.machine.rr 6 := qRReg 6 (by decide)
  have buffer : q.machine.nr 58 = s.machine.nr 58 := qNReg 58 (by decide)
  have metadata : q.machine.nr 57 = s.machine.nr 57 := qNReg 57 (by decide)
  have configured : ChildLogConfigured t.machine := by
    refine ⟨?_,?_,?_⟩
    · change 0 < u.machine.nr 1
      rw [uNReg 1 (by decide)]
      exact log.active
    · change u.machine.nr 41 = 8*2^u.machine.nr 2
      rw [uNReg 41 (by decide),uNReg 2 (by decide)]
      exact log.stride
    · change ∃ i, u.machine.nr 40 = ledgerLogAddress (u.machine.nr 2) (u.machine.nr 56) i
      rw [uNReg 40 (by decide),uNReg 2 (by decide),uNReg 56 (by decide)]
      exact log.cursor
  refine ⟨?_,uLive,rfl,?_,configured,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change {u with machine := t.machine,work := u.work+1} = _
    rw [uState,qState]
    simp [prefixTime,copyTime,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] <;> omega
  · rw [← accuracy]
    exact ⟨inputs.initN,inputs.initR,inputs.updateN,inputs.updateR,inputs.reserved⟩
  · change u.machine.nr 40 = u.machine.nr 38
    rw [uNReg 40 (by decide),uNReg 38 (by decide)]
    exact empty
  · exact cursor.trans (congrArg (·+childInputCells n G.length) buffer)
  · exact (uRReg 62 (by decide)).trans strength
  · exact (uRReg 63 (by decide)).trans zero
  · intro j safe
    exact (uNReg j (by omega)).trans (qNReg j (by omega))
  · intro j safe
    exact (uRReg j (by omega)).trans (qRReg j (by omega))
  · intro i outside
    exact (uNat i (by simpa only [buffer] using outside)).trans (congrFun qNat i)
  · intro i outside untouched
    exact (uReal i (by simpa only [buffer] using outside) (by simpa only [metadata] using untouched)).trans (congrFun qReal i)

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

/-- A private setup block with no visible output runs the same way in a
decremental game. The deletion-only flag is used at a live outer yield,
and such a yield would append a checkpoint permanently. -/
theorem expanderPrivateBlock_decremental (P : OnlineProgram) (n m b T : ℕ) (eps : ℝ)
    (G : Graph) (S : Strategy) (tape : BucketTape) (s : InteractionState) (ticks : ℕ)
    (hOut : ((onlineStep P n m b T eps G false S tape)^[ticks] s).outputs = s.outputs) :
    (onlineStep P n m b T eps G true S tape)^[ticks] s =
      (onlineStep P n m b T eps G false S tape)^[ticks] s := by
  let advance := onlineStep P n m b T eps G false S tape
  let decAdvance := onlineStep P n m b T eps G true S tape
  change (advance^[ticks] s).outputs = s.outputs at hOut
  have prefixAt (u : InteractionState) (i : ℕ) : u.outputs <+: (advance^[i] u).outputs := by
    induction i with
    | zero => exact List.prefix_rfl
    | succ i ih =>
        rw [Function.iterate_succ_apply']
        exact ih.trans (onlineStep_outputs_prefix P n m b T eps G false S tape _)
  have sameOne (i : ℕ) (hI : i < ticks) : decAdvance (advance^[i] s) = advance (advance^[i] s) := by
    let u := advance^[i] s
    change decAdvance u = advance u
    by_cases hDone : u.done = true
    · simp [advance, decAdvance, onlineStep, hDone]
    by_cases hHalt : u.machine.halted = true
    · simp [advance, decAdvance, onlineStep, hHalt]
    have hDone' : u.done = false := Bool.eq_false_iff.mpr hDone
    have hActive : u.machine.halted = false := Bool.eq_false_iff.mpr hHalt
    cases fetch : P[u.machine.pc]? with
    | none => simp [advance, decAdvance, onlineStep, hDone', hActive, fetch]
    | some op =>
        cases op <;> try simp [advance, decAdvance, onlineStep, hDone', hActive, fetch]
        exfalso
        have hAppend := onlineStep_yield_outputs P n m b T eps G false S tape u hDone' hActive fetch
        have hPast : s.outputs.length ≤ u.outputs.length := (prefixAt s i).length_le
        have hNext : s.outputs.length < (advance u).outputs.length := by
          change s.outputs.length < (onlineStep P n m b T eps G false S tape u).outputs.length
          rw [hAppend, List.length_append, List.length_singleton]
          omega
        have hLater : (advance u).outputs <+: (advance^[ticks] s).outputs := by
          have hEq : advance^[ticks] s = advance^[ticks - (i + 1)] (advance u) := by
            calc
              advance^[ticks] s = advance^[(ticks - (i + 1)) + (i + 1)] s := by
                rw [Nat.sub_add_cancel (by omega : i + 1 ≤ ticks)]
              _ = advance^[ticks - (i + 1)] (advance u) := by
                rw [Function.iterate_add_apply, Function.iterate_succ_apply']
          rw [hEq]
          exact prefixAt _ _
        rw [hOut] at hLater
        exact (Nat.not_lt_of_ge hLater.length_le) hNext
  have agree (i : ℕ) (hi : i ≤ ticks) : decAdvance^[i] s = advance^[i] s := by
    induction i with
    | zero => rfl
    | succ i ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega)]
        exact sameOne i (by omega)
  exact agree ticks le_rfl

/-- Reuse the scheduler's verified input load, slot log configuration,
and sampling-strength computation in the decremental coordinator. -/
theorem expanderBoot_ready (pre post : OnlineProgram) (samplingK entry bits n m T : ℕ)
    (eps : ℝ) (G : Graph) (S : Strategy) (tape : BucketTape) (s : InteractionState)
    (hPC : s.machine.pc = pre.length) (hLive : s.machine.halted = false) (hRunning : s.done = false)
    (hBits : s.machine.rr 2 = (bits : ℝ)) (hSlot : 0 < s.machine.nr 1) (hUnit : UnweightedInput G)
    (hRoom : s.machine.nr 58 + childInputCells n G.length ≤ s.machine.nr 56) :
    let P := pre ++ schedulerBootCode pre.length samplingK entry ++ post
    let ticks := 64 + 8 * s.machine.nr 2 + 26 * G.length
    let t := (onlineStep P n m 0 T eps G true S tape)^[ticks] s
    t = {s with machine := t.machine, work := s.work + ticks} ∧ t.machine.halted = false ∧
      t.machine.pc = entry ∧ ChildInputArrays t.machine n m (s.machine.rr 6) G ([], []) ∧
      ChildLogConfigured t.machine ∧ t.machine.nr 40 = t.machine.nr 38 ∧
      t.machine.nr 58 = s.machine.nr 58 + childInputCells n G.length ∧
      t.machine.rr 62 = (10000 * (samplingK * bits ^ 2) : ℕ) ∧ t.machine.rr 63 = 0 ∧
      (∀ j, j = 1 ∨ j = 2 ∨ 42 ≤ j ∧ j ≠ 58 → t.machine.nr j = s.machine.nr j) ∧
      (∀ j, 64 ≤ j → t.machine.rr j = s.machine.rr j) ∧
      (∀ i, i < s.machine.nr 58 ∨ t.machine.nr 58 ≤ i → t.machine.nm i = s.machine.nm i) ∧
      (∀ i, (i < s.machine.nr 58 ∨ t.machine.nr 58 ≤ i) → i ≠ s.machine.nr 57 →
        t.machine.rm i = s.machine.rm i) := by
  let P := pre ++ schedulerBootCode pre.length samplingK entry ++ post
  let ticks := 64 + 8 * s.machine.nr 2 + 26 * G.length
  have hBoot := schedulerBoot_ready pre post samplingK entry bits n m T eps G S tape s
    hPC hLive hRunning hBits hSlot hUnit hRoom
  have hOut := congrArg InteractionState.outputs hBoot.1
  change ((onlineStep P n m 0 T eps G false S tape)^[ticks] s).outputs = s.outputs at hOut
  dsimp only
  rw [expanderPrivateBlock_decremental P n m 0 T eps G S tape s ticks hOut]
  exact hBoot

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

set_option maxHeartbeats 450000

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

/-- The checked loader's header, row copy, and unit-weight copy preserve
the allocator's four concrete input buffer pointers. -/
theorem expanderLoader_pointerLayout (pre post : OnlineProgram)
    (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (openRun : s.done = false) :
    let P := pre ++ decomposerInputSetup pre.length ++ post
    let t := (onlineStep P n m 0 T ε G false S ω)^[37 + 26 * G.length] s
    t.machine.nr 17 = s.machine.nr 58 ∧ t.machine.nr 18 = s.machine.nr 58 ∧
      t.machine.nr 19 = s.machine.nr 58 + (3 + 3 * G.length) ∧
      t.machine.nr 20 = t.machine.nr 19 := by
  let ns : List ArithmeticInstruction := [.natConst 10 3,.natAdd 12 17 10,.natSub 11 21 10]
  let rs : List ArithmeticInstruction := [.natAdd 12 18 9,.natSub 11 22 9,.realConst 13 1]
  let dpre := pre ++ decomposerDimensions
  let aCode := allocateChildInputCode ++ ns
  let npre := embedCoreBlock dpre aCode []
  let ncopy := copyDecomposerNatCode npre.length false
  let rpre := npre ++ ncopy
  let wpre := embedCoreBlock rpre rs []
  let wcopy := writeUnitWeights wpre.length
  let P := pre ++ decomposerInputSetup pre.length ++ post
  let f := onlineStep P n m 0 T ε G false S ω
  have npreLen : npre.length = pre.length+32 := by
    simp [npre,embedCoreBlock,dpre,aCode,ns,decomposerDimensions,allocateChildInputCode] <;> omega
  have wpreLen : wpre.length = pre.length+42 := by
    simp [wpre,embedCoreBlock,rpre,ncopy,npreLen,copyDecomposerNatCode,rs] <;> omega
  have shape : P = wpre ++ wcopy ++ post := by
    simp [P,decomposerInputSetup,wpre,wcopy,rpre,ncopy,npre,npreLen,wpreLen,embedCoreBlock,dpre,
      aCode,ns,rs,decomposerDimensions,allocateChildInputCode,copyDecomposerNatCode,writeUnitWeights,
      relocateBranch,List.append_assoc,Nat.add_assoc]
  let dpost := (aCode.map (fun op => OnlineInstruction.core (relocateBranch dpre.length op))) ++
    ncopy ++ rs.map OnlineInstruction.core ++ wcopy ++ post
  have dshape : P = pre ++ decomposerDimensions ++ dpost := by
    rw [shape]
    simp [wpre,rpre,npre,dpre,dpost,embedCoreBlock,rs,relocateBranch,List.append_assoc]
  let d := f^[9] s
  have dims := checkedDimensions pre dpost n m T ε G S ω s pc live openRun
  dsimp only at dims
  rw [← dshape] at dims
  obtain ⟨stateD,pcD,liveD,nD,edgesD,capD,accD,natD,realD,keepD,keepDRR⟩ := dims
  change d = {s with machine := d.machine,work := s.work+9} at stateD
  change d.machine.pc = pre.length+9 at pcD
  have atAlloc : d.machine.pc = dpre.length := by simpa [dpre,decomposerDimensions] using pcD
  have hdD : d.done = false := by change d.done = false; rw [stateD]; exact openRun
  let q : InteractionState := {d with machine := {d.machine with pc := 0}}
  let a := s.machine.nr 58
  let e := G.length
  have cursorD : d.machine.nr 58 = a := keepD 58 (by decide)
  let u := (arithmeticStep allocateChildInputCode)^[20] q.machine
  obtain ⟨pcU,liveU,nBase,rBase,upN,upR,nLen,rLen,mLen,wLen,cursorU,natU,realU,rrU,zeroU,oneU,keepU⟩ :=
    checkedAllocator q.machine rfl liveD
  change u.pc = 20 at pcU
  change u.halted = false at liveU
  change d.machine.nr 11 = e at edgesD
  change u.nr 17 = d.machine.nr 58 at nBase
  change u.nr 18 = d.machine.nr 58 at rBase
  change u.nr 19 = d.machine.nr 58+(3+3*d.machine.nr 11) at upN
  change u.nr 20 = u.nr 19 at upR
  change u.nr 21 = 3+3*d.machine.nr 11 at nLen
  change u.nr 22 = 1+d.machine.nr 11 at rLen
  change u.nr 8 = 0 at zeroU
  change u.nr 9 = 1 at oneU
  rw [cursorD] at nBase rBase upN
  rw [edgesD] at upN nLen rLen
  let v := (arithmeticStep aCode)^[23] q.machine
  have aRun : (arithmeticStep aCode)^[20] q.machine = u := by
    simpa only [aCode,shiftPC,List.nil_append,List.length_nil,Nat.zero_add,
      show allocateChildInputCode.map (relocateBranch 0) = allocateChildInputCode from rfl] using
      relocateBranch_liveRun [] allocateChildInputCode ns q.machine 20 liveU
  let naturalRegisters := Function.update (Function.update (Function.update u.nr 10 3) 12 (a+3)) 11 (3*e)
  have vShape : v = {u with pc := 23,nr := naturalRegisters} := by
    have fetch0 : aCode[20]? = some (.natConst 10 3) := rfl
    have fetch1 : aCode[21]? = some (.natAdd 12 17 10) := rfl
    have fetch2 : aCode[22]? = some (.natSub 11 21 10) := rfl
    change (arithmeticStep aCode)^[23] q.machine = _
    rw [show (23 : ℕ) = 3+20 by decide,Function.iterate_add_apply,aRun]
    simp [naturalRegisters,Function.iterate_succ_apply',arithmeticStep,pcU,liveU,fetch0,fetch1,fetch2,nBase,nLen] <;> omega
  let aPost := ncopy ++ rs.map OnlineInstruction.core ++ wcopy ++ post
  have compilerShape : embedCoreBlock dpre aCode aPost = P := by
    rw [dshape]
    simp [embedCoreBlock,dpre,aPost,dpost,List.append_assoc]
  have vLive : v.halted = false := by rw [vShape]; exact liveU
  have aExec := embedCoreBlock_liveRun dpre aCode aPost n m 0 T ε G false S ω q 23 hdD vLive
  rw [compilerShape,show ({q with machine := shiftPC dpre.length q.machine} : InteractionState) = d by
    simp [q,shiftPC,← atAlloc]] at aExec
  let v' : InteractionState := {q with machine := shiftPC dpre.length v,work := d.work+23}
  have atNat : v'.machine.pc = npre.length := by
    simp [v',vShape,shiftPC,npreLen,dpre,decomposerDimensions]
  have naturalRun := copyDecomposerNat_correct npre (rs.map OnlineInstruction.core ++ wcopy ++ post)
    false n m 0 T ε G false S ω v' (3*e) atNat vLive hdD
    (by simp [v',vShape,naturalRegisters,shiftPC]) (by simp [v',vShape,naturalRegisters,shiftPC,zeroU])
    (by simp [v',vShape,naturalRegisters,shiftPC,oneU])
  dsimp only at naturalRun
  have nshape : npre ++ ncopy ++ (rs.map OnlineInstruction.core ++ wcopy ++ post) = P := by
    rw [shape]
    simp [wpre,rpre,embedCoreBlock,rs,relocateBranch,List.append_assoc]
  rw [show npre ++ copyDecomposerNatCode npre.length false ++ _ = P from nshape] at naturalRun
  let mid := f^[7*(3*e)+1] v'
  obtain ⟨midState,midPc,midLive,midReal,midRR,midReg,midNat⟩ := naturalRun
  change mid = {v' with machine := mid.machine,work := v'.work+7*(3*e)+1} at midState
  change mid.machine.pc = npre.length+7 at midPc
  change mid.machine.halted = false at midLive
  have midRegisters (j : ℕ) (safe : j ≤ 9 ∨ 14 ≤ j) : mid.machine.nr j = u.nr j := by
    exact (midReg j (by omega) (by omega) (by omega) (by omega)).trans
      (by simp [v',vShape,naturalRegisters,shiftPC,Function.update_of_ne (by omega : j ≠ 10),
        Function.update_of_ne (by omega : j ≠ 11),Function.update_of_ne (by omega : j ≠ 12)])
  have constant (j : ℕ) (h : j = 8 ∨ j = 9) : mid.machine.nr j = u.nr j := midRegisters j (by omega)
  let ready : InteractionState := {mid with work := mid.work+3,machine := {mid.machine with
    pc := wpre.length
    nr := Function.update (Function.update mid.machine.nr 12 (a+1)) 11 e
    rr := Function.update mid.machine.rr 13 1}}
  have move : f^[3] mid = ready := by
    have g0 : P[rpre.length]? = some (.core (.natAdd 12 18 9)) := by
      rw [shape]; simp [wpre,embedCoreBlock,rs,relocateBranch,List.append_assoc,List.getElem?_append_right]
    have g1 : P[rpre.length+1]? = some (.core (.natSub 11 22 9)) := by
      rw [shape]; simp [wpre,embedCoreBlock,rs,relocateBranch,List.append_assoc,List.getElem?_append_right]
    have g2 : P[rpre.length+2]? = some (.core (.realConst 13 1)) := by
      rw [shape]; simp [wpre,embedCoreBlock,rs,relocateBranch,List.append_assoc,List.getElem?_append_right]
    have hpc : mid.machine.pc = rpre.length := by simpa [rpre,ncopy,copyDecomposerNatCode] using midPc
    have hd : mid.done = false := by change mid.done = false; rw [midState]; exact hdD
    simp [f,ready,Function.iterate_succ_apply',onlineStep,arithmeticStep,midLive,hd,hpc,g0,g1,g2,
      midRegisters 18 (by decide),midRegisters 22 (by decide),rBase,rLen,constant 9 (by simp),
      oneU,wpre,embedCoreBlock,rs,List.getElem?_map,Nat.add_assoc]
  have finish := writeUnitWeights_correct wpre post n m 0 T ε G false S ω ready e rfl midLive
    (by change mid.done = false; rw [midState]; exact hdD) (by simp [ready])
    (by change mid.machine.nr 8 = 0; exact (constant 8 (by simp)).trans zeroU)
    (by change mid.machine.nr 9 = 1; exact (constant 9 (by simp)).trans oneU)
    (by simp [ready])
  dsimp only at finish
  rw [← shape] at finish
  let t := f^[5*e+1] ready
  obtain ⟨endState,endPc,endLive,endNat,endRR,endReg,endReal⟩ := finish
  change t = {ready with machine := t.machine,work := ready.work+5*e+1} at endState
  change t.machine.pc = wpre.length+5 at endPc
  change t.machine.halted = false at endLive
  have splitTime : 37+26*e = (5*e+1)+(3+((7*(3*e)+1)+(23+9))) := by omega
  change let t := f^[37+26*e] s; _
  dsimp only
  rw [splitTime,Function.iterate_add_apply,Function.iterate_add_apply f 3,
    Function.iterate_add_apply f (7*(3*e)+1),Function.iterate_add_apply f 23,aExec,move]
  change t.machine.nr 17 = _ ∧ t.machine.nr 18 = _ ∧ t.machine.nr 19 = _ ∧ t.machine.nr 20 = _
  have keep (j : ℕ) (hj : j ≤ 9 ∨ 14 ≤ j) : t.machine.nr j = u.nr j := by
    exact (endReg j (by omega) (by omega)).trans (by
      simp [ready,midRegisters j hj,Function.update_of_ne (by omega : j ≠ 11),
        Function.update_of_ne (by omega : j ≠ 12)])
  exact ⟨(keep 17 (by decide)).trans nBase, (keep 18 (by decide)).trans rBase,
    (keep 19 (by decide)).trans upN,
    (keep 20 (by decide)).trans (upR.trans (keep 19 (by decide)).symm)⟩

theorem expanderBoot_pointerLayout (pre post : OnlineProgram) (K entry bits n m T : ℕ)
    (eps : ℝ) (G : Graph) (S : Strategy) (tape : BucketTape) (s : InteractionState)
    (hPC : s.machine.pc = pre.length) (hLive : s.machine.halted = false) (hDone : s.done = false)
    (hBits : s.machine.rr 2 = (bits : ℝ)) (hSlot : 0 < s.machine.nr 1) (hUnit : UnweightedInput G)
    (hRoom : s.machine.nr 58 + childInputCells n G.length ≤ s.machine.nr 56) :
    let P := pre ++ schedulerBootCode pre.length K entry ++ post
    let ticks := 64 + 8 * s.machine.nr 2 + 26 * G.length
    let t := (onlineStep P n m 0 T eps G true S tape)^[ticks] s
    t.machine.nr 17 = s.machine.nr 58 ∧ t.machine.nr 18 = s.machine.nr 58 ∧
      t.machine.nr 19 = s.machine.nr 58 + (3 + 3 * G.length) ∧ t.machine.nr 20 = t.machine.nr 19 := by
  let start := (samplingStrengthCode K).map OnlineInstruction.core
  let front := pre ++ start ++ coreAt (pre.length + start.length) storeLogArenaCode
  let branch : OnlineProgram := [.core (.jump entry)]
  let P := pre ++ schedulerBootCode pre.length K entry ++ post
  let step := onlineStep P n m 0 T eps G false S tape
  let qTicks := 4 + (2 * (4 * s.machine.nr 2 + 6) + 10)
  let loadTicks := 37 + 26 * G.length
  let allTicks := 64 + 8 * s.machine.nr 2 + 26 * G.length
  have hLength : front.length = pre.length + 32 := by
    simp [front, start, coreAt, samplingStrengthCode, storeLogArenaCode_length, Nat.add_assoc]
  have hProgram : P = front ++ decomposerInputSetup front.length ++ (branch ++ post) := by
    simp [P, schedulerBootCode, front, start, branch, samplingStrengthCode,
      List.append_assoc, Nat.add_assoc, Nat.add_comm] <;> congr 1 <;> omega
  let q := step^[qTicks] s
  obtain ⟨qState, qLive, qPC, _, _, _, _, _, _, qFrame, _⟩ :=
    schedulerBoot_prologue_ready pre post K entry bits n m T eps G S tape s hPC hLive hDone hBits hSlot
  have qDone : q.done = false := by
    have h := congrArg InteractionState.done qState
    change q.done = s.done at h
    exact h.trans hDone
  have qAt : q.machine.pc = front.length := qPC.trans hLength.symm
  have qRoom : q.machine.nr 58 + childInputCells n G.length ≤ q.machine.nr 56 := by
    rwa [qFrame 58 (by decide), qFrame 56 (by decide)]
  have pointers := expanderLoader_pointerLayout front (branch ++ post) n m T eps G S tape q qAt qLive qDone
  have loaded := decomposerInputSetup_correct front (branch ++ post) n m T eps G S tape q qAt qLive qDone hUnit qRoom
  dsimp only at pointers loaded
  rw [← hProgram] at pointers loaded
  let u := step^[loadTicks] q
  obtain ⟨uState, uLive, uPC, _, _, _, _, _, _⟩ := loaded
  change u.machine.halted = false at uLive
  have uDone : u.done = false := by
    have h := congrArg InteractionState.done uState
    change u.done = q.done at h
    exact h.trans qDone
  have fetch : P[u.machine.pc]? = some (.core (.jump entry)) := by
    rw [show u.machine.pc = front.length + (decomposerInputSetup front.length).length from uPC,
      hProgram, List.append_assoc, List.getElem?_append_right (by simp), Nat.add_sub_cancel_left,
      List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl
  have jump : step u = {u with machine := {u.machine with pc := entry}, work := u.work + 1} := by
    simp [step, onlineStep, arithmeticStep, List.getElem?_map, fetch, uDone, uLive]
  have hBoot := schedulerBoot_ready pre post K entry bits n m T eps G S tape s
    hPC hLive hDone hBits hSlot hUnit hRoom
  have hOutputs := congrArg InteractionState.outputs hBoot.1
  change (step^[allTicks] s).outputs = s.outputs at hOutputs
  dsimp only
  rw [expanderPrivateBlock_decremental P n m 0 T eps G S tape s allTicks hOutputs]
  change (step^[allTicks] s).machine.nr 17 = _ ∧ (step^[allTicks] s).machine.nr 18 = _ ∧
    (step^[allTicks] s).machine.nr 19 = _ ∧ (step^[allTicks] s).machine.nr 20 = (step^[allTicks] s).machine.nr 19
  rw [show allTicks = 1 + (loadTicks + qTicks) by dsimp only [allTicks, loadTicks, qTicks]; omega,
    Function.iterate_add_apply, Function.iterate_add_apply step loadTicks qTicks, Function.iterate_one, jump]
  obtain ⟨p17, p18, p19, p20⟩ := pointers
  have qBase : q.machine.nr 58 = s.machine.nr 58 := qFrame 58 (by decide)
  exact ⟨p17.trans qBase, p18.trans qBase, p19.trans (congrArg (· + (3 + 3 * G.length)) qBase), p20⟩

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

theorem expanderDenseBootstrap_correct (pre post : OnlineProgram) (D q samplingK entry n m T : ℕ)
    (eps : ℝ) (G : Graph) (S : Strategy) (tape : BucketTape) (s : InteractionState)
    (hPC : s.machine.pc = 0) (hLive : s.machine.halted = false) (hDone : s.done = false)
    (hLabels : s.machine.nr 62 = n) (hCapacity : s.machine.nr 25 = m)
    (hInput : s.machine.rr 0 = eps) (hUnit : UnweightedInput G)
    (hBound : G.length ≤ m) :
    let P := expanderDenseBootstrap pre post D q samplingK entry
    let start := {s with machine := shiftPC pre.length s.machine}
    let bits := capacityBits (max 2 m)
    let prep := 16 + ((expanderAccuracyForBootCode D q).length + (5 * bits + 10))
    let load := 64 + 8 * bits + 26 * G.length
    let t := (onlineStep P n m 0 T eps G true S tape)^[load + prep] start
    t = {s with machine := t.machine, work := s.work + (load + prep)} ∧
      t.machine.pc = entry ∧ t.machine.halted = false ∧
      ChildInputArrays t.machine n m (phaseAccuracy D q (2 + ((max 2 m).log2 : ℝ)) eps) G ([], []) ∧
      ChildLogConfigured t.machine ∧ t.machine.nr 40 = t.machine.nr 38 ∧
      t.machine.nr 1 = 1 ∧ t.machine.nr 2 = bits ∧
      t.machine.nr 56 = 3 * m + 2 + childInputCells n m ∧
      t.machine.nr 60 = s.machine.nr 60 ∧ t.machine.nr 61 = s.machine.nr 61 ∧ t.machine.nr 62 = n ∧
      t.machine.rr 62 = (10000 * (samplingK * bits ^ 2) : ℕ) ∧ t.machine.rr 63 = 0 ∧
      t.machine.nr 57 = 3 * m + 1 ∧
      (∀ j ≥ 64, t.machine.nr j = s.machine.nr j ∧ t.machine.rr j = s.machine.rr j) ∧
      (∀ i, i ≤ 3 * m ∨ t.machine.nr 56 ≤ i →
        t.machine.nm i = s.machine.nm i ∧ t.machine.rm i = s.machine.rm i) ∧
      t.machine.nr 17 = 3 * m + 2 ∧ t.machine.nr 18 = 3 * m + 2 ∧
      t.machine.nr 19 = 3 * m + 2 + (3 + 3 * G.length) ∧ t.machine.nr 20 = t.machine.nr 19 := by
  let leading := embedCoreBlock pre (expanderDensePrologueCode D q) []
  let suffix := schedulerBootCode leading.length samplingK entry ++ post
  let P := expanderDenseBootstrap pre post D q samplingK entry
  let step := onlineStep P n m 0 T eps G true S tape
  let bits := capacityBits (max 2 m)
  let prep := 16 + ((expanderAccuracyForBootCode D q).length + (5 * bits + 10))
  let init := (arithmeticStep (expanderDensePrologueCode D q))^[prep] s.machine
  obtain ⟨hMP, hML, hSlot, hBits, hBitsR, hAccuracy, hRoom, hMeta, hArena, hCurr, hStart, hN, hNat, hReal⟩ :=
    expanderDensePrologue_correct D q n m s.machine hPC hLive hLabels hCapacity
  let u : InteractionState := {s with machine := shiftPC pre.length init, work := s.work + prep}
  have hRun : step^[prep] {s with machine := shiftPC pre.length s.machine} = u := by
    have h := embedCoreBlock_liveRun pre (expanderDensePrologueCode D q) suffix
      n m 0 T eps G true S tape s prep hDone hML
    simpa only [step, P, expanderDenseBootstrap, suffix, leading, embedCoreBlock, List.append_nil,
      List.append_assoc, u, init] using h
  have hPCU : u.machine.pc = leading.length := by
    change pre.length + init.pc = leading.length
    rw [show init.pc = (expanderDensePrologueCode D q).length from hMP]
    simp [leading, embedCoreBlock]
  have hSpace : u.machine.nr 58 + childInputCells n G.length ≤ u.machine.nr 56 := by
    change init.nr 58 + childInputCells n G.length ≤ init.nr 56
    change init.nr 56 = init.nr 58 + childInputCells n m at hRoom
    rw [hRoom]
    unfold childInputCells
    omega
  have hUReal : u.machine.rr 2 = (bits : ℝ) := hBitsR
  have hBoot := expanderBoot_ready leading post samplingK entry bits n m T eps G S tape u
    hPCU hML hDone hUReal (by change 0 < init.nr 1; rw [hSlot]; decide) hUnit hSpace
  have hPointers := expanderBoot_pointerLayout leading post samplingK entry bits n m T eps G S tape u
    hPCU hML hDone hUReal (by change 0 < init.nr 1; rw [hSlot]; decide) hUnit hSpace
  let load := 64 + 8 * bits + 26 * G.length
  have hUBits : u.machine.nr 2 = bits := hBits
  dsimp only at hBoot
  rw [hUBits] at hBoot
  dsimp only at hPointers
  rw [hUBits] at hPointers
  obtain ⟨result, hActive, hEntry, hReady, hLogged, hReset, hCursor,
    hCoefficient, hZero, hFrame, hRFrame, hNMemory, hRMemory⟩ := hBoot
  let t := step^[load] u
  change t = {u with machine := t.machine, work := u.work + load} at result
  have hReady' : ChildInputArrays t.machine n m (phaseAccuracy D q (2 + ((max 2 m).log2 : ℝ)) eps) G ([], []) := by
    change ChildInputArrays t.machine n m (u.machine.rr 6) G ([], []) at hReady
    have hEta : u.machine.rr 6 = phaseAccuracy D q (2 + ((max 2 m).log2 : ℝ)) eps := by
      change init.rr 6 = _
      rw [hAccuracy, hInput]
    rwa [hEta] at hReady
  dsimp only
  rw [Function.iterate_add_apply step load prep, hRun]
  have hArena' : t.machine.nr 56 = u.machine.nr 56 := hFrame 56 (by omega)
  have hMeta' : u.machine.nr 57 = 3 * m + 1 := hMeta
  have hBuffer : u.machine.nr 58 = 3 * m + 2 := hArena
  obtain ⟨p17, p18, p19, p20⟩ := hPointers
  refine ⟨?_,
    hEntry, hActive, hReady', hLogged, hReset, ?_, ?_, ?_, ?_, ?_, ?_, hCoefficient, hZero,
    (hFrame 57 (by decide)).trans hMeta', ?_, ?_,
    p17.trans hBuffer, p18.trans hBuffer, p19.trans (congrArg (· + (3 + 3 * G.length)) hBuffer), p20⟩
  · change t = {s with machine := t.machine, work := s.work + (load + prep)}
    simpa only [u, Nat.add_comm load prep, Nat.add_assoc] using result
  · exact (hFrame 1 (by simp)).trans hSlot
  · exact (hFrame 2 (by simp)).trans hBits
  · exact (hFrame 56 (by omega)).trans (hRoom.trans (congrArg (· + childInputCells n m) hArena))
  · exact (hFrame 60 (by omega)).trans hCurr
  · exact (hFrame 61 (by omega)).trans hStart
  · exact (hFrame 62 (by omega)).trans hN
  · intro j hj
    obtain ⟨keepNat, keepReal⟩ := expanderDensePrologue_high D q prep j s.machine hj
    exact ⟨(hFrame j (by omega)).trans keepNat, (hRFrame j hj).trans keepReal⟩
  · intro i hi
    have hAfter : t.machine.nr 58 ≤ t.machine.nr 56 := hCursor.trans_le (hSpace.trans_eq hArena'.symm)
    have hOutside : i < u.machine.nr 58 ∨ t.machine.nr 58 ≤ i := by
      rcases hi with hLow | hHigh
      · exact Or.inl (by rw [hBuffer]; omega)
      · exact Or.inr (hAfter.trans hHigh)
    have hExcept : i ≠ u.machine.nr 57 := by
      rw [hMeta']
      rcases hi with hLow | hHigh
      · omega
      · rw [hArena'] at hHigh
        exact Nat.ne_of_gt (by omega : 3 * m + 1 < i)
    exact ⟨(hNMemory i hOutside).trans (congrFun hNat i),
      (hRMemory i hOutside hExcept).trans (congrFun hReal i)⟩

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

theorem expanderSeedPhase_correct (s : ArithmeticState) (pc : ℕ) (coefficient : ℝ)
    (hPC : s.pc = 0) (hLive : s.halted = false) (hStrength : s.rr 62 = coefficient)
    (hZero : s.rr 63 = 0) :
    let t := (arithmeticStep expanderSeedPhaseCode)^[7] s
    t.pc = 7 ∧ t.halted = false ∧ t.nr 35 = s.nr 40 ∧ t.nr 63 = 0 ∧
      (activeChildState t pc).rr 2000 = coefficient ∧ (activeChildState t pc).rr 2001 = 0 ∧
      t.nm = s.nm ∧ t.rm = Function.update s.rm (s.nr 57) coefficient ∧
      (∀ j, j ≠ 8 → j ≠ 35 → j ≠ 63 → t.nr j = s.nr j) := by
  simp [expanderSeedPhaseCode, arithmeticStep, Function.iterate_succ_apply', activeChildState, virtualState,
    childReg, hPC, hLive, hStrength, hZero, Function.update_apply]
  intro j h8 h35 h63
  simp [h8, h35, h63]

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

/-- Seeding changes the active virtual state only at the two reserved
real registers. The persistent coefficient lives below its data bank. -/
theorem expanderSeedPhase_activeView (s : ArithmeticState) (pc : ℕ) (coefficient : ℝ)
    (hPC : s.pc = 0) (hLive : s.halted = false) (hCoefficient : s.rr 62 = coefficient)
    (hZero : s.rr 63 = 0) (hMetadata : s.nr 57 < s.nr 56) :
    let t := (arithmeticStep expanderSeedPhaseCode)^[7] s
    let view := activeChildState s pc
    activeChildState t pc =
      {view with rr := Function.update (Function.update view.rr 2001 0) 2000 coefficient} := by
  let t := (arithmeticStep expanderSeedPhaseCode)^[7] s
  let v := activeChildState s pc
  let u := activeChildState t pc
  obtain ⟨_, active, _, _, value, zero, hNat, hReal, hReg⟩ :=
    expanderSeedPhase_correct s pc coefficient hPC hLive hCoefficient hZero
  change t.nm = s.nm at hNat
  change t.rm = Function.update s.rm (s.nr 57) coefficient at hReal
  have hTReal (j : ℕ) (h8 : j ≠ 8) (hCoefficientReg : j ≠ childReg 2000)
      (hZeroReg : j ≠ childReg 2001) : t.rr j = s.rr j := by
    simp [t, expanderSeedPhaseCode, arithmeticStep, Function.iterate_succ_apply', hPC, hLive,
      Function.update_of_ne h8, Function.update_of_ne hCoefficientReg, Function.update_of_ne hZeroReg]
  have hNR : u.nr = v.nr := by
    funext j
    change t.nr (childReg j) = s.nr (childReg j)
    exact hReg _ (by simp [childReg]; omega) (by simp [childReg]; omega) (by simp [childReg]; omega)
  have hRR : u.rr = Function.update (Function.update v.rr 2001 0) 2000 coefficient := by
    funext j
    by_cases hC : j = 2000
    · subst j
      simpa only [Function.update_self] using value
    · by_cases hZ : j = 2001
      · subst j
        simpa only [Function.update_of_ne (by decide : (2001 : ℕ) ≠ 2000), Function.update_self] using zero
      · rw [Function.update_of_ne hC, Function.update_of_ne hZ]
        change t.rr (childReg j) = s.rr (childReg j)
        exact hTReal _ (by simp [childReg]; omega)
          (by simp only [childReg]; omega) (by simp only [childReg]; omega)
  have control (j : ℕ) (hj : j = 1 ∨ j = 2 ∨ j = 56) : t.nr j = s.nr j := by
    exact hReg j (by omega) (by omega) (by omega)
  have hNM : u.nm = v.nm := by
    simp only [u, v, activeChildState, hNat, control 1 (by decide), control 2 (by decide),
      control 56 (by decide)]
  have hRM : u.rm = v.rm := by
    funext i
    have power : 0 < (2 : ℕ) ^ s.nr 2 := by positivity
    have lower : s.nr 56 ≤ contextAddress (s.nr 2) (s.nr 1) (s.nr 56 + childDataCell i) := by
      have fact := Nat.le_mul_of_pos_right (s.nr 56 + childDataCell i) power
      unfold contextAddress
      omega
    simp only [u, v, activeChildState, contextBankView, control 1 (by decide), control 2 (by decide),
      control 56 (by decide), hReal, Function.update_of_ne (show
        contextAddress (s.nr 2) (s.nr 1) (s.nr 56 + childDataCell i) ≠ s.nr 57 by omega)]
  have hHalt : u.halted = v.halted := active.trans hLive.symm
  have hPos : u.pc = v.pc := rfl
  change u = {v with rr := Function.update (Function.update v.rr 2001 0) 2000 coefficient}
  cases hu : u
  cases hv : v
  simp only [hu, hv, ArithmeticState.mk.injEq] at hPos hNR hRR hNM hRM hHalt ⊢
  exact ⟨hPos, hNR, hRR, hNM, hRM, hHalt⟩

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

theorem expanderNested_start (front seed child middle next body : OnlineProgram)
    (callback finish stop start : ℕ) (hStart : front.length = start) :
    ∃ pre rest, pre.length = start ∧
      compiledSchedulerChild
        (compiledSchedulerChild (compiledSchedulerChild (front ++ seed) callback child []) finish middle [])
        stop next body = pre ++ seed ++ rest := by
  let A := front ++ seed
  let B := compiledSchedulerChild A callback child []
  let C := compiledSchedulerChild B finish middle []
  let rest := blocks (schedulerChildEntry A.length child) callback 0 child ++ [.core .halt] ++
    blocks (schedulerChildEntry B.length middle) finish 0 middle ++ [.core .halt] ++
    blocks (schedulerChildEntry C.length next) stop 0 next ++ [.core .halt] ++ body
  refine ⟨front, rest, hStart, ?_⟩
  simp only [rest, C, B, A, compiledSchedulerChild, List.append_nil, List.append_assoc]

/-- The common loader ends immediately before the input-capacity write,
sampling coefficient setup, and first exact-or-sampled branch. -/
theorem expanderCoordinator_startLayout (D q K : ℕ) :
    let A := expanderCoordinatorAddresses D q K
    ∃ front rest, front.length = A.initialization ∧
      expanderCoordinatorProgram D q K =
        front ++ (expanderLocalCapacity.map .core ++ expanderSeedPhaseCode.map .core ++
          [expanderSelectChild A.exactChild A.sampledChild]) ++ rest := by
  dsimp only
  unfold expanderCoordinatorAddresses expanderCoordinatorProgram expanderCoordinatorAssembly
  dsimp only
  apply expanderNested_start
  simp only [expanderDenseBootstrap, embedCoreBlock, List.length_append, List.length_map,
    List.length_nil, schedulerBootCode_length, Nat.add_zero]

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

/-- Seed a fresh child and choose its storage branch after the input
dimensions and coefficient are ready. Used for initialization and restart. -/
theorem expanderSeedEntry_online (before rest : OnlineProgram) (exactEntry sampledEntry n m T : ℕ)
    (eps coefficient : ℝ) (G : Graph) (S : Strategy) (tape : BucketTape) (s : InteractionState)
    (hPC : s.machine.pc = before.length) (hLive : s.machine.halted = false) (hDone : s.done = false)
    (hCoefficient : s.machine.rr 62 = coefficient) (hZero : s.machine.rr 63 = 0)
    (hMetadata : s.machine.nr 57 < s.machine.nr 56) :
    let P := embedCoreBlock before expanderSeedPhaseCode
      ([expanderSelectChild exactEntry sampledEntry] ++ rest)
    let t := (onlineStep P n m 0 T eps G true S tape)^[8] s
    t.machine.pc = (if s.machine.nr 61 ≤ s.machine.nr 62 then exactEntry else sampledEntry) ∧
      t.machine.halted = false ∧ t = {s with machine := t.machine, work := s.work + 8} ∧
      t.machine.nr 35 = s.machine.nr 40 ∧ t.machine.nr 63 = 0 ∧
      (activeChildState t.machine 0).rr 2000 = coefficient ∧ (activeChildState t.machine 0).rr 2001 = 0 ∧
      t.machine.nm = s.machine.nm ∧ t.machine.rm = Function.update s.machine.rm (s.machine.nr 57) coefficient ∧
      (∀ j, j ≠ 8 → j ≠ 35 → j ≠ 63 → t.machine.nr j = s.machine.nr j) ∧
      activeChildState t.machine 0 = {activeChildState s.machine 0 with
        rr := Function.update (Function.update (activeChildState s.machine 0).rr 2001 0) 2000 coefficient} ∧
      (∀ i < 8, before.length ≤ ((onlineStep P n m 0 T eps G true S tape)^[i] s).machine.pc) := by
  let after := [expanderSelectChild exactEntry sampledEntry] ++ rest
  let P := embedCoreBlock before expanderSeedPhaseCode after
  let step := onlineStep P n m 0 T eps G true S tape
  let raw := {s with machine := {s.machine with pc := 0}}
  let u := (arithmeticStep expanderSeedPhaseCode)^[7] raw.machine
  let seeded : InteractionState := {raw with machine := shiftPC before.length u, work := raw.work + 7}
  obtain ⟨hExit, hActive, hLog, hFlag, hValue, hClear, hNat, hReal, hFrame⟩ :=
    expanderSeedPhase_correct raw.machine 0 coefficient rfl hLive hCoefficient hZero
  have hMount := embedCoreBlock_liveRun before expanderSeedPhaseCode after n m 0 T eps G true
    S tape raw 7 hDone hActive
  have hShift : {raw with machine := shiftPC before.length raw.machine} = s := by
    simp only [raw, shiftPC, Nat.add_zero, ← hPC]
  have hFirst : step^[7] s = seeded := by
    simpa only [step, hShift, seeded, u] using hMount
  have hFetch : P[seeded.machine.pc]? = some (expanderSelectChild exactEntry sampledEntry) := by
    unfold P
    have loc : seeded.machine.pc = before.length + 7 := by change before.length + u.pc = _; rw [hExit]
    have len : (embedCoreBlock before expanderSeedPhaseCode []).length = before.length + 7 := by
      simp [embedCoreBlock, expanderSeedPhaseCode]
    rw [show embedCoreBlock before expanderSeedPhaseCode after =
        embedCoreBlock before expanderSeedPhaseCode [] ++ after by simp only [embedCoreBlock, List.append_nil],
      loc, ← len, List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl
  let branch := if s.machine.nr 61 ≤ s.machine.nr 62 then exactEntry else sampledEntry
  let final : InteractionState := {seeded with machine := {seeded.machine with pc := branch}, work := seeded.work + 1}
  have hSecond : step seeded = final := by
    have keep (i : ℕ) (hi : i = 61 ∨ i = 62) : seeded.machine.nr i = s.machine.nr i :=
      hFrame i (by omega) (by omega) (by omega)
    simp only [step, onlineStep, show seeded.done = false from hDone,
      show seeded.machine.halted = false from hActive, hFetch, Bool.false_eq_true, or_self, if_false,
      expanderSelectChild, arithmeticStep, List.getElem?_map, Option.map_some, keep 61 (by decide),
      keep 62 (by decide), final, branch]
  have hRun : (onlineStep P n m 0 T eps G true S tape)^[8] s = final := by
    change step (step^[7] s) = final
    rw [hFirst]
    exact hSecond
  dsimp only
  rw [hRun]
  have hView := expanderSeedPhase_activeView raw.machine 0 coefficient rfl hLive hCoefficient hZero hMetadata
  refine ⟨rfl, hActive, by simp [final, seeded, raw, Nat.add_assoc], hLog, hFlag,
    hValue, hClear, hNat, hReal, hFrame, hView, ?_⟩
  intro i hi
  have alive := arithmeticRun_live_prefix expanderSeedPhaseCode raw.machine 7 hActive i (by omega)
  have atI := embedCoreBlock_liveRun before expanderSeedPhaseCode after n m 0 T eps G true S tape raw i hDone alive
  rw [hShift] at atI
  change before.length ≤ (step^[i] s).machine.pc
  rw [atI]
  exact Nat.le_add_right _ _

/-- The initial branch seeds the configurable coefficient and starts
the correct compiled child for the birth graph's size. -/
theorem expanderCoordinator_firstPhaseEntry (D q K n m T : ℕ) (eps coefficient : ℝ)
    (G : Graph) (S : Strategy) (tape : BucketTape) (s : InteractionState)
    (hPC : s.machine.pc = (expanderCoordinatorAddresses D q K).initialization + 3)
    (hLive : s.machine.halted = false) (hDone : s.done = false)
    (hCoefficient : s.machine.rr 62 = coefficient) (hZero : s.machine.rr 63 = 0)
    (hMetadata : s.machine.nr 57 < s.machine.nr 56) :
    let P := expanderCoordinatorProgram D q K
    let A := expanderCoordinatorAddresses D q K
    let t := (onlineStep P n m 0 T eps G true S tape)^[8] s
    t.machine.pc = (if s.machine.nr 61 ≤ s.machine.nr 62 then A.exactChild else A.sampledChild) ∧
      t.machine.halted = false ∧ t = {s with machine := t.machine, work := s.work + 8} ∧
      t.machine.nr 35 = s.machine.nr 40 ∧ t.machine.nr 63 = 0 ∧
      (activeChildState t.machine 0).rr 2000 = coefficient ∧ (activeChildState t.machine 0).rr 2001 = 0 ∧
      t.machine.nm = s.machine.nm ∧ t.machine.rm = Function.update s.machine.rm (s.machine.nr 57) coefficient ∧
      (∀ j, j ≠ 8 → j ≠ 35 → j ≠ 63 → t.machine.nr j = s.machine.nr j) ∧
      activeChildState t.machine 0 = {activeChildState s.machine 0 with
        rr := Function.update (Function.update (activeChildState s.machine 0).rr 2001 0) 2000 coefficient} := by
  let A := expanderCoordinatorAddresses D q K
  let P := expanderCoordinatorProgram D q K
  let step := onlineStep P n m 0 T eps G true S tape
  obtain ⟨front, rest, hFront, hCode⟩ := expanderCoordinator_startLayout D q K
  let before := front ++ (expanderLocalCapacity.map OnlineInstruction.core)
  let after := [expanderSelectChild A.exactChild A.sampledChild] ++ rest
  have hBefore : before.length = A.initialization + 3 := by simp [A, before, hFront, expanderLocalCapacity]
  have hProgram : P = embedCoreBlock before expanderSeedPhaseCode after := by
    change expanderCoordinatorProgram D q K = _
    rw [hCode]
    simp only [before, after, A, embedCoreBlock, List.append_assoc] <;> rfl
  have run := expanderSeedEntry_online before rest A.exactChild A.sampledChild n m T eps coefficient
    G S tape s (hPC.trans hBefore.symm) hLive hDone hCoefficient hZero hMetadata
  dsimp only at run ⊢
  rw [← hProgram] at run
  obtain ⟨pc, live, next, log, flag, value, zero, nm, rm, nr, view, _⟩ := run
  exact ⟨pc, live, next, log, flag, value, zero, nm, rm, nr, view⟩

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

/-- A finite initial block can be checked with the remaining code left
off. If its final state is active, all earlier instructions were fetched
inside the block, and mounting the suffix gives the same states. -/
theorem expanderInteraction_prefix (front suffix : OnlineProgram) (n m T ticks : ℕ) (eps : ℝ)
    (G : Graph) (S : Strategy) (tape : BucketTape)
    (hDone : (interaction front n m 0 T eps G true S tape ticks).done = false)
    (hLive : (interaction front n m 0 T eps G true S tape ticks).machine.halted = false) :
    (∀ i ≤ ticks, interaction (front ++ suffix) n m 0 T eps G true S tape i =
      interaction front n m 0 T eps G true S tape i) ∧
    (∀ i < ticks, (interaction front n m 0 T eps G true S tape i).machine.pc < front.length) := by
  let short := interaction front n m 0 T eps G true S tape
  let long := interaction (front ++ suffix) n m 0 T eps G true S tape
  have shortStep (i : ℕ) :
      short (i + 1) = onlineStep front n m 0 T eps G true S tape (short i) := by
    simp only [short, interaction, Function.iterate_succ_apply']
  have active (i : ℕ) (hi : i ≤ ticks) :
      (short i).done = false ∧ (short i).machine.halted = false := by
    by_contra! stopped
    have hStop : (short i).done = true ∨ (short i).machine.halted = true := by
      cases hD : (short i).done <;> cases hL : (short i).machine.halted <;> simp_all
    have stays := interaction_after_inactive front n m 0 T eps G true S tape hi hStop
    first | change short i = short ticks at stays | (change short ticks = short i at stays; symm at stays)
    rw [stays] at hStop
    change (short ticks).done = false at hDone
    change (short ticks).machine.halted = false at hLive
    simp [hDone, hLive] at hStop
  have inside (i : ℕ) (hi : i < ticks) : (short i).machine.pc < front.length := by
    by_contra! outside
    have miss : front[(short i).machine.pc]? = none := List.getElem?_eq_none_iff.mpr outside
    obtain ⟨noDone, noHalt⟩ := active i hi.le
    obtain ⟨nextDone, nextLive⟩ := active (i + 1) (Nat.succ_le_of_lt hi)
    rw [shortStep] at nextDone nextLive
    simp [onlineStep, noDone, noHalt, miss] at nextDone nextLive
  refine ⟨?_, inside⟩
  intro i hi
  induction i with
  | zero => rfl
  | succ i ih =>
      change long (i + 1) = short (i + 1)
      have hLong : long (i + 1) = onlineStep (front ++ suffix) n m 0 T eps G true S tape (long i) := by
        simp only [long, interaction, Function.iterate_succ_apply']
      have previous : long i = short i := ih (by omega)
      rw [hLong, previous, shortStep]
      let current := short i
      have spot := inside i (by omega)
      obtain ⟨op, fetch⟩ : ∃ op, front[current.machine.pc]? = some op := ⟨front[current.machine.pc],
        List.getElem?_eq_getElem spot⟩
      have fetchLong : (front ++ suffix)[current.machine.pc]? = some op := by
        rw [List.getElem?_append_left spot, fetch]
      change onlineStep (front ++ suffix) n m 0 T eps G true S tape current =
        onlineStep front n m 0 T eps G true S tape current
      cases op <;>
        simp only [onlineStep, fetch, fetchLong, arithmeticStep, List.getElem?_map, Option.map_some]

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

/-- The child uses the birth graph's length as its capacity. Rewriting
the single dimension cell leaves its packed input and empty update
buffers ready for the context compiler. -/
theorem expanderLocalCapacity_correct (s : ArithmeticState) (n m : ℕ) (eta : ℝ) (G : Graph)
    (hPC : s.pc = 0) (hLive : s.halted = false) (hBirth : s.nr 61 = G.length)
    (hInput : ChildInputArrays s n m eta G ([], [])) :
    let t := (arithmeticStep expanderLocalCapacity)^[3] s
    t.pc = 3 ∧ t.halted = false ∧
      ChildInputArrays t n G.length eta G ([], []) ∧
      t.rm = s.rm ∧ t.rr = s.rr ∧
      (∀ j ≥ s.nr 56, t.nm j = s.nm j) ∧
      (∀ j, j ≠ 8 → j ≠ 9 → t.nr j = s.nr j) ∧
      t.nm = Function.update s.nm (s.nr 17 + 1) G.length := by
  let t := (arithmeticStep expanderLocalCapacity)^[3] s
  let u : ArithmeticState :=
    {s with
      pc := 3
      nr := Function.update (Function.update s.nr 8 1) 9 (s.nr 17 + 1)
      nm := Function.update s.nm (s.nr 17 + 1) G.length}
  have hState : t = u := by
    simp [t, u, expanderLocalCapacity, arithmeticStep, Function.iterate_succ_apply', hPC, hLive, hBirth]
  have hRoom : s.nr 17 + 1 < s.nr 56 := by
    have space := hInput.reserved 17 (by decide) (by decide)
    have size := hInput.initN.length_eq
    change s.nr 17 + s.nr 21 ≤ s.nr 56 at space
    simp [initialNatInput] at size
    omega
  change (arithmeticStep expanderLocalCapacity)^[3] s = u at hState
  dsimp only
  rw [hState]
  refine ⟨rfl, hLive, ⟨?_, hInput.initR, ?_, ?_, ?_⟩, rfl, rfl, ?_, ?_, rfl⟩
  · refine ⟨by simpa [u, initialNatInput] using hInput.initN.length_eq, ?_⟩
    intro i hi
    have hi' : i < (initialNatInput n m G).length := by simpa [initialNatInput] using hi
    have hOld := hInput.initN.cells i hi'
    change Function.update s.nm (s.nr 17 + 1) G.length (s.nr 17 + i) = _
    cases i with
    | zero =>
        simpa [initialNatInput, show s.nr 17 ≠ s.nr 17 + 1 by omega] using hOld
    | succ i =>
        cases i with
        | zero => simp [initialNatInput]
        | succ j =>
            rw [Function.update_of_ne (show s.nr 17 + (j + 1 + 1) ≠ s.nr 17 + 1 by omega)]
            simpa [initialNatInput] using hOld
  · exact ⟨hInput.updateN.length_eq, fun i hi => by simp at hi⟩
  · exact ⟨hInput.updateR.length_eq, fun i hi => by simp at hi⟩
  · intro j hLo hHi
    simpa [u, Function.update_of_ne (show j ≠ 8 by omega), Function.update_of_ne (show j ≠ 9 by omega),
      Function.update_of_ne (show j + 4 ≠ 8 by omega), Function.update_of_ne (show j + 4 ≠ 9 by omega)]
      using hInput.reserved j hLo hHi
  · intro j hj
    exact Function.update_of_ne (show j ≠ s.nr 17 + 1 by omega) ..
  · intro j h8 h9
    simp only [u, Function.update_of_ne h8, Function.update_of_ne h9]

/-- The mounted coordinator uses the actual birth size in the child
header. Its physical input capacity and phase counters stay fixed. -/
theorem expanderCoordinator_localCapacity (D q K n m T : ℕ) (eps eta : ℝ)
    (G birth : Graph) (S : Strategy) (tape : BucketTape) (s : InteractionState)
    (hPC : s.machine.pc = (expanderCoordinatorAddresses D q K).initialization)
    (hLive : s.machine.halted = false) (hDone : s.done = false)
    (hBirth : s.machine.nr 61 = birth.length)
    (hInput : ChildInputArrays s.machine n m eta birth ([], [])) :
    let P := expanderCoordinatorProgram D q K
    let t := (onlineStep P n m 0 T eps G true S tape)^[3] s
    t.machine.pc = (expanderCoordinatorAddresses D q K).initialization + 3 ∧
      t.machine.halted = false ∧ ChildInputArrays t.machine n birth.length eta birth ([], []) ∧
      t = {s with machine := t.machine, work := s.work + 3} ∧
      t.machine.rm = s.machine.rm ∧ t.machine.rr = s.machine.rr ∧
      (∀ j ≥ s.machine.nr 56, t.machine.nm j = s.machine.nm j) ∧
      (∀ j, j ≠ 8 → j ≠ 9 → t.machine.nr j = s.machine.nr j) ∧
      t.machine.nm = Function.update s.machine.nm (s.machine.nr 17 + 1) birth.length := by
  let A := expanderCoordinatorAddresses D q K
  let P := expanderCoordinatorProgram D q K
  obtain ⟨front, rest, hFront, hCode⟩ := expanderCoordinator_startLayout D q K
  let suffix := expanderSeedPhaseCode.map OnlineInstruction.core ++ [expanderSelectChild A.exactChild A.sampledChild] ++ rest
  have hMount : P = embedCoreBlock front expanderLocalCapacity suffix := by
    change expanderCoordinatorProgram D q K = _
    rw [hCode]
    simp only [embedCoreBlock, List.append_assoc, suffix, A] <;> rfl
  let raw := {s with machine := {s.machine with pc := 0}}
  let u := (arithmeticStep expanderLocalCapacity)^[3] raw.machine
  let t : InteractionState := {raw with machine := shiftPC front.length u, work := raw.work + 3}
  have hRaw : ChildInputArrays raw.machine n m eta birth ([], []) :=
    ⟨hInput.initN, hInput.initR, hInput.updateN, hInput.updateR, hInput.reserved⟩
  obtain ⟨hExit, hActive, hArrays, hReal, hRReg, hNat, hFrame, hWrite⟩ :=
    expanderLocalCapacity_correct raw.machine n m eta birth rfl hLive hBirth hRaw
  have hShift : {raw with machine := shiftPC front.length raw.machine} = s := by
    simp only [raw, shiftPC, Nat.add_zero, hFront, ← hPC]
  have hRun := embedCoreBlock_liveRun front expanderLocalCapacity suffix
    n m 0 T eps G true S tape raw 3 hDone hActive
  dsimp only at hRun ⊢
  rw [← hMount, hShift] at hRun
  rw [hRun]
  have hAt : (shiftPC front.length u).pc = A.initialization + 3 := by
    change front.length + u.pc = _
    rw [show u.pc = 3 from hExit, hFront]
  exact ⟨hAt, hActive, ⟨hArrays.initN, hArrays.initR, hArrays.updateN, hArrays.updateR, hArrays.reserved⟩,
    rfl, hReal, hRReg, hNat, hFrame, hWrite⟩

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

def expanderStartupSeed (D q K : ℕ) : OnlineProgram :=
  let A := expanderCoordinatorAddresses D q K
  expanderLocalCapacity.map .core ++ expanderSeedPhaseCode.map .core ++
    [expanderSelectChild A.exactChild A.sampledChild]

@[irreducible] private def expanderStartupProgram (D q K : ℕ) : OnlineProgram :=
  expanderDenseBootstrap (expanderInitialDispatch 10 10) (expanderStartupSeed D q K)
    D q K (expanderCoordinatorAddresses D q K).initialization

theorem expanderCompiled_prefix (front child suffix : OnlineProgram) (callback : ℕ) :
    front <+: compiledSchedulerChild front callback child suffix := by
  unfold compiledSchedulerChild
  exact List.prefix_append _ _ |>.trans (List.prefix_append _ _) |>.trans (List.prefix_append _ _)

theorem expanderStartup_prefix (D q K : ℕ) :
    expanderStartupProgram D q K <+: expanderCoordinatorProgram D q K := by
  unfold expanderStartupProgram expanderStartupSeed
  have shape (pre seed : OnlineProgram) (start : ℕ) :
      expanderDenseBootstrap pre seed D q K start = expanderDenseBootstrap pre [] D q K start ++ seed := by
    simp only [expanderDenseBootstrap, List.append_assoc, List.append_nil]
  rw [shape]
  unfold expanderCoordinatorProgram expanderCoordinatorAddresses expanderCoordinatorAssembly
  dsimp only
  exact (expanderCompiled_prefix _ _ _ _).trans
    ((expanderCompiled_prefix _ _ _ _).trans (expanderCompiled_prefix _ _ _ _))

theorem expanderStartup_length (D q K : ℕ) :
    (expanderStartupProgram D q K).length = (expanderCoordinatorAddresses D q K).sampledChild := by
  unfold expanderStartupProgram expanderStartupSeed expanderCoordinatorAddresses expanderCoordinatorAssembly
  dsimp only
  simp only [expanderDenseBootstrap, embedCoreBlock, List.length_append, List.length_map,
    List.length_nil, schedulerBootCode_length, Nat.add_assoc, Nat.add_zero, Nat.zero_add,
    List.length_cons]

set_option maxHeartbeats 550000 in
set_option maxRecDepth 4096 in
theorem expanderStartup_dispatch (D q K n m T : ℕ) (eps : ℝ) (G : Graph)
    (S : Strategy) (tape : BucketTape) :
    let s := interaction (expanderStartupProgram D q K) n m 0 T eps G true S tape 10
    s.machine.pc = 10 ∧ s.machine.nr 25 = m ∧ s.machine.nr 61 = G.length ∧
      s.machine.nr 62 = n ∧ s.machine.rr 0 = eps ∧ s.done = false ∧ s.machine.halted = false := by
  let A := expanderCoordinatorAddresses D q K
  let pre := expanderInitialDispatch 10 10
  let suffix := expanderStartupSeed D q K
  obtain ⟨tail, bootLayout⟩ := bootstrap_starts_with pre suffix D q K A.initialization
  have tailLayout : expanderStartupProgram D q K = expanderInitialDispatch 10 10 ++ tail := by
    unfold expanderStartupProgram
    exact bootLayout
  have initialRun := expanderInitialDispatch_correct 10 10 n m T eps G S tape tail
  dsimp only at initialRun
  obtain ⟨initialPC, initialM, _, initialBirth, initialN, initialEps, _, _, _, _, _, initialDone,
    initialLive, _, _⟩ := initialRun
  dsimp only
  rw [tailLayout]
  exact ⟨by simpa only [ite_self] using initialPC, initialM, initialBirth, initialN, initialEps,
    initialDone, initialLive⟩

set_option maxHeartbeats 550000 in
set_option maxRecDepth 4096 in
theorem expanderStartup_boot (D q K n m T : ℕ) (eps : ℝ) (G : Graph)
    (S : Strategy) (tape : BucketTape) (hUnit : UnweightedInput G) (hCap : G.length ≤ m) :
    let P := expanderStartupProgram D q K
    let A := expanderCoordinatorAddresses D q K
    let bits := capacityBits (max 2 m)
    let ticks := 10 + (64 + 8 * bits + 26 * G.length +
      (16 + ((expanderAccuracyForBootCode D q).length + (5 * bits + 10))))
    let u := interaction P n m 0 T eps G true S tape ticks
    u.machine.pc = A.initialization ∧ u.machine.halted = false ∧ u.done = false ∧
      ChildInputArrays u.machine n m (phaseAccuracy D q (2 + ((max 2 m).log2 : ℝ)) eps) G ([], []) ∧
      u.machine.nr 61 = G.length ∧ u.machine.rr 62 = (10000 * (K * bits ^ 2) : ℕ) ∧
      u.machine.rr 63 = 0 ∧ u.machine.nr 57 = 3 * m + 1 ∧
      u.machine.nr 56 = 3 * m + 2 + childInputCells n m := by
  let A := expanderCoordinatorAddresses D q K
  let pre := expanderInitialDispatch 10 10
  let suffix := expanderStartupSeed D q K
  let P := expanderStartupProgram D q K
  let step := onlineStep P n m 0 T eps G true S tape
  let bits := capacityBits (max 2 m)
  let bootTicks := 64 + 8 * bits + 26 * G.length +
    (16 + ((expanderAccuracyForBootCode D q).length + (5 * bits + 10)))
  let initial := interaction P n m 0 T eps G true S tape 10
  obtain ⟨initialPC, initialM, initialBirth, initialN, initialEps, initialDone, initialLive⟩ :=
    expanderStartup_dispatch D q K n m T eps G S tape
  let raw : InteractionState := {initial with machine := {initial.machine with pc := 0}}
  have shifted : {raw with machine := shiftPC pre.length raw.machine} = initial := by
    have atTen : initial.machine.pc = 10 := initialPC
    simp only [raw, shiftPC, show pre.length = 10 from rfl, Nat.add_zero, ← atTen]
  have mounted := expanderDenseBootstrap_correct pre suffix D q K A.initialization n m T eps G S tape raw
    rfl initialLive initialDone initialN initialM initialEps hUnit hCap
  dsimp only at mounted
  let startupPrefix := expanderDenseBootstrap pre suffix D q K A.initialization
  let boot := (onlineStep startupPrefix n m 0 T eps G true S tape)^[bootTicks]
    {raw with machine := shiftPC pre.length raw.machine}
  obtain ⟨bState, bPC, bLive, bInput, _, _, _, _, bBase, _, bBirth, bN, bCoeff, bZero, bMeta, _, _, _, _, _, _⟩ :=
    mounted
  have bDone : boot.done = false := (congrArg InteractionState.done bState).trans initialDone
  have atBoot : interaction P n m 0 T eps G true S tape (10 + bootTicks) = boot := by
    have code : startupPrefix = P := by unfold startupPrefix P expanderStartupProgram; rfl
    change (step^[10 + bootTicks]) ({G := G} : InteractionState) =
      (onlineStep startupPrefix n m 0 T eps G true S tape)^[bootTicks] {raw with machine := shiftPC pre.length raw.machine}
    rw [code, shifted]
    rw [Nat.add_comm 10, Function.iterate_add_apply] <;> rfl
  let facts (s : InteractionState) := s.machine.pc = A.initialization ∧ s.machine.halted = false ∧ s.done = false ∧
    ChildInputArrays s.machine n m (phaseAccuracy D q (2 + ((max 2 m).log2 : ℝ)) eps) G ([], []) ∧
    s.machine.nr 61 = G.length ∧ s.machine.rr 62 = (10000 * (K * bits ^ 2) : ℕ) ∧
    s.machine.rr 63 = 0 ∧ s.machine.nr 57 = 3 * m + 1 ∧ s.machine.nr 56 = 3 * m + 2 + childInputCells n m
  have found : facts boot := ⟨bPC, bLive, bDone, bInput, bBirth.trans initialBirth, bCoeff, bZero, bMeta, bBase⟩
  exact (congrArg facts atBoot).mpr found

set_option maxHeartbeats 550000 in
set_option maxRecDepth 4096 in
theorem expanderStartup_active (D q K n m T : ℕ) (eps : ℝ) (G : Graph)
    (S : Strategy) (tape : BucketTape) (hUnit : UnweightedInput G) (hCap : G.length ≤ m) :
    let P := expanderStartupProgram D q K
    let bits := capacityBits (max 2 m)
    let ticks := 10 + (64 + 8 * bits + 26 * G.length +
      (16 + ((expanderAccuracyForBootCode D q).length + (5 * bits + 10)))) + 11
    let s := interaction P n m 0 T eps G true S tape ticks
    s.done = false ∧ s.machine.halted = false := by
  let A := expanderCoordinatorAddresses D q K
  let pre := expanderInitialDispatch 10 10
  let P := expanderStartupProgram D q K
  let step := onlineStep P n m 0 T eps G true S tape
  let eta := phaseAccuracy D q (2 + ((max 2 m).log2 : ℝ)) eps
  let coefficient : ℝ := (10000 * (K * capacityBits (max 2 m) ^ 2) : ℕ)
  let bits := capacityBits (max 2 m)
  let bootTicks := 64 + 8 * bits + 26 * G.length +
    (16 + ((expanderAccuracyForBootCode D q).length + (5 * bits + 10)))
  let boot := interaction P n m 0 T eps G true S tape (10 + bootTicks)
  obtain ⟨bPC, bLive, bDone, bInput, bBirth, bCoeff, bZero, bMeta, bBase⟩ :=
    expanderStartup_boot D q K n m T eps G S tape hUnit hCap
  let before := expanderDenseBootstrap pre [] D q K A.initialization
  let after := [expanderSelectChild A.exactChild A.sampledChild]
  let rest := expanderSeedPhaseCode.map OnlineInstruction.core ++ after
  have beforeLen : before.length = A.initialization := by
    unfold before A expanderCoordinatorAddresses expanderCoordinatorAssembly
    simp only [expanderDenseBootstrap, embedCoreBlock, List.length_append, List.length_map,
      List.length_nil, schedulerBootCode_length, Nat.add_zero, pre]
  have localLayout : P = embedCoreBlock before expanderLocalCapacity rest := by
    simp only [P, before, A, rest, after, pre, expanderStartupProgram, expanderStartupSeed,
      expanderDenseBootstrap, embedCoreBlock, List.append_nil, List.append_assoc] <;> rfl
  let localRaw := {boot with machine := {boot.machine with pc := 0}}
  have shiftLocal : {localRaw with machine := shiftPC before.length localRaw.machine} = boot := by
    change boot.machine.pc = A.initialization at bPC
    simp only [localRaw, shiftPC, Nat.add_zero, beforeLen, ← bPC]
  have localInput : ChildInputArrays localRaw.machine n m eta G ([], []) :=
    ⟨bInput.initN, bInput.initR, bInput.updateN, bInput.updateR, bInput.reserved⟩
  obtain ⟨localPC, localLive, _, _, localsR, _, localsN, _⟩ :=
    expanderLocalCapacity_correct localRaw.machine n m eta G rfl bLive
      bBirth localInput
  have runLocal := embedCoreBlock_liveRun before expanderLocalCapacity rest n m 0 T eps G true S tape
    localRaw 3 bDone localLive
  rw [← localLayout, shiftLocal] at runLocal
  let loaded := step^[3] boot
  let localState := (arithmeticStep expanderLocalCapacity)^[3] localRaw.machine
  let seedPre := before ++ expanderLocalCapacity.map OnlineInstruction.core
  have seedLayout : P = embedCoreBlock seedPre expanderSeedPhaseCode after := by
    rw [localLayout]
    simp only [seedPre, rest, embedCoreBlock, List.append_assoc] <;> rfl
  have loadedPC : loaded.machine.pc = seedPre.length := by
    change (onlineStep P n m 0 T eps G true S tape)^[3] boot = _ at runLocal
    change ((onlineStep P n m 0 T eps G true S tape)^[3] boot).machine.pc = _
    rw [runLocal]
    change before.length + localState.pc = seedPre.length
    rw [show localState.pc = 3 from localPC]
    simp only [seedPre, List.length_append, List.length_map, show expanderLocalCapacity.length = 3 from rfl]
  have loadedLive : loaded.machine.halted = false := by
    change ((onlineStep P n m 0 T eps G true S tape)^[3] boot).machine.halted = false
    rw [runLocal]
    exact localLive
  have loadedDone : loaded.done = false := by
    change ((onlineStep P n m 0 T eps G true S tape)^[3] boot).done = false
    rw [runLocal]
    exact bDone
  have loadedRR : loaded.machine.rr = boot.machine.rr := by
    change ((onlineStep P n m 0 T eps G true S tape)^[3] boot).machine.rr = _
    rw [runLocal]
    exact localsR
  have loadedMeta : loaded.machine.nr 57 < loaded.machine.nr 56 := by
    change ((onlineStep P n m 0 T eps G true S tape)^[3] boot).machine.nr 57 <
      ((onlineStep P n m 0 T eps G true S tape)^[3] boot).machine.nr 56
    rw [runLocal]
    change localState.nr 57 < localState.nr 56
    rw [localsN 57 (by decide) (by decide), localsN 56 (by decide) (by decide)]
    change boot.machine.nr 57 < boot.machine.nr 56
    rw [bMeta, bBase]
    omega
  have seeded := expanderSeedEntry_online seedPre [] A.exactChild A.sampledChild n m T eps coefficient
    G S tape loaded loadedPC loadedLive loadedDone ((congrFun loadedRR 62).trans bCoeff)
    ((congrFun loadedRR 63).trans bZero) loadedMeta
  dsimp only at seeded
  have seedCode : P = embedCoreBlock seedPre expanderSeedPhaseCode
      ([expanderSelectChild A.exactChild A.sampledChild] ++ []) := by
    simpa only [List.append_nil, after] using seedLayout
  rw [← seedCode] at seeded
  change (step^[10 + bootTicks + 11] ({G := G} : InteractionState)).done = false ∧
    (step^[10 + bootTicks + 11] ({G := G} : InteractionState)).machine.halted = false
  rw [show 10 + bootTicks + 11 = (8 + 3) + (10 + bootTicks) by omega, Function.iterate_add_apply,
    Function.iterate_add_apply step 8 3]
  exact ⟨(congrArg InteractionState.done seeded.2.2.1).trans loadedDone, seeded.2.1⟩

/-- Startup cannot visit any child instruction before the first entry.
The statement is independent of the tape and outer strategy. -/
theorem expanderCoordinator_beforeFirstEntry (D q K n m T : ℕ) (eps : ℝ) (G : Graph)
    (S : Strategy) (tape : BucketTape) (hUnit : UnweightedInput G) (hCap : G.length ≤ m) :
    let P := expanderCoordinatorProgram D q K
    let bits := capacityBits (max 2 m)
    let ticks := 10 + (64 + 8 * bits + 26 * G.length +
      (16 + ((expanderAccuracyForBootCode D q).length + (5 * bits + 10)))) + 11
    ∀ i < ticks, (interaction P n m 0 T eps G true S tape i).machine.pc <
      (expanderCoordinatorAddresses D q K).sampledChild := by
  let bits := capacityBits (max 2 m)
  let ticks := 10 + (64 + 8 * bits + 26 * G.length +
    (16 + ((expanderAccuracyForBootCode D q).length + (5 * bits + 10)))) + 11
  obtain ⟨tail, layout⟩ := expanderStartup_prefix D q K
  obtain ⟨hDone, hLive⟩ := expanderStartup_active D q K n m T eps G S tape hUnit hCap
  obtain ⟨eq, range⟩ := expanderInteraction_prefix (expanderStartupProgram D q K) tail n m T ticks
    eps G S tape hDone hLive
  dsimp only
  intro i hi
  rw [← layout, eq i hi.le, ← expanderStartup_length D q K]
  exact range i hi

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

/-- The scheduler prologue starts the store log at record zero. The
input loader preserves that cursor when it installs the birth arrays. -/
theorem expanderBoot_logZero (pre post : OnlineProgram) (K entry bits n m T : ℕ)
    (eps : ℝ) (G : Graph) (S : Strategy) (tape : BucketTape) (s : InteractionState)
    (hPC : s.machine.pc = pre.length) (hLive : s.machine.halted = false) (hDone : s.done = false)
    (hBits : s.machine.rr 2 = (bits : ℝ)) (hSlot : 0 < s.machine.nr 1) (hUnit : UnweightedInput G)
    (hRoom : s.machine.nr 58 + childInputCells n G.length ≤ s.machine.nr 56) :
    let P := pre ++ schedulerBootCode pre.length K entry ++ post
    let ticks := 64 + 8 * s.machine.nr 2 + 26 * G.length
    let t := (onlineStep P n m 0 T eps G true S tape)^[ticks] s
    t.machine.nr 40 = ledgerLogAddress (t.machine.nr 2) (t.machine.nr 56) 0 := by
  let P := pre ++ schedulerBootCode pre.length K entry ++ post
  let next := onlineStep P n m 0 T eps G false S tape
  let first := samplingStrengthCode K
  let front := embedCoreBlock pre first []
  let lead := embedCoreBlock front storeLogArenaCode []
  let suffix := [.core (.jump entry)] ++ post
  let copy := decomposerInputSetup lead.length
  have frontLen : front.length = pre.length + 4 := by simp [front, embedCoreBlock, first, samplingStrengthCode]
  have leadLen : lead.length = pre.length + 32 := by
    simp [lead, embedCoreBlock, frontLen, storeLogArenaCode_length, Nat.add_assoc]
  have layout : P = lead ++ copy ++ suffix := by
    unfold copy
    rw [leadLen]
    simp only [P, schedulerBootCode, lead, front, suffix, coreAt, embedCoreBlock, first,
      List.length_append, List.length_map, List.append_nil,
      show (samplingStrengthCode K).length = 4 from rfl, storeLogArenaCode_length,
      List.append_assoc, Nat.add_assoc, Nat.reduceAdd]
    rfl
  have layoutLog : P = embedCoreBlock front storeLogArenaCode (copy ++ suffix) := by
    rw [layout]
    simp only [lead, embedCoreBlock, List.append_nil, List.append_assoc]
  have layoutFirst : P = embedCoreBlock pre first (coreAt front.length storeLogArenaCode ++ copy ++ suffix) := by
    rw [layoutLog]
    simp only [front, coreAt, embedCoreBlock, List.append_nil, List.append_assoc]
  let raw := {s with machine := {s.machine with pc := 0}}
  let u := (arithmeticStep first)^[4] raw.machine
  obtain ⟨uPC, uLive, _, _, uNR, _, _⟩ := samplingStrengthCode_correct raw.machine K bits rfl hLive hBits
  have firstRun := embedCoreBlock_liveRun pre first (coreAt front.length storeLogArenaCode ++ copy ++ suffix)
    n m 0 T eps G false S tape raw 4 hDone uLive
  have firstAt : {raw with machine := shiftPC pre.length raw.machine} = s := by
    simp only [raw, shiftPC, Nat.add_zero, ← hPC]
  rw [← layoutFirst, firstAt] at firstRun
  let logStart : InteractionState := {raw with machine := {u with pc := 0}, work := s.work + 4}
  have secondAt : {logStart with machine := shiftPC front.length logStart.machine} =
      {raw with machine := shiftPC pre.length u, work := raw.work + 4} := by
    change u.pc = 4 at uPC
    simp [logStart, raw, shiftPC, frontLen, uPC]
  let logTicks := 2 * (4 * s.machine.nr 2 + 6) + 10
  let v := (arithmeticStep storeLogArenaCode)^[logTicks] logStart.machine
  have readBits : logStart.machine.nr 2 = s.machine.nr 2 := congrFun uNR 2
  have zeroLog := storeLogArena_correct logStart.machine rfl uLive
  dsimp only at zeroLog
  rw [readBits] at zeroLog
  obtain ⟨vPC, vLive, _, vBits, vFloor, addr, zero, _, _, _, _⟩ := zeroLog
  have hZero : v.nr 40 = ledgerLogAddress (v.nr 2) (v.nr 56) 0 := by rw [zero, addr, vBits, vFloor]
  let ready : InteractionState := {logStart with machine := shiftPC front.length v, work := logStart.work + logTicks}
  have logRun := embedCoreBlock_liveRun front storeLogArenaCode (copy ++ suffix)
    n m 0 T eps G false S tape logStart logTicks hDone vLive
  rw [← layoutLog, secondAt] at logRun
  have reached : next^[logTicks + 4] s = ready := by
    rw [Function.iterate_add_apply, firstRun]
    exact logRun
  have readyPC : ready.machine.pc = lead.length := by
    change front.length + v.pc = lead.length
    rw [show v.pc = 28 from vPC]
    simp [lead, embedCoreBlock, storeLogArenaCode_length]
  have prologue := schedulerBoot_prologue_ready pre post K entry bits n m T eps G S tape s hPC hLive hDone hBits hSlot
  dsimp only at prologue
  rw [show 4 + logTicks = logTicks + 4 by omega, reached] at prologue
  obtain ⟨_, _, _, _, _, _, _, _, _, keepReg, _⟩ := prologue
  have readyRoom : ready.machine.nr 58 + childInputCells n G.length ≤ ready.machine.nr 56 := by
    rw [keepReg 58 (by omega), keepReg 56 (by omega)]
    exact hRoom
  have copyRun := decomposerInputSetup_correct lead suffix n m T eps G S tape ready
    readyPC vLive hDone hUnit readyRoom
  dsimp only at copyRun
  rw [← show P = lead ++ decomposerInputSetup lead.length ++ suffix from layout] at copyRun
  let copyTicks := 37 + 26 * G.length
  let w := next^[copyTicks] ready
  obtain ⟨wState, wLive, wPC, _, _, wRegs, _, _, _⟩ := copyRun
  change w.machine.halted = false at wLive
  have wDone : w.done = false := (congrArg InteractionState.done wState).trans hDone
  have fetch : P[w.machine.pc]? = some (.core (.jump entry)) := by
    change w.machine.pc = lead.length + copy.length at wPC
    rw [wPC, layout, show lead.length + copy.length = (lead ++ copy).length from List.length_append.symm,
      List.getElem?_append_right le_rfl, Nat.sub_self] <;> rfl
  have jump : next w = {w with machine := {w.machine with pc := entry}, work := w.work + 1} := by
    simp [next, onlineStep, arithmeticStep, List.getElem?_map, fetch, wDone, wLive]
  have run : next^[64 + 8 * s.machine.nr 2 + 26 * G.length] s = next w := by
    rw [show 64 + 8 * s.machine.nr 2 + 26 * G.length = 1 + (copyTicks + (logTicks + 4)) by
        dsimp only [copyTicks, logTicks]; omega,
      Function.iterate_add_apply, Function.iterate_add_apply next copyTicks (logTicks + 4),
      Function.iterate_one, reached]
  have rawBoot := schedulerBoot_ready pre post K entry bits n m T eps G S tape s hPC hLive hDone hBits hSlot hUnit hRoom
  have noOut := congrArg InteractionState.outputs rawBoot.1
  dsimp only
  rw [expanderPrivateBlock_decremental P n m 0 T eps G S tape s _ noOut, run, jump]
  change w.machine.nr 40 = ledgerLogAddress (w.machine.nr 2) (w.machine.nr 56) 0
  rw [wRegs 40 (by decide), wRegs 2 (by decide), wRegs 56 (by decide)]
  exact hZero

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

theorem expanderDenseBoot_cursor (pre post : OnlineProgram) (D q K entry n m T : ℕ)
    (eps : ℝ) (G : Graph) (S : Strategy) (tape : BucketTape) (s : InteractionState)
    (hPC : s.machine.pc = 0) (hLive : s.machine.halted = false) (hDone : s.done = false)
    (hLabels : s.machine.nr 62 = n) (hCapacity : s.machine.nr 25 = m)
    (hUnit : UnweightedInput G) (hCap : G.length ≤ m) :
    let P := expanderDenseBootstrap pre post D q K entry
    let start := {s with machine := shiftPC pre.length s.machine}
    let bits := capacityBits (max 2 m)
    let prep := 16 + ((expanderAccuracyForBootCode D q).length + (5 * bits + 10))
    let load := 64 + 8 * bits + 26 * G.length
    let t := (onlineStep P n m 0 T eps G true S tape)^[load + prep] start
    t.machine.nr 40 = ledgerLogAddress (t.machine.nr 2) (t.machine.nr 56) 0 := by
  let code := expanderDensePrologueCode D q
  let leading := embedCoreBlock pre code []
  let suffix := schedulerBootCode leading.length K entry ++ post
  let P := expanderDenseBootstrap pre post D q K entry
  let bits := capacityBits (max 2 m)
  let prep := 16 + ((expanderAccuracyForBootCode D q).length + (5 * bits + 10))
  let init := (arithmeticStep code)^[prep] s.machine
  let u : InteractionState := {s with machine := shiftPC pre.length init, work := s.work + prep}
  obtain ⟨initPC, initLive, slot, bitCount, bitReal, _, room, _, _, _, _, _, _, _⟩ :=
    expanderDensePrologue_correct D q n m s.machine hPC hLive hLabels hCapacity
  have hStart := embedCoreBlock_liveRun pre code suffix n m 0 T eps G true S tape s prep hDone initLive
  have mount : P = embedCoreBlock pre code suffix := by
    simp only [P, expanderDenseBootstrap, leading, code, embedCoreBlock, suffix, List.append_nil, List.append_assoc]
  change (onlineStep (embedCoreBlock pre code suffix) n m 0 T eps G true S tape)^[prep]
    {s with machine := shiftPC pre.length s.machine} = u at hStart
  rw [← mount] at hStart
  have uPC : u.machine.pc = leading.length := by
    change pre.length + init.pc = leading.length
    rw [show init.pc = code.length from initPC]
    simp [leading, embedCoreBlock]
  have uRoom : u.machine.nr 58 + childInputCells n G.length ≤ u.machine.nr 56 := by
    change init.nr 58 + childInputCells n G.length ≤ init.nr 56
    change init.nr 56 = init.nr 58 + childInputCells n m at room
    rw [room]
    unfold childInputCells
    omega
  have cursor := expanderBoot_logZero leading post K entry bits n m T eps G S tape u
    uPC initLive hDone bitReal (by change 0 < init.nr 1; rw [slot]; decide) hUnit uRoom
  dsimp only at cursor ⊢
  change u.machine.nr 2 = bits at bitCount
  rw [bitCount] at cursor
  rw [Function.iterate_add_apply, hStart]
  exact cursor

theorem expanderCoordinator_bootCursor (D q K n m T : ℕ)
    (eps : ℝ) (G : Graph) (S : Strategy) (tape : BucketTape)
    (hUnit : UnweightedInput G) (hCap : G.length ≤ m) :
    let P := expanderCoordinatorProgram D q K
    let bits := capacityBits (max 2 m)
    let ticks := 10 + (64 + 8 * bits + 26 * G.length +
      (16 + ((expanderAccuracyForBootCode D q).length + (5 * bits + 10))))
    let t := interaction P n m 0 T eps G true S tape ticks
    t.machine.nr 40 = ledgerLogAddress (t.machine.nr 2) (t.machine.nr 56) 0 := by
  let P := expanderCoordinatorProgram D q K
  let A := expanderCoordinatorAddresses D q K
  let pre := expanderInitialDispatch 10 10
  let step := onlineStep P n m 0 T eps G true S tape
  let initial := interaction P n m 0 T eps G true S tape 10
  obtain ⟨pc, cap, _, _, labels, _, _, _, _, _, _, running, active, _, _⟩ :=
    expanderCoordinator_initial D q K n m T eps G S tape
  obtain ⟨post, layout⟩ := expanderCoordinator_bootLayout D q K
  let raw : InteractionState := {initial with machine := {initial.machine with pc := 0}}
  have hStart : {raw with machine := shiftPC pre.length raw.machine} = initial := by
    change initial.machine.pc = 10 at pc
    simp only [raw, shiftPC, show pre.length = 10 from rfl, Nat.add_zero, ← pc]
  have cursor := expanderDenseBoot_cursor pre post D q K A.initialization n m T eps G S tape raw
    rfl active running labels cap hUnit hCap
  dsimp only at cursor ⊢
  rw [← show P = expanderDenseBootstrap pre post D q K A.initialization from layout, hStart] at cursor
  dsimp only [interaction]
  rw [Nat.add_comm 10, Function.iterate_add_apply]
  exact cursor

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

/-- The linked program reaches its first phase setup through the shared
input loader. This prefix has no output, consumes no tape, and keeps
the counters needed by the phase dispatcher. -/
theorem expanderCoordinator_boot (D q K n m T : ℕ) (eps : ℝ)
    (G : Graph) (S : Strategy) (tape : BucketTape)
    (hUnit : UnweightedInput G) (hCap : G.length ≤ m) :
    let P := expanderCoordinatorProgram D q K
    let entry := (expanderCoordinatorAddresses D q K).initialization
    let bits := capacityBits (max 2 m)
    let eta := phaseAccuracy D q (2 + ((max 2 m).log2 : ℝ)) eps
    let ticks := 10 + (64 + 8 * bits + 26 * G.length +
      (16 + ((expanderAccuracyForBootCode D q).length + (5 * bits + 10))))
    let u := interaction P n m 0 T eps G true S tape ticks
    u.machine.pc = entry ∧ u.machine.halted = false ∧
      ChildInputArrays u.machine n m eta G ([], []) ∧ ChildLogConfigured u.machine ∧
      u.machine.nr 40 = u.machine.nr 38 ∧ u.machine.nr 1 = 1 ∧ u.machine.nr 2 = bits ∧
      u.machine.nr 56 = 3 * m + 2 + childInputCells n m ∧
      u.machine.nr 60 = G.length ∧ u.machine.nr 61 = G.length ∧ u.machine.nr 62 = n ∧
      u.machine.rr 62 = (10000 * (K * bits ^ 2) : ℕ) ∧ u.machine.rr 63 = 0 ∧
      u.G = G ∧ u.work = ticks ∧ u.outputs = [] ∧ u.done = false ∧
      u.history = ([], [], []) ∧ u.machine.nr 57 = 3 * m + 1 ∧
      (∀ j ≥ 64, u.machine.nr j = 0 ∧ u.machine.rr j = 0) ∧
      (∀ i, i ≤ 3 * m ∨ u.machine.nr 56 ≤ i → u.machine.nm i = 0 ∧ u.machine.rm i = 0) ∧
      u.machine.nr 17 = 3 * m + 2 ∧ u.machine.nr 18 = 3 * m + 2 ∧
      u.machine.nr 19 = 3 * m + 2 + (3 + 3 * G.length) ∧ u.machine.nr 20 = u.machine.nr 19 := by
  dsimp only
  let P := expanderCoordinatorProgram D q K
  let step := onlineStep P n m 0 T eps G true S tape
  let entry := (expanderCoordinatorAddresses D q K).initialization
  let bits := capacityBits (max 2 m)
  let load := 64 + 8 * bits + 26 * G.length
  let prep := 16 + ((expanderAccuracyForBootCode D q).length + (5 * bits + 10))
  let before := expanderInitialDispatch 10 10
  let start := interaction P n m 0 T eps G true S tape 10
  let raw : InteractionState := {start with machine := {start.machine with pc := 0}}
  have hStart := expanderCoordinator_initial D q K n m T eps G S tape
  change start.machine.pc = 10 ∧ _ at hStart
  obtain ⟨hPC, hM, hLiveCount, hBirth, hN, hEps, hNat, hReal, hGraph, hWork, hOut, hDone, hLive, hHist, hHigh⟩ :=
    hStart
  obtain ⟨suffix, hLayout⟩ := expanderCoordinator_bootLayout D q K
  have hProgram : P = expanderDenseBootstrap before suffix D q K entry := hLayout
  have hShift : {raw with machine := shiftPC before.length raw.machine} = start := by
    simp [raw, shiftPC, before, expanderInitialDispatch, ← hPC]
  have boot := expanderDenseBootstrap_correct before suffix D q K entry n m T eps G S tape raw
    rfl hLive hDone hN hM hEps hUnit hCap
  dsimp only at boot
  rw [← hProgram, hShift] at boot
  let u := (step^[load + prep]) start
  obtain ⟨hState, uPC, uLive, uArrays, uLog, uCursor, uSlot, uBits, uArena,
    uLiveCount, uBirth, uLabels, uCoeff, uZero, uMeta, uHigh, uMemory, p17, p18, p19, p20⟩ := boot
  have hTime : interaction P n m 0 T eps G true S tape (10 + (load + prep)) = u := by
    dsimp only [interaction, u, start, step]
    rw [Nat.add_comm 10, Function.iterate_add_apply]
  rw [hTime]
  have uGraph : u.G = G := (congrArg InteractionState.G hState).trans hGraph
  have uWork : u.work = 10 + (load + prep) := by
    have count := congrArg InteractionState.work hState
    change u.work = start.work + (load + prep) at count
    exact count.trans (congrArg (· + (load + prep)) hWork)
  have uOutputs : u.outputs = [] := (congrArg InteractionState.outputs hState).trans hOut
  have uDone : u.done = false := (congrArg InteractionState.done hState).trans hDone
  have uHist : u.history = ([], [], []) := (congrArg InteractionState.history hState).trans hHist
  refine ⟨uPC, uLive, uArrays, uLog, uCursor, uSlot, uBits, uArena,
    uLiveCount.trans hLiveCount, uBirth.trans hBirth, uLabels, uCoeff, uZero,
    uGraph, uWork, uOutputs, uDone, uHist, uMeta, ?_, ?_, p17, p18, p19, p20⟩
  · intro j hj
    exact ⟨(uHigh j hj).1.trans (hHigh j hj).1, (uHigh j hj).2.trans (hHigh j hj).2⟩
  · intro i hi
    exact ⟨(uMemory i hi).1.trans (congrFun hNat i), (uMemory i hi).2.trans (congrFun hReal i)⟩

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

set_option maxHeartbeats 1600000

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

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

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

theorem expanderSeed_inputArrays {s t : ArithmeticState} {n m : ℕ} {eta : ℝ} {G : Graph}
    (coefficient : ℝ) (hInput : ChildInputArrays s n m eta G ([], []))
    (hNat : t.nm = s.nm) (hReal : t.rm = Function.update s.rm (s.nr 57) coefficient)
    (hMetadata : s.nr 57 < s.nr 18)
    (hRegs : ∀ j, 17 ≤ j ∧ j ≤ 24 ∨ j = 56 → t.nr j = s.nr j) :
    ChildInputArrays t n m eta G ([], []) := by
  have keep (j : ℕ) (hj : 17 ≤ j ∧ j ≤ 24) := hRegs j (Or.inl hj)
  obtain ⟨a, b, c, d, reserved⟩ := hInput
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa only [hNat, keep 17 (by decide), keep 21 (by decide)] using a
  · rw [keep 18 (by decide), keep 22 (by decide)]
    refine ⟨b.length_eq, ?_⟩
    intro i hi
    rw [hReal, Function.update_of_ne (by omega : s.nr 18 + i ≠ s.nr 57)]
    exact b.cells i hi
  · simpa only [hNat, keep 19 (by decide), keep 23 (by decide)] using c
  · refine ⟨by simpa only [keep 24 (by decide)] using d.length_eq, ?_⟩
    intro i hi
    simp at hi
  · intro j lo hi
    rw [keep j (by omega), keep (j + 4) (by omega), hRegs 56 (Or.inr rfl)]
    exact reserved j lo hi

set_option maxHeartbeats 700000 in
/-- Compose the linked input load, local capacity write and coefficient
seed. The resulting virtual machine is ready for the checked child run. -/
theorem expanderCoordinator_firstReady (D q K n m T : ℕ) (eps : ℝ)
    (G : Graph) (S : Strategy) (tape : BucketTape)
    (hUnit : UnweightedInput G) (hCap : G.length ≤ m) :
    let P := expanderCoordinatorProgram D q K
    let A := expanderCoordinatorAddresses D q K
    let bits := capacityBits (max 2 m)
    let eta := phaseAccuracy D q (2 + ((max 2 m).log2 : ℝ)) eps
    let coefficient : ℝ := (10000 * (K * bits ^ 2) : ℕ)
    let ticks := 10 + (64 + 8 * bits + 26 * G.length +
      (16 + ((expanderAccuracyForBootCode D q).length + (5 * bits + 10)))) + 11
    let t := interaction P n m 0 T eps G true S tape ticks
    t.machine.pc = (if G.length ≤ n then A.exactChild else A.sampledChild) ∧
      t.machine.halted = false ∧ t.done = false ∧ t.G = G ∧ t.outputs = [] ∧ t.work = ticks ∧
      t.history = ([], [], []) ∧
      ChildInputArrays t.machine n G.length eta G ([], []) ∧
      ChildLogConfigured t.machine ∧ t.machine.nr 35 = t.machine.nr 40 ∧ t.machine.nr 63 = 0 ∧
      t.machine.nr 1 = 1 ∧ t.machine.nr 2 = bits ∧
      t.machine.nr 60 = G.length ∧ t.machine.nr 61 = G.length ∧ t.machine.nr 62 = n ∧
      t.machine.nr 17 + t.machine.nr 21 ≤ t.machine.nr 19 ∧
      t.machine.nr 19 + 2 ≤ t.machine.nr 56 ∧
      activeChildState t.machine 0 =
        {({} : ArithmeticState) with rr := Function.update (fun _ => 0) 2000 coefficient} ∧
      t.machine.nr 56 = 3 * m + 2 + childInputCells n m ∧
      (∀ i ≤ 3 * m, t.machine.nm i = 0 ∧ t.machine.rm i = 0) ∧
      t.machine.nr 40 = ledgerLogAddress (t.machine.nr 2) (t.machine.nr 56) 0 ∧
      (∀ j, 17 ≤ j → j ≤ 20 → 3 * m < t.machine.nr j) ∧
      t.machine.nr 57 = 3*m+1 ∧ t.machine.rm (t.machine.nr 57) = coefficient ∧
      (∀ i ≥ t.machine.nr 56, t.machine.nm i = 0 ∧ t.machine.rm i = 0) := by
  let P := expanderCoordinatorProgram D q K
  let A := expanderCoordinatorAddresses D q K
  let step := onlineStep P n m 0 T eps G true S tape
  let bits := capacityBits (max 2 m)
  let eta := phaseAccuracy D q (2 + ((max 2 m).log2 : ℝ)) eps
  let coefficient : ℝ := (10000 * (K * bits ^ 2) : ℕ)
  let bootTicks := 10 + (64 + 8 * bits + 26 * G.length +
    (16 + ((expanderAccuracyForBootCode D q).length + (5 * bits + 10))))
  let boot := interaction P n m 0 T eps G true S tape bootTicks
  obtain ⟨bPC, bLive, bInputs, bLog, _, bSlot, bBits, bBase, bCount, bBirth, bLabels,
    bCoefficient, bZero, bGraph, bWork, bOut, bDone, bHist, bMeta, bRegs, bMem,
    b17, b18, b19, b20⟩ := expanderCoordinator_boot D q K n m T eps G S tape hUnit hCap
  let loaded := step^[3] boot
  obtain ⟨lPC, lLive, lInput, lState, lReal, lRReg, lNat, lReg, lWrite⟩ :=
    expanderCoordinator_localCapacity D q K n m T eps eta G G S tape boot bPC bLive bDone bBirth bInputs
  have lDone : loaded.done = false := (congrArg InteractionState.done lState).trans bDone
  have lMeta : loaded.machine.nr 57 < loaded.machine.nr 56 := by
    rw [show loaded.machine.nr 57 = 3 * m + 1 from (lReg 57 (by decide) (by decide)).trans bMeta,
      show loaded.machine.nr 56 = 3 * m + 2 + childInputCells n m from
        (lReg 56 (by decide) (by decide)).trans bBase]
    omega
  let t := step^[8] loaded
  obtain ⟨tPC, tLive, tState, tLogHead, tFlag, _, _, tNat, tReal, tReg, tView⟩ :=
    expanderCoordinator_firstPhaseEntry D q K n m T eps coefficient G S tape loaded
      lPC lLive lDone ((congrFun lRReg 62).trans bCoefficient) ((congrFun lRReg 63).trans bZero) lMeta
  have same (j : ℕ) (hJ : j ∉ ([8, 9, 35, 63] : List ℕ)) :
      t.machine.nr j = boot.machine.nr j := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hJ
    exact (tReg j hJ.1 hJ.2.2.1 hJ.2.2.2).trans (lReg j hJ.1 hJ.2.1)
  have lA : loaded.machine.nr 57 = 3 * m + 1 := (lReg 57 (by decide) (by decide)).trans bMeta
  have lR : loaded.machine.nr 18 = 3 * m + 2 := (lReg 18 (by decide) (by decide)).trans b18
  change ChildInputArrays loaded.machine n G.length eta G ([], []) at lInput
  change t.machine.nm = loaded.machine.nm at tNat
  change t.machine.rm = Function.update loaded.machine.rm (loaded.machine.nr 57) coefficient at tReal
  have data : ChildInputArrays t.machine n G.length eta G ([], []) := by
    apply expanderSeed_inputArrays coefficient lInput tNat tReal (by rw [lA, lR]; omega)
    intro j hJ
    exact tReg j (by omega) (by omega) (by omega)
  have lStateZero : activeChildState loaded.machine 0 = ({} : ArithmeticState) := by
    apply activeChildState_initial loaded.machine lLive
    · intro j hj
      exact ⟨(lReg j (by omega) (by omega)).trans (bRegs j hj).1, (congrFun lRReg j).trans (bRegs j hj).2⟩
    · intro i hi
      have base : loaded.machine.nr 56 = boot.machine.nr 56 := lReg 56 (by decide) (by decide)
      have old : boot.machine.nr 56 ≤ i := base ▸ hi
      exact ⟨(lNat i old).trans (bMem i (Or.inr old)).1, (congrFun lReal i).trans (bMem i (Or.inr old)).2⟩
  have tInitial : activeChildState t.machine 0 =
      {({} : ArithmeticState) with rr := Function.update (fun _ => 0) 2000 coefficient} := by
    rw [tView, lStateZero]
    have unset : Function.update (fun _ : ℕ => (0 : ℝ)) 2001 0 = fun _ => 0 := by
      funext i
      simp [Function.update_apply]
    simp only [unset]
  have hTLog : ChildLogConfigured t.machine := by
    refine ⟨?_, ?_, ?_⟩
    · simpa only [same 1 (by decide)] using bLog.active
    · simpa only [same 41 (by decide), same 2 (by decide)] using bLog.stride
    · simpa only [same 40 (by decide), same 2 (by decide), same 56 (by decide)] using bLog.cursor
  have atEntry : t.machine.pc = (if G.length ≤ n then A.exactChild else A.sampledChild) := by
    rw [tPC, show loaded.machine.nr 61 = G.length from (lReg 61 (by decide) (by decide)).trans bBirth,
      show loaded.machine.nr 62 = n from (lReg 62 (by decide) (by decide)).trans bLabels]
  have time : interaction P n m 0 T eps G true S tape (bootTicks + 11) = t := by
    change step^[bootTicks + 11] ({G := G} : InteractionState) = t
    rw [Nat.add_comm bootTicks, Function.iterate_add_apply]
    change step^[11] boot = t
    exact Function.iterate_add_apply step 8 3 boot
  have ticks : t.work = bootTicks + 11 := by
    have h1 := congrArg InteractionState.work lState
    have h2 := congrArg InteractionState.work tState
    change loaded.work = boot.work + 3 at h1
    change t.work = loaded.work + 8 at h2
    change boot.work = bootTicks at bWork
    omega
  have sep : t.machine.nr 17 + t.machine.nr 21 ≤ t.machine.nr 19 := by
    have lengths := data.initN.length_eq
    simp [initialNatInput] at lengths
    have alpha := (same 17 (by decide)).trans b17
    have beta := (same 19 (by decide)).trans b19
    omega
  have room : t.machine.nr 19 + 2 ≤ t.machine.nr 56 := by
    rw [(same 19 (by decide)).trans b19, (same 56 (by decide)).trans bBase]
    unfold childInputCells
    omega
  have bootCursor := expanderCoordinator_bootCursor D q K n m T eps G S tape hUnit hCap
  have tCursor : t.machine.nr 40 = ledgerLogAddress (t.machine.nr 2) (t.machine.nr 56) 0 := by
    rw [same 40 (by decide), same 2 (by decide), same 56 (by decide)]
    exact bootCursor
  dsimp only
  rw [time]
  refine ⟨atEntry, tLive, (congrArg InteractionState.done tState).trans lDone,
    (congrArg InteractionState.G tState).trans ((congrArg InteractionState.G lState).trans bGraph),
    (congrArg InteractionState.outputs tState).trans ((congrArg InteractionState.outputs lState).trans bOut),
    ticks, (congrArg InteractionState.history tState).trans ((congrArg InteractionState.history lState).trans bHist),
    data, hTLog, tLogHead.trans (tReg 40 (by decide) (by decide) (by decide)).symm, tFlag,
    (same 1 (by decide)).trans bSlot, (same 2 (by decide)).trans bBits, (same 60 (by decide)).trans bCount,
    (same 61 (by decide)).trans bBirth, (same 62 (by decide)).trans bLabels, sep, room, tInitial,
    (same 56 (by decide)).trans bBase, ?_, tCursor, ?_, (same 57 (by decide)).trans bMeta, ?_, ?_⟩
  · intro i hi
    obtain ⟨initialNat, initialReal⟩ := bMem i (Or.inl hi)
    have hWrite : loaded.machine.nm = Function.update boot.machine.nm (boot.machine.nr 17 + 1) G.length := lWrite
    have apartNat : i ≠ boot.machine.nr 17 + 1 := by rw [b17]; omega
    have apartReal : i ≠ loaded.machine.nr 57 := by rw [lA]; omega
    refine ⟨?_, ?_⟩
    · rw [tNat, hWrite, Function.update_of_ne apartNat]
      exact initialNat
    · rw [tReal, Function.update_of_ne apartReal, show loaded.machine.rm = boot.machine.rm from lReal]
      exact initialReal
  · intro j lo hi
    rw [same j (by simp; omega)]
    interval_cases j
    · rw [show boot.machine.nr 17 = 3*m+2 from b17]; omega
    · rw [show boot.machine.nr 18 = 3*m+2 from b18]; omega
    · rw [show boot.machine.nr 19 = 3*m+2+(3+3*G.length) from b19]; omega
    · rw [show boot.machine.nr 20 = boot.machine.nr 19 from b20,
        show boot.machine.nr 19 = 3*m+2+(3+3*G.length) from b19]; omega
  · rw [same 57 (by decide), tReal,
      show loaded.machine.nr 57 = boot.machine.nr 57 from lReg 57 (by decide) (by decide),
      Function.update_self]
  · intro i hi
    have high : boot.machine.nr 56 ≤ i := by rwa [← same 56 (by decide)]
    obtain ⟨nat, real⟩ := bMem i (Or.inr high)
    have apartN : i ≠ boot.machine.nr 17 + 1 := by
      have below : t.machine.nr 19 + 2 ≤ t.machine.nr 56 := room
      have order := below.trans hi
      rw [same 19 (by decide), show boot.machine.nr 19 = 3*m+2+(3+3*G.length) from b19] at order
      rw [show boot.machine.nr 17 = 3*m+2 from b17]
      omega
    have apartR : i ≠ loaded.machine.nr 57 := by rw [lA, bBase] at *; omega
    refine ⟨?_, ?_⟩
    · rw [tNat, lWrite, Function.update_of_ne apartN]
      exact nat
    · rw [tReal, Function.update_of_ne apartR, lReal]
      exact real

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

theorem expanderBirthState_noDraw {slots : ℕ} (P : OnlineProgram) (n m T ticks : ℕ)
    (eps : ℝ) (G : Graph) (S : Strategy) (tapes : Fin (slots + 1) → BucketTape)
    (empty : (interaction P n m 0 T eps G true S (fun _ => 0) ticks).history.2.2 = []) :
    ∀ i ≤ ticks, expanderBirthState P n m T eps G S tapes i =
      (interaction P n m 0 T eps G true S (fun _ => 0) i, fun _ => 0) := by
  let init : InteractionState := {G := G}
  let step := onlineStep P n m 0 T eps G true S (fun _ => 0)
  let observe := routedReadStep (schedulerDrawStates P) (schedulerActiveSlot slots)
    (fun u x => onlineStep P n m 0 T eps G true S (fun _ => x) u) tapes
  have count : (step^[ticks] init).history.2.2.length = init.history.2.2.length := by
    change (interaction P n m 0 T eps G true S (fun _ => 0) ticks).history.2.2.length = 0
    rw [empty, List.length_nil]
  have quiet := noDraw_of_equal_count P n m 0 T eps G true S (fun _ => 0) init ticks count
  intro i hi
  change observe^[i] (init, fun _ => 0) = (step^[i] init, fun _ => 0)
  induction i with
  | zero => rfl
  | succ i ih =>
      rw [Function.iterate_succ_apply', ih (by omega), Function.iterate_succ_apply' step]
      simp only [observe, routedReadStep, quiet i (by omega), if_false, step]

/-- The first phase's input observed by the probability proof is the
actual graph loaded by the program before it makes any random draw. -/
theorem expanderCoordinator_firstBirth {D q K n m T : ℕ}
    (eps : ℝ) (G : Graph) (S : Strategy) (tapes : Fin (max 2 m + 1) → BucketTape)
    (slot : Fin (max 2 m + 1)) (hSlot : slot.val = 1)
    (hUnit : UnweightedInput G) (hCap : G.length ≤ m) (hDense : n < G.length) :
    expanderBirthData (expanderCoordinatorProgram D q K) n m T
      (expanderCoordinatorAddresses D q K).sampledChild eps G S slot tapes =
      (true, initialNatInput n G.length G) := by
  let P := expanderCoordinatorProgram D q K
  let A := expanderCoordinatorAddresses D q K
  let bits := capacityBits (max 2 m)
  let ticks := 10 + (64 + 8 * bits + 26 * G.length +
    (16 + ((expanderAccuracyForBootCode D q).length + (5 * bits + 10)))) + 11
  let s := interaction P n m 0 T eps G true S (fun _ => 0) ticks
  obtain ⟨pc, live, done, _, _, _, history, inputs, _, _, _, slotReg, _, _, _, _, _, _, _, _, _, _⟩ :=
    expanderCoordinator_firstReady D q K n m T eps G S (fun _ => 0) hUnit hCap
  have empty : s.history.2.2 = [] := congrArg (fun h : History => h.2.2) history
  have unconsumed := expanderBirthState_noDraw P n m T ticks eps G S tapes empty
  have first := expanderCoordinator_beforeFirstEntry D q K n m T eps G S (fun _ => 0) hUnit hCap
  have hFirstPC : s.machine.pc = A.sampledChild := by
    simpa only [if_neg (Nat.not_le_of_gt hDense)] using pc
  have selected : schedulerActiveSlot (max 2 m) s = slot := by
    apply Fin.ext
    change s.machine.nr 1 = 1 at slotReg
    unfold schedulerActiveSlot
    rw [dif_pos (by rw [slotReg]; omega)]
    exact slotReg.trans hSlot.symm
  apply expanderBirthData_first_arrays P n m T A.sampledChild eps
    (phaseAccuracy D q (2 + ((max 2 m).log2 : ℝ)) eps) G G S slot tapes ticks
  · rw [unconsumed ticks le_rfl]
    exact ⟨hFirstPC, done, live, selected, rfl⟩
  · intro i hi h
    rw [unconsumed i hi.le] at h
    exact (Nat.ne_of_lt (first i hi)) h.1
  · rw [unconsumed ticks le_rfl]
    exact inputs

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

theorem expanderDeliveryTrace_projects {slots : ℕ} (callback : ℕ)
    (P : OnlineProgram) (n m T : ℕ) (eps : ℝ) (G : Graph) (S : Strategy)
    (tapes : Fin (slots + 1) → BucketTape) (tick : ℕ) :
    let trace := expanderDeliveryTrace callback P n m T eps G S tapes tick
    (trace.1.1, trace.2) = expanderBirthState P n m T eps G S tapes tick := by
  classical
  let draw := schedulerDrawStates P
  let advance u x := onlineStep P n m 0 T eps G true S (fun _ => x) u
  let jump := routedReadStep draw (schedulerActiveSlot slots) advance tapes
  let monitor := routedReadStep (Prod.fst ⁻¹' draw)
    (fun p : SchedulerMonitor slots => schedulerActiveSlot slots p.1)
    (monitorScheduler slots callback callback advance) tapes
  let project (p : SchedulerMonitor slots × (Fin (slots + 1) → ℕ)) := (p.1.1, p.2)
  have step (p : SchedulerMonitor slots × (Fin (slots + 1) → ℕ)) :
      project (monitor p) = jump (project p) := by
    by_cases hDraw : p.1.1 ∈ draw
    · simp [project, monitor, jump, routedReadStep, routedTapeStep, monitorScheduler, hDraw]
    · simp [project, monitor, jump, routedReadStep, monitorScheduler, hDraw]
  let init : SchedulerMonitor slots × (Fin (slots + 1) → ℕ) :=
    (({G := G}, fun _ => 0), fun _ => 0)
  change project (monitor^[tick] init) = jump^[tick] (project init)
  induction tick with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', step, ih]

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

/-- The induced strategy's callback ordinal counts actual pauses of its
own slot. A coordinator segment can prove the ordinal by listing its
visits to that address. -/
theorem expanderDeliveryTrace_count {slots : ℕ} (callback : ℕ) (P : OnlineProgram) (n m T : ℕ)
    (eps : ℝ) (G : Graph) (S : Strategy) (tapes : Fin (slots + 1) → BucketTape)
    (slot : Fin (slots + 1)) (start length : ℕ) :
    let draw := schedulerDrawStates P
    let advance u x := onlineStep P n m 0 T eps G true S (fun _ => x) u
    let routed := optionalSchedulerDraw draw advance (fun u => popActivationTape (schedulerActiveSlot slots u))
    let state i := ((routed^[i]) (({G := G} : InteractionState), tapes)).1
    let hit i := (state i).machine.pc = callback ∧ schedulerActiveSlot slots (state i) = slot
    (expanderDeliveryTrace callback P n m T eps G S tapes (start + length)).1.2 slot =
      (expanderDeliveryTrace callback P n m T eps G S tapes start).1.2 slot +
        ((List.range length).filter fun i => decide (hit (start + i))).length := by
  classical
  let trace := expanderDeliveryTrace callback P n m T eps G S tapes
  let draw := schedulerDrawStates P
  let advance u x := onlineStep P n m 0 T eps G true S (fun _ => x) u
  let routed := optionalSchedulerDraw draw advance (fun u => popActivationTape (schedulerActiveSlot slots u))
  let state i := ((routed^[i]) (({G := G} : InteractionState), tapes)).1
  let hit i := (state i).machine.pc = callback ∧ schedulerActiveSlot slots (state i) = slot
  have same (i : ℕ) : (trace i).1.1 = state i := by
    have p := congrArg Prod.fst (expanderDeliveryTrace_projects callback P n m T eps G S tapes i)
    exact p.trans (expanderBirthState_eq_routed P n m T eps G S tapes i)
  have nextCount (i : ℕ) : (trace (i + 1)).1.2 slot =
      (trace i).1.2 slot + if hit i then 1 else 0 := by
    let p := trace i
    have next : trace (i + 1) =
        routedReadStep (Prod.fst ⁻¹' draw) (fun p : SchedulerMonitor slots => schedulerActiveSlot slots p.1)
          (monitorScheduler slots callback callback advance) tapes p := by
      simp only [trace, expanderDeliveryTrace, Function.iterate_succ_apply', p, draw, advance]
    have pEq : p.1.1 = state i := same i
    have increments :
        (trace (i + 1)).1.2 slot =
          (if p.1.1.machine.pc = callback then
            Function.update p.1.2 (schedulerActiveSlot slots p.1.1)
              (p.1.2 (schedulerActiveSlot slots p.1.1) + 1) else p.1.2) slot := by
      rw [next]
      by_cases hDraw : p.1.1 ∈ draw <;>
        simp [routedReadStep, routedTapeStep, monitorScheduler, schedulerPauseEvent, draw, hDraw]
    rw [increments]
    change _ = p.1.2 slot + if hit i then 1 else 0
    unfold hit
    rw [← pEq]
    by_cases hPC : p.1.1.machine.pc = callback
    · by_cases hSlot : schedulerActiveSlot slots p.1.1 = slot
      · simp [hPC, hSlot]
      · have reverse : slot ≠ schedulerActiveSlot slots p.1.1 := Ne.symm hSlot
        simp [hPC, hSlot, reverse, Function.update_apply]
    · simp [hPC]
  change (trace (start + length)).1.2 slot =
    (trace start).1.2 slot + ((List.range length).filter fun i => decide (hit (start + i))).length
  induction length with
  | zero => simp
  | succ k ih =>
      have next : (trace (start + (k + 1))).1.2 slot =
          (trace (start + k)).1.2 slot + if hit (start + k) then 1 else 0 :=
        nextCount (start + k)
      rw [next, ih, List.range_succ, List.filter_append, List.length_append]
      by_cases h : hit (start + k) <;> simp [h, Nat.add_assoc]

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

open Classical in
theorem expanderAdvance_draw_length (P : OnlineProgram) (n m T : ℕ)
    (eps : ℝ) (G : Graph) (S : Strategy) (u : InteractionState) (x : ℝ) :
    (onlineStep P n m 0 T eps G true S (fun _ => x) u).history.2.2.length =
      u.history.2.2.length + if u ∈ schedulerDrawStates P then 1 else 0 := by
  classical
  by_cases done : u.done = true
  · simp [onlineStep, schedulerDrawStates, done]
  have hDone : u.done = false := Bool.eq_false_of_not_eq_true done
  by_cases halted : u.machine.halted = true
  · simp [onlineStep, schedulerDrawStates, hDone, halted]
  have hHalted : u.machine.halted = false := Bool.eq_false_of_not_eq_true halted
  cases fetched : P[u.machine.pc]? with
  | none => simp [onlineStep, schedulerDrawStates, hDone, hHalted, fetched]
  | some op =>
      cases op <;> simp [onlineStep, schedulerDrawStates, hDone, hHalted, fetched]
      split
      · rfl
      · split <;> rfl

/-- A deterministic coordinator passage leaves every read counter
unchanged, even when it switches the active slot along the way. -/
theorem expanderReadRun_noDraw {slots : ℕ} (P : OnlineProgram) (n m T : ℕ)
    (eps : ℝ) (G : Graph) (S : Strategy) (tapes : Fin (slots + 1) → BucketTape)
    (s : InteractionState) (seen : Fin (slots + 1) → ℕ) (ticks : ℕ) :
    let draw := schedulerDrawStates P
    let advance u x := onlineStep P n m 0 T eps G true S (fun _ => x) u
    let t := (routedReadStep draw (schedulerActiveSlot slots) advance tapes)^[ticks] (s, seen)
    t.1.history.2.2.length = s.history.2.2.length → t.2 = seen := by
  classical
  let draw := schedulerDrawStates P
  let advance u x := onlineStep P n m 0 T eps G true S (fun _ => x) u
  let step := routedReadStep draw (schedulerActiveSlot slots) advance tapes
  let trace k := step^[k] (s, seen)
  have lengthStep (u : InteractionState) (x : ℝ) :
      (advance u x).history.2.2.length = u.history.2.2.length + if u ∈ draw then 1 else 0 :=
    expanderAdvance_draw_length P n m T eps G S u x
  have next (k : ℕ) : trace (k + 1) = step (trace k) := Function.iterate_succ_apply' step k (s, seen)
  have lengthTrace (k : ℕ) : (trace (k + 1)).1.history.2.2.length =
      (trace k).1.history.2.2.length + if (trace k).1 ∈ draw then 1 else 0 := by
    rw [next]
    by_cases hit : (trace k).1 ∈ draw <;>
      simp only [step, routedReadStep, routedTapeStep, hit, if_true, if_false, lengthStep]
  have mono : Monotone (fun k => (trace k).1.history.2.2.length) := by
    apply monotone_nat_of_le_succ
    intro k
    change (trace k).1.history.2.2.length ≤ (trace (k + 1)).1.history.2.2.length
    rw [lengthTrace]
    exact Nat.le_add_right _ _
  change (trace ticks).1.history.2.2.length = s.history.2.2.length → (trace ticks).2 = seen
  induction ticks with
  | zero => intro _; rfl
  | succ k ih =>
      intro hCount
      have before : s.history.2.2.length ≤ (trace k).1.history.2.2.length := mono (Nat.zero_le k)
      have same : (trace k).1.history.2.2.length = s.history.2.2.length := by
        rw [lengthTrace] at hCount
        omega
      have noHit : (trace k).1 ∉ draw := by
        intro hit
        rw [lengthTrace, same, if_pos hit] at hCount
        omega
      rw [next]
      simpa only [step, routedReadStep, noHit, if_false] using ih same

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

def expanderCoordinatorCallbackCode (D q K : ℕ) : OnlineProgram :=
  let A := expanderCoordinatorAddresses D q K
  [.core (.natConst 8 (expanderCoordinatorClippedTarget D q K)),
    .core (.natBranch 54 8 A.replay (A.sampledCallback + 2))] ++
    expanderPhaseCallback A.replay A.dispatch

theorem expanderPublication_tail (front scan callback dispatch prepare replay tail : OnlineProgram)
    (restart publication resume : ℕ)
    (hLength : (compiledSchedulerChild front restart scan []).length +
      callback.length + dispatch.length + prepare.length + replay.length = publication) :
    ∃ pre, pre.length = publication ∧ compiledSchedulerChild front restart scan
      (callback ++ (dispatch ++ (prepare ++ (replay ++ (expanderPhasePublish publication resume ++ tail))))) =
      pre ++ (expanderPhasePublish publication resume ++ tail) := by
  let pre := compiledSchedulerChild front restart scan [] ++ callback ++ dispatch ++ prepare ++ replay
  refine ⟨pre, ?_, ?_⟩
  · simpa only [pre, List.length_append] using hLength
  · simp only [pre, compiledSchedulerChild, List.append_nil, List.append_assoc]

/-- The coordinator exposes exactly the public yield and deletion
forwarding block proved by the publication and resume lemmas. -/
theorem expanderCoordinator_publicationAndResume (D q K : ℕ) :
    let A := expanderCoordinatorAddresses D q K
    (∃ pre tail, pre.length = A.publication ∧ expanderCoordinatorProgram D q K =
      pre ++ (expanderPhasePublish A.publication A.resume ++
        ((resumeDispatchCode A.resume (expanderCoordinatorTargets D q K)).map .core ++ tail))) ∧
    (∃ front rest : OnlineProgram, front.length = A.replay ∧
      expanderCoordinatorProgram D q K =
        front ++ expanderCoreAt A.replay expanderPrepareReplayCode ++
          expanderCoreAt (A.replay + expanderPrepareReplayCode.length) expanderOutputLogCode ++ (.yield :: rest)) ∧
    (∃ front rest : OnlineProgram, front.length = A.sampledCallback ∧
      expanderCoordinatorProgram D q K = front ++ expanderCoordinatorCallbackCode D q K ++ rest) ∧
    (∃ front : OnlineProgram, front.length = A.restart ∧ expanderCoordinatorProgram D q K =
      front ++ expanderRestartContinuation A.restart A.exactChild A.sampledChild
        (switchRegistersWithStrength (exactStorageOnlineProgram ++ expanderRestartScanChild)
          (configurableAdditiveProgram 2000 2001))) ∧
    (∃ front rest : OnlineProgram, front.length = A.dispatch ∧
      expanderCoordinatorProgram D q K =
        embedCoreBlock front expanderCoordinatorDispatchCode
          ([.core (.jump A.replay), .core (.jump A.restartScan), .core (.jump A.restartScan)] ++ rest)) := by
  let A := expanderCoordinatorAddresses D q K
  let sampled := configurableAdditiveProgram 2000 2001
  let exactChild := exactStorageOnlineProgram
  let scan := expanderRestartScanChild
  let initial := expanderInitialDispatch 10 10
  let load := expanderDenseBootstrap initial [] D q K A.initialization
  let seed := expanderLocalCapacity.map OnlineInstruction.core ++ expanderSeedPhaseCode.map .core ++
    [expanderSelectChild A.exactChild A.sampledChild]
  let sampledPrefix := load ++ seed
  let exactPrefix := compiledSchedulerChild sampledPrefix A.sampledCallback sampled []
  let scanPrefix := compiledSchedulerChild exactPrefix A.replay exactChild []
  let callback := expanderCoordinatorCallbackCode D q K
  let dispatch := expanderCoreAt A.dispatch expanderCoordinatorDispatchCode ++
    [.core (.jump A.replay), .core (.jump A.restartScan), .core (.jump A.restartScan)]
  let prepare := expanderCoreAt A.replay expanderPrepareReplayCode
  let replay := expanderCoreAt (A.replay + expanderPrepareReplayCode.length) expanderOutputLogCode
  let resume := (resumeDispatchCode A.resume (expanderCoordinatorTargets D q K)).map OnlineInstruction.core
  let tail := expanderRestartContinuation A.restart A.exactChild A.sampledChild
    (switchRegistersWithStrength (exactChild ++ scan) sampled)
  have hProgram : expanderCoordinatorProgram D q K = compiledSchedulerChild scanPrefix A.restart scan
      (callback ++ (dispatch ++ (prepare ++ (replay ++ (expanderPhasePublish A.publication A.resume ++
        (resume ++ tail)))))) := by
    simp only [scanPrefix, exactPrefix, sampledPrefix, load, seed, callback, dispatch, prepare,
      replay, resume, tail, expanderCoordinatorCallbackCode, expanderCoordinatorClippedTarget,
      sampled, exactChild, scan, initial, A, expanderCoordinatorProgram,
      expanderCoordinatorTargets, expanderCoordinatorAddresses, expanderCoordinatorAssembly, List.append_assoc]
  have hLoad : load.length = A.initialization := by
    unfold load A expanderCoordinatorAddresses expanderCoordinatorAssembly
    simp only [expanderDenseBootstrap, embedCoreBlock, List.length_append, List.length_map,
      List.length_nil, schedulerBootCode_length, Nat.add_zero, initial]
  have hSampled : sampledPrefix.length = A.sampledChild := by
    have size : A.sampledChild = A.initialization +
        (expanderLocalCapacity.length + expanderSeedPhaseCode.length + 1) := by
      unfold A expanderCoordinatorAddresses expanderCoordinatorAssembly
      rfl
    simp only [sampledPrefix, seed, List.length_append, List.length_map, List.length_cons,
      List.length_nil, hLoad, size]
  have hExact : exactPrefix.length = A.exactChild := by
    simp only [exactPrefix, expanderCompiledChild_length, hSampled, List.length_nil, Nat.add_zero]
    unfold A expanderCoordinatorAddresses expanderCoordinatorAssembly
    rfl
  have hScan : scanPrefix.length = A.restartScan := by
    simp only [scanPrefix, expanderCompiledChild_length, hExact, List.length_nil, Nat.add_zero]
    unfold A expanderCoordinatorAddresses expanderCoordinatorAssembly
    rfl
  have hCallback : (compiledSchedulerChild scanPrefix A.restart scan []).length = A.sampledCallback := by
    simp only [expanderCompiledChild_length, hScan, List.length_nil, Nat.add_zero]
    unfold A scan expanderCoordinatorAddresses expanderCoordinatorAssembly
    rfl
  have hLength : (compiledSchedulerChild scanPrefix A.restart scan []).length + callback.length +
      dispatch.length + prepare.length + replay.length = A.publication := by
    have hPublication : A.publication = A.sampledCallback + 4 + expanderCoordinatorDispatchCode.length + 3 +
        expanderPrepareReplayCode.length + expanderOutputLogCode.length := by
      unfold A expanderCoordinatorAddresses expanderCoordinatorAssembly
      rfl
    rw [hCallback, hPublication]
    simp only [callback, dispatch, prepare, replay, expanderCoordinatorCallbackCode, expanderCoreAt, expanderPhaseCallback, List.length_append,
      List.length_map, List.length_cons, List.length_nil]
    omega
  obtain ⟨pre, hPre, hTail⟩ := expanderPublication_tail scanPrefix scan callback dispatch prepare replay
    (resume ++ tail) A.restart A.publication A.resume hLength
  refine ⟨⟨pre, tail, hPre, hProgram.trans hTail⟩, ?_, ?_, ?_, ?_⟩
  · let front := compiledSchedulerChild scanPrefix A.restart scan [] ++ callback ++ dispatch
    refine ⟨front, (expanderPhasePublish A.publication A.resume).tail ++ (resume ++ tail), ?_, ?_⟩
    · have hReplay : A.replay = A.sampledCallback + 4 + expanderCoordinatorDispatchCode.length + 3 := by
        unfold A expanderCoordinatorAddresses expanderCoordinatorAssembly
        rfl
      rw [show front.length = _ from List.length_append, List.length_append, hCallback, hReplay]
      simp only [callback, dispatch, expanderCoordinatorCallbackCode, expanderCoreAt, expanderPhaseCallback,
        List.length_append, List.length_map, List.length_cons, List.length_nil]
      omega
    · rw [hProgram]
      simp only [front, prepare, replay, compiledSchedulerChild, List.append_nil, List.append_assoc]
      rfl
  · refine ⟨compiledSchedulerChild scanPrefix A.restart scan [],
      dispatch ++ (prepare ++ (replay ++ (expanderPhasePublish A.publication A.resume ++ (resume ++ tail)))),
      hCallback, ?_⟩
    rw [hProgram]
    simp only [callback, compiledSchedulerChild, List.append_nil, List.append_assoc]
  · let front := pre ++ expanderPhasePublish A.publication A.resume ++ resume
    refine ⟨front, ?_, ?_⟩
    · have hResume : A.resume = A.publication + (expanderPhasePublish A.publication A.resume).length := by
        have lengths : (expanderPhasePublish A.publication A.resume).length =
            (expanderPhasePublish 0 0).length := by simp [expanderPhasePublish]
        rw [lengths]
        unfold A expanderCoordinatorAddresses expanderCoordinatorAssembly
        rfl
      have hRestart : A.restart = A.resume + (resumeDispatchCode A.resume (expanderCoordinatorTargets D q K)).length := by
        unfold A expanderCoordinatorTargets expanderCoordinatorAddresses expanderCoordinatorAssembly
        rfl
      change front.length = A.restart
      rw [show front.length = (pre ++ expanderPhasePublish A.publication A.resume).length + resume.length
          from List.length_append, List.length_append, hPre, ← hResume,
        show resume.length = (resumeDispatchCode A.resume (expanderCoordinatorTargets D q K)).length
          from List.length_map _]
      exact hRestart.symm
    · simpa only [front, tail, sampled, exactChild, scan, List.append_assoc] using hProgram.trans hTail
  · let front := compiledSchedulerChild scanPrefix A.restart scan [] ++ callback
    have hFront : front.length = A.dispatch := by
      have hDispatch : A.dispatch = A.sampledCallback + 4 := by
        unfold A expanderCoordinatorAddresses expanderCoordinatorAssembly
        rfl
      rw [show front.length = _ from List.length_append, hCallback, hDispatch]
      rfl
    refine ⟨front, prepare ++ (replay ++ (expanderPhasePublish A.publication A.resume ++ (resume ++ tail))),
      hFront, ?_⟩
    rw [hProgram]
    unfold embedCoreBlock
    rw [hFront]
    simp only [front, dispatch, expanderCoreAt, compiledSchedulerChild, List.append_nil,
      List.append_assoc] <;> rfl

theorem expanderCoordinator_publicationLayout (D q K : ℕ) :
    let A := expanderCoordinatorAddresses D q K
    ∃ pre post, pre.length = A.publication ∧ expanderCoordinatorProgram D q K =
      pre ++ expanderPhasePublish A.publication A.resume ++ post := by
  obtain ⟨pre, tail, hLen, hLayout⟩ := (expanderCoordinator_publicationAndResume D q K).1
  exact ⟨pre, _, hLen, by simpa only [List.append_assoc] using hLayout⟩

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

theorem ExpanderLoopInput.run_add (x : ExpanderLoopInput) (tapes : x.Tapes) (start duration : ℕ) :
    x.run tapes (start + duration) = (x.step^[duration]) (x.run tapes start) := by
  unfold ExpanderLoopInput.run
  rw [Nat.add_comm start duration, Function.iterate_add_apply]

theorem ExpanderLoopInput.outputs_mono (x : ExpanderLoopInput) (tapes : x.Tapes) :
    Monotone (fun i => (x.run tapes i).1.outputs.length) := by
  classical
  apply monotone_nat_of_le_succ
  intro k
  change (x.run tapes k).1.outputs.length ≤ (x.run tapes (k + 1)).1.outputs.length
  rw [x.run_add tapes k 1, Function.iterate_one]
  unfold ExpanderLoopInput.step optionalSchedulerDraw
  split <;> apply List.IsPrefix.length_le <;> apply onlineStep_outputs_prefix

theorem ExpanderLoopInput.noPublicBefore (x : ExpanderLoopInput) (tapes : x.Tapes) (lo hi : ℕ)
    (published : (x.run tapes hi).1.outputs = (x.run tapes lo).1.outputs)
    (opened : (x.run tapes hi).1.done = false) (live : (x.run tapes hi).1.machine.halted = false) :
    ∀ i, lo ≤ i → i < hi → (x.run tapes i).1.machine.pc ≠ x.addresses.publication := by
  classical
  intro i lower upper atPub
  let state := x.run tapes i
  have frozen : state.1.done = true ∨ state.1.machine.halted = true → x.step state = state := by
    intro stopped
    have noDraw : state.1 ∉ schedulerDrawStates x.program := by
      rcases stopped with h | h <;> simp [schedulerDrawStates, h]
    simp [ExpanderLoopInput.step, optionalSchedulerDraw, noDraw, onlineStep, stopped]
  have active : state.1.done = false ∧ state.1.machine.halted = false := by
    by_contra! stopped
    have stopped' : state.1.done = true ∨ state.1.machine.halted = true := by
      cases h : state.1.done <;> cases l : state.1.machine.halted <;> simp_all
    have eq : x.run tapes hi = state := by
      rw [show hi = i + (hi - i) by omega, x.run_add]
      exact Function.iterate_fixed (frozen stopped') _
    rw [← eq] at stopped'
    simp only [opened, live, Bool.false_eq_true, or_self] at stopped'
  obtain ⟨front, tail, hFront, layout⟩ := expanderCoordinator_publicationLayout x.D x.q x.strength
  have fetch : x.program[state.1.machine.pc]? = some .yield := by
    change (expanderCoordinatorProgram x.D x.q x.strength)[state.1.machine.pc]? = _
    change state.1.machine.pc = x.addresses.publication at atPub
    rw [layout, atPub, ← hFront, List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl
  have noDraw : state.1 ∉ schedulerDrawStates x.program := by
    simp [schedulerDrawStates, fetch]
  have add : (x.run tapes (i + 1)).1.outputs.length = state.1.outputs.length + 1 := by
    rw [x.run_add tapes i 1, Function.iterate_one]
    change (x.step state).1.outputs.length = state.1.outputs.length + 1
    simp only [ExpanderLoopInput.step, optionalSchedulerDraw, if_neg noDraw]
    rw [onlineStep_yield_outputs _ _ _ _ _ _ _ _ _ _ _ active.1 active.2 fetch,
      List.length_append, List.length_singleton]
  have a := x.outputs_mono tapes lower
  have b := x.outputs_mono tapes (Nat.succ_le_of_lt upper)
  change (x.run tapes (i+1)).1.outputs.length ≤ (x.run tapes hi).1.outputs.length at b
  rw [add, published] at b
  change state.1.outputs.length + 1 ≤ (x.run tapes lo).1.outputs.length at b
  change (x.run tapes lo).1.outputs.length ≤ state.1.outputs.length at a
  omega

theorem ExpanderLoopPhase.read_preserved {x : ExpanderLoopInput}
    (p : ExpanderLoopPhase x) (tapes : x.Tapes) (start duration : ℕ)
    (hDraws : (x.run tapes (start + duration)).1.history.2.2.length =
        (x.run tapes start).1.history.2.2.length) :
    (p.trace tapes (start + duration)).2 = (p.trace tapes start).2 := by
  let read i := expanderBirthState x.program x.n x.m x.T x.eps x.graph x.strategy tapes i
  let step := routedReadStep (schedulerDrawStates x.program) (schedulerActiveSlot x.slots)
    (fun u r => onlineStep x.program x.n x.m 0 x.T x.eps x.graph true x.strategy (fun _ => r) u) tapes
  have project (i : ℕ) : ((p.trace tapes i).1.1, (p.trace tapes i).2) = read i :=
    expanderDeliveryTrace_projects x.addresses.publication x.program x.n x.m x.T x.eps x.graph x.strategy tapes i
  have states (i : ℕ) : (read i).1 = (x.run tapes i).1 :=
    expanderBirthState_eq_routed x.program x.n x.m x.T x.eps x.graph x.strategy tapes i
  have advance : read (start + duration) = (step^[duration]) (read start) := by
    change (step^[start + duration]) _ = (step^[duration]) ((step^[start]) _)
    rw [Nat.add_comm start duration, Function.iterate_add_apply]
  have unchanged : ((step^[duration]) (read start)).1.history.2.2.length =
      (read start).1.history.2.2.length := by rwa [← advance, states, states]
  have counters := expanderReadRun_noDraw x.program x.n x.m x.T x.eps x.graph x.strategy tapes
    (read start).1 (read start).2 duration unchanged
  change ((step^[duration]) (read start)).2 = (read start).2 at counters
  rw [← advance] at counters
  exact (congrArg Prod.snd (project (start + duration))).trans
    (counters.trans (congrArg Prod.snd (project start)).symm)

theorem ExpanderLoopPhase.callback_count_preserved {x : ExpanderLoopInput}
    (p : ExpanderLoopPhase x) (tapes : x.Tapes) (start duration : ℕ)
    (hRange : ∀ i < duration, (x.run tapes (start + i)).1.machine.pc ≠ x.addresses.publication) :
    (p.trace tapes (start + duration)).1.2 p.slot = (p.trace tapes start).1.2 p.slot := by
  classical
  have counted := expanderDeliveryTrace_count x.addresses.publication x.program x.n x.m x.T x.eps x.graph x.strategy
    tapes p.slot start duration
  dsimp only at counted
  let hit i := (x.run tapes (start + i)).1.machine.pc = x.addresses.publication ∧
    schedulerActiveSlot x.slots (x.run tapes (start + i)).1 = p.slot
  change (p.trace tapes (start + duration)).1.2 p.slot = (p.trace tapes start).1.2 p.slot +
    ((List.range duration).filter fun i => decide (hit i)).length at counted
  have empty : (List.range duration).filter (fun i => decide (hit i)) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro i hi
    obtain ⟨hIndex, hHit⟩ := List.mem_filter.mp hi
    exact hRange i (List.mem_range.mp hIndex) (of_decide_eq_true hHit).1
  simpa only [empty, List.length_nil, Nat.add_zero] using counted

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

/-- Coordinator work with no draws runs unchanged in the routed tape
model, even when it changes the selected context. -/
theorem expander_routed_no_draw (slots : ℕ) (P : OnlineProgram) (n m T : ℕ) (eps : ℝ)
    (G : Graph) (S : Strategy) (s : InteractionState) (tapes : Fin (slots + 1) → BucketTape)
    (ticks : ℕ) :
    let selected := tapes (schedulerActiveSlot slots s)
    let tape := schedulerSegmentTape (fun _ => 0) selected s.history.2.2.length 0
    let t := (onlineStep P n m 0 T eps G true S tape)^[ticks] s
    t.history.2.2.length = s.history.2.2.length →
    let advance u x := onlineStep P n m 0 T eps G true S (fun _ => x) u
    let routed := optionalSchedulerDraw (schedulerDrawStates P) advance
      (fun u => popActivationTape (schedulerActiveSlot slots u))
    routed^[ticks] (s, tapes) = (t, tapes) := by
  let j := schedulerActiveSlot slots s
  let tape := schedulerSegmentTape (fun _ => 0) (tapes j) s.history.2.2.length 0
  let t := (onlineStep P n m 0 T eps G true S tape)^[ticks] s
  dsimp only
  intro hCount
  change t.history.2.2.length = s.history.2.2.length at hCount
  have hStream : tapes j = fun i => tape (s.history.2.2.length + i) := by
    funext i
    simp [tape, schedulerSegmentTape_tail]
  have none := noDraw_of_equal_count P n m 0 T eps G true S tape s ticks hCount
  have hRoute := schedulerRouted_from_single slots P n m 0 T eps G true S s tapes tape ticks
    hStream (fun i hi hd => (none i hi hd).elim)
  dsimp only at hRoute ⊢
  rw [show ((onlineStep P n m 0 T eps G true S tape)^[ticks] s).history.2.2.length =
    s.history.2.2.length from hCount, ← hStream, Function.update_eq_self] at hRoute
  exact hRoute

end AdaptiveRefresh.Main.Reduction

set_option autoImplicit false

set_option maxHeartbeats 600000

set_option maxRecDepth 4096

namespace AdaptiveRefresh.Main.Reduction

/-- Initialize the first phase using the linked boot block. In the
sampled case the checked birth observer identifies the installed graph
before the child reads its first draw. -/
theorem expanderLoop_initialFresh (x : ExpanderLoopInput) (tapes : x.Tapes)
    (hEta : x.eta = phaseAccuracy x.D x.q (2 + ((max 2 x.m).log2 : ℝ)) x.eps)
    (hValid : ValidGraph x.n x.graph) (hUnit : UnweightedInput x.graph)
    (hCapacity : x.graph.length ≤ x.m) :
    ∃ tick p, ExpanderLoopFresh x tapes tick p ∧ p.birth = x.graph ∧
      (x.run tapes tick).1.outputs = [] ∧ p.slot.val = 1 ∧
      (x.run tapes tick).1.work = 10 + (64 + 8 * x.bits + 26 * x.graph.length +
        (16 + ((expanderAccuracyForBootCode x.D x.q).length + (5 * x.bits + 10)))) + 11 ∧
      (p.prior = ([], []) ∧ p.sampled = decide (x.n < p.birth.length)) ∧
      ExpanderBootHeader tapes tick := by
  let first : InteractionState := {G := x.graph}
  let tape := schedulerSegmentTape (fun _ => 0) (tapes (schedulerActiveSlot x.slots first)) 0 0
  let tick := 10 + (64 + 8 * x.bits + 26 * x.graph.length +
    (16 + ((expanderAccuracyForBootCode x.D x.q).length + (5 * x.bits + 10)))) + 11
  let s := interaction x.program x.n x.m 0 x.T x.eps x.graph true x.strategy tape tick
  obtain ⟨pc, live, opened, graph, empty, bootWork, history, arrays, log, _, flag, slotReg, bitsReg,
    liveCount, capacityReg, labels, sep, room, view, floor, zeros, logZero, outside, metadata, coefficient, high⟩ :=
    expanderCoordinator_firstReady x.D x.q x.strength x.n x.m x.T x.eps x.graph x.strategy tape hUnit hCapacity
  have quiet : s.history.2.2.length = first.history.2.2.length := by
    change s.history.2.2.length = 0
    rw [show s.history = ([], [], []) from history]
    rfl
  have route : x.run tapes tick = (s, tapes) :=
    expander_routed_no_draw x.slots x.program x.n x.m x.T x.eps x.graph x.strategy first tapes tick quiet
  let slot : Fin (x.slots + 1) := ⟨1, by unfold ExpanderLoopInput.slots; omega⟩
  let p : ExpanderLoopPhase x := ⟨x.graph, slot, decide (x.n < x.graph.length), 0, tick, ([], [])⟩
  have noDraws : (p.trace tapes tick).2 p.slot = 0 := by
    have h := p.read_preserved tapes 0 tick (by rw [Nat.zero_add, route]; exact quiet)
    rw [Nat.zero_add] at h
    exact (congrFun h p.slot).trans rfl
  have noPublic : (p.trace tapes tick).1.2 p.slot = 0 := by
    have h := p.callback_count_preserved tapes 0 tick (by
      intro i hi
      apply x.noPublicBefore tapes 0 tick
      · rw [route]; exact empty
      · rw [route]; exact opened
      · rw [route]; exact live
      · omega
      · simpa using hi)
    rw [Nat.zero_add] at h
    exact h.trans rfl
  refine ⟨tick, p, ?_, rfl, ?_, rfl, ?_, ⟨rfl, rfl⟩, ?_⟩
  · refine ⟨?_, by rw [route] <;> exact opened, by rw [route] <;> exact live, by rw [route] <;> exact graph,
      hValid, hUnit, hCapacity, ?_, by rw [route] <;> exact view, ?_, ?_, ?_, by rw [route],
      by rw [route] <;> exact log, by rw [route] <;> exact logZero, by rw [route] <;> exact flag,
      by rw [route] <;> exact capacityReg, by rw [route] <;> exact bitsReg, ?_, by rw [route] <;> exact slotReg,
      (show 0 < 1 by decide), by rw [route] <;> exact labels, by rw [route] <;> exact liveCount, by rw [route] <;> exact sep,
      by rw [route] <;> exact room, ?_, noDraws, noPublic, ?_⟩
    · rw [route]
      change s.machine.pc = if decide (x.n < x.graph.length) then x.addresses.sampledChild else x.addresses.exactChild
      by_cases sparse : x.graph.length ≤ x.n
      · have h : ¬ x.n < x.graph.length := Nat.not_lt_of_ge sparse
        simpa only [h, decide_false, Bool.false_eq_true, if_false, sparse, if_true] using pc
      · have h : x.n < x.graph.length := Nat.lt_of_not_ge sparse
        simpa only [h, decide_true, if_true, sparse, if_false] using pc
    · intro sampled
      have dense : x.n < x.graph.length := of_decide_eq_true sampled
      exact expanderCoordinator_firstBirth (D := x.D) (q := x.q) (K := x.strength) (T := x.T)
        x.eps x.graph x.strategy tapes slot rfl hUnit hCapacity dense
    · rw [route, hEta]
      exact arrays
    · rw [route]
      change schedulerActiveSlot x.slots s = slot
      unfold schedulerActiveSlot
      rw [show s.machine.nr 1 = 1 from slotReg, dif_pos slot.isLt]
    · rw [route]
      change s.machine.nr 1 < 2 ^ s.machine.nr 2
      rw [show s.machine.nr 1 = 1 from slotReg, show s.machine.nr 2 = x.bits from bitsReg]
      exact (by unfold ExpanderLoopInput.slots; omega : 1 ≤ x.slots).trans_lt
        (capacity_lt_two_pow_bits x.slots)
    · rw [route]
      change 3 * x.graph.length < s.machine.nr 56
      rw [show s.machine.nr 56 = 3 * x.m + 2 + childInputCells x.n x.m from floor]
      omega
    · intro j lo hi
      rw [route]
      exact (by omega : 3 * x.graph.length ≤ 3 * x.m).trans_lt (outside j lo hi)
    · intro i hi
      rw [route]
      change i ≤ 3 * x.graph.length at hi
      exact zeros i (hi.trans (Nat.mul_le_mul_left 3 hCapacity))
  · rw [route]
    exact empty
  · rw [route]
    exact bootWork
  · exact ⟨by rw [route] <;> exact floor, by rw [route] <;> exact metadata, by rw [route] <;> exact coefficient,
      by rw [route] <;> exact high, by rw [route] <;> exact congrArg (fun h : History => h.2.2) history⟩

end AdaptiveRefresh.Main.Reduction

theorem solution : type_of% @AdaptiveRefresh.Main.Reduction.expanderLoop_initialFresh :=
  @AdaptiveRefresh.Main.Reduction.expanderLoop_initialFresh
