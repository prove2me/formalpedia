-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.scheduler_memory_kernel_specifications
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-15T20:46:58.296065+00:00
-- url     : https://prove2.me/submissions/a6189488-04b2-4596-a3ed-ca1d3d044e2e

import Definitions.hex_da.hex_64.Def_AdaptiveRefresh_Main_Reduction_SchedulerMemory

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

open private contextAccess from Definitions.hex_da.hex_64.Def_AdaptiveRefresh_Main_Reduction_SchedulerMemory

theorem le_contextAddress (bits context address : ℕ) : address ≤ contextAddress bits context address := by
  have scale : 1 ≤ 2^bits := Nat.one_le_iff_ne_zero.mpr (by positivity)
  calc
    address = address*1 := by rw [Nat.mul_one]
    _ ≤ address*2^bits := Nat.mul_le_mul_left _ scale
    _ ≤ contextAddress bits context address := Nat.le_add_right _ _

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

private noncomputable def addressStep (tail : List ArithmeticInstruction) :
    ArithmeticState → ArithmeticState :=
  arithmeticStep (contextAddressCode ++ tail)

private def addressReady (s : ArithmeticState) (left acc ctx : ℕ) : Prop :=
  s.pc = 4 ∧ s.halted = false ∧ s.nr 3 = left ∧ s.nr 4 = acc ∧
    s.nr 1 = ctx ∧ s.nr 5 = 0 ∧ s.nr 6 = 1

private theorem addressInit (tail : List ArithmeticInstruction) (s : ArithmeticState)
    (hpc : s.pc = 0) (hh : s.halted = false) :
    let t := (addressStep tail)^[4] s
    addressReady t (s.nr 2) (s.nr 0) (s.nr 1) ∧ t.nm = s.nm ∧ t.rm = s.rm ∧
      t.nr 7 = s.nr 7 ∧ t.rr = s.rr := by
  simp [addressReady, addressStep, contextAddressCode, arithmeticStep, hpc, hh,
    Function.iterate_succ_apply']

private theorem addressDouble {tail : List ArithmeticInstruction} {s : ArithmeticState} {k acc ctx : ℕ}
    (hs : addressReady s (k + 1) acc ctx) :
    let t := (addressStep tail)^[4] s
    addressReady t k (2 * acc) ctx ∧ t.nm = s.nm ∧ t.rm = s.rm ∧ t.nr 7 = s.nr 7 ∧
      t.rr = s.rr := by
  obtain ⟨hpc, hh, hLeft, hAcc, hCtx, hZero, hOne⟩ := hs
  simp [addressStep, contextAddressCode, addressReady, arithmeticStep, hpc, hh, hLeft, hAcc,
    hCtx, hZero, hOne, Function.iterate_succ_apply']
  omega

private theorem addressFinish {tail : List ArithmeticInstruction} {s : ArithmeticState} {acc ctx : ℕ}
    (hs : addressReady s 0 acc ctx) :
    let t := (addressStep tail)^[2] s
    t.pc = 9 ∧ t.halted = false ∧ t.nr 4 = acc + ctx ∧ t.nm = s.nm ∧ t.rm = s.rm ∧
      t.nr 7 = s.nr 7 ∧ t.rr = s.rr := by
  obtain ⟨hpc, hh, hLeft, hAcc, hCtx, hZero, _⟩ := hs
  simp [addressStep, contextAddressCode, arithmeticStep, hpc, hh, hLeft, hAcc, hCtx,
    hZero, Function.iterate_succ_apply']

private theorem addressLoop (k : ℕ) {tail : List ArithmeticInstruction}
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

private theorem addressStep_frame (s : ArithmeticState) (reg : ℕ)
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

private theorem contextMemoryCode_access (realBank store : Bool) (u : ArithmeticState)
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

private def capacityCounter (s : ArithmeticState) (capacity exponent : ℕ) (accuracy : ℝ) : Prop :=
  s.pc = 5 ∧ s.halted = false ∧ s.nr 0 = capacity ∧ s.nr 1 = 2 ^ exponent ∧
    s.nr 2 = exponent ∧ s.nr 3 = 1 ∧ s.rr 1 = 1 ∧ s.rr 2 = exponent ∧ s.rr 0 = accuracy

private theorem capacityBits_init (s : ArithmeticState) (hpc : s.pc = 0)
    (hh : s.halted = false) :
    capacityCounter ((arithmeticStep capacityBitsCode)^[5] s) (s.nr 0) 0 (s.rr 0) := by
  simp [capacityCounter, capacityBitsCode, arithmeticStep, hpc, hh, Function.iterate_succ_apply']

private theorem capacityBits_double {s : ArithmeticState} {m j : ℕ} {accuracy : ℝ}
    (hs : capacityCounter s m j accuracy) (hle : 2 ^ j ≤ m) :
    capacityCounter ((arithmeticStep capacityBitsCode)^[5] s) m (j + 1) accuracy := by
  obtain ⟨hpc, hh, hM, hp, hexp, hu, hru, hrexp, hAccuracy⟩ := hs
  simp [capacityCounter, capacityBitsCode, arithmeticStep, hpc, hh, hM, hp, hexp, hu,
    hru, hrexp, hAccuracy, hle, pow_succ, Function.iterate_succ_apply']
  omega

private theorem capacityBits_count (s : ArithmeticState) (hpc : s.pc = 0)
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

theorem logCapacity_le_two_mul_bits (m : ℕ) :
    logCapacity m ≤ 2 * (capacityBits (max 2 m) : ℝ) := by
  let M := max 2 m
  let b := capacityBits M
  have hM : 0 < (M : ℝ) := by dsimp [M]; positivity
  have hlt : (M : ℝ) < (2 : ℝ) ^ b := by
    exact_mod_cast capacity_lt_two_pow_bits M
  have hLog := Real.log_le_log hM hlt.le
  rw [Real.log_pow] at hLog
  have hTwo : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at h ⊢
    exact h
  have hOne : 1 ≤ b := by
    dsimp [b, capacityBits, M]
    split <;> omega
  change 1 + Real.log M ≤ 2 * (b : ℝ)
  have hOneReal : 1 ≤ (b : ℝ) := by exact_mod_cast hOne
  have hLog' := hLog.trans (mul_le_mul_of_nonneg_left hTwo (show (0 : ℝ) ≤ b by positivity))
  linarith

theorem capacityBits_le_real_log (m : ℕ) :
    (capacityBits (max 2 m) : ℝ) ≤ 1 + Real.log (max 2 m : ℕ) / Real.log 2 := by
  let M := max 2 m
  have hM : M ≠ 0 := by dsimp [M]; omega
  have hPow : (2 : ℝ) ^ M.log2 ≤ (M : ℝ) := by
    exact_mod_cast Nat.log2_self_le hM
  have hLow := Real.log_le_log (show 0 < (2 : ℝ) ^ M.log2 by positivity) hPow
  rw [Real.log_pow] at hLow
  have hLog : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have h := (le_div_iff₀ hLog).mpr hLow
  change (capacityBits M : ℝ) ≤ 1 + Real.log (M : ℝ) / Real.log 2
  simp only [capacityBits, if_neg hM, Nat.cast_add, Nat.cast_one]
  linarith

theorem context_fits_polynomial_stride {m d context : ℕ}
    (h : context < (max 2 m) ^ d) :
    context < 2 ^ (capacityBits (max 2 m) * d) := by
  rw [pow_mul]
  exact lt_of_lt_of_le h (Nat.pow_le_pow_left (capacity_lt_two_pow_bits _).le _)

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

theorem executeContextStores_fresh {A : Type*} (offset bits context : ℕ) (bank : ℕ → A)
    (stores : List (ContextStore A)) (hc : context < 2 ^ bits)
    (hStores : ∀ s ∈ stores, s.context < 2 ^ bits ∧ context ≠ s.context) :
    contextBankView (executeContextStores offset bits bank stores) offset bits context =
      contextBankView bank offset bits context := by
  induction stores generalizing bank with
  | nil => rfl
  | cons s stores ih =>
    obtain ⟨hs, hn⟩ := hStores s (by simp)
    change contextBankView
      (executeContextStores offset bits
        (Function.update bank (contextAddress bits s.context (offset + s.address)) s.value) stores)
      offset bits context = _
    rw [ih _ (fun t ht => hStores t (List.mem_cons_of_mem s ht))]
    simpa [hn] using contextBankView_store bank s.value (offset := offset)
      (address := s.address) hs hc

end AdaptiveRefresh.Main.Reduction

open VehicleRoutingSurvey.Routing AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction

theorem solution :
  (∀ (bits context address : ℕ),
    address ≤ contextAddress bits context address) ∧
  (∀ {bits c₁ c₂ a₁ a₂ : ℕ}
    (hc₁ : c₁ < 2 ^ bits) (hc₂ : c₂ < 2 ^ bits)
    (h : contextAddress bits c₁ a₁ = contextAddress bits c₂ a₂),
    c₁ = c₂ ∧ a₁ = a₂) ∧
  (∀ (tail : List ArithmeticInstruction)
    (s : ArithmeticState) (hpc : s.pc = 0) (hh : s.halted = false),
    let t := (arithmeticStep (contextAddressCode ++ tail))^[4 * s.nr 2 + 6] s
    t.pc = 9 ∧ t.halted = false ∧ t.nr 4 = contextAddress (s.nr 2) (s.nr 1) (s.nr 0) ∧
      t.nm = s.nm ∧ t.rm = s.rm ∧ t.nr 7 = s.nr 7 ∧ t.rr = s.rr) ∧
  (∀ {A : Type*} (bank : ℕ → A)
    {bits ctx address other : ℕ} (hctx : ctx < 2 ^ bits) (hOther : other < 2 ^ bits)
    (value : A) (i : ℕ),
    Function.update bank (contextAddress bits ctx address) value (contextAddress bits other i) =
      if other = ctx ∧ i = address then value else bank (contextAddress bits other i)) ∧
  (∀ (s : ArithmeticState) (steps reg : ℕ)
    (hr : reg < 3 ∨ 7 ≤ reg),
    let t := (arithmeticStep contextAddressCode)^[steps] s
    t.nr reg = s.nr reg ∧ t.rr = s.rr) ∧
  (∀ (realBank store : Bool) (s : ArithmeticState)
    (hpc : s.pc = 0) (hh : s.halted = false),
    let a := contextAddress (s.nr 2) (s.nr 1) (s.nr 0)
    let t := (arithmeticStep (contextMemoryCode realBank store))^[4 * s.nr 2 + 7] s
    t.pc = 10 ∧ t.halted = false ∧
      t.nr 7 = (if !realBank && !store then s.nm a else s.nr 7) ∧
      t.rr 7 = (if realBank && !store then s.rm a else s.rr 7) ∧
      t.nm = (if !realBank && store then Function.update s.nm a (s.nr 7) else s.nm) ∧
      t.rm = (if realBank && store then Function.update s.rm a (s.rr 7) else s.rm)) ∧
  (∀ (capacity : ℕ),
    capacity < 2 ^ capacityBits capacity) ∧
  (∀ (s : ArithmeticState) (hpc : s.pc = 0) (hh : s.halted = false),
    let b := capacityBits (s.nr 0)
    let t := (arithmeticStep capacityBitsCode)^[5 * b + 6] s
    t.pc = 10 ∧ t.halted = false ∧ t.nr 2 = b ∧ t.rr 2 = (b : ℝ) ∧ t.rr 0 = s.rr 0) ∧
  (∀ (m : ℕ),
    logCapacity m ≤ 2 * (capacityBits (max 2 m) : ℝ)) ∧
  (∀ (m : ℕ),
    (capacityBits (max 2 m) : ℝ) ≤ 1 + Real.log (max 2 m : ℕ) / Real.log 2) ∧
  (∀ {m d context : ℕ}
    (h : context < (max 2 m) ^ d),
    context < 2 ^ (capacityBits (max 2 m) * d)) ∧
  (∀ {A : Type*} (bank : ℕ → A) (value : A)
    {offset bits context address other : ℕ}
    (hContext : context < 2 ^ bits) (hOther : other < 2 ^ bits),
    contextBankView (Function.update bank (contextAddress bits context (offset + address)) value)
        offset bits other =
      if other = context then Function.update (contextBankView bank offset bits other) address value
      else contextBankView bank offset bits other) ∧
  (∀ {A : Type*} (bank : ℕ → A) (value : A)
    {offset bits context address i : ℕ} (hi : i < offset),
    Function.update bank (contextAddress bits context (offset + address)) value i = bank i) ∧
  (∀ {A : Type*} (offset bits context : ℕ) (bank : ℕ → A)
    (stores : List (ContextStore A)) (hc : context < 2 ^ bits)
    (hStores : ∀ s ∈ stores, s.context < 2 ^ bits ∧ context ≠ s.context),
    contextBankView (executeContextStores offset bits bank stores) offset bits context =
      contextBankView bank offset bits context) :=
  ⟨@le_contextAddress,
    @contextAddress_injective,
    @contextAddressCode_correct,
    @contextBank_update,
    @contextAddressCode_registers,
    @contextMemoryCode_correct,
    @capacity_lt_two_pow_bits,
    @capacityBitsCode_correct,
    @logCapacity_le_two_mul_bits,
    @capacityBits_le_real_log,
    @context_fits_polynomial_stride,
    @contextBankView_store,
    @contextBankView_store_prefix,
    @executeContextStores_fresh⟩

#print axioms solution
