-- Prove2me | solution 1 for CountingLinExt33.lemma_3
-- status  : ACCEPTED   (prove)
-- author  : @Helton
-- created : 2026-11-30T10:15:08.584176+00:00
-- url     : https://prove2.me/submissions/d6bb8f4c-7638-46c2-88ae-54f4abcdf752

import Definitions.hex_3e.hex_e7.Def_CountingLinExt33_Machine

set_option autoImplicit false

namespace CountingLinExt33.RAM

open MinrankTW

abbrev Memory := ℕ → ℕ

/-- A RAM instruction that falls through to the next instruction. -/
inductive Operation where
  | const (dst value : ℕ)
  | add (dst left right : ℕ)
  | sub (dst left right : ℕ)
  | half (dst src : ℕ)
  | load (dst address : ℕ)
  | store (address src : ℕ)

def Operation.instruction : Operation → Instr
  | .const dst value => .const dst value
  | .add dst left right => .add dst left right
  | .sub dst left right => .sub dst left right
  | .half dst src => .half dst src
  | .load dst address => .load dst address
  | .store address src => .store address src

def Operation.apply (mem : Memory) : Operation → Memory
  | .const dst value => Function.update mem dst value
  | .add dst left right => Function.update mem dst (mem left + mem right)
  | .sub dst left right => Function.update mem dst (mem left - mem right)
  | .half dst src => Function.update mem dst (mem src / 2)
  | .load dst address => Function.update mem dst (mem (mem address))
  | .store address src => Function.update mem (mem address) (mem src)

/-- Structured RAM code with zero tests and just one reserved register for unconditional jumps. -/
inductive Code where
  | skip
  | op (instruction : Operation)
  | seq (first second : Code)
  | ifZero (reg : ℕ) (whenZero otherwise : Code)
  | whileNonzero (reg : ℕ) (body : Code)

def Code.size : Code → ℕ
  | .skip => 0
  | .op _ => 1
  | .seq first second => first.size + second.size
  | .ifZero _ whenZero otherwise => 1 + otherwise.size + 1 + whenZero.size
  | .whileNonzero _ body => 1 + body.size + 1

def Code.compile (jumpReg pc : ℕ) : Code → List Instr
  | .skip => []
  | .op instr => [instr.instruction]
  | .seq first second =>
    first.compile jumpReg pc ++ second.compile jumpReg (pc + first.size)
  | .ifZero reg whenZero otherwise =>
    [.jz reg (pc + 1 + otherwise.size + 1)] ++
      otherwise.compile jumpReg (pc + 1) ++
      [.jz jumpReg (pc + 1 + otherwise.size + 1 + whenZero.size)] ++
      whenZero.compile jumpReg (pc + 1 + otherwise.size + 1)
  | .whileNonzero reg body =>
    [.jz reg (pc + 1 + body.size + 1)] ++ body.compile jumpReg (pc + 1) ++ [.jz jumpReg pc]

@[simp] theorem Code.compile_length (c : Code) (jumpReg pc : ℕ) :
    (c.compile jumpReg pc).length = c.size := by
  induction c generalizing pc <;> simp_all [Code.compile, Code.size] <;> omega

/-- The structured execution counts emitted instructions, including all jumps. -/
inductive Executes (jumpReg : ℕ) : Code → Memory → Memory → ℕ → Prop where
  | skip (mem : Memory) : Executes jumpReg .skip mem mem 0
  | op (instr : Operation) (mem : Memory) : Executes jumpReg (.op instr) mem (instr.apply mem) 1
  | seq {a b : Code} {start mid finish : Memory} {t u : ℕ}
      (first : Executes jumpReg a start mid t) (second : Executes jumpReg b mid finish u) :
      Executes jumpReg (.seq a b) start finish (t + u)
  | ifYes {reg : ℕ} {yes no : Code} {start finish : Memory} {t : ℕ}
      (condition : start reg = 0) (branch : Executes jumpReg yes start finish t) :
      Executes jumpReg (.ifZero reg yes no) start finish (1 + t)
  | ifNo {reg : ℕ} {yes no : Code} {start finish : Memory} {t : ℕ}
      (condition : start reg ≠ 0) (branch : Executes jumpReg no start finish t)
      (jump : finish jumpReg = 0) :
      Executes jumpReg (.ifZero reg yes no) start finish (1 + (t + 1))
  | done {reg : ℕ} {body : Code} {mem : Memory}
      (condition : mem reg = 0) :
      Executes jumpReg (.whileNonzero reg body) mem mem 1
  | iterate {reg : ℕ} {body : Code} {start mid finish : Memory} {t u : ℕ}
      (condition : start reg ≠ 0) (one : Executes jumpReg body start mid t)
      (jump : mid jumpReg = 0) (rest : Executes jumpReg (.whileNonzero reg body) mid finish u) :
      Executes jumpReg (.whileNonzero reg body) start finish (1 + (t + (1 + u)))


/-- A block of operations with no control-flow instructions. -/
def Code.linear (ops : List Operation) : Code :=
  ops.foldr (fun instr rest => .seq (.op instr) rest) .skip

theorem Executes.linear (jumpReg : ℕ) (ops : List Operation) (mem : Memory) :
    Executes jumpReg (Code.linear ops) mem (ops.foldl Operation.apply mem) ops.length := by
  induction ops generalizing mem with
  | nil => exact .skip mem
  | cons op ops ih =>
    have h := Executes.seq (.op op mem) (ih (op.apply mem))
    simpa [Code.linear, Nat.add_comm] using h


/-- A decreasing natural-number measure bounds a loop's emitted instruction count. -/
theorem Executes.while_bounded (jumpReg reg : ℕ) (body : Code)
    (Inv : Memory → Prop) (measure : Memory → ℕ) (maxBodySteps : ℕ)
    (hbody : ∀ mem, Inv mem → mem reg ≠ 0 →
      ∃ next t, Executes jumpReg body mem next t ∧ Inv next ∧ next jumpReg = 0 ∧
        measure next < measure mem ∧ t ≤ maxBodySteps)
    (start : Memory) (hstart : Inv start) :
    ∃ finish t, Executes jumpReg (.whileNonzero reg body) start finish t ∧
      Inv finish ∧ finish reg = 0 ∧ t ≤ measure start * (maxBodySteps + 2) + 1 := by
  have loop (k : ℕ) : ∀ mem, measure mem = k → Inv mem →
      ∃ finish t, Executes jumpReg (.whileNonzero reg body) mem finish t ∧
        Inv finish ∧ finish reg = 0 ∧ t ≤ k * (maxBodySteps + 2) + 1 := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro mem hk hmem
      by_cases hz : mem reg = 0
      · exact ⟨mem, 1, .done hz, hmem, hz, Nat.le_add_left 1 _⟩
      · obtain ⟨next, t, hstep, hnext, hjump, hsmall, ht⟩ := hbody mem hmem hz
        rw [hk] at hsmall
        obtain ⟨last, u, hrest, hlast, hreg, hu⟩ := ih _ hsmall next rfl hnext
        refine ⟨last, 1 + (t + (1 + u)), .iterate hz hstep hjump hrest, hlast, hreg, ?_⟩
        calc
          1 + (t + (1 + u)) ≤ (measure next + 1) * (maxBodySteps + 2) + 1 := by
            rw [Nat.succ_mul]
            omega
          _ ≤ k * (maxBodySteps + 2) + 1 :=
            Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hsmall)) 1
  exact loop _ start rfl hstart

/-- Execute a countdown loop and retain its invariant at the final index. -/
theorem Executes.counted (jumpReg guard limit cost : ℕ) (body : Code)
    (Inv : ℕ → Memory → Prop)
    (guardValue : ∀ k s, Inv k s → s guard = limit - k)
    (advanceOne : ∀ k s, k < limit → Inv k s →
      ∃ out t, Executes jumpReg body s out t ∧
        Inv (k + 1) out ∧ out jumpReg = 0 ∧ t ≤ cost)
    (k : ℕ) (s : Memory) (hk : k ≤ limit) (hInv : Inv k s) :
    ∃ out t, Executes jumpReg (.whileNonzero guard body) s out t ∧
      Inv limit out ∧ t ≤ (limit - k) * (cost + 2) + 1 := by
  let stable (s : Memory) := ∃ i ≤ limit, Inv i s
  have step (mem : Memory) (hm : stable mem) (hne : mem guard ≠ 0) :
      ∃ out t, Executes jumpReg body mem out t ∧ stable out ∧ out jumpReg = 0 ∧
        out guard < mem guard ∧ t ≤ cost := by
    obtain ⟨i, hi, h⟩ := hm
    have hg := guardValue i mem h
    have hlt : i < limit := by omega
    obtain ⟨out, t, he, hout, hz, ht⟩ := advanceOne i mem hlt h
    refine ⟨out, t, he, ⟨i + 1, by omega, hout⟩, hz, ?_, ht⟩
    rw [guardValue _ _ hout, hg]
    omega
  obtain ⟨out, t, he, ⟨i, hi, h⟩, hz, ht⟩ :=
    Executes.while_bounded jumpReg guard body stable (fun m => m guard) cost step
      s ⟨k, hk, hInv⟩
  rw [guardValue _ _ h] at hz
  have hlast : i = limit := by omega
  exact ⟨out, t, he, hlast ▸ h, by simpa only [guardValue _ _ hInv] using ht⟩

def Occupies (program : List Instr) (pc : ℕ) (block : List Instr) : Prop :=
  ∃ pre post, pre.length = pc ∧ program = pre ++ block ++ post

theorem Occupies.left {program : List Instr} {pc : ℕ} {a b : List Instr}
    (h : Occupies program pc (a ++ b)) : Occupies program pc a := by
  obtain ⟨pre, post, hpre, hprogram⟩ := h
  exact ⟨pre, b ++ post, hpre, by simpa only [List.append_assoc] using hprogram⟩

theorem Occupies.right {program : List Instr} {pc : ℕ} {a b : List Instr}
    (h : Occupies program pc (a ++ b)) : Occupies program (pc + a.length) b := by
  obtain ⟨pre, post, hpre, hprogram⟩ := h
  exact ⟨pre ++ a, post, by simp [hpre], by simpa only [List.append_assoc] using hprogram⟩

theorem Occupies.single {program : List Instr} {pc : ℕ} {instr : Instr}
    (h : Occupies program pc [instr]) : program[pc]? = some instr := by
  obtain ⟨pre, post, rfl, rfl⟩ := h
  rw [List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self]
  rfl

theorem run_add_steps (program : List Instr) (cfg : Config) (t u : ℕ) :
    run program cfg (t + u) = run program (run program cfg t) u := by
  induction t generalizing cfg with
  | zero => simp [run]
  | succ t ih => rw [Nat.succ_add, run, run, ih]

private theorem run_op {program : List Instr} {pc : ℕ} {instr : Operation} {mem : Memory}
    (h : Occupies program pc [instr.instruction]) :
    run program ⟨pc, mem⟩ 1 = ⟨pc + 1, instr.apply mem⟩ := by
  have hi := h.single
  cases instr <;> simp [run, step, hi, Operation.apply, Operation.instruction]

private theorem run_jump_zero {program : List Instr} {pc reg dest : ℕ} {mem : Memory}
    (h : Occupies program pc [.jz reg dest]) (hz : mem reg = 0) :
    run program ⟨pc, mem⟩ 1 = ⟨dest, mem⟩ := by
  simp [run, step, h.single, hz]

private theorem run_jump_nonzero {program : List Instr} {pc reg dest : ℕ} {mem : Memory}
    (h : Occupies program pc [.jz reg dest]) (hz : mem reg ≠ 0) :
    run program ⟨pc, mem⟩ 1 = ⟨pc + 1, mem⟩ := by
  simp [run, step, h.single, hz]

theorem Executes.compiled {jumpReg : ℕ} {code : Code} {start finish : Memory} {steps : ℕ}
    (execution : Executes jumpReg code start finish steps) (program : List Instr) (pc : ℕ)
    (placement : Occupies program pc (code.compile jumpReg pc)) :
    run program ⟨pc, start⟩ steps = ⟨pc + code.size, finish⟩ := by
  induction execution generalizing pc with
  | skip => simp [run, Code.size]
  | op instr mem => exact run_op placement
  | seq first second ih₁ ih₂ =>
    rw [run_add_steps]
    rw [ih₁ _ placement.left]
    have ht := placement.right
    simp only [Code.compile_length] at ht
    rw [ih₂ _ ht]
    simp [Code.size, Nat.add_assoc]
  | @ifYes reg yes no start finish t condition branch ih =>
    have h := placement
    change Occupies program pc
      ([.jz reg (pc + 1 + no.size + 1)] ++
        no.compile jumpReg (pc + 1) ++
        [.jz jumpReg (pc + 1 + no.size + 1 + yes.size)] ++
        yes.compile jumpReg (pc + 1 + no.size + 1)) at h
    simp only [List.append_assoc] at h
    rw [run_add_steps, run_jump_zero h.left condition]
    have hy := h.right.right.right
    simp only [List.length_cons, List.length_nil, Code.compile_length] at hy
    rw [ih _ hy]
    simp [Code.size, Nat.add_assoc]
  | @ifNo reg yes no start finish t condition branch jump ih =>
    have h := placement
    change Occupies program pc
      ([.jz reg (pc + 1 + no.size + 1)] ++
        no.compile jumpReg (pc + 1) ++
        [.jz jumpReg (pc + 1 + no.size + 1 + yes.size)] ++
        yes.compile jumpReg (pc + 1 + no.size + 1)) at h
    simp only [List.append_assoc] at h
    rw [run_add_steps, run_jump_nonzero h.left condition, run_add_steps]
    rw [ih (pc + 1) h.right.left]
    have hj := h.right.right.left
    simp only [List.length_cons, List.length_nil, Code.compile_length] at hj
    rw [run_jump_zero hj jump]
    simp [Code.size, Nat.add_assoc]
  | @done reg body mem condition =>
    have h := placement
    change Occupies program pc
      ([.jz reg (pc + 1 + body.size + 1)] ++ body.compile jumpReg (pc + 1) ++ [.jz jumpReg pc]) at h
    simp only [List.append_assoc] at h
    rw [run_jump_zero h.left condition]
    simp [Code.size, Nat.add_assoc]
  | @iterate reg body start mid finish t u condition one jump rest ih₁ ih₂ =>
    have h := placement
    change Occupies program pc
      ([.jz reg (pc + 1 + body.size + 1)] ++ body.compile jumpReg (pc + 1) ++ [.jz jumpReg pc]) at h
    simp only [List.append_assoc] at h
    rw [run_add_steps, run_jump_nonzero h.left condition, run_add_steps]
    rw [ih₁ (pc + 1) h.right.left, run_add_steps]
    have hj := h.right.right
    simp only [List.length_cons, List.length_nil, Code.compile_length] at hj
    rw [run_jump_zero hj jump]
    exact ih₂ _ placement

theorem Executes.halts {jumpReg : ℕ} {code : Code} {start finish : Memory} {steps : ℕ}
    (execution : Executes jumpReg code start finish steps) :
    run (code.compile jumpReg 0) ⟨0, start⟩ steps = ⟨code.size, finish⟩ ∧
      IsHalted (code.compile jumpReg 0) ⟨code.size, finish⟩ := by
  refine ⟨?_, ?_⟩
  · simpa using execution.compiled (code.compile jumpReg 0) 0 ⟨[], [], rfl, by simp⟩
  · right
    apply List.getElem?_eq_none
    simp


/-- A uniform bound on the addresses, jump destinations, and immediates in one instruction. -/
def OperandsWithin (limit : ℕ) : Instr → Prop
  | .const i c => i ≤ limit ∧ c ≤ limit
  | .add i j k | .sub i j k => i ≤ limit ∧ j ≤ limit ∧ k ≤ limit
  | .half i j | .load i j | .store i j | .jz i j => i ≤ limit ∧ j ≤ limit
  | .halt => True

private theorem step_cost_of_bounds (program : List Instr) (cfg : Config) (limit : ℕ)
    (hprogram : ∀ instr ∈ program, OperandsWithin limit instr)
    (hmem : ∀ i, cfg.mem i ≤ limit) :
    stepCost program cfg ≤ 1 + 6 * logLen (2 * limit) := by
  have log_bound (v : ℕ) (hv : v ≤ 2 * limit) : logLen v ≤ logLen (2 * limit) :=
    Nat.add_le_add_right (Nat.size_le_size hv) 1
  have log_single (v : ℕ) (hv : v ≤ limit) : logLen v ≤ logLen (2 * limit) :=
    log_bound v (by omega)
  have log_mem (i : ℕ) : logLen (cfg.mem i) ≤ logLen (2 * limit) :=
    log_single _ (hmem i)
  cases h : program[cfg.pc]? with
  | none =>
    simp [stepCost, h]
  | some instr =>
    have hi := hprogram instr (List.mem_of_getElem? h)
    cases instr with
    | const i c =>
      obtain ⟨hi, hc⟩ := hi
      have h₁ := log_single i hi
      have h₂ := log_single c hc
      simp only [stepCost, h]
      omega
    | add i j k =>
      obtain ⟨hi, hj, hk⟩ := hi
      have h₁ := log_single i hi
      have h₂ := log_single j hj
      have h₃ := log_single k hk
      have h₄ := log_mem j
      have h₅ := log_mem k
      have h₆ := log_bound (cfg.mem j + cfg.mem k) (by have := hmem j; have := hmem k; omega)
      simp only [stepCost, h]
      omega
    | sub i j k =>
      obtain ⟨hi, hj, hk⟩ := hi
      have h₁ := log_single i hi
      have h₂ := log_single j hj
      have h₃ := log_single k hk
      have h₄ := log_mem j
      have h₅ := log_mem k
      have h₆ := log_single (cfg.mem j - cfg.mem k) ((Nat.sub_le _ _).trans (hmem j))
      simp only [stepCost, h]
      omega
    | half i j =>
      obtain ⟨hi, hj⟩ := hi
      have h₁ := log_single i hi
      have h₂ := log_single j hj
      have h₃ := log_mem j
      have h₄ := log_single (cfg.mem j / 2) ((Nat.div_le_self _ _).trans (hmem j))
      simp only [stepCost, h]
      omega
    | load i j =>
      obtain ⟨hi, hj⟩ := hi
      have h₁ := log_single i hi
      have h₂ := log_single j hj
      have h₃ := log_mem j
      have h₄ := log_mem (cfg.mem j)
      simp only [stepCost, h]
      omega
    | store i j =>
      obtain ⟨hi, hj⟩ := hi
      have h₁ := log_single i hi
      have h₂ := log_single j hj
      have h₃ := log_mem i
      have h₄ := log_mem j
      simp only [stepCost, h]
      omega
    | jz i l =>
      obtain ⟨hi, hl⟩ := hi
      have h₁ := log_single i hi
      have h₂ := log_single l hl
      have h₃ := log_mem i
      simp only [stepCost, h]
      omega
    | halt =>
      simp [stepCost, h]

theorem run_cost_of_bounds (program : List Instr) (cfg : Config) (steps limit : ℕ)
    (hprogram : ∀ instr ∈ program, OperandsWithin limit instr)
    (hmem : ∀ t < steps, ∀ i, (run program cfg t).mem i ≤ limit) :
    runCost program cfg steps ≤ steps * (1 + 6 * logLen (2 * limit)) := by
  induction steps generalizing cfg with
  | zero => simp [runCost]
  | succ steps ih =>
    have hhead := step_cost_of_bounds program cfg limit hprogram (hmem 0 (Nat.zero_lt_succ _))
    have htail := ih (step program cfg) (fun t ht i => hmem (t + 1) (Nat.succ_lt_succ ht) i)
    rw [runCost, Nat.succ_mul]
    exact (Nat.add_le_add hhead htail).trans_eq (Nat.add_comm _ _)


theorem operandsWithin_mono {a b : ℕ} (hle : a ≤ b) (instr : Instr)
    (h : OperandsWithin a instr) : OperandsWithin b instr := by
  cases instr <;> simp only [OperandsWithin] at * <;> omega

private theorem step_mem_bound (program : List Instr) (cfg : Config) (limit : ℕ)
    (hcode : ∀ instr ∈ program, OperandsWithin limit instr)
    (hmem : ∀ i, cfg.mem i ≤ limit) :
    ∀ i, (step program cfg).mem i ≤ 2 * limit := by
  have held (i : ℕ) : cfg.mem i ≤ 2 * limit := by have := hmem i; omega
  have updated (dst v : ℕ) (hv : v ≤ 2 * limit) (i : ℕ) :
      Function.update cfg.mem dst v i ≤ 2 * limit := by
    rw [Function.update_apply]
    split
    · exact hv
    · exact held i
  intro i
  cases h : program[cfg.pc]? with
  | none => simpa [step, h] using held i
  | some instr =>
    have hb := hcode instr (List.mem_of_getElem? h)
    cases instr with
    | const dst val =>
      simp only [step, h]
      exact updated dst val (by have := hb.2; omega) i
    | add dst l r =>
      simp only [step, h]
      exact updated dst _ (by have := hmem l; have := hmem r; omega) i
    | sub dst l r =>
      simp only [step, h]
      exact updated dst _ ((Nat.sub_le _ _).trans (held l)) i
    | half dst src =>
      simp only [step, h]
      exact updated dst _ ((Nat.div_le_self _ _).trans (held src)) i
    | load dst src =>
      simp only [step, h]
      exact updated dst _ (held (cfg.mem src)) i
    | store dst src =>
      simp only [step, h]
      exact updated _ _ (held src) i
    | jz reg _ =>
      by_cases hz : cfg.mem reg = 0 <;> simpa [step, h, hz] using held i
    | halt => simpa [step, h] using held i

theorem run_mem_pow_bound (program : List Instr) (cfg : Config) (steps bits : ℕ)
    (hcode : ∀ instr ∈ program, OperandsWithin (2^bits) instr)
    (hmem : ∀ i, cfg.mem i ≤ 2^bits) :
    ∀ i, (run program cfg steps).mem i ≤ 2^(bits + steps) := by
  induction steps generalizing cfg bits with
  | zero => simpa [run] using hmem
  | succ steps ih =>
    have hnext : ∀ i, (step program cfg).mem i ≤ 2^(bits + 1) := by
      rw [pow_succ']
      exact step_mem_bound program cfg _ hcode hmem
    have hle : 2 ^ bits ≤ (2 : ℕ) ^ (bits + 1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hs := ih (step program cfg) (bits + 1)
      (fun instr hin => operandsWithin_mono hle instr (hcode instr hin)) hnext
    have he : bits + 1 + steps = bits + (steps + 1) := by omega
    simpa only [run, he] using hs

/-- Any run with a polynomial instruction bound has polynomial logarithmic time when its initial
memory and the program operands have polynomial bit bounds. An addition can at most double the
maximum value in each step. -/
theorem run_cost_of_steps (program : List Instr) (cfg : Config) (steps bits : ℕ)
    (hcode : ∀ instr ∈ program, OperandsWithin (2^bits) instr)
    (hmem : ∀ i, cfg.mem i ≤ 2^bits) :
    runCost program cfg steps ≤ steps * (1 + 6 * (bits + steps + 3)) := by
  have hle : 2 ^ bits ≤ (2 : ℕ) ^ (bits + steps) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hg (t : ℕ) (ht : t < steps) (i : ℕ) :
      (run program cfg t).mem i ≤ 2^(bits + steps) :=
    (run_mem_pow_bound program cfg t bits hcode hmem i).trans
      (Nat.pow_le_pow_right (by decide) (by omega))
  have hc := run_cost_of_bounds program cfg steps (2^(bits + steps))
    (fun instr hin => operandsWithin_mono hle instr (hcode instr hin)) hg
  rwa [← pow_succ', logLen, Nat.size_pow] at hc


theorem runCost_add_steps (program : List Instr) (cfg : Config) (t u : ℕ) :
    runCost program cfg (t + u) =
      runCost program cfg t + runCost program (run program cfg t) u := by
  induction t generalizing cfg with
  | zero => simp [run, runCost]
  | succ t ih => simp only [Nat.succ_add, runCost, run, ih, Nat.add_assoc]

/-- Starting each iteration with bounded words makes the logarithmic cost proportional to
the number of iterations, even when the loop's measure is exponential. -/
theorem Executes.while_with_cost {program : List Instr} {pc jumpReg reg bits maxSteps : ℕ}
    {body : Code} (placement : Occupies program pc ((Code.whileNonzero reg body).compile jumpReg pc))
    (hcode : ∀ instr ∈ program, OperandsWithin (2^bits) instr)
    (Inv : Memory → Prop) (measure : Memory → ℕ)
    (hword : ∀ mem, Inv mem → ∀ i, mem i ≤ 2^bits)
    (hbody : ∀ mem, Inv mem → mem reg ≠ 0 →
      ∃ next t, Executes jumpReg body mem next t ∧ Inv next ∧ next jumpReg = 0 ∧
        measure next < measure mem ∧ t ≤ maxSteps)
    (start : Memory) (hstart : Inv start) :
    let allowance := 1 + 6*(bits+maxSteps+5)
    ∃ finish t, Executes jumpReg (.whileNonzero reg body) start finish t ∧
      Inv finish ∧ finish reg = 0 ∧
      runCost program ⟨pc, start⟩ t ≤ (measure start * (maxSteps+2) + 1) * allowance := by
  let allowance := 1 + 6*(bits+maxSteps+5)
  change ∃ finish t, Executes jumpReg (.whileNonzero reg body) start finish t ∧
    Inv finish ∧ finish reg = 0 ∧
    runCost program ⟨pc, start⟩ t ≤ (measure start * (maxSteps+2) + 1) * allowance
  have segment (mem : Memory) (hm : Inv mem) (t : ℕ) (ht : t ≤ maxSteps+2) :
      runCost program ⟨pc, mem⟩ t ≤ t*allowance := by
    have h := run_cost_of_steps program ⟨pc, mem⟩ t bits hcode (hword mem hm)
    exact h.trans (Nat.mul_le_mul_left t (by dsimp [allowance]; omega))
  have placed := placement
  change Occupies program pc
    ([.jz reg (pc+1+body.size+1)] ++ body.compile jumpReg (pc+1) ++ [.jz jumpReg pc]) at placed
  simp only [List.append_assoc] at placed
  have bodyPlacement : Occupies program (pc+1) (body.compile jumpReg (pc+1)) := placed.right.left
  have back : Occupies program (pc+1+body.size) [.jz jumpReg pc] := by
    simpa only [List.length_cons, List.length_nil, Nat.zero_add, Code.compile_length] using placed.right.right
  have loop (k : ℕ) : ∀ mem, measure mem = k → Inv mem →
      ∃ finish t, Executes jumpReg (.whileNonzero reg body) mem finish t ∧
        Inv finish ∧ finish reg = 0 ∧
        runCost program ⟨pc, mem⟩ t ≤ (k*(maxSteps+2)+1)*allowance := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro mem hmeasure hm
      by_cases hz : mem reg = 0
      · refine ⟨mem, 1, .done hz, hm, hz, (segment mem hm 1 (by omega)).trans ?_⟩
        exact Nat.mul_le_mul_right _ (Nat.le_add_left 1 _)
      · obtain ⟨next, t, hb, hnext, hjump, hsmall, ht⟩ := hbody mem hm hz
        rw [hmeasure] at hsmall
        obtain ⟨last, u, hrest, hlast, hguard, hu⟩ := ih _ hsmall next rfl hnext
        have cycle : run program ⟨pc, mem⟩ (1+(t+1)) = ⟨pc, next⟩ := by
          rw [run_add_steps, run_jump_nonzero placed.left hz, run_add_steps,
            hb.compiled _ (pc+1) bodyPlacement, run_jump_zero back hjump]
        refine ⟨last, 1+(t+(1+u)), .iterate hz hb hjump hrest, hlast, hguard, ?_⟩
        rw [show 1+(t+(1+u)) = (1+(t+1))+u by omega, runCost_add_steps, cycle]
        have hs : 1+(t+1) ≤ maxSteps+2 := by omega
        calc
          _ ≤ (maxSteps+2)*allowance + (measure next*(maxSteps+2)+1)*allowance :=
            Nat.add_le_add ((segment _ hm _ hs).trans (Nat.mul_le_mul_right _ hs)) hu
          _ = ((measure next+1)*(maxSteps+2)+1)*allowance := by ring
          _ ≤ _ := Nat.mul_le_mul_right _ (Nat.add_le_add_right
            (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hsmall)) _)
  exact loop _ start rfl hstart

end CountingLinExt33.RAM

namespace CountingLinExt33.RAM

open MinrankTW

private structure MemoryBound where
  addresses : Finset ℕ
  values : ℕ → ℕ
  zero_off : ∀ i, i ∉ addresses → values i = 0

private def MemoryBound.bits (b : MemoryBound) : ℕ :=
  ∑ i ∈ b.addresses, (logLen i + logLen (b.values i))

private def MemoryBound.write (b : MemoryBound) (a v : ℕ) : MemoryBound where
  addresses := insert a b.addresses
  values := Function.update b.values a (max (b.values a) v)
  zero_off i hi := by
    simp only [Finset.mem_insert, not_or] at hi
    rw [Function.update_of_ne hi.1]
    exact b.zero_off i hi.2

private theorem MemoryBound.le_write (b : MemoryBound) (a v i : ℕ) :
    b.values i ≤ (b.write a v).values i := by
  by_cases h : i = a
  · subst i
    simp [MemoryBound.write]
  · simp [MemoryBound.write, Function.update_of_ne h]

private theorem MemoryBound.write_covers (b : MemoryBound) (mem : ℕ → ℕ)
    (hmem : ∀ i, mem i ≤ b.values i) (a v i : ℕ) :
    Function.update mem a v i ≤ (b.write a v).values i := by
  by_cases h : i = a
  · subst i
    simp [MemoryBound.write]
  · simpa [MemoryBound.write, Function.update_of_ne h] using hmem i

private theorem MemoryBound.write_bits (b : MemoryBound) (a v : ℕ) :
    (b.write a v).bits ≤ b.bits + (logLen a + logLen v) := by
  classical
  let old (i : ℕ) := logLen i + logLen (b.values i)
  let new (i : ℕ) := logLen i + logLen ((b.write a v).values i)
  have hoff (i : ℕ) (hi : i ≠ a) : new i = old i := by
    simp [new, old, MemoryBound.write, Function.update_of_ne hi]
  have hon : new a = logLen a + logLen (max (b.values a) v) := by
    simp [new, MemoryBound.write]
  change (∑ i ∈ insert a b.addresses, new i) ≤ (∑ i ∈ b.addresses, old i) + _
  by_cases ha : a ∈ b.addresses
  · rw [Finset.insert_eq_of_mem ha, ← Finset.add_sum_erase _ new ha,
      ← Finset.add_sum_erase _ old ha]
    have hs : (∑ i ∈ b.addresses.erase a, new i) =
        ∑ i ∈ b.addresses.erase a, old i :=
      Finset.sum_congr rfl (fun i hi => hoff i (Finset.ne_of_mem_erase hi))
    rw [hs, hon]
    have hm : logLen (max (b.values a) v) ≤ logLen (b.values a) + logLen v := by
      rcases le_total (b.values a) v with h | h
      · rw [max_eq_right h]
        omega
      · rw [max_eq_left h]
        omega
    dsimp [old]
    omega
  · rw [Finset.sum_insert ha, hon, b.zero_off a ha, zero_max]
    have hs : (∑ i ∈ b.addresses, new i) = ∑ i ∈ b.addresses, old i :=
      Finset.sum_congr rfl (fun i hi => hoff i (fun h => ha (h ▸ hi)))
    rw [hs, Nat.add_comm]

private theorem step_memory_bound (prog : List Instr) (cfg : Config) (b : MemoryBound)
    (hb : ∀ i, cfg.mem i ≤ b.values i) :
    ∃ b' : MemoryBound, (∀ i, b.values i ≤ b'.values i) ∧
      (∀ i, (step prog cfg).mem i ≤ b'.values i) ∧
      b'.bits ≤ b.bits + stepCost prog cfg := by
  have fixed (hs : step prog cfg = cfg) :
      ∃ b' : MemoryBound, (∀ i, b.values i ≤ b'.values i) ∧
        (∀ i, (step prog cfg).mem i ≤ b'.values i) ∧
        b'.bits ≤ b.bits + stepCost prog cfg :=
    ⟨b, fun _ => le_rfl, hs.symm ▸ hb, Nat.le_add_right _ _⟩
  have same (hs : (step prog cfg).mem = cfg.mem) :
      ∃ b' : MemoryBound, (∀ i, b.values i ≤ b'.values i) ∧
        (∀ i, (step prog cfg).mem i ≤ b'.values i) ∧
        b'.bits ≤ b.bits + stepCost prog cfg :=
    ⟨b, fun _ => le_rfl, hs.symm ▸ hb, Nat.le_add_right _ _⟩
  have changed (a v : ℕ) (hs : (step prog cfg).mem = Function.update cfg.mem a v)
      (hc : logLen a + logLen v ≤ stepCost prog cfg) :
      ∃ b' : MemoryBound, (∀ i, b.values i ≤ b'.values i) ∧
        (∀ i, (step prog cfg).mem i ≤ b'.values i) ∧
        b'.bits ≤ b.bits + stepCost prog cfg :=
    ⟨b.write a v, b.le_write a v, hs.symm ▸ b.write_covers cfg.mem hb a v,
      (b.write_bits a v).trans (Nat.add_le_add_left hc _)⟩
  cases h : prog[cfg.pc]? with
  | none => exact fixed (by simp [step, h])
  | some instr =>
    cases instr with
    | const a v =>
      exact changed a v (by simp [step, h]) (by simp [stepCost, h])
    | add a i j =>
      exact changed a (cfg.mem i + cfg.mem j)
        (by simp [step, h]) (by simp [stepCost, h]; omega)
    | sub a i j =>
      exact changed a (cfg.mem i - cfg.mem j)
        (by simp [step, h]) (by simp [stepCost, h]; omega)
    | half a i =>
      exact changed a (cfg.mem i / 2)
        (by simp [step, h]) (by simp [stepCost, h]; omega)
    | load a i =>
      exact changed a (cfg.mem (cfg.mem i))
        (by simp [step, h]) (by simp [stepCost, h]; omega)
    | store a i =>
      exact changed (cfg.mem a) (cfg.mem i) (by simp [step, h]) (by simp [stepCost, h])
    | jz i dest => exact same (by by_cases hi : cfg.mem i = 0 <;> simp [step, h, hi])
    | halt => exact fixed (by simp [step, h])

private theorem run_memory_bound (prog : List Instr) (steps : ℕ) (cfg : Config)
    (b : MemoryBound) (hb : ∀ i, cfg.mem i ≤ b.values i) :
    ∃ b' : MemoryBound, (∀ i, b.values i ≤ b'.values i) ∧
      (∀ t ≤ steps, ∀ i, (run prog cfg t).mem i ≤ b'.values i) ∧
      b'.bits ≤ b.bits + runCost prog cfg steps := by
  induction steps generalizing cfg b with
  | zero =>
    refine ⟨b, fun _ => le_rfl, ?_, by simp [runCost]⟩
    intro t ht
    obtain rfl : t = 0 := Nat.eq_zero_of_le_zero ht
    exact hb
  | succ steps ih =>
    obtain ⟨b₁, hle₁, hb₁, hbits₁⟩ := step_memory_bound prog cfg b hb
    obtain ⟨b₂, hle₂, hb₂, hbits₂⟩ := ih (step prog cfg) b₁ hb₁
    refine ⟨b₂, fun i => (hle₁ i).trans (hle₂ i), ?_, ?_⟩
    · intro t ht i
      cases t with
      | zero => exact (hb i).trans ((hle₁ i).trans (hle₂ i))
      | succ t => exact hb₂ t (Nat.le_of_succ_le_succ ht) i
    · simp only [runCost]
      omega

private theorem run_stays_halted (prog : List Instr) (cfg : Config)
    (h : IsHalted prog cfg) (t : ℕ) : run prog cfg t = cfg := by
  have hs : step prog cfg = cfg := by
    rcases h with h | h <;> simp [step, h]
  induction t with
  | zero => rfl
  | succ t ih => rw [run, hs, ih]

private theorem space_from_run_cost (prog : List Instr) (mem : ℕ → ℕ) (t : ℕ)
    (b : MemoryBound) (hb : ∀ i, mem i ≤ b.values i)
    (halted : IsHalted prog (run prog ⟨0, mem⟩ t)) :
    SpaceWithin prog mem (b.bits + runCost prog ⟨0, mem⟩ t) := by
  obtain ⟨b', _, hrange, hbits⟩ := run_memory_bound prog t ⟨0, mem⟩ b hb
  have hall (k i : ℕ) : (run prog ⟨0, mem⟩ k).mem i ≤ b'.values i := by
    by_cases h : k ≤ t
    · exact hrange k h i
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt (Nat.lt_of_not_ge h))
      rw [hd, run_add_steps, run_stays_halted prog _ halted]
      exact hrange t le_rfl i
  refine ⟨b'.addresses, b'.values, ?_, hall, hbits⟩
  intro k i hmem
  by_contra hi
  exact hmem (Nat.eq_zero_of_le_zero (b'.zero_off i hi ▸ hall k i))

private def inputMemoryBound (input : List ℕ) : MemoryBound where
  addresses := Finset.range input.length
  values := inputMem input
  zero_off _i hi :=
    List.getD_eq_default _ _ (Nat.le_of_not_gt (fun h => hi (Finset.mem_range.2 h)))

/-- The input's initial memory representation, before any instruction is executed. -/
def initialBits (input : List ℕ) : ℕ := (inputMemoryBound input).bits

theorem initialBits_le (input : List ℕ) (len bound : ℕ) (hlen : input.length ≤ len)
    (hval : ∀ i, inputMem input i ≤ bound) :
    initialBits input ≤ input.length * (logLen len + logLen bound) := by
  unfold initialBits inputMemoryBound MemoryBound.bits
  calc
    _ ≤ ∑ _i ∈ Finset.range input.length, (logLen len + logLen bound) := by
      apply Finset.sum_le_sum
      intro i hi
      have haddr : i ≤ len := (Nat.le_of_lt (Finset.mem_range.1 hi)).trans hlen
      exact Nat.add_le_add (Nat.add_le_add_right (Nat.size_le_size haddr) 1)
        (Nat.add_le_add_right (Nat.size_le_size (hval i)) 1)
    _ = _ := by simp

/-- The time account also covers workspace once the initial input bits are charged. -/
theorem runsWithin_of_budget (program : List Instr) (input : List ℕ) (limit : ℝ)
    (Q : Memory → Prop) (t : ℕ)
    (hhalt : IsHalted program (run program ⟨0, inputMem input⟩ t))
    (hout : Q (run program ⟨0, inputMem input⟩ t).mem)
    (hbudget : ((initialBits input + runCost program ⟨0, inputMem input⟩ t : ℕ) : ℝ) ≤ limit) :
    RunsWithin program input limit Q := by
  have hfloor : initialBits input + runCost program ⟨0, inputMem input⟩ t ≤ ⌊limit⌋₊ :=
    Nat.le_floor hbudget
  refine ⟨⟨t, hhalt, by omega, hout⟩, ?_⟩
  obtain ⟨s, b, hsupport, hvalues, hspace⟩ :=
    space_from_run_cost program (inputMem input) t (inputMemoryBound input) (fun _ => le_rfl) hhalt
  exact ⟨s, b, hsupport, hvalues, hspace.trans hfloor⟩

theorem Executes.runsWithin {jumpReg : ℕ} {code : Code} {input : List ℕ}
    {out : Memory} {t : ℕ} (h : Executes jumpReg code (inputMem input) out t)
    (limit : ℝ) (Q : Memory → Prop) (hout : Q out)
    (hb : ((initialBits input + runCost (code.compile jumpReg 0) ⟨0, inputMem input⟩ t : ℕ) : ℝ)
      ≤ limit) : RunsWithin (code.compile jumpReg 0) input limit Q := by
  obtain ⟨hrun, hhalt⟩ := h.halts
  exact runsWithin_of_budget _ _ _ _ t (hrun.symm ▸ hhalt) (hrun.symm ▸ hout) hb

private def operandTotal : Instr → ℕ
  | .const a b | .half a b | .load a b | .store a b | .jz a b => a+b
  | .add a b c | .sub a b c => a+b+c
  | .halt => 0

theorem operand_bound_exists (program : List Instr) :
    ∃ k, ∀ instr ∈ program, OperandsWithin k instr := by
  induction program with
  | nil => exact ⟨0, by simp⟩
  | cons instr tail ih =>
    obtain ⟨k, hk⟩ := ih
    have hInstr : OperandsWithin (operandTotal instr) instr := by
      cases instr <;> simp only [operandTotal, OperandsWithin] <;> omega
    refine ⟨max (operandTotal instr) k, fun i hi => ?_⟩
    rcases List.mem_cons.1 hi with rfl | h
    · exact operandsWithin_mono (le_max_left _ _) _ hInstr
    · exact operandsWithin_mono (le_max_right _ _) _ (hk _ h)

theorem logLen_le_succ (n : ℕ) : logLen n ≤ n+1 :=
  Nat.add_le_add_right ((Nat.size_le).2 n.lt_two_pow_self) 1

/-- For fixed code, a polynomial instruction count gives polynomial time and space on
quadratically sized inputs whose entries are at most (n+1). -/
theorem polynomial_runsWithin_of_steps (program : List Instr) (c d : ℕ) :
    ∃ c' d', ∀ n (input : List ℕ) (Q : Memory → Prop) t,
      input.length ≤ 2 * (n+1)^2 → (∀ i, inputMem input i ≤ n+1) →
      t ≤ c * (n+1)^d → IsHalted program (run program ⟨0, inputMem input⟩ t) →
      Q (run program ⟨0, inputMem input⟩ t).mem →
      RunsWithin program input (polyBound c' d' n) Q := by
  obtain ⟨k, hcode⟩ := operand_bound_exists program
  let e := max d 1
  let C := 1 + 6*(k+c+4)
  let D := max 4 (e+e)
  refine ⟨10+c*C, D, ?_⟩
  intro n input Q t hlen hval ht hhalt hout
  let a := n+1
  let p := a^e
  let bits := k+a
  have ha : 0 < a := Nat.succ_pos _
  have ha2 : a ≤ a^2 := by
    simpa only [pow_one] using (Nat.pow_le_pow_right ha (show 1 ≤ 2 by decide))
  have oneA2 : 1 ≤ a^2 := (Nat.succ_le_of_lt ha).trans ha2
  have haP : a ≤ p := by
    simpa only [p, pow_one] using (Nat.pow_le_pow_right ha (le_max_right d 1))
  have oneP : 1 ≤ p := (Nat.succ_le_of_lt ha).trans haP
  have htp : t ≤ c*p := ht.trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_right ha (le_max_left d 1)))
  have hK : k ≤ 2^bits := (Nat.le_add_right k a).trans bits.lt_two_pow_self.le
  have hA : a ≤ 2^bits := (Nat.le_add_left a k).trans bits.lt_two_pow_self.le
  have hcost := run_cost_of_steps program ⟨0, inputMem input⟩ t bits
    (fun instr hi => operandsWithin_mono hK _ (hcode instr hi)) (fun i => (hval i).trans hA)
  have hinput : initialBits input ≤ 10*a^4 := calc
    _ ≤ input.length * (logLen (2*a^2) + logLen a) := initialBits_le input _ _ hlen hval
    _ ≤ 2*a^2 * ((2*a^2+1) + (a+1)) :=
      Nat.mul_le_mul hlen (Nat.add_le_add (logLen_le_succ _) (logLen_le_succ _))
    _ ≤ 2*a^2 * (5*a^2) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring
  have hkP : k ≤ k*p := by simpa using Nat.mul_le_mul_left k oneP
  have h3P : 3 ≤ 3*p := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left 3 oneP
  have hsum : bits + t + 3 ≤ (k+c+4)*p := by
    dsimp [bits]
    rw [Nat.add_mul, Nat.add_mul, show 4*p = p + 3*p by ring]
    omega
  have hf : 1 + 6*(bits+t+3) ≤ C*p := calc
    _ ≤ p + 6*((k+c+4)*p) := Nat.add_le_add oneP (Nat.mul_le_mul_left _ hsum)
    _ = C*p := by dsimp [C]; ring
  have htime : runCost program ⟨0, inputMem input⟩ t ≤ c*C*a^(e+e) := calc
    _ ≤ t * (1 + 6*(bits+t+3)) := hcost
    _ ≤ (c*p)*(C*p) := Nat.mul_le_mul htp hf
    _ = _ := by simp only [p, pow_add]; ring
  apply runsWithin_of_budget program input _ Q t hhalt hout
  have hfull : initialBits input + runCost program ⟨0, inputMem input⟩ t ≤
      (10+c*C)*a^D := calc
    _ ≤ 10*a^4 + c*C*a^(e+e) := Nat.add_le_add hinput htime
    _ ≤ 10*a^D + c*C*a^D := Nat.add_le_add
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right ha (le_max_left _ _)))
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right ha (le_max_right _ _)))
    _ = _ := by ring
  unfold polyBound
  dsimp [a] at hfull
  exact_mod_cast hfull

end CountingLinExt33.RAM

namespace CountingLinExt33.IdealMachine

open RAM CountingLinExt33.Main

namespace Reg

abbrev input := 0
abbrev vertices := 1
abbrev one := 2
abbrev jump := 3
abbrev inputLength := 4
abbrev matrix := 5
abbrev buffer := 6
abbrev counts := 7
abbrev queue := 8
abbrev remaining := 9
abbrev index := 10
abbrev pointer := 11
abbrev value := 12
abbrev quotient := 13
abbrev twice := 14
abbrev stride := 15
abbrev pivot := 16
abbrev pivotLeft := 17
abbrev rowLeft := 18
abbrev rowOffset := 19
abbrev pivotOffset := 20
abbrev toPivot := 21
abbrev fromPivot := 22
abbrev oldEdge := 23
abbrev head := 24
abbrev tail := 25
abbrev mask := 26
abbrev count := 27
abbrev bit := 28
abbrev power := 29
abbrev restMask := 30
abbrev child := 31
abbrev permitted := 32
abbrev trial := 33
abbrev maskLimit := 34
abbrev closed := 35
abbrev childCount := 36
abbrev queued := 37

end Reg

def registerCount : ℕ := 38

def block (commands : List Code) : Code := commands.foldr Code.seq .skip

abbrev set (dst value : ℕ) : Code := .op (.const dst value)
abbrev add (dst left right : ℕ) : Code := .op (.add dst left right)
abbrev sub (dst left right : ℕ) : Code := .op (.sub dst left right)
abbrev load (dst address : ℕ) : Code := .op (.load dst address)
abbrev store (address src : ℕ) : Code := .op (.store address src)

def copy (dst src : ℕ) : Code := add dst src Reg.jump
def advance (reg : ℕ) : Code := add reg reg Reg.one
def decrease (reg : ℕ) : Code := sub reg reg Reg.one

def readBit (src dst : ℕ) : Code := .linear [
  .half Reg.quotient src,
  .add Reg.twice Reg.quotient Reg.quotient,
  .sub dst src Reg.twice,
  .add src Reg.quotient Reg.jump
]


/-- Splitting a word exposes its low bit and leaves the remaining bits in the source. -/
theorem readBit_correct (mem : Memory) (src dst : ℕ)
    (hsrc : src ≠ Reg.quotient ∧ src ≠ Reg.twice ∧ src ≠ Reg.jump ∧ src ≠ dst)
    (hdst : dst ≠ Reg.quotient ∧ dst ≠ Reg.twice ∧ dst ≠ Reg.jump)
    (hz : mem Reg.jump = 0) :
    ∃ out : Memory, Executes Reg.jump (readBit src dst) mem out 4 ∧
      out src = mem src / 2 ∧ out dst = mem src % 2 ∧
      ∀ i, i ≠ src → i ≠ dst → i ≠ Reg.quotient → i ≠ Reg.twice → out i = mem i := by
  unfold readBit
  refine ⟨_, Executes.linear _ _ _, ?_⟩
  simp only [List.foldl_cons, List.foldl_nil, Operation.apply]
  have hsd : dst ≠ src := Ne.symm hsrc.2.2.2
  have hqd : Reg.quotient ≠ dst := Ne.symm hdst.1
  have hjd : Reg.jump ≠ dst := Ne.symm hdst.2.2
  simp [Function.update_of_ne, hz, hsrc.1, hsrc.2.1, hsd, hqd, hjd]
  refine ⟨by omega, ?_⟩
  intro i hs hd hq ht
  simp [Function.update_of_ne, hs, hd, hq, ht]


private def packOps (registers : List ℕ) : List Operation :=
  registers.flatMap fun reg => [
    .add Reg.input Reg.input Reg.input,
    .add Reg.input Reg.input reg
  ]

private def packedValue (mem : Memory) (registers : List ℕ) : ℕ :=
  (registers.map mem).foldl (fun word bit => word + word + bit) (mem Reg.input)

private theorem pack_effect (reg : List ℕ) (mem : Memory) (h : Reg.input ∉ reg) :
    (packOps reg).foldl Operation.apply mem =
      Function.update mem Reg.input (packedValue mem reg) := by
  induction reg generalizing mem with
  | nil => simp [packOps, packedValue]
  | cons i rest ih =>
    have hi : i ≠ Reg.input := fun e => h (e ▸ List.mem_cons_self)
    have hrest : Reg.input ∉ rest := fun hmem => h (List.mem_cons_of_mem _ hmem)
    let word := mem Reg.input + mem Reg.input + mem i
    let mid := Function.update mem Reg.input word
    have hmap : rest.map mid = rest.map mem := by
      apply List.map_congr_left
      intro j hj
      have hj' : j ≠ Reg.input := fun e => hrest (e ▸ hj)
      simp [mid, Function.update_of_ne hj']
    simp only [packOps, List.flatMap_cons, List.cons_append, List.nil_append,
      List.foldl_cons, Operation.apply, Function.update_self, Function.update_of_ne hi,
      Function.update_idem]
    change (packOps rest).foldl Operation.apply mid =
      Function.update mem Reg.input (packedValue mem (i :: rest))
    have hp : packedValue mid rest = packedValue mem (i :: rest) := by
      unfold packedValue
      rw [hmap, List.map_cons, List.foldl_cons]
      simp [mid, word]
    rw [ih mid hrest, hp]
    simp [mid, Function.update_idem]

private theorem pack_exec (registers : List ℕ) (mem : Memory) (h : Reg.input ∉ registers) :
    Executes Reg.jump (.linear (packOps registers)) mem
      (Function.update mem Reg.input (packedValue mem registers)) (2 * registers.length) := by
  have hlen : (packOps registers).length = 2 * registers.length := by
    simp [packOps, List.length_flatMap, Nat.mul_comm]
  simpa only [pack_effect registers mem h, hlen] using
    Executes.linear Reg.jump (packOps registers) mem

private def prefixIndices (k : ℕ) : List ℕ :=
  (List.range k).map (fun i => i + 1)

@[simp] private theorem prefixIndices_length (k : ℕ) : (prefixIndices k).length = k := by
  simp [prefixIndices]

private theorem input_not_mem_prefix (k : ℕ) : Reg.input ∉ prefixIndices k := by
  simp [prefixIndices, Reg.input]

private theorem packedValue_succ (mem : Memory) (k : ℕ) :
    packedValue mem (prefixIndices (k + 1)) =
      packedValue mem (prefixIndices k) + packedValue mem (prefixIndices k) + mem (k + 1) := by
  unfold packedValue prefixIndices
  rw [List.range_succ, List.map_append, List.map_append, List.foldl_append]
  rfl

private theorem packedValue_mod (mem : Memory) (k : ℕ) (h : mem (k + 1) ≤ 1) :
    packedValue mem (prefixIndices (k + 1)) % 2 = mem (k + 1) := by
  rw [packedValue_succ]
  omega

private theorem packedValue_half (mem : Memory) (k : ℕ) (h : mem (k + 1) ≤ 1) :
    packedValue mem (prefixIndices (k + 1)) / 2 = packedValue mem (prefixIndices k) := by
  rw [packedValue_succ]
  omega

private theorem packedValue_div (mem : Memory) (k : ℕ) (h : ∀ i, 0 < i → mem i ≤ 1) :
    packedValue mem (prefixIndices k) / 2 ^ k = mem Reg.input := by
  induction k with
  | zero => simp [packedValue, prefixIndices]
  | succ k ih =>
    rw [pow_succ', ← Nat.div_div_eq_div_mul, packedValue_half mem k (h _ (by omega)), ih]

private theorem halves_effect (mem : Memory) (reg count : ℕ) :
    (List.replicate count (Operation.half reg reg)).foldl Operation.apply mem =
      Function.update mem reg (mem reg / 2 ^ count) := by
  induction count generalizing mem with
  | zero => simp
  | succ count ih =>
    rw [List.replicate_succ, List.foldl_cons, ih]
    simp only [Operation.apply, Function.update_self, Function.update_idem]
    rw [Nat.div_div_eq_div_mul, pow_succ']

private def initializeHeader : Code := block [
  .linear (packOps (prefixIndices (registerCount - 1))),
  .linear [.const Reg.jump 0, .const Reg.one 1, .add Reg.vertices Reg.input Reg.jump],
  .linear (List.replicate (registerCount - 1) (Operation.half Reg.vertices Reg.vertices))
]

private theorem initializeHeader_correct (mem : Memory) (h : ∀ i, 0 < i → mem i ≤ 1) :
    ∃ out, Executes Reg.jump initializeHeader mem out (3 * registerCount) ∧
      out Reg.input = packedValue mem (prefixIndices (registerCount - 1)) ∧
      out Reg.vertices = mem Reg.input ∧ out Reg.one = 1 ∧ out Reg.jump = 0 ∧
      ∀ i, registerCount ≤ i → out i = mem i := by
  let regs := prefixIndices (registerCount - 1)
  let packed := packedValue mem regs
  let tmp := Function.update mem Reg.input packed
  let ops := [Operation.const Reg.jump 0, .const Reg.one 1, .add Reg.vertices Reg.input Reg.jump]
  let initialized := ops.foldl Operation.apply tmp
  let halves := List.replicate (registerCount - 1) (Operation.half Reg.vertices Reg.vertices)
  let out := halves.foldl Operation.apply initialized
  have hpack := pack_exec regs mem (input_not_mem_prefix _)
  have htail := Executes.seq (Executes.linear Reg.jump halves initialized) (.skip out)
  have hexec := Executes.seq hpack (Executes.seq (Executes.linear Reg.jump ops tmp) htail)
  have hdiv := packedValue_div mem (registerCount - 1) h
  have hout : out = Function.update initialized Reg.vertices (mem Reg.input) := by
    simp [out, halves, halves_effect, initialized, ops, Operation.apply, tmp, packed, regs, hdiv]
  refine ⟨out, ?_, ?_⟩
  · simpa [initializeHeader, block, regs, ops, halves, registerCount] using hexec
  · rw [hout]
    refine ⟨by simp [initialized, ops, Operation.apply, tmp, packed, regs],
      by simp, by simp [initialized, ops, Operation.apply, tmp],
      by simp [initialized, ops, Operation.apply, tmp], ?_⟩
    intro i hi
    have h0 : i ≠ Reg.input := by unfold registerCount Reg.input at *; omega
    have h1 : i ≠ Reg.vertices := by unfold registerCount Reg.vertices at *; omega
    have h2 : i ≠ Reg.one := by unfold registerCount Reg.one at *; omega
    have h3 : i ≠ Reg.jump := by unfold registerCount Reg.jump at *; omega
    simp [initialized, ops, Operation.apply, tmp, Function.update_of_ne, h0, h1, h2, h3]

private def inputLengthStart : List Operation :=
  [.const Reg.inputLength 2, .add Reg.remaining Reg.vertices Reg.jump]

private def inputLengthStep : List Operation :=
  [.add Reg.inputLength Reg.inputLength Reg.vertices, .sub Reg.remaining Reg.remaining Reg.one]

private def computeInputLength : Code :=
  .seq (.linear inputLengthStart) (.whileNonzero Reg.remaining (.linear inputLengthStep))

private theorem computeInputLength_correct (mem : Memory) (hz : mem Reg.jump = 0)
    (hone : mem Reg.one = 1) :
    ∃ out t, Executes Reg.jump computeInputLength mem out t ∧
      out Reg.inputLength = mem Reg.vertices * mem Reg.vertices + 2 ∧
      (∀ i, i ≠ Reg.inputLength → i ≠ Reg.remaining → out i = mem i) ∧
      t ≤ 4 * mem Reg.vertices + 3 := by
  let n := mem Reg.vertices
  let Inv (s : Memory) : Prop :=
    s Reg.remaining ≤ n ∧ s Reg.inputLength = (n - s Reg.remaining) * n + 2 ∧
      ∀ i, i ≠ Reg.inputLength → i ≠ Reg.remaining → s i = mem i
  let init := inputLengthStart.foldl Operation.apply mem
  have hi : init Reg.remaining = n := by simp [init, inputLengthStart, Operation.apply, hz, n]
  have hinv : Inv init := by
    refine ⟨hi.le, ?_, ?_⟩
    · rw [hi]
      simp [init, inputLengthStart, Operation.apply]
    · intro i hm hr
      simp [init, inputLengthStart, Operation.apply, Function.update_of_ne, hm, hr]
  have hb (s : Memory) (hs : Inv s) (hr : s Reg.remaining ≠ 0) :
      ∃ out t, Executes Reg.jump (.linear inputLengthStep) s out t ∧ Inv out ∧
        out Reg.jump = 0 ∧ out Reg.remaining < s Reg.remaining ∧ t ≤ 2 := by
    let out := inputLengthStep.foldl Operation.apply s
    have hone' : s Reg.one = 1 := (hs.2.2 _ (by decide) (by decide)).trans hone
    have hn' : s Reg.vertices = n := hs.2.2 _ (by decide) (by decide)
    have hrem : out Reg.remaining = s Reg.remaining - 1 := by
      simp [out, inputLengthStep, Operation.apply, hone']
    have hframe (i : ℕ) (hm : i ≠ Reg.inputLength) (hr : i ≠ Reg.remaining) :
        out i = mem i := by
      simpa [out, inputLengthStep, Operation.apply, Function.update_of_ne, hm, hr] using hs.2.2 i hm hr
    refine ⟨out, 2, Executes.linear _ _ _, ⟨?_, ?_, hframe⟩, ?_, ?_, le_rfl⟩
    · rw [hrem]
      exact (Nat.sub_le _ _).trans hs.1
    · have hd : n - (s Reg.remaining - 1) = n - s Reg.remaining + 1 := by
        have := hs.1
        omega
      rw [hrem, hd, Nat.succ_mul]
      simp [out, inputLengthStep, Operation.apply, hs.2.1, hn', Nat.add_comm]
      omega
    · exact (hframe _ (by decide) (by decide)).trans hz
    · rw [hrem]
      omega
  obtain ⟨out, t, hloop, ho, hdone, htime⟩ :=
    Executes.while_bounded Reg.jump Reg.remaining (.linear inputLengthStep) Inv
      (fun s => s Reg.remaining) 2 hb init hinv
  refine ⟨out, 2+t, .seq (Executes.linear _ _ _) hloop, ?_, ho.2.2, ?_⟩
  · simpa [hdone, n] using ho.2.1
  · change t ≤ init Reg.remaining * (2 + 2) + 1 at htime
    rw [hi] at htime
    dsimp [n] at htime
    omega

private def reserveOps : List Operation := [
  .const Reg.stride registerCount,
  .add Reg.stride Reg.stride Reg.inputLength,
  .add Reg.matrix Reg.stride Reg.jump,
  .add Reg.buffer Reg.matrix Reg.stride,
  .add Reg.counts Reg.buffer Reg.stride
]

private def reserveInput : Code := .linear reserveOps

private theorem reserveInput_correct (mem : Memory) (hz : mem Reg.jump = 0) :
    let base := registerCount + mem Reg.inputLength
    ∃ out, Executes Reg.jump reserveInput mem out 5 ∧
      out Reg.matrix = base ∧ out Reg.buffer = 2 * base ∧ out Reg.counts = 3 * base ∧
      ∀ i, i ≠ Reg.stride → i ≠ Reg.matrix → i ≠ Reg.buffer → i ≠ Reg.counts →
        out i = mem i := by
  let out := reserveOps.foldl Operation.apply mem
  refine ⟨out, Executes.linear _ _ _, ?_, ?_, ?_, ?_⟩
  · simp [out, reserveOps, Operation.apply, hz]
  · simp [out, reserveOps, Operation.apply, hz]
    omega
  · simp [out, reserveOps, Operation.apply, hz]
    omega
  · intro i hStride hMatrix hBuffer hCounts
    simp [out, reserveOps, Operation.apply, Function.update_of_ne, hStride, hMatrix, hBuffer, hCounts]

private def copyTailStart : List Operation :=
  [.const Reg.index registerCount, .sub Reg.remaining Reg.inputLength Reg.index]

private def copyTailStep : List Operation := [
  .load Reg.value Reg.index,
  .add Reg.pointer Reg.matrix Reg.index,
  .store Reg.pointer Reg.value,
  .add Reg.index Reg.index Reg.one,
  .sub Reg.remaining Reg.remaining Reg.one
]

private def copyTail : Code :=
  .seq (.linear copyTailStart) (.whileNonzero Reg.remaining (.linear copyTailStep))

private theorem copyTailStep_effect (mem : Memory)
    (hlarge : registerCount ≤ mem Reg.matrix + mem Reg.index) (hone : mem Reg.one = 1) :
    let dest := mem Reg.matrix + mem Reg.index
    let value := mem (mem Reg.index)
    copyTailStep.foldl Operation.apply mem =
      Function.update
        (Function.update
          (Function.update (Function.update (Function.update mem Reg.value value) Reg.pointer dest)
            dest value)
          Reg.index (mem Reg.index + 1))
        Reg.remaining (mem Reg.remaining - 1) := by
  have hI : Reg.index ≠ mem Reg.matrix + mem Reg.index := by
    unfold registerCount Reg.index at *
    omega
  have hO : Reg.one ≠ mem Reg.matrix + mem Reg.index := by
    unfold registerCount Reg.one at *
    omega
  have hR : Reg.remaining ≠ mem Reg.matrix + mem Reg.index := by
    unfold registerCount Reg.remaining at *
    omega
  simp [copyTailStep, Operation.apply, Function.update_of_ne, hI, hO, hR, hone]

private theorem copyTail_correct (mem : Memory) (hz : mem Reg.jump = 0)
    (hone : mem Reg.one = 1) (hbase : registerCount ≤ mem Reg.matrix)
    (hlen : mem Reg.inputLength ≤ mem Reg.matrix) :
    let base := mem Reg.matrix
    let len := mem Reg.inputLength
    ∃ out t, Executes Reg.jump copyTail mem out t ∧
      (∀ i, registerCount ≤ i → i < len → out (base + i) = mem i) ∧
      (∀ i, i ≠ Reg.remaining → i ≠ Reg.index → i ≠ Reg.pointer → i ≠ Reg.value →
        (i < base + registerCount ∨ base + max len registerCount ≤ i) → out i = mem i) ∧
      t ≤ 7 * len + 3 := by
  let base := mem Reg.matrix
  let len := mem Reg.inputLength
  let last := max len registerCount
  change registerCount ≤ base at hbase
  change len ≤ base at hlen
  have hlast : last ≤ base := max_le hlen hbase
  let frame (s : Memory) (stop : ℕ) :=
    ∀ i, i ≠ Reg.remaining → i ≠ Reg.index → i ≠ Reg.pointer → i ≠ Reg.value →
      (i < base + registerCount ∨ base + stop ≤ i) → s i = mem i
  let Inv (s : Memory) :=
    registerCount ≤ s Reg.index ∧ s Reg.index ≤ last ∧ s Reg.remaining = last - s Reg.index ∧
    (∀ i, registerCount ≤ i → i < s Reg.index → s (base + i) = mem i) ∧ frame s (s Reg.index)
  let start := copyTailStart.foldl Operation.apply mem
  have hstartIndex : start Reg.index = registerCount := by
    simp [start, copyTailStart, Operation.apply]
  have hstartRemaining : start Reg.remaining = len - registerCount := by
    simp [start, copyTailStart, Operation.apply, len]
  have hstartInv : Inv start := by
    refine ⟨hstartIndex.ge, by rw [hstartIndex]; exact le_max_right _ _, ?_, ?_, ?_⟩
    · rw [hstartRemaining, hstartIndex]
      dsimp [last]
      omega
    · intro i hi hlt
      rw [hstartIndex] at hlt
      omega
    · intro i hr hi hp hv _
      simp [start, copyTailStart, Operation.apply, Function.update_of_ne, hi, hr]
  have readFixed (s : Memory) (hs : Inv s) (i : ℕ) (hi : i < registerCount)
      (hr : i ≠ Reg.remaining) (hj : i ≠ Reg.index) (hp : i ≠ Reg.pointer)
      (hv : i ≠ Reg.value) : s i = mem i :=
    hs.2.2.2.2 i hr hj hp hv (Or.inl (by omega))
  have hbody (s : Memory) (hs : Inv s) (hr : s Reg.remaining ≠ 0) :
      ∃ out t, Executes Reg.jump (.linear copyTailStep) s out t ∧ Inv out ∧
        out Reg.jump = 0 ∧ out Reg.remaining < s Reg.remaining ∧ t ≤ 5 := by
    let i := s Reg.index
    have hidx : registerCount ≤ i := hs.1
    have hi : i < last := by have := hs.2.2.1; omega
    have hmatrix : s Reg.matrix = base :=
      readFixed s hs _ (by decide) (by decide) (by decide) (by decide) (by decide)
    have hsOne := (readFixed s hs Reg.one (by decide) (by decide) (by decide)
      (by decide) (by decide)).trans hone
    have hsrc : s i = mem i := by
      refine hs.2.2.2.2 _ ?_ ?_ ?_ ?_ (Or.inl (by omega))
      · unfold registerCount Reg.remaining at *; omega
      · unfold registerCount Reg.index at *; omega
      · unfold registerCount Reg.pointer at *; omega
      · unfold registerCount Reg.value at *; omega
    let out := copyTailStep.foldl Operation.apply s
    have heffect : out =
        Function.update
          (Function.update
            (Function.update (Function.update (Function.update s Reg.value (mem i))
              Reg.pointer (base + i)) (base + i) (mem i))
            Reg.index (i + 1))
          Reg.remaining (s Reg.remaining - 1) := by
      have hh : registerCount ≤ s Reg.matrix + s Reg.index := by
        rw [hmatrix]
        omega
      simpa [out, hmatrix, i, hsrc] using copyTailStep_effect s hh hsOne
    have houtIndex : out Reg.index = i + 1 := by rw [heffect]; simp
    have houtRemaining : out Reg.remaining = s Reg.remaining - 1 := by rw [heffect]; simp
    have hcopyNew (a : ℕ) (ha : base ≤ a) : out a = if a = base + i then mem i else s a := by
      have hr' : a ≠ Reg.remaining := by unfold registerCount Reg.remaining at *; omega
      have hi' : a ≠ Reg.index := by unfold registerCount Reg.index at *; omega
      have hp' : a ≠ Reg.pointer := by unfold registerCount Reg.pointer at *; omega
      have hv' : a ≠ Reg.value := by unfold registerCount Reg.value at *; omega
      rw [heffect]
      simp only [Function.update_of_ne hr', Function.update_of_ne hi']
      by_cases he : a = base + i <;> simp [Function.update_of_ne, hp', hv', he]
    have hOutFrame : frame out (out Reg.index) := by
      intro a hr' hi' hp' hv' ha
      rw [houtIndex] at ha
      have hne : a ≠ base + i := by omega
      have ha' : a < base + registerCount ∨ base + s Reg.index ≤ a := by
        change a < base + registerCount ∨ base + i ≤ a
        omega
      rw [heffect]
      simp [Function.update_of_ne, hr', hi', hp', hv', hne, hs.2.2.2.2 a hr' hi' hp' hv' ha']
    refine ⟨out, 5, Executes.linear _ _ _, ⟨?_, ?_, ?_, ?_, hOutFrame⟩, ?_, ?_, le_rfl⟩
    · rw [houtIndex]; omega
    · rw [houtIndex]; omega
    · rw [houtRemaining, houtIndex]
      have := hs.2.2.1
      change s Reg.remaining - 1 = last - (s Reg.index + 1)
      omega
    · intro j hj hlt
      rw [houtIndex] at hlt
      rw [hcopyNew _ (by omega)]
      by_cases he : j = i
      · subst j; simp
      · simp [he, hs.2.2.2.1 j hj (by change j < i; omega)]
    · exact (hOutFrame _ (by decide) (by decide) (by decide) (by decide)
        (Or.inl (by unfold registerCount Reg.jump; omega))).trans hz
    · rw [houtRemaining]; omega
  obtain ⟨out, t, he, hInv, hzero, htime⟩ :=
    Executes.while_bounded Reg.jump Reg.remaining (.linear copyTailStep) Inv
      (fun s => s Reg.remaining) 5 hbody start hstartInv
  have hend : out Reg.index = last := by
    have := hInv.2.1
    have := hInv.2.2.1
    omega
  refine ⟨out, 2 + t, .seq (Executes.linear _ _ _) he, ?_, ?_, ?_⟩
  · intro i hi hlt
    exact hInv.2.2.2.1 i hi (by rw [hend]; exact hlt.trans_le (le_max_left _ _))
  · simpa [hend, frame, last] using hInv.2.2.2.2
  · change t ≤ start Reg.remaining * (5 + 2) + 1 at htime
    rw [hstartRemaining] at htime
    omega

private def restoreOps (i : ℕ) : List Operation :=
  [.const Reg.pointer i, .add Reg.pointer Reg.matrix Reg.pointer, .store Reg.pointer Reg.bit]

private def restoreOne (i : ℕ) : Code :=
  .seq (readBit Reg.input Reg.bit) (.linear (restoreOps i))

private def restorePrefix (k : ℕ) : Code :=
  block ((List.range k).reverse.map fun i => restoreOne (i + 1))

private theorem restorePrefix_succ (k : ℕ) :
    restorePrefix (k + 1) = .seq (restoreOne (k + 1)) (restorePrefix k) := by
  simp [restorePrefix, List.range_succ, block]

private theorem restoreOne_correct (mem : Memory) (i : ℕ) (hz : mem Reg.jump = 0)
    (hbase : registerCount ≤ mem Reg.matrix) :
    ∃ out, Executes Reg.jump (restoreOne i) mem out 7 ∧
      out Reg.input = mem Reg.input / 2 ∧
      out (mem Reg.matrix + i) = mem Reg.input % 2 ∧
      ∀ a, a ≠ Reg.input → a ≠ Reg.bit → a ≠ Reg.pointer → a ≠ Reg.quotient →
        a ≠ Reg.twice → a ≠ mem Reg.matrix + i → out a = mem a := by
  obtain ⟨mid, he, hinput, hbit, hframe⟩ :=
    readBit_correct mem Reg.input Reg.bit (by decide) (by decide) hz
  let out := (restoreOps i).foldl Operation.apply mid
  have hmatrix : mid Reg.matrix = mem Reg.matrix :=
    hframe _ (by decide) (by decide) (by decide) (by decide)
  have hlarge : registerCount ≤ mem Reg.matrix + i := by omega
  have h0 : Reg.input ≠ mem Reg.matrix + i := by unfold registerCount Reg.input at *; omega
  have heffect :
      out = Function.update
        (Function.update mid Reg.pointer (mem Reg.matrix + i))
        (mem Reg.matrix + i) (mem Reg.input % 2) := by
    simp [out, restoreOps, Operation.apply, hmatrix, hbit, Function.update_idem]
  refine ⟨out, .seq he (Executes.linear _ _ _), ?_, ?_, ?_⟩
  · rw [heffect]
    simp [h0, Function.update_of_ne, hinput]
  · rw [heffect]
    simp
  · intro a hI hB hP hQ hT hD
    rw [heffect]
    simp [Function.update_of_ne, hP, hD, hframe a hI hB hQ hT]

private theorem restorePrefix_correct (source : Memory) (hbits : ∀ i, 0 < i → source i ≤ 1)
    (k : ℕ) (mem : Memory) (hz : mem Reg.jump = 0) (hbase : registerCount ≤ mem Reg.matrix)
    (hpack : mem Reg.input = packedValue source (prefixIndices k)) :
    ∃ out, Executes Reg.jump (restorePrefix k) mem out (7*k) ∧
      out Reg.input = source Reg.input ∧
      (∀ i, 0 < i → i ≤ k → out (mem Reg.matrix + i) = source i) ∧
      ∀ i, i ≠ Reg.input → i ≠ Reg.bit → i ≠ Reg.pointer → i ≠ Reg.quotient →
        i ≠ Reg.twice → (i ≤ mem Reg.matrix ∨ mem Reg.matrix + k < i) → out i = mem i := by
  induction k generalizing mem with
  | zero =>
    refine ⟨mem, ?_, ?_, ?_, fun _ _ _ _ _ _ _ => rfl⟩
    · exact .skip mem
    · simpa [packedValue, prefixIndices] using hpack
    · omega
  | succ k ih =>
    obtain ⟨mid, hstep, hhalf, hbit, hframe⟩ := restoreOne_correct mem (k+1) hz hbase
    have hlarge : registerCount ≤ mem Reg.matrix + (k+1) := by omega
    have hz' : mid Reg.jump = 0 := by
      rw [hframe _ (by decide) (by decide) (by decide) (by decide) (by decide)
        (by unfold registerCount Reg.jump at *; omega)]
      exact hz
    have hmatrix : mid Reg.matrix = mem Reg.matrix :=
      hframe _ (by decide) (by decide) (by decide) (by decide) (by decide)
        (by
          change 38 ≤ mem Reg.matrix at hbase
          change 5 ≠ mem Reg.matrix + (k + 1)
          omega)
    have hmidPack : mid Reg.input = packedValue source (prefixIndices k) := by
      rw [hhalf, hpack, packedValue_half _ _ (hbits _ (by omega))]
    obtain ⟨out, hrest, hn, hvalues, hrestFrame⟩ :=
      ih mid hz' (hmatrix.symm ▸ hbase) hmidPack
    refine ⟨out, ?_, hn, ?_, ?_⟩
    · rw [restorePrefix_succ]
      convert Executes.seq hstep hrest using 1
      omega
    · intro i hi hle
      by_cases he : i ≤ k
      · simpa [hmatrix] using hvalues i hi he
      · have hi' : i = k+1 := by omega
        subst i
        let addr := mem Reg.matrix + (k+1)
        change out addr = source (k+1)
        have hAddr : out addr = mid addr := by
          refine hrestFrame _ ?_ ?_ ?_ ?_ ?_ (Or.inr (by rw [hmatrix]; dsimp [addr]; omega))
          all_goals unfold registerCount Reg.input Reg.bit Reg.pointer Reg.quotient Reg.twice at *
          all_goals change 38 ≤ addr at hlarge
          all_goals omega
        rw [hAddr]
        change mid (mem Reg.matrix + (k+1)) = _
        rw [hbit, hpack, packedValue_mod _ _ (hbits _ (by omega))]
    · intro i hi hb hp hq ht hloc
      have hloc' : i ≤ mid Reg.matrix ∨ mid Reg.matrix + k < i := by rw [hmatrix]; omega
      exact (hrestFrame i hi hb hp hq ht hloc').trans (hframe i hi hb hp hq ht (by omega))

private def readTagOps : List Operation :=
  [.add Reg.pointer Reg.matrix Reg.one, .load Reg.closed Reg.pointer]

private def readTag : Code := .linear readTagOps

private theorem readTag_correct (mem : Memory) (hone : mem Reg.one = 1)
    (hbase : registerCount ≤ mem Reg.matrix) :
    ∃ out, Executes Reg.jump readTag mem out 2 ∧
      out Reg.closed = mem (mem Reg.matrix + 1) ∧
      ∀ i, i ≠ Reg.pointer → i ≠ Reg.closed → out i = mem i := by
  let out := readTagOps.foldl Operation.apply mem
  refine ⟨out, Executes.linear _ _ _, ?_, ?_⟩
  · have hne : mem Reg.matrix + 1 ≠ Reg.pointer := by
      change 38 ≤ mem Reg.matrix at hbase
      change mem Reg.matrix + 1 ≠ 11
      omega
    simp [out, readTagOps, Operation.apply, hone, Function.update_of_ne hne]
  · intro i hp hc
    simp [out, readTagOps, Operation.apply, Function.update_of_ne, hp, hc]

/-- Preserve the low input cells while freeing the fixed working registers. -/
def prepareInput : Code := block [
  initializeHeader,
  computeInputLength,
  reserveInput,
  copyTail,
  restorePrefix (registerCount - 1),
  readTag
]

/-- The working registers and the relocated matrix after reading the input. -/
structure PreparedInput (source out : Memory) : Prop where
  vertices : out Reg.vertices = source Reg.input
  one : out Reg.one = 1
  jump : out Reg.jump = 0
  length : out Reg.inputLength = source Reg.input * source Reg.input + 2
  matrix : out Reg.matrix = registerCount + out Reg.inputLength
  buffer : out Reg.buffer = 2 * out Reg.matrix
  counts : out Reg.counts = 3 * out Reg.matrix
  closed : out Reg.closed = source 1
  copied : ∀ i, 0 < i → i < out Reg.inputLength → out (out Reg.matrix + i) = source i
  frame : ∀ i, 2 * out Reg.matrix ≤ i → out i = source i

theorem prepareInput_correct (source : Memory) (hbits : ∀ i, 0 < i → source i ≤ 1) :
    ∃ out t, Executes Reg.jump prepareInput source out t ∧ PreparedInput source out ∧
      t ≤ 400 + 4 * source Reg.input + 7 * (source Reg.input * source Reg.input + 2) := by
  let n := source Reg.input
  let len := n * n + 2
  let base := registerCount + len
  obtain ⟨header, hheader, hpacked, hn, hone, hjump, hHeaderFrame⟩ :=
    initializeHeader_correct source hbits
  obtain ⟨sized, ts, hsizeRun, hlen, hSizeFrame, hSizeTime⟩ :=
    computeInputLength_correct header hjump hone
  have hsizedLen : sized Reg.inputLength = len := by rw [hlen, hn]
  have hsizeJump := (hSizeFrame Reg.jump (by decide) (by decide)).trans hjump
  obtain ⟨reserved, hResRun, hmatrix, hbuffer, hcounts, hResFrame⟩ :=
    reserveInput_correct sized hsizeJump
  have hbase : reserved Reg.matrix = base := by rw [hmatrix, hsizedLen]
  have hreservedLen := (hResFrame Reg.inputLength (by decide) (by decide) (by decide)
    (by decide)).trans hsizedLen
  have hreservedJump := (hResFrame Reg.jump (by decide) (by decide) (by decide)
    (by decide)).trans hsizeJump
  have hreservedOne := (hResFrame Reg.one (by decide) (by decide) (by decide) (by decide)).trans
    ((hSizeFrame Reg.one (by decide) (by decide)).trans hone)
  have hreservePacked := (hResFrame Reg.input (by decide) (by decide) (by decide) (by decide)).trans
    ((hSizeFrame Reg.input (by decide) (by decide)).trans hpacked)
  have hbaseLower : registerCount ≤ base := by dsimp [base]; omega
  obtain ⟨copied, tc, hCopyRun, hCopied, hCopyFrame, hCopyTime⟩ := copyTail_correct reserved
    hreservedJump hreservedOne (by rw [hbase]; exact hbaseLower)
    (by rw [hbase, hreservedLen]; dsimp [base]; omega)
  have htailKeep (i : ℕ) (hi : i ≤ 7) : copied i = reserved i := by
    apply hCopyFrame i <;> unfold Reg.remaining Reg.index Reg.pointer Reg.value registerCount at *
    all_goals omega
  have hcopyBase : copied Reg.matrix = base := (htailKeep _ (by decide)).trans hbase
  have hcopyJump := (htailKeep Reg.jump (by decide)).trans hreservedJump
  have hcopyPack := (htailKeep Reg.input (by decide)).trans hreservePacked
  obtain ⟨restored, hRestoreRun, _, hRestored, hRestoreFrame⟩ :=
    restorePrefix_correct source hbits (registerCount - 1) copied hcopyJump
      (by rw [hcopyBase]; exact hbaseLower) hcopyPack
  have hrestoreKeep (i : ℕ) (hi : 1 ≤ i ∧ i ≤ 7) : restored i = copied i := by
    apply hRestoreFrame i
    · unfold Reg.input; omega
    · unfold Reg.bit; omega
    · unfold Reg.pointer; omega
    · unfold Reg.quotient; omega
    · unfold Reg.twice; omega
    · rw [hcopyBase]; exact Or.inl (by unfold registerCount at hbaseLower; omega)
  have hrestoreOne := (hrestoreKeep Reg.one (by decide)).trans
    ((htailKeep _ (by decide)).trans hreservedOne)
  obtain ⟨out, hTagRun, hTag, hTagFrame⟩ := readTag_correct restored hrestoreOne (by rw [hrestoreKeep _ (by decide), hcopyBase]; exact hbaseLower)
  have hf : ∀ i, 1 ≤ i ∧ i ≤ 7 → out i = reserved i := by
    intro i hi
    have hp : i ≠ Reg.pointer := by unfold Reg.pointer; omega
    have hc : i ≠ Reg.closed := by unfold Reg.closed; omega
    exact (hTagFrame i hp hc).trans ((hrestoreKeep i hi).trans (htailKeep i hi.2))
  have houtMatrix : out Reg.matrix = base := (hf _ (by decide)).trans hbase
  have houtLen : out Reg.inputLength = len := (hf _ (by decide)).trans hreservedLen
  have hrestBase : restored Reg.matrix = base := (hrestoreKeep _ (by decide)).trans hcopyBase
  have hbeforeCopy (i : ℕ) (hi : registerCount ≤ i) : reserved i = source i := by
    have h1 : i ≠ Reg.stride := by unfold registerCount Reg.stride at *; omega
    have h2 : i ≠ Reg.matrix := by unfold registerCount Reg.matrix at *; omega
    have h3 : i ≠ Reg.buffer := by unfold registerCount Reg.buffer at *; omega
    have h4 : i ≠ Reg.counts := by unfold registerCount Reg.counts at *; omega
    have h5 : i ≠ Reg.inputLength := by unfold registerCount Reg.inputLength at *; omega
    have h6 : i ≠ Reg.remaining := by unfold registerCount Reg.remaining at *; omega
    exact (hResFrame i h1 h2 h3 h4).trans ((hSizeFrame i h5 h6).trans (hHeaderFrame i hi))
  have hafterRestore (i : ℕ) (hi : registerCount ≤ i)
      (haddr : base + (registerCount - 1) < i) : out i = copied i := by
    have h1 : i ≠ Reg.pointer := by unfold registerCount Reg.pointer at *; omega
    have h2 : i ≠ Reg.closed := by unfold registerCount Reg.closed at *; omega
    refine (hTagFrame i h1 h2).trans (hRestoreFrame i ?_ ?_ h1 ?_ ?_ (Or.inr ?_))
    · unfold registerCount Reg.input at *; omega
    · unfold registerCount Reg.bit at *; omega
    · unfold registerCount Reg.quotient at *; omega
    · unfold registerCount Reg.twice at *; omega
    · rw [hcopyBase]; exact haddr
  refine ⟨out, 3 * registerCount + (ts + (5 + (tc + (7 * (registerCount - 1) + (2 + 0))))), ?_, ?_, ?_⟩
  · exact Executes.seq hheader (Executes.seq hsizeRun (Executes.seq hResRun
      (Executes.seq hCopyRun (Executes.seq hRestoreRun (Executes.seq hTagRun (.skip out))))))
  · refine ⟨?_, (hf _ (by decide)).trans hreservedOne, (hf _ (by decide)).trans hreservedJump,
      houtLen, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (hf _ (by decide)).trans
        ((hResFrame _ (by decide) (by decide) (by decide) (by decide)).trans
          ((hSizeFrame _ (by decide) (by decide)).trans hn))
    · rw [houtMatrix, houtLen]
    · rw [hf Reg.buffer (by decide), hbuffer, hsizedLen, houtMatrix]
    · rw [hf Reg.counts (by decide), hcounts, hsizedLen, houtMatrix]
    · rw [hTag, hrestBase]
      simpa [hcopyBase] using hRestored 1 (by decide) (by decide)
    · intro i hpos hlt
      rw [houtMatrix]
      rw [houtLen] at hlt
      by_cases hi : i < registerCount
      · have hp : base + i ≠ Reg.pointer := by unfold registerCount Reg.pointer at *; omega
        have hc : base + i ≠ Reg.closed := by unfold registerCount Reg.closed at *; omega
        rw [hTagFrame _ hp hc]
        simpa [hcopyBase] using hRestored i hpos (by omega)
      · rw [hafterRestore _ (by omega) (by omega)]
        have hCopy := hCopied i (by omega) (by rw [hreservedLen]; exact hlt)
        rw [hbase] at hCopy
        exact hCopy.trans (hbeforeCopy _ (by omega))
    · intro i hi
      rw [houtMatrix] at hi
      have hr : registerCount ≤ i := by omega
      have hc : copied i = reserved i := by
        refine hCopyFrame i ?_ ?_ ?_ ?_ (Or.inr ?_)
        · unfold registerCount Reg.remaining at *; omega
        · unfold registerCount Reg.index at *; omega
        · unfold registerCount Reg.pointer at *; omega
        · unfold registerCount Reg.value at *; omega
        · rw [hbase, hreservedLen]
          have : max len registerCount ≤ base := max_le (by dsimp [base]; omega) hbaseLower
          omega
      exact (hafterRestore i hr (by omega)).trans (hc.trans (hbeforeCopy i hr))
  · rw [hn] at hSizeTime
    rw [hreservedLen] at hCopyTime
    unfold registerCount
    change 3 * 38 + (ts + (5 + (tc + (7 * (38 - 1) + (2 + 0))))) ≤ 400 + 4 * n + 7 * len
    omega

private def bitValue (b : Bool) : ℕ := if b then 1 else 0

private def closureReadOps : List Operation := [
  .add Reg.pointer Reg.matrix Reg.rowOffset,
  .add Reg.pointer Reg.pointer Reg.index,
  .load Reg.oldEdge Reg.pointer,
  .add Reg.pointer Reg.matrix Reg.pivotOffset,
  .add Reg.pointer Reg.pointer Reg.index,
  .load Reg.fromPivot Reg.pointer,
  .add Reg.value Reg.toPivot Reg.fromPivot,
  .sub Reg.value Reg.value Reg.one,
  .add Reg.value Reg.value Reg.oldEdge
]

private def closureWriteOps : List Operation := [
  .add Reg.pointer Reg.buffer Reg.rowOffset,
  .add Reg.pointer Reg.pointer Reg.index,
  .store Reg.pointer Reg.value,
  .add Reg.index Reg.index Reg.one,
  .sub Reg.remaining Reg.remaining Reg.one
]

private def normalizeBit : Code := .ifZero Reg.value .skip (set Reg.value 1)

private theorem normalizeBit_correct (mem : Memory) (hz : mem Reg.jump = 0) :
    ∃ out t, Executes Reg.jump normalizeBit mem out t ∧
      out Reg.value = (if mem Reg.value = 0 then 0 else 1) ∧
      (∀ i, i ≠ Reg.value → out i = mem i) ∧ t ≤ 3 := by
  by_cases hv : mem Reg.value = 0
  · exact ⟨mem, 1, Executes.ifYes hv (.skip mem), by simp [hv], fun _ _ => rfl, by decide⟩
  · let out := Operation.apply mem (.const Reg.value 1)
    have hframe (i : ℕ) (hi : i ≠ Reg.value) : out i = mem i := by
      simp [out, Operation.apply, Function.update_of_ne hi]
    exact ⟨out, 3, Executes.ifNo hv (.op _ _) ((hframe _ (by decide)).trans hz),
      by simp [out, Operation.apply, hv], hframe, le_rfl⟩

private theorem normalize_closure_bit (old toPivot fromPivot : Bool) :
    (if (bitValue toPivot + bitValue fromPivot - 1) + bitValue old = 0 then 0 else 1) =
      bitValue (old || (toPivot && fromPivot)) := by
  cases old <;> cases toPivot <;> cases fromPivot <;> decide

private def closeCell : Code :=
  .seq (.linear closureReadOps) (.seq normalizeBit (.linear closureWriteOps))

private def closureWrites : List ℕ :=
  [Reg.pointer, Reg.oldEdge, Reg.fromPivot, Reg.value, Reg.index, Reg.remaining]

private theorem closeCell_correct (mem : Memory) (old toPivot fromPivot : Bool)
    (hz : mem Reg.jump = 0) (hone : mem Reg.one = 1)
    (hMatrix : registerCount ≤ mem Reg.matrix) (hBuffer : registerCount ≤ mem Reg.buffer)
    (hOld : mem (mem Reg.matrix + mem Reg.rowOffset + mem Reg.index) = bitValue old)
    (hTo : mem Reg.toPivot = bitValue toPivot)
    (hFrom : mem (mem Reg.matrix + mem Reg.pivotOffset + mem Reg.index) = bitValue fromPivot) :
    let dest := mem Reg.buffer + mem Reg.rowOffset + mem Reg.index
    ∃ out t, Executes Reg.jump closeCell mem out t ∧
      out dest = bitValue (old || (toPivot && fromPivot)) ∧
      out Reg.index = mem Reg.index + 1 ∧ out Reg.remaining = mem Reg.remaining - 1 ∧
      (∀ i, i ∉ closureWrites →
        i ≠ dest → out i = mem i) ∧ t ≤ 17 := by
  let read := closureReadOps.foldl Operation.apply mem
  have hOldPtr : mem Reg.matrix + mem Reg.rowOffset + mem Reg.index ≠ Reg.pointer := by
    change 38 ≤ mem Reg.matrix at hMatrix
    change _ ≠ 11
    omega
  have hFromPtr : mem Reg.matrix + mem Reg.pivotOffset + mem Reg.index ≠ Reg.pointer := by
    change 38 ≤ mem Reg.matrix at hMatrix
    change _ ≠ 11
    omega
  have hFromOld : mem Reg.matrix + mem Reg.pivotOffset + mem Reg.index ≠ Reg.oldEdge := by
    change 38 ≤ mem Reg.matrix at hMatrix
    change _ ≠ 23
    omega
  have hread : read Reg.value = (bitValue toPivot + bitValue fromPivot - 1) + bitValue old := by
    simp [read, closureReadOps, Operation.apply, Function.update_of_ne, hOldPtr, hFromPtr,
      hFromOld, hOld, hTo, hFrom, hone, Function.update_idem]
  have hReadKeep (i : ℕ) (hp : i ≠ Reg.pointer) (ho : i ≠ Reg.oldEdge)
      (hf : i ≠ Reg.fromPivot) (hv : i ≠ Reg.value) : read i = mem i := by
    simp [read, closureReadOps, Operation.apply, Function.update_of_ne, hp, ho, hf, hv]
  have hreadJump := (hReadKeep Reg.jump (by decide) (by decide) (by decide) (by decide)).trans hz
  obtain ⟨norm, t, hNormRun, hNormValue, hNormKeep, hNormTime⟩ :=
    normalizeBit_correct read hreadJump
  have hbit : norm Reg.value = bitValue (old || (toPivot && fromPivot)) := by
    rw [hNormValue, hread, normalize_closure_bit]
  have hkeep (i : ℕ) (hp : i ≠ Reg.pointer) (ho : i ≠ Reg.oldEdge)
      (hf : i ≠ Reg.fromPivot) (hv : i ≠ Reg.value) : norm i = mem i :=
    (hNormKeep i hv).trans (hReadKeep i hp ho hf hv)
  have hbuf := hkeep Reg.buffer (by decide) (by decide) (by decide) (by decide)
  have hrow := hkeep Reg.rowOffset (by decide) (by decide) (by decide) (by decide)
  have hindex := hkeep Reg.index (by decide) (by decide) (by decide) (by decide)
  have hremaining := hkeep Reg.remaining (by decide) (by decide) (by decide) (by decide)
  have hOne := (hkeep Reg.one (by decide) (by decide) (by decide) (by decide)).trans hone
  let dest := mem Reg.buffer + mem Reg.rowOffset + mem Reg.index
  have hd : 38 ≤ dest := by change 38 ≤ mem Reg.buffer at hBuffer; dsimp [dest]; omega
  have hdi : Reg.index ≠ dest := by change 10 ≠ dest; omega
  have hdr : Reg.remaining ≠ dest := by change 9 ≠ dest; omega
  have hdo : Reg.one ≠ dest := by change 2 ≠ dest; omega
  let out := closureWriteOps.foldl Operation.apply norm
  have hwrite : out =
      Function.update
        (Function.update
          (Function.update (Function.update norm Reg.pointer dest) dest
            (bitValue (old || (toPivot && fromPivot))))
          Reg.index (mem Reg.index + 1))
        Reg.remaining (mem Reg.remaining - 1) := by
    simp [out, closureWriteOps, Operation.apply, hbuf, hrow, hindex, hremaining, hOne, hbit,
      dest, Function.update_of_ne, hdi, hdr, hdo, Function.update_idem]
  refine ⟨out, 9 + (t + 5), Executes.seq (Executes.linear _ _ _)
    (Executes.seq hNormRun (Executes.linear _ _ _)), ?_, ?_, ?_, ?_, by omega⟩
  · change out dest = _
    rw [hwrite]
    simp [Function.update_of_ne, hdi.symm, hdr.symm]
  · rw [hwrite]
    simp
  · rw [hwrite]
    simp
  · intro i hreg hi
    simp only [closureWrites, List.mem_cons, List.not_mem_nil, or_false, not_or] at hreg
    obtain ⟨hp, ho, hf, hv, hj, hr⟩ := hreg
    change i ≠ dest at hi
    rw [hwrite]
    simp [Function.update_of_ne, hp, hj, hr, hi, hkeep i hp ho hf hv]

private def closeCells : Code := .whileNonzero Reg.remaining closeCell

/-- The inner loop copies the pivot update for one row. Both rows it reads are disjoint from the
destination row. -/
private theorem closeCells_correct (mem : Memory) {n : ℕ} (old fromPivot : Fin n → Bool)
    (toPivot : Bool) (hz : mem Reg.jump = 0) (hone : mem Reg.one = 1)
    (hm : registerCount ≤ mem Reg.matrix) (hb : registerCount ≤ mem Reg.buffer)
    (hi : mem Reg.index = 0) (hr : mem Reg.remaining = n)
    (hTo : mem Reg.toPivot = bitValue toPivot)
    (hOld : ∀ c, mem (mem Reg.matrix + mem Reg.rowOffset + c.val) = bitValue (old c))
    (hFrom : ∀ c, mem (mem Reg.matrix + mem Reg.pivotOffset + c.val) = bitValue (fromPivot c))
    (hDisjoint : ∀ c d : Fin n,
      mem Reg.matrix + mem Reg.rowOffset + c.val ≠ mem Reg.buffer + mem Reg.rowOffset + d.val ∧
      mem Reg.matrix + mem Reg.pivotOffset + c.val ≠ mem Reg.buffer + mem Reg.rowOffset + d.val) :
    let start := mem Reg.buffer + mem Reg.rowOffset
    ∃ out t, Executes Reg.jump closeCells mem out t ∧
      (∀ c : Fin n,
        out (start + c.val) = bitValue (old c || (toPivot && fromPivot c))) ∧
      (∀ a, a ∉ closureWrites → (∀ c : Fin n, a ≠ start + c.val) → out a = mem a) ∧
      t ≤ 19 * n + 1 := by
  let start := mem Reg.buffer + mem Reg.rowOffset
  have hstart : registerCount ≤ start := by dsimp [start]; omega
  let Frame (j : ℕ) (s : Memory) :=
    ∀ a, a ∉ closureWrites → (∀ k < j, a ≠ start + k) → s a = mem a
  let Inv (j : ℕ) (s : Memory) :=
    s Reg.index = j ∧ s Reg.remaining = n - j ∧
      (∀ c : Fin n, c.val < j → s (start + c.val) = bitValue (old c || (toPivot && fromPivot c))) ∧
      Frame j s
  have low (j : ℕ) (s : Memory) (h : Inv j s) (a : ℕ)
      (ha : a < registerCount) (hReg : a ∉ closureWrites) : s a = mem a :=
    h.2.2.2 a hReg (fun _ _ => by omega)
  have step (j : ℕ) (s : Memory) (hj : j < n) (hs : Inv j s) :
      ∃ out t, Executes Reg.jump closeCell s out t ∧
        Inv (j + 1) out ∧ out Reg.jump = 0 ∧ t ≤ 17 := by
    let c : Fin n := ⟨j, hj⟩
    have eqLow (a : ℕ) (ha : a < registerCount) (hReg : a ∉ closureWrites) : s a = mem a :=
      low j s hs a ha hReg
    have hsM := eqLow Reg.matrix (by decide) (by decide)
    have hsB := eqLow Reg.buffer (by decide) (by decide)
    have hsR := eqLow Reg.rowOffset (by decide) (by decide)
    have hsP := eqLow Reg.pivotOffset (by decide) (by decide)
    have hsJ := (eqLow Reg.jump (by decide) (by decide)).trans hz
    have hs1 := (eqLow Reg.one (by decide) (by decide)).trans hone
    have hsTo := (eqLow Reg.toPivot (by decide) (by decide)).trans hTo
    have hsOld : s (s Reg.matrix + s Reg.rowOffset + s Reg.index) = bitValue (old c) := by
      rw [hsM, hsR, hs.1]
      refine (hs.2.2.2 _ ?_ ?_).trans (hOld c)
      · simp [closureWrites, Reg.pointer, Reg.oldEdge, Reg.fromPivot, Reg.value, Reg.index,
          Reg.remaining]
        change 38 ≤ mem Reg.matrix at hm
        omega
      · exact fun k hk => (hDisjoint c ⟨k, hk.trans hj⟩).1
    have hsFrom : s (s Reg.matrix + s Reg.pivotOffset + s Reg.index) = bitValue (fromPivot c) := by
      rw [hsM, hsP, hs.1]
      refine (hs.2.2.2 _ ?_ ?_).trans (hFrom c)
      · simp [closureWrites, Reg.pointer, Reg.oldEdge, Reg.fromPivot, Reg.value, Reg.index,
          Reg.remaining]
        change 38 ≤ mem Reg.matrix at hm
        omega
      · exact fun k hk => (hDisjoint c ⟨k, hk.trans hj⟩).2
    obtain ⟨out, t, he, hWrite, hIndex, hRemaining, hKeep, hTime⟩ :=
      closeCell_correct s (old c) toPivot (fromPivot c) hsJ hs1 (by rw [hsM]; exact hm)
        (by rw [hsB]; exact hb) hsOld hsTo hsFrom
    have hdest : s Reg.buffer + s Reg.rowOffset + s Reg.index = start + j := by
      rw [hsB, hsR, hs.1]
    rw [hdest] at hWrite hKeep
    have keep (a : ℕ) (hReg : a ∉ closureWrites) (ha : a ≠ start + j) : out a = s a :=
      hKeep a hReg ha
    refine ⟨out, t, he, ⟨hIndex.trans (congrArg (· + 1) hs.1), ?_, ?_, ?_⟩,
      (keep _ (by decide) (by unfold Reg.jump registerCount at *; omega)).trans hsJ, hTime⟩
    · rw [hRemaining, hs.2.1]; omega
    · intro col hcol
      by_cases he : col.val = j
      · have hc : col = c := Fin.ext he
        subst col
        exact hWrite
      · have hn : start + col.val ≠ start + j := by omega
        rw [keep _ ?_ hn]
        · exact hs.2.2.1 col (by omega)
        · simp [closureWrites, Reg.pointer, Reg.oldEdge, Reg.fromPivot, Reg.value, Reg.index,
            Reg.remaining]
          change 38 ≤ start at hstart
          omega
    · intro a ha hRange
      exact (keep a ha (hRange j (by omega))).trans
        (hs.2.2.2 a ha (fun k hk => hRange k (by omega)))
  have hInit : Inv 0 mem :=
    ⟨hi, by simpa using hr, fun _ h => by omega, fun _ _ _ => rfl⟩
  obtain ⟨out, t, he, hLast, hTime⟩ :=
    Executes.counted Reg.jump Reg.remaining n 17 closeCell Inv (fun _ _ h => h.2.1)
      step 0 mem (Nat.zero_le _) hInit
  refine ⟨out, t, he, fun c => hLast.2.2.1 c c.isLt, ?_, by simpa [Nat.mul_comm] using hTime⟩
  intro a ha hrange
  exact hLast.2.2.2 a ha (fun k hk => hrange ⟨k, hk⟩)

def matrixAddr {n : ℕ} (base : ℕ) (i j : Fin n) : ℕ :=
  base + (2 + i.val * n + j.val)

private theorem offset_lt {n : ℕ} (i j : Fin n) :
    2 + i.val * n + j.val < n * n + 2 := by
  have hi : i.val * n + j.val < n * n := calc
    _ < i.val * n + n := Nat.add_lt_add_left j.isLt _
    _ = (i.val + 1) * n := by rw [Nat.succ_mul]
    _ ≤ n * n := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt i.isLt)
  omega

theorem matrixAddr_in_block {n : ℕ} (base : ℕ) (i j : Fin n) :
    base ≤ matrixAddr base i j ∧ matrixAddr base i j < base + (n * n + 2) := by
  unfold matrixAddr
  have := offset_lt i j
  omega

private def MatrixAt {n : ℕ} (mem : Memory) (base : ℕ) (m : Fin n → Fin n → Bool) : Prop :=
  ∀ i j, mem (matrixAddr base i j) = bitValue (m i j)

private def SeparateMatrices (n a b : ℕ) : Prop :=
  a + (n * n + 2) ≤ b ∨ b + (n * n + 2) ≤ a

private theorem separate_addr {n a b : ℕ} (h : SeparateMatrices n a b)
    (i j k l : Fin n) : matrixAddr a i j ≠ matrixAddr b k l := by
  have ha := matrixAddr_in_block a i j
  have hb := matrixAddr_in_block b k l
  unfold SeparateMatrices at h
  omega

private theorem separate_swap {n a b : ℕ} (h : SeparateMatrices n a b) :
    SeparateMatrices n b a := h.symm

private def rowStartOps : List Operation := [
  .add Reg.pointer Reg.matrix Reg.rowOffset,
  .add Reg.pointer Reg.pointer Reg.pivot,
  .load Reg.toPivot Reg.pointer,
  .const Reg.index 0,
  .add Reg.remaining Reg.vertices Reg.jump
]

private def rowFinishOps : List Operation := [
  .add Reg.rowOffset Reg.rowOffset Reg.vertices,
  .sub Reg.rowLeft Reg.rowLeft Reg.one
]

private def closeRow : Code :=
  .seq (.linear rowStartOps) (.seq closeCells (.linear rowFinishOps))

private def rowWrites : List ℕ := Reg.rowOffset :: Reg.rowLeft :: Reg.toPivot :: closureWrites

private theorem closureWrites_lt (a : ℕ) (ha : a ∈ closureWrites) : a < registerCount := by
  simp [closureWrites, Reg.pointer, Reg.oldEdge, Reg.fromPivot, Reg.value, Reg.index,
    Reg.remaining] at ha
  change a < 38
  omega

private theorem rowWrites_lt (a : ℕ) (ha : a ∈ rowWrites) : a < registerCount := by
  simp only [rowWrites, List.mem_cons] at ha
  rcases ha with h | h | h | h
  · subst a; decide
  · subst a; decide
  · subst a; decide
  · exact closureWrites_lt _ h

/-- Compute one complete row of a Floyd–Warshall pivot in the other matrix. -/
private theorem closeRow_correct (mem : Memory) {n a b : ℕ} (m : Fin n → Fin n → Bool)
    (r k : Fin n) (ha : registerCount ≤ a) (hb : registerCount ≤ b)
    (hsep : SeparateMatrices n a b) (hmat : MatrixAt mem a m)
    (hA : mem Reg.matrix = a) (hB : mem Reg.buffer = b) (hN : mem Reg.vertices = n)
    (hz : mem Reg.jump = 0) (hone : mem Reg.one = 1) (hK : mem Reg.pivot = k.val)
    (hRow : mem Reg.rowOffset = 2 + r.val * n) (hPivot : mem Reg.pivotOffset = 2 + k.val * n) :
    ∃ out t, Executes Reg.jump closeRow mem out t ∧
      out Reg.rowOffset = 2 + (r.val + 1) * n ∧ out Reg.rowLeft = mem Reg.rowLeft - 1 ∧
      (∀ c, out (matrixAddr b r c) = bitValue (m r c || (m r k && m k c))) ∧
      (∀ i, i ∉ rowWrites → (∀ c, i ≠ matrixAddr b r c) → out i = mem i) ∧
      t ≤ 19 * n + 8 := by
  let start := rowStartOps.foldl Operation.apply mem
  have startKeep (i : ℕ) (hp : i ≠ Reg.pointer) (ht : i ≠ Reg.toPivot)
      (hi : i ≠ Reg.index) (hr : i ≠ Reg.remaining) : start i = mem i := by
    simp [start, rowStartOps, Operation.apply, Function.update_of_ne, hp, ht, hi, hr]
  have startHigh (i : ℕ) (hi : registerCount ≤ i) : start i = mem i := by
    change 38 ≤ i at hi
    exact startKeep i (by change i ≠ 11; omega) (by change i ≠ 21; omega)
      (by change i ≠ 10; omega) (by change i ≠ 9; omega)
  have sA := (startKeep Reg.matrix (by decide) (by decide) (by decide) (by decide)).trans hA
  have sB := (startKeep Reg.buffer (by decide) (by decide) (by decide) (by decide)).trans hB
  have sRow := (startKeep Reg.rowOffset (by decide) (by decide) (by decide) (by decide)).trans hRow
  have sPivot := (startKeep Reg.pivotOffset (by decide) (by decide) (by decide) (by decide)).trans hPivot
  have sJ := (startKeep Reg.jump (by decide) (by decide) (by decide) (by decide)).trans hz
  have sOne := (startKeep Reg.one (by decide) (by decide) (by decide) (by decide)).trans hone
  have sI : start Reg.index = 0 := by simp [start, rowStartOps, Operation.apply]
  have sRem : start Reg.remaining = n := by simp [start, rowStartOps, Operation.apply, hN, hz]
  have sTo : start Reg.toPivot = bitValue (m r k) := by
    have hloc : matrixAddr a r k ≠ Reg.pointer := by
      have := (matrixAddr_in_block a r k).1
      change 38 ≤ a at ha
      change _ ≠ 11
      omega
    have hloc' : a + (2 + (r.val * n + k.val)) ≠ Reg.pointer := by
      simpa only [matrixAddr, Nat.add_assoc] using hloc
    rw [← hmat r k]
    simp [start, rowStartOps, Operation.apply, hA, hRow, hK, Function.update_of_ne,
      hloc', matrixAddr, Nat.add_assoc]
  have sOld (c : Fin n) :
      start (start Reg.matrix + start Reg.rowOffset + c.val) = bitValue (m r c) := by
    have e : start Reg.matrix + start Reg.rowOffset + c.val = matrixAddr a r c := by
      simp [sA, sRow, matrixAddr, Nat.add_assoc]
    rw [e, startHigh _ (ha.trans (matrixAddr_in_block a r c).1)]
    exact hmat r c
  have sFrom (c : Fin n) :
      start (start Reg.matrix + start Reg.pivotOffset + c.val) = bitValue (m k c) := by
    have e : start Reg.matrix + start Reg.pivotOffset + c.val = matrixAddr a k c := by
      simp [sA, sPivot, matrixAddr, Nat.add_assoc]
    rw [e, startHigh _ (ha.trans (matrixAddr_in_block a k c).1)]
    exact hmat k c
  have sSep (c d : Fin n) :
      start Reg.matrix + start Reg.rowOffset + c.val ≠ start Reg.buffer + start Reg.rowOffset + d.val ∧
      start Reg.matrix + start Reg.pivotOffset + c.val ≠ start Reg.buffer + start Reg.rowOffset + d.val := by
    simpa [sA, sB, sRow, sPivot, matrixAddr, Nat.add_assoc] using
      And.intro (separate_addr hsep r c r d) (separate_addr hsep k c r d)
  obtain ⟨mid, t, he, hupdate, hframe, htime⟩ :=
    closeCells_correct start (m r) (m k) (m r k) sJ sOne (by rw [sA]; exact ha)
      (by rw [sB]; exact hb) sI sRem sTo sOld sFrom sSep
  have dest (c : Fin n) : start Reg.buffer + start Reg.rowOffset + c.val = matrixAddr b r c := by
    simp [sB, sRow, matrixAddr, Nat.add_assoc]
  simp only [dest] at hupdate hframe
  have midLow (i : ℕ) (hi : i < registerCount) (hs : i ∉ closureWrites) :
      mid i = start i :=
    hframe i hs (fun c => by have := hb.trans (matrixAddr_in_block b r c).1; omega)
  have mN := (midLow Reg.vertices (by decide) (by decide)).trans
    ((startKeep _ (by decide) (by decide) (by decide) (by decide)).trans hN)
  have mOne := (midLow Reg.one (by decide) (by decide)).trans sOne
  have mRow := (midLow Reg.rowOffset (by decide) (by decide)).trans sRow
  have mLeft := (midLow Reg.rowLeft (by decide) (by decide)).trans
    (startKeep _ (by decide) (by decide) (by decide) (by decide))
  let out := rowFinishOps.foldl Operation.apply mid
  have outKeep (i : ℕ) (hRow : i ≠ Reg.rowOffset) (hLeft : i ≠ Reg.rowLeft) : out i = mid i := by
    simp [out, rowFinishOps, Operation.apply, Function.update_of_ne, hRow, hLeft]
  refine ⟨out, 5 + (t + 2), .seq (Executes.linear _ _ _) (.seq he (Executes.linear _ _ _)),
    ?_, ?_, ?_, ?_, by omega⟩
  · simp [out, rowFinishOps, Operation.apply, mRow, mN, Nat.succ_mul, Nat.add_assoc]
  · simp [out, rowFinishOps, Operation.apply, mLeft, mOne]
  · intro c
    have h := hb.trans (matrixAddr_in_block b r c).1
    change 38 ≤ matrixAddr b r c at h
    rw [outKeep _ (by change _ ≠ 19; omega) (by change _ ≠ 18; omega)]
    exact hupdate c
  · intro i hReg hAddr
    simp only [rowWrites, List.mem_cons, not_or] at hReg
    obtain ⟨hR, hL, hT, hC⟩ := hReg
    have nonScratch (r : ℕ) (hr : r ∈ closureWrites) : i ≠ r := fun h => hC (h.symm ▸ hr)
    exact (outKeep _ hR hL).trans ((hframe i hC hAddr).trans
      (startKeep _ (nonScratch _ (by decide)) hT (nonScratch _ (by decide)) (nonScratch _ (by decide))))

private def pivotUpdate {n : ℕ} (m : Fin n → Fin n → Bool) (k : Fin n) :
    Fin n → Fin n → Bool := fun r c => m r c || (m r k && m k c)

private theorem earlier_matrix_row {n : ℕ} (base : ℕ) (i j r c : Fin n) (h : i.val < r.val) :
    matrixAddr base i j < matrixAddr base r c := by
  have hmul : (i.val + 1) * n ≤ r.val * n :=
    Nat.mul_le_mul_right n (Nat.succ_le_of_lt h)
  rw [Nat.succ_mul] at hmul
  have := j.isLt
  unfold matrixAddr
  omega

private def closeRows : Code := .whileNonzero Reg.rowLeft closeRow

private theorem closeRows_correct (mem : Memory) {n a b : ℕ} (m : Fin n → Fin n → Bool)
    (k : Fin n) (ha : registerCount ≤ a) (hb : registerCount ≤ b)
    (hsep : SeparateMatrices n a b) (hmat : MatrixAt mem a m)
    (hA : mem Reg.matrix = a) (hB : mem Reg.buffer = b) (hN : mem Reg.vertices = n)
    (hz : mem Reg.jump = 0) (hone : mem Reg.one = 1) (hK : mem Reg.pivot = k.val)
    (hRow : mem Reg.rowOffset = 2) (hLeft : mem Reg.rowLeft = n)
    (hPivot : mem Reg.pivotOffset = 2 + k.val * n) :
    ∃ out t, Executes Reg.jump closeRows mem out t ∧ MatrixAt out b (pivotUpdate m k) ∧
      (∀ i, i ∉ rowWrites → (∀ r c : Fin n, i ≠ matrixAddr b r c) → out i = mem i) ∧
      t ≤ n * (19 * n + 10) + 1 := by
  let updated := pivotUpdate m k
  let Frame (j : ℕ) (s : Memory) :=
    ∀ i, i ∉ rowWrites → (∀ (r : Fin n), r.val < j → ∀ c, i ≠ matrixAddr b r c) → s i = mem i
  let Inv (j : ℕ) (s : Memory) :=
    s Reg.rowOffset = 2 + j*n ∧ s Reg.rowLeft = n - j ∧
      (∀ (r : Fin n), r.val < j → ∀ c, s (matrixAddr b r c) = bitValue (updated r c)) ∧
        Frame j s
  have step (j : ℕ) (s : Memory) (hj : j < n) (hs : Inv j s) :
      ∃ out t, Executes Reg.jump closeRow s out t ∧
        Inv (j+1) out ∧ out Reg.jump = 0 ∧ t ≤ 19 * n + 8 := by
    let r : Fin n := ⟨j, hj⟩
    have low (i : ℕ) (hi : i < registerCount) (hReg : i ∉ rowWrites) : s i = mem i :=
      hs.2.2.2 i hReg (fun r _ c => by have := hb.trans (matrixAddr_in_block b r c).1; omega)
    have hsMat : MatrixAt s a m := by
      intro x y
      have hlarge := ha.trans (matrixAddr_in_block a x y).1
      exact (hs.2.2.2 _ (fun h => (not_lt_of_ge hlarge) (rowWrites_lt _ h))
        (fun r _ c => separate_addr hsep x y r c)).trans (hmat x y)
    have hjump := (low Reg.jump (by decide) (by decide)).trans hz
    obtain ⟨out, t, he, hrow, hleft, hupdate, hframe, htime⟩ :=
      closeRow_correct s m r k ha hb hsep hsMat
        ((low _ (by decide) (by decide)).trans hA)
        ((low _ (by decide) (by decide)).trans hB)
        ((low _ (by decide) (by decide)).trans hN) hjump
        ((low _ (by decide) (by decide)).trans hone)
        ((low _ (by decide) (by decide)).trans hK) hs.1
        ((low _ (by decide) (by decide)).trans hPivot)
    have hJ : out Reg.jump = 0 :=
      (hframe _ (by decide) (fun c => by
        have := hb.trans (matrixAddr_in_block b r c).1
        have lowJump : Reg.jump < registerCount := by decide
        omega)).trans hjump
    refine ⟨out, t, he, ⟨hrow, ?_, ?_, ?_⟩, hJ, htime⟩
    · rw [hleft, hs.2.1]
      omega
    · intro x hx c
      by_cases h : x.val = j
      · have he : x = r := Fin.ext h
        subst x
        exact hupdate c
      · have hlt : x.val < j := by omega
        have hlarge := hb.trans (matrixAddr_in_block b x c).1
        exact (hframe _ (fun h => (not_lt_of_ge hlarge) (rowWrites_lt _ h))
          (fun y => (earlier_matrix_row _ x c r y hlt).ne)).trans (hs.2.2.1 x hlt c)
    · intro i hReg hRange
      exact (hframe i hReg (fun c => hRange r (by change j < j+1; omega) c)).trans
        (hs.2.2.2 i hReg (fun r hr c => hRange r (by omega) c))
  have init : Inv 0 mem := ⟨by simpa using hRow, by simpa using hLeft,
    fun _ h => by omega, fun _ _ _ => rfl⟩
  obtain ⟨out, t, he, hend, htime⟩ :=
    Executes.counted Reg.jump Reg.rowLeft n (19*n+8) closeRow Inv
      (fun _ _ h => h.2.1) step 0 mem (Nat.zero_le _) init
  refine ⟨out, t, he, fun r => hend.2.2.1 r r.isLt, ?_, by simpa using htime⟩
  intro i hReg hloc
  exact hend.2.2.2 i hReg (fun r _ c => hloc r c)

/-- The two matrix regions and the fixed registers used by the pivot loops. -/
structure MatrixWorkspace (n : ℕ) (mem : Memory) : Prop where
  vertices : mem Reg.vertices = n
  one : mem Reg.one = 1
  jump : mem Reg.jump = 0
  matrixLow : registerCount ≤ mem Reg.matrix
  bufferLow : registerCount ≤ mem Reg.buffer
  separated : SeparateMatrices n (mem Reg.matrix) (mem Reg.buffer)
  matrixFits : mem Reg.matrix + (n*n+2) ≤ mem Reg.counts
  bufferFits : mem Reg.buffer + (n*n+2) ≤ mem Reg.counts

private def pivotStartOps : List Operation :=
  [.const Reg.rowOffset 2, .add Reg.rowLeft Reg.vertices Reg.jump]

private def pivotFinishOps : List Operation := [
  .add Reg.value Reg.matrix Reg.jump,
  .add Reg.matrix Reg.buffer Reg.jump,
  .add Reg.buffer Reg.value Reg.jump,
  .add Reg.pivot Reg.pivot Reg.one,
  .add Reg.pivotOffset Reg.pivotOffset Reg.vertices,
  .sub Reg.pivotLeft Reg.pivotLeft Reg.one
]

private def closePivot : Code :=
  .seq (.linear pivotStartOps) (.seq closeRows (.linear pivotFinishOps))

private theorem closePivot_correct (mem : Memory) {n : ℕ} (m : Fin n → Fin n → Bool)
    (k : Fin n) (hw : MatrixWorkspace n mem) (hmat : MatrixAt mem (mem Reg.matrix) m)
    (hk : mem Reg.pivot = k.val) (hoff : mem Reg.pivotOffset = 2 + k.val * n) :
    ∃ out t, Executes Reg.jump closePivot mem out t ∧ MatrixWorkspace n out ∧
      MatrixAt out (out Reg.matrix) (pivotUpdate m k) ∧
      out Reg.pivot = mem Reg.pivot + 1 ∧ out Reg.pivotOffset = 2 + (k.val+1)*n ∧
      out Reg.pivotLeft = mem Reg.pivotLeft - 1 ∧ out Reg.counts = mem Reg.counts ∧
      (∀ i, mem Reg.counts ≤ i → out i = mem i) ∧ t ≤ n * (19*n+10) + 9 := by
  let start := pivotStartOps.foldl Operation.apply mem
  have keepStart (i : ℕ) (hr : i ≠ Reg.rowOffset) (hl : i ≠ Reg.rowLeft) :
      start i = mem i := by
    simp [start, pivotStartOps, Operation.apply, Function.update_of_ne, hr, hl]
  have hinitRow : start Reg.rowOffset = 2 := by simp [start, pivotStartOps, Operation.apply]
  have hinitLeft : start Reg.rowLeft = n := by
    simp [start, pivotStartOps, Operation.apply, hw.vertices, hw.jump]
  have hstartMat : MatrixAt start (mem Reg.matrix) m := by
    intro i j
    have hlo := hw.matrixLow.trans (matrixAddr_in_block (mem Reg.matrix) i j).1
    change 38 ≤ matrixAddr (mem Reg.matrix) i j at hlo
    rw [keepStart _ (by change _ ≠ 19; omega) (by change _ ≠ 18; omega)]
    exact hmat i j
  obtain ⟨mid, t, he, hnew, hframe, htime⟩ :=
    closeRows_correct start m k hw.matrixLow hw.bufferLow hw.separated hstartMat
      (keepStart _ (by decide) (by decide)) (keepStart _ (by decide) (by decide))
      ((keepStart _ (by decide) (by decide)).trans hw.vertices)
      ((keepStart _ (by decide) (by decide)).trans hw.jump)
      ((keepStart _ (by decide) (by decide)).trans hw.one)
      ((keepStart _ (by decide) (by decide)).trans hk) hinitRow hinitLeft
      ((keepStart _ (by decide) (by decide)).trans hoff)
  have midLow (i : ℕ) (hi : i < registerCount) (hr : i ∉ rowWrites)
      (ho : i ≠ Reg.rowOffset) (hl : i ≠ Reg.rowLeft) : mid i = mem i :=
    (hframe i hr (fun r c => by
      have := hw.bufferLow.trans (matrixAddr_in_block (mem Reg.buffer) r c).1
      omega)).trans (keepStart i ho hl)
  have mA := midLow Reg.matrix (by decide) (by decide) (by decide) (by decide)
  have mB := midLow Reg.buffer (by decide) (by decide) (by decide) (by decide)
  have mJ := (midLow Reg.jump (by decide) (by decide) (by decide) (by decide)).trans hw.jump
  have mOne := (midLow Reg.one (by decide) (by decide) (by decide) (by decide)).trans hw.one
  have mN := (midLow Reg.vertices (by decide) (by decide) (by decide) (by decide)).trans hw.vertices
  have mK := midLow Reg.pivot (by decide) (by decide) (by decide) (by decide)
  have mOff := (midLow Reg.pivotOffset (by decide) (by decide) (by decide) (by decide)).trans hoff
  have mLeft := midLow Reg.pivotLeft (by decide) (by decide) (by decide) (by decide)
  have mCounts := midLow Reg.counts (by decide) (by decide) (by decide) (by decide)
  let out := pivotFinishOps.foldl Operation.apply mid
  have outMat : out Reg.matrix = mem Reg.buffer := by
    simp [out, pivotFinishOps, Operation.apply, mJ, mB]
  have outBuf : out Reg.buffer = mem Reg.matrix := by
    simp [out, pivotFinishOps, Operation.apply, mJ, mA]
  have outCounts : out Reg.counts = mem Reg.counts := by
    simp [out, pivotFinishOps, Operation.apply, mCounts]
  have outHigh (i : ℕ) (hi : registerCount ≤ i) : out i = mid i := by
    change 38 ≤ i at hi
    have hv : i ≠ Reg.value := by change i ≠ 12; omega
    have hm : i ≠ Reg.matrix := by change i ≠ 5; omega
    have hb : i ≠ Reg.buffer := by change i ≠ 6; omega
    have hp : i ≠ Reg.pivot := by change i ≠ 16; omega
    have ho : i ≠ Reg.pivotOffset := by change i ≠ 20; omega
    have hl : i ≠ Reg.pivotLeft := by change i ≠ 17; omega
    simp [out, pivotFinishOps, Operation.apply, Function.update_of_ne, hv, hm, hb, hp, ho, hl]
  have outWork : MatrixWorkspace n out := by
    refine ⟨?_, ?_, ?_, outMat.symm ▸ hw.bufferLow, outBuf.symm ▸ hw.matrixLow, ?_, ?_, ?_⟩
    · simp [out, pivotFinishOps, Operation.apply, mN]
    · simp [out, pivotFinishOps, Operation.apply, mOne]
    · simp [out, pivotFinishOps, Operation.apply, mJ]
    · rw [outMat, outBuf]
      exact separate_swap hw.separated
    · rw [outMat, outCounts]
      exact hw.bufferFits
    · rw [outBuf, outCounts]
      exact hw.matrixFits
  refine ⟨out, 2 + (t + 6), .seq (Executes.linear _ _ _) (.seq he (Executes.linear _ _ _)),
    outWork, ?_, ?_, ?_, ?_, outCounts, ?_, by omega⟩
  · rw [outMat]
    intro r c
    rw [outHigh _ (hw.bufferLow.trans (matrixAddr_in_block (mem Reg.buffer) r c).1)]
    exact hnew r c
  · simp [out, pivotFinishOps, Operation.apply, mK, mOne]
  · simp [out, pivotFinishOps, Operation.apply, mOff, mN, Nat.succ_mul, Nat.add_assoc]
  · simp [out, pivotFinishOps, Operation.apply, mLeft, mOne]
  · intro i hi
    have large : registerCount ≤ i := hw.bufferLow.trans (by have := hw.bufferFits; omega)
    have hnot : i ∉ rowWrites := fun h => (not_lt_of_ge large) (rowWrites_lt i h)
    have haddr (r c : Fin n) : i ≠ matrixAddr (mem Reg.buffer) r c := by
      have := (matrixAddr_in_block (mem Reg.buffer) r c).2
      have := hw.bufferFits
      omega
    rw [outHigh _ large, hframe _ hnot haddr, keepStart _]
    · change 38 ≤ i at large; change i ≠ 19; omega
    · change 38 ≤ i at large; change i ≠ 18; omega

private theorem order_input_length {n : ℕ} (a : OrderInput n) :
    (encodeOrder a).length = n * n + 2 := by
  simp [encodeOrder, List.length_flatMap, Nat.add_comm]
  omega

private theorem input_mem_zero {n : ℕ} (a : OrderInput n) :
    inputMem (encodeOrder a) 0 = n := rfl

private theorem input_mem_bit {n : ℕ} (a : OrderInput n) (i : ℕ) (hi : 0 < i) :
    inputMem (encodeOrder a) i ≤ 1 := by
  cases i with
  | zero => omega
  | succ i =>
    let tail : List ℕ := (if a.closed then 1 else 0) ::
      (List.finRange n).flatMap (fun x => (List.finRange n).map (fun y => if a.edge x y then 1 else 0))
    change tail.getD i 0 ≤ 1
    by_cases hb : i < tail.length
    · rw [List.getD_eq_getElem _ _ hb]
      have hm : tail[i] ∈ tail := List.getElem_mem hb
      rcases List.mem_cons.1 hm with hm | hm
      · rw [hm]
        split <;> decide
      · obtain ⟨x, _, h⟩ := List.mem_flatMap.1 hm
        obtain ⟨y, _, he⟩ := List.mem_map.1 h
        rw [← he]
        split <;> decide
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt hb)]
      decide

private theorem getD_row_major {α β : Type} (xs : List α) (row : α → List β) (width : ℕ)
    (hwidth : ∀ x ∈ xs, (row x).length = width) (fallback : β)
    (i j : ℕ) (hi : i < xs.length) (hj : j < width) :
    (xs.flatMap row).getD (i * width + j) fallback = (row xs[i]).getD j fallback := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    have hx := hwidth x (by simp)
    rw [List.flatMap_cons]
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      exact List.getD_append _ _ _ _ (by rwa [hx])
    | succ i =>
      have hi' : i < xs.length := Nat.lt_of_succ_lt_succ hi
      have hstart : (row x).length ≤ (i+1) * width + j := by
        rw [hx, Nat.succ_mul]
        omega
      rw [List.getD_append_right _ _ _ _ hstart]
      have he : (i+1) * width + j - (row x).length = i * width + j := by
        rw [hx, Nat.succ_mul]
        omega
      rw [he]
      exact ih (fun y hy => hwidth y (List.mem_cons_of_mem _ hy)) i hi'

private theorem input_mem_edge {n : ℕ} (a : OrderInput n) (i j : Fin n) :
    inputMem (encodeOrder a) (2 + i.val * n + j.val) = if a.edge i j then 1 else 0 := by
  let row (x : Fin n) := (List.finRange n).map (fun y => if a.edge x y then (1 : ℕ) else 0)
  change ([n, if a.closed then 1 else 0] ++ (List.finRange n).flatMap row).getD
    (2 + i.val * n + j.val) 0 = _
  rw [List.getD_append_right _ _ _ _ (by simp; omega)]
  have hindex : 2 + i.val * n + j.val - ([n, if a.closed then 1 else 0] : List ℕ).length
      = i.val * n + j.val := by simp; omega
  rw [hindex]
  have hi : i.val < (List.finRange n).length := by simp
  rw [getD_row_major _ row n (fun x _ => by simp [row]) 0 _ _ hi j.isLt]
  have hrow : (List.finRange n)[i.val] = i := Fin.ext (by simp [List.getElem_finRange])
  rw [hrow, List.getD_eq_getElem _ _ (by simp [row])]
  change ((List.finRange n).map (fun y => if a.edge i y then (1 : ℕ) else 0))[j.val] = _
  simp only [List.getElem_map]
  have hcol : (List.finRange n)[j.val]'(by simp) = j := Fin.ext (by simp [List.getElem_finRange])
  rw [hcol]

private theorem input_mem_tag {n : ℕ} (a : OrderInput n) :
    inputMem (encodeOrder a) 1 = (if a.closed then 1 else 0) := rfl

/-- Every encoded matrix cell is present at its row-major offset after the input prologue. -/
theorem PreparedInput.edge {n : ℕ} {a : OrderInput n} {out : Memory}
    (h : PreparedInput (inputMem (encodeOrder a)) out) (i j : Fin n) :
    out (out Reg.matrix + (2 + i.val * n + j.val)) = bitValue (a.edge i j) := by
  have hlt : i.val * n + j.val < n * n := calc
    _ < i.val * n + n := Nat.add_lt_add_left j.isLt _
    _ = (i.val + 1) * n := by rw [Nat.succ_mul]
    _ ≤ n * n := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt i.isLt)
  rw [h.copied _ (by omega) (by rw [h.length, input_mem_zero]; omega)]
  exact input_mem_edge a i j

theorem PreparedInput.tag {n : ℕ} {a : OrderInput n} {out : Memory}
    (h : PreparedInput (inputMem (encodeOrder a)) out) :
    out Reg.closed = bitValue a.closed :=
  h.closed.trans (input_mem_tag a)

theorem PreparedInput.trailingZero {n : ℕ} {a : OrderInput n} {out : Memory}
    (h : PreparedInput (inputMem (encodeOrder a)) out) {i : ℕ}
    (hi : 2 * out Reg.matrix ≤ i) : out i = 0 := by
  have hlen : (encodeOrder a).length ≤ i := by
    rw [order_input_length a, h.matrix, h.length, input_mem_zero] at *
    omega
  rw [h.frame _ hi]
  exact List.getD_eq_default _ _ hlen

theorem prepareOrder_correct {n : ℕ} (a : OrderInput n) :
    ∃ out t, Executes Reg.jump prepareInput (inputMem (encodeOrder a)) out t ∧
      PreparedInput (inputMem (encodeOrder a)) out ∧ t ≤ 400 + 4 * n + 7 * (n * n + 2) := by
  simpa only [input_mem_zero] using prepareInput_correct _ (input_mem_bit a)

private def matrixAfter {n : ℕ} (m : Fin n → Fin n → Bool) (j : ℕ) :
    Fin n → Fin n → Bool := ((List.finRange n).take j).foldl pivotUpdate m

private theorem matrixAfter_succ {n j : ℕ} (m : Fin n → Fin n → Bool) (h : j < n) :
    matrixAfter m (j+1) = pivotUpdate (matrixAfter m j) ⟨j, h⟩ := by
  have hl : j < (List.finRange n).length := by simpa using h
  have e : (List.finRange n)[j] = (⟨j, h⟩ : Fin n) := Fin.ext (by simp [List.getElem_finRange])
  simp [matrixAfter, List.take_succ_eq_append_getElem hl, List.foldl_append, e]

private def pivotSeedOps : List Operation :=
  [.const Reg.pivot 0, .const Reg.pivotOffset 2, .add Reg.pivotLeft Reg.vertices Reg.jump]

private def closeOpenMatrix : Code :=
  .seq (.linear pivotSeedOps) (.whileNonzero Reg.pivotLeft closePivot)

private theorem closeOpenMatrix_correct (mem : Memory) {n : ℕ} (m : Fin n → Fin n → Bool)
    (hw : MatrixWorkspace n mem) (hm : MatrixAt mem (mem Reg.matrix) m) :
    ∃ out t, Executes Reg.jump closeOpenMatrix mem out t ∧ MatrixWorkspace n out ∧
      MatrixAt out (out Reg.matrix) (boolClosure m) ∧ out Reg.counts = mem Reg.counts ∧
      (∀ i, mem Reg.counts ≤ i → out i = mem i) ∧ t ≤ n * (n * (19*n+10) + 11) + 4 := by
  let init := pivotSeedOps.foldl Operation.apply mem
  have keep (i : ℕ) (hp : i ≠ Reg.pivot) (ho : i ≠ Reg.pivotOffset) (hl : i ≠ Reg.pivotLeft) :
      init i = mem i := by
    simp [init, pivotSeedOps, Operation.apply, Function.update_of_ne, hp, ho, hl]
  have keepHigh (i : ℕ) (hi : registerCount ≤ i) : init i = mem i := by
    change 38 ≤ i at hi
    exact keep i (by change i ≠ 16; omega) (by change i ≠ 20; omega)
      (by change i ≠ 17; omega)
  have iA := keep Reg.matrix (by decide) (by decide) (by decide)
  have iB := keep Reg.buffer (by decide) (by decide) (by decide)
  have iC := keep Reg.counts (by decide) (by decide) (by decide)
  let Inv (j : ℕ) (s : Memory) :=
    MatrixWorkspace n s ∧ s Reg.pivot = j ∧ s Reg.pivotOffset = 2+j*n ∧
      s Reg.pivotLeft = n-j ∧ MatrixAt s (s Reg.matrix) (matrixAfter m j) ∧
      s Reg.counts = mem Reg.counts ∧ ∀ i, mem Reg.counts ≤ i → s i = mem i
  have iWork : MatrixWorkspace n init :=
    ⟨(keep _ (by decide) (by decide) (by decide)).trans hw.vertices,
      (keep _ (by decide) (by decide) (by decide)).trans hw.one,
      (keep _ (by decide) (by decide) (by decide)).trans hw.jump,
      by rw [iA]; exact hw.matrixLow, by rw [iB]; exact hw.bufferLow,
      by rw [iA, iB]; exact hw.separated,
      by rw [iA, iC]; exact hw.matrixFits, by rw [iB, iC]; exact hw.bufferFits⟩
  have highCounts : registerCount ≤ mem Reg.counts := hw.matrixLow.trans (by have := hw.matrixFits; omega)
  have hInit : Inv 0 init := by
    refine ⟨iWork, ?_, ?_, ?_, ?_, iC, fun i hi => keepHigh i (highCounts.trans hi)⟩
    · simp [init, pivotSeedOps, Operation.apply]
    · simp [init, pivotSeedOps, Operation.apply]
    · simp [init, pivotSeedOps, Operation.apply, hw.vertices, hw.jump]
    · rw [iA]
      intro r c
      rw [keepHigh _ (hw.matrixLow.trans (matrixAddr_in_block (mem Reg.matrix) r c).1)]
      simpa [matrixAfter] using hm r c
  have step (j : ℕ) (s : Memory) (hj : j < n) (hs : Inv j s) :
      ∃ out t, Executes Reg.jump closePivot s out t ∧
        Inv (j+1) out ∧ out Reg.jump = 0 ∧ t ≤ n * (19*n+10) + 9 := by
    obtain ⟨out, t, he, hWork, hMat, hPivot, hOffset, hLeft, hCounts, hFrame, hTime⟩ :=
      closePivot_correct s (matrixAfter m j) ⟨j, hj⟩ hs.1 hs.2.2.2.2.1 hs.2.1 hs.2.2.1
    refine ⟨out, t, he, ⟨hWork, hPivot.trans (congrArg (·+1) hs.2.1), hOffset, ?_, ?_,
      hCounts.trans hs.2.2.2.2.2.1, ?_⟩, hWork.jump, hTime⟩
    · rw [hLeft, hs.2.2.2.1]
      omega
    · rw [matrixAfter_succ m hj]
      exact hMat
    · intro i hi
      exact (hFrame _ (hs.2.2.2.2.2.1.symm ▸ hi)).trans (hs.2.2.2.2.2.2 i hi)
  obtain ⟨out, t, he, hLast, hTime⟩ :=
    Executes.counted Reg.jump Reg.pivotLeft n (n*(19*n+10)+9) closePivot Inv
      (fun _ _ h => h.2.2.2.1) step 0 init (Nat.zero_le _) hInit
  refine ⟨out, 3+t, .seq (Executes.linear _ _ _) he, hLast.1, ?_,
    hLast.2.2.2.2.2.1, hLast.2.2.2.2.2.2, ?_⟩
  · have hLastMatrix := hLast.2.2.2.2.1
    have ht : (List.finRange n).take n = List.finRange n :=
      List.take_of_length_le (by rw [List.length_finRange])
    have hc : (List.finRange n).foldl pivotUpdate m = boolClosure m := rfl
    rw [matrixAfter, ht, hc] at hLastMatrix
    exact hLastMatrix
  · have hadd : n * (19*n+10) + 9 + 2 = n * (19*n+10) + 11 := by omega
    rw [Nat.sub_zero, hadd] at hTime
    omega

/-- Apply all Floyd–Warshall pivots when the input does not already encode the strict order. -/
def closeOrder : Code := .ifZero Reg.closed closeOpenMatrix .skip

structure OrderMatrix {n : ℕ} (P : PartialOrder (Fin n)) (mem : Memory) : Prop where
  workspace : MatrixWorkspace n mem
  order : ∀ i j, mem (matrixAddr (mem Reg.matrix) i j) = 1 ↔ P.lt i j
  binary : ∀ i j : Fin n, mem (matrixAddr (mem Reg.matrix) i j) ≤ 1

structure PreparedPoset {n : ℕ} (P : PartialOrder (Fin n)) (mem : Memory)
    extends OrderMatrix P mem : Prop where
  free : ∀ i, mem Reg.counts ≤ i → mem i = 0

theorem MatrixWorkspace.congr {n : ℕ} {mem out : Memory} (h : MatrixWorkspace n mem)
    (keep : ∀ a, 1 ≤ a → a ≤ Reg.counts → out a = mem a) : MatrixWorkspace n out where
  vertices := (keep _ (by decide) (by decide)).trans h.vertices
  one := (keep _ (by decide) (by decide)).trans h.one
  jump := (keep _ (by decide) (by decide)).trans h.jump
  matrixLow := by rw [keep _ (by decide) (by decide)]; exact h.matrixLow
  bufferLow := by rw [keep _ (by decide) (by decide)]; exact h.bufferLow
  separated := by rw [keep Reg.matrix (by decide) (by decide), keep Reg.buffer (by decide) (by decide)]; exact h.separated
  matrixFits := by rw [keep Reg.matrix (by decide) (by decide), keep Reg.counts (by decide) (by decide)]; exact h.matrixFits
  bufferFits := by rw [keep Reg.buffer (by decide) (by decide), keep Reg.counts (by decide) (by decide)]; exact h.bufferFits

theorem OrderMatrix.congr {n : ℕ} {P : PartialOrder (Fin n)} {mem out : Memory}
    (h : OrderMatrix P mem) (keep : ∀ a, 1 ≤ a → a ≤ Reg.counts → out a = mem a)
    (cells : ∀ a, registerCount ≤ a → a < mem Reg.counts → out a = mem a) :
    OrderMatrix P out := by
  have atCell (i j : Fin n) :
      out (matrixAddr (out Reg.matrix) i j) = mem (matrixAddr (mem Reg.matrix) i j) := by
    rw [keep Reg.matrix (by decide) (by decide)]
    exact cells _ (h.workspace.matrixLow.trans (matrixAddr_in_block (mem Reg.matrix) i j).1)
      ((matrixAddr_in_block (mem Reg.matrix) i j).2.trans_le h.workspace.matrixFits)
  exact ⟨h.workspace.congr keep, fun i j => (congrArg (· = 1) (atCell i j)).to_iff.trans (h.order i j),
    fun i j => by rw [atCell i j]; exact h.binary i j⟩

private theorem workspace_of_prepared {n : ℕ} {a : OrderInput n} {mem : Memory}
    (h : PreparedInput (inputMem (encodeOrder a)) mem) : MatrixWorkspace n mem := by
  have hlen : mem Reg.inputLength = n*n+2 := by rw [h.length, input_mem_zero]
  have hm : mem Reg.matrix = registerCount + (n*n+2) := h.matrix.trans (by rw [hlen])
  refine ⟨h.vertices.trans (input_mem_zero a), h.one, h.jump, ?_, ?_, ?_, ?_, ?_⟩
  · omega
  · rw [h.buffer]; omega
  · left
    rw [h.buffer]
    omega
  · rw [h.counts]
    omega
  · rw [h.buffer, h.counts]
    omega

theorem closeOrder_correct {n : ℕ} (P : PartialOrder (Fin n)) (a : OrderInput n)
    (hv : ValidInput P a) (mem : Memory) (h : PreparedInput (inputMem (encodeOrder a)) mem) :
    ∃ out t, Executes Reg.jump closeOrder mem out t ∧ PreparedPoset P out ∧
      t ≤ n * (n * (19*n+10) + 11) + 5 := by
  have hw := workspace_of_prepared h
  have hm : MatrixAt mem (mem Reg.matrix) a.edge := h.edge
  have hfree (i : ℕ) (hi : mem Reg.counts ≤ i) : mem i = 0 := by
    apply h.trailingZero
    rw [h.counts] at hi
    omega
  have tag := h.tag
  unfold ValidInput at hv
  cases hc : a.closed with
  | false =>
    have hz : mem Reg.closed = 0 := by simpa [hc, bitValue] using tag
    obtain ⟨out, t, he, ho, hmatrix, hcnt, hframe, htime⟩ :=
      closeOpenMatrix_correct mem a.edge hw hm
    refine ⟨out, 1+t, Executes.ifYes hz he, ⟨⟨ho, ?_, ?_⟩, ?_⟩, by omega⟩
    · intro i j
      rw [hmatrix i j]
      simp [hc] at hv
      simpa [bitValue] using hv i j
    · intro i j
      rw [hmatrix i j]
      cases boolClosure a.edge i j <;> decide
    · intro i hi
      rw [hcnt] at hi
      exact (hframe _ hi).trans (hfree _ hi)
  | true =>
    have hne : mem Reg.closed ≠ 0 := by simp [tag, hc, bitValue]
    refine ⟨mem, 2, Executes.ifNo hne (.skip mem) hw.jump, ⟨⟨hw, ?_, ?_⟩, hfree⟩, by omega⟩
    · intro i j
      rw [hm i j]
      simp [hc] at hv
      simpa [bitValue] using hv i j
    · intro i j
      rw [hm i j]
      cases a.edge i j <;> decide

/-- The full shared prologue reads the platform encoding and constructs the strict-order matrix. -/
theorem preparePoset_correct {n : ℕ} (P : PartialOrder (Fin n)) (a : OrderInput n)
    (hv : ValidInput P a) :
    ∃ out t, Executes Reg.jump (.seq prepareInput closeOrder) (inputMem (encodeOrder a)) out t ∧
      PreparedPoset P out ∧ t ≤ 405 + 4*n + 7*(n*n+2) + n*(n*(19*n+10)+11) := by
  obtain ⟨mem, s, hprepare, h, hs⟩ := prepareOrder_correct a
  obtain ⟨out, t, hclose, hready, ht⟩ := closeOrder_correct P a hv mem h
  exact ⟨out, s+t, .seq hprepare hclose, hready, by omega⟩

theorem order_input_bounds {n : ℕ} (a : OrderInput n) :
    (encodeOrder a).length ≤ 2*(n+1)^2 ∧ ∀ i, inputMem (encodeOrder a) i ≤ n+1 := by
  constructor
  · rw [order_input_length]
    nlinarith
  · intro i
    by_cases hi : i = 0
    · subst i
      rw [input_mem_zero]
      omega
    · exact (input_mem_bit a i (by omega)).trans (Nat.le_add_left _ _)

/-- Discharge the RAM cost accounting for a polynomial-step run on the platform's order encoding. -/
theorem polynomial_order_runsWithin_of_steps (program : List MinrankTW.Instr) (c d : ℕ) :
    ∃ c' d', ∀ n (a : OrderInput n) (Q : Memory → Prop) t,
      t ≤ c * (n+1)^d →
      MinrankTW.IsHalted program (MinrankTW.run program ⟨0, inputMem (encodeOrder a)⟩ t) →
      Q (MinrankTW.run program ⟨0, inputMem (encodeOrder a)⟩ t).mem →
      RunsWithin program (encodeOrder a) (polyBound c' d' n) Q := by
  obtain ⟨c', d', h⟩ := polynomial_runsWithin_of_steps program c d
  exact ⟨c', d', fun n a Q t ht hf hq =>
    h n (encodeOrder a) Q t (order_input_bounds a).1 (order_input_bounds a).2 ht hf hq⟩

end CountingLinExt33.IdealMachine

namespace CountingLinExt33.MatchingMachine

open RAM
open IdealMachine (block set add sub load store copy advance decrease registerCount prepareInput closeOrder)

namespace MatchReg

abbrev leftPartner := 7
abbrev rightPartner := 8
abbrev leftSeen := 26
abbrev rightParent := 27
abbrev frontier := 28
abbrev searchAgain := 36
abbrev reachedFree := 34
abbrev left := 16
abbrev right := 10
abbrev rightCode := 35
abbrev leftCode := 29
abbrev nextRight := 30
abbrev out := 0
abbrev label := 32
abbrev vertex := 31

end MatchReg

/-- Number vertex identifiers from 1 in tables whose zero entry means absent. -/
private def enqueueLeftOps (vertex : ℕ) : List Operation := [
  .add IdealMachine.Reg.pointer MatchReg.leftSeen vertex,
  .store IdealMachine.Reg.pointer IdealMachine.Reg.one,
  .add IdealMachine.Reg.pointer MatchReg.frontier IdealMachine.Reg.tail,
  .store IdealMachine.Reg.pointer vertex,
  .add IdealMachine.Reg.tail IdealMachine.Reg.tail IdealMachine.Reg.one
]

private def enqueueLeft (vertex : ℕ) : Code := .linear (enqueueLeftOps vertex)

namespace Search

open IdealMachine

/-- Mark the left vertex and write it at the current end of the search queue. -/
private theorem enqueueLeft_correct (mem : Memory) (vertex : ℕ) (hv : vertex < registerCount)
    (hptr : vertex ≠ Reg.pointer) (hone : mem Reg.one = 1)
    (hSeen : registerCount ≤ mem MatchReg.leftSeen)
    (hQueue : registerCount ≤ mem MatchReg.frontier)
    (hsep : mem MatchReg.leftSeen + mem vertex ≠ mem MatchReg.frontier + mem Reg.tail) :
    ∃ out, Executes Reg.jump (enqueueLeft vertex) mem out 5 ∧
      out Reg.tail = mem Reg.tail + 1 ∧
      out (mem MatchReg.leftSeen + mem vertex) = 1 ∧
      out (mem MatchReg.frontier + mem Reg.tail) = mem vertex ∧
      ∀ i, i ≠ Reg.pointer → i ≠ Reg.tail → i ≠ mem MatchReg.leftSeen + mem vertex →
        i ≠ mem MatchReg.frontier + mem Reg.tail → out i = mem i := by
  let marked := mem MatchReg.leftSeen + mem vertex
  let appended := mem MatchReg.frontier + mem Reg.tail
  let out := (enqueueLeftOps vertex).foldl Operation.apply mem
  have lowNotMarked (i : ℕ) (hi : i < registerCount) : i ≠ marked := by
    dsimp [marked]
    omega
  have lowNotAppended (i : ℕ) (hi : i < registerCount) : i ≠ appended := by
    dsimp [appended]
    omega
  have frontM : MatchReg.frontier ≠ mem MatchReg.leftSeen + mem vertex := lowNotMarked _ (by decide)
  have tailM : Reg.tail ≠ mem MatchReg.leftSeen + mem vertex := lowNotMarked _ (by decide)
  have tailA : Reg.tail ≠ mem MatchReg.frontier + mem Reg.tail := lowNotAppended _ (by decide)
  have ptrM : Reg.pointer ≠ mem MatchReg.leftSeen + mem vertex := lowNotMarked _ (by decide)
  have oneM : Reg.one ≠ mem MatchReg.leftSeen + mem vertex := lowNotMarked _ (by decide)
  have oneA : Reg.one ≠ mem MatchReg.frontier + mem Reg.tail := lowNotAppended _ (by decide)
  have verM : vertex ≠ mem MatchReg.leftSeen + mem vertex := lowNotMarked _ hv
  have effect : out =
      Function.update (Function.update (Function.update
        (Function.update (Function.update mem Reg.pointer marked) marked 1)
        Reg.pointer appended) appended (mem vertex)) Reg.tail (mem Reg.tail + 1) := by
    simp [out, enqueueLeftOps, Operation.apply, Function.update_of_ne, marked, appended,
      frontM, tailM, tailA, ptrM, oneM, oneA, verM, hptr, hone]
  refine ⟨out, Executes.linear _ _ _, ?_, ?_, ?_, ?_⟩
  · rw [effect, Function.update_self]
  · have hp : marked ≠ Reg.pointer := ptrM.symm
    have ht : marked ≠ Reg.tail := tailM.symm
    change out marked = 1
    rw [effect, Function.update_of_ne ht, Function.update_of_ne hsep,
      Function.update_of_ne hp, Function.update_self]
  · have ht : appended ≠ Reg.tail := tailA.symm
    change out appended = mem vertex
    rw [effect, Function.update_of_ne ht, Function.update_self]
  · intro i hp ht hm ha
    rw [effect, Function.update_of_ne ht, Function.update_of_ne ha, Function.update_of_ne hp,
      Function.update_of_ne hm, Function.update_of_ne hp]

private def resetSearchOps : List Operation := [
  .const Reg.head 0,
  .const Reg.tail 0,
  .const MatchReg.reachedFree 0,
  .const MatchReg.left 0,
  .add Reg.remaining Reg.vertices Reg.jump
]

private def clearVisitOps : List Operation := [
  .add Reg.pointer MatchReg.leftSeen MatchReg.left,
  .store Reg.pointer Reg.jump,
  .add Reg.pointer MatchReg.rightParent MatchReg.left,
  .store Reg.pointer Reg.jump,
  .add MatchReg.left MatchReg.left Reg.one,
  .sub Reg.remaining Reg.remaining Reg.one
]

private def resetCursorOps : List Operation :=
  [.const MatchReg.left 0, .add Reg.remaining Reg.vertices Reg.jump]

private def probeLeftOps : List Operation :=
  [.add Reg.pointer MatchReg.leftPartner MatchReg.left, .load Reg.value Reg.pointer]

private def advanceLeftOps : List Operation :=
  [.add MatchReg.left MatchReg.left Reg.one, .sub Reg.remaining Reg.remaining Reg.one]

private def seedOne : Code :=
  .seq (.linear probeLeftOps)
    (.seq (.ifZero Reg.value (enqueueLeft MatchReg.left) .skip) (.linear advanceLeftOps))

def startSearch : Code :=
  .seq (.linear resetSearchOps)
    (.seq (.whileNonzero Reg.remaining (.linear clearVisitOps))
      (.seq (.linear resetCursorOps)
        (.seq (.whileNonzero Reg.remaining seedOne) (copy Reg.queued Reg.tail))))

private theorem clearVisit_correct (mem : Memory) (hone : mem Reg.one = 1) (hzero : mem Reg.jump = 0)
    (hleft : registerCount ≤ mem MatchReg.leftSeen) (hright : registerCount ≤ mem MatchReg.rightParent)
    (hsep : mem MatchReg.leftSeen ≠ mem MatchReg.rightParent) :
    ∃ out, Executes Reg.jump (.linear clearVisitOps) mem out 6 ∧
      out MatchReg.left = mem MatchReg.left+1 ∧ out Reg.remaining = mem Reg.remaining-1 ∧
      out (mem MatchReg.leftSeen+mem MatchReg.left) = 0 ∧
      out (mem MatchReg.rightParent+mem MatchReg.left) = 0 ∧
      ∀ i, i ≠ Reg.pointer → i ≠ MatchReg.left → i ≠ Reg.remaining →
        i ≠ mem MatchReg.leftSeen+mem MatchReg.left →
        i ≠ mem MatchReg.rightParent+mem MatchReg.left → out i = mem i := by
  let left := mem MatchReg.leftSeen+mem MatchReg.left
  let right := mem MatchReg.rightParent+mem MatchReg.left
  let out := clearVisitOps.foldl Operation.apply mem
  have hl (i : ℕ) (hi : i < registerCount) : i ≠ mem MatchReg.leftSeen+mem MatchReg.left := by omega
  have hr (i : ℕ) (hi : i < registerCount) : i ≠ mem MatchReg.rightParent+mem MatchReg.left := by omega
  have hne : left ≠ right := fun he => hsep (Nat.add_right_cancel he)
  have effect : out = Function.update (Function.update
      (Function.update (Function.update (Function.update (Function.update
        mem Reg.pointer left) left 0) Reg.pointer right) right 0)
      MatchReg.left (mem MatchReg.left+1)) Reg.remaining (mem Reg.remaining-1) := by
    simp only [out, clearVisitOps, List.foldl_cons, List.foldl_nil, Operation.apply,
      Function.update_self, Function.update_of_ne, left, right]
    simp [Function.update_of_ne, hl _ (by decide : Reg.jump < registerCount),
      hl _ (by decide : MatchReg.rightParent < registerCount), hl _ (by decide : MatchReg.left < registerCount),
      hl _ (by decide : Reg.one < registerCount), hl _ (by decide : Reg.remaining < registerCount),
      hr _ (by decide : Reg.jump < registerCount), hr _ (by decide : MatchReg.left < registerCount),
      hr _ (by decide : Reg.one < registerCount), hr _ (by decide : Reg.remaining < registerCount),
      hone, hzero]
  refine ⟨out, Executes.linear _ _ _, ?_, ?_, ?_, ?_, ?_⟩
  · rw [effect, Function.update_of_ne (by decide : MatchReg.left ≠ Reg.remaining), Function.update_self]
  · rw [effect, Function.update_self]
  · change out left = 0
    rw [effect, Function.update_of_ne (hl Reg.remaining (by decide)).symm,
      Function.update_of_ne (hl MatchReg.left (by decide)).symm, Function.update_of_ne hne,
      Function.update_of_ne (hl Reg.pointer (by decide)).symm, Function.update_self]
  · change out right = 0
    rw [effect, Function.update_of_ne (hr Reg.remaining (by decide)).symm,
      Function.update_of_ne (hr MatchReg.left (by decide)).symm, Function.update_self]
  · intro i hp hi ht hl hr
    rw [effect, Function.update_of_ne ht, Function.update_of_ne hi, Function.update_of_ne hr,
      Function.update_of_ne hp, Function.update_of_ne hl, Function.update_of_ne hp]

private theorem seedOne_correct (mem : Memory)
    (hone : mem Reg.one = 1) (hzero : mem Reg.jump = 0) (hpartner : registerCount ≤ mem MatchReg.leftPartner)
    (hseen : registerCount ≤ mem MatchReg.leftSeen) (hfront : registerCount ≤ mem MatchReg.frontier)
    (hsep : mem MatchReg.leftSeen+mem MatchReg.left ≠ mem MatchReg.frontier+mem Reg.tail) :
    let vertex := mem MatchReg.left
    let marked := mem MatchReg.leftSeen+vertex
    let appended := mem MatchReg.frontier+mem Reg.tail
    let free := mem (mem MatchReg.leftPartner+vertex) = 0
    ∃ out t, Executes Reg.jump seedOne mem out t ∧ t ≤ 10 ∧
      out MatchReg.left = vertex+1 ∧ out Reg.remaining = mem Reg.remaining-1 ∧
      out Reg.tail = mem Reg.tail+(if free then 1 else 0) ∧
      out marked = (if free then 1 else mem marked) ∧
      out appended = (if free then vertex else mem appended) ∧
      ∀ i, i ≠ Reg.pointer → i ≠ Reg.value → i ≠ Reg.tail → i ≠ MatchReg.left → i ≠ Reg.remaining →
        i ≠ marked → i ≠ appended → out i = mem i := by
  let vertex := mem MatchReg.left
  let marked := mem MatchReg.leftSeen+vertex
  let appended := mem MatchReg.frontier+mem Reg.tail
  let free := mem (mem MatchReg.leftPartner+vertex) = 0
  have markHi : registerCount ≤ marked := hseen.trans (Nat.le_add_right _ _)
  have nextHi : registerCount ≤ appended := hfront.trans (Nat.le_add_right _ _)
  let probed := probeLeftOps.foldl Operation.apply mem
  have hProbe : Executes Reg.jump (.linear probeLeftOps) mem probed 2 := Executes.linear _ _ _
  have probedKeep (i : ℕ) (hp : i ≠ Reg.pointer) (hv : i ≠ Reg.value) : probed i = mem i := by
    simp [probed, probeLeftOps, Operation.apply, Function.update_of_ne, hp, hv]
  have probedLow (i : ℕ) (hp : i ≠ Reg.pointer) (hv : i ≠ Reg.value) : probed i = mem i :=
    probedKeep i hp hv
  have probedHigh (i : ℕ) (hi : registerCount ≤ i) : probed i = mem i := by
    change 38 ≤ i at hi
    exact probedKeep i (by change i ≠ 11; omega) (by change i ≠ 12; omega)
  have addr : mem MatchReg.leftPartner+vertex ≠ Reg.pointer := by
    change 38 ≤ mem MatchReg.leftPartner at hpartner
    change mem MatchReg.leftPartner+vertex ≠ 11
    omega
  have result : probed Reg.value = mem (mem MatchReg.leftPartner+vertex) := by
    simp [probed, probeLeftOps, Operation.apply, Function.update_of_ne, addr, vertex]
  have ep : probed MatchReg.leftSeen = mem MatchReg.leftSeen := probedLow _ (by decide) (by decide)
  have ev : probed MatchReg.left = vertex := probedLow _ (by decide) (by decide)
  have ef : probed MatchReg.frontier = mem MatchReg.frontier := probedLow _ (by decide) (by decide)
  have et : probed Reg.tail = mem Reg.tail := probedLow _ (by decide) (by decide)
  have ez : probed Reg.jump = 0 := (probedLow _ (by decide) (by decide)).trans hzero
  have hChoice : ∃ mid u, Executes Reg.jump (.ifZero Reg.value (enqueueLeft MatchReg.left) .skip)
        probed mid u ∧ u ≤ 6 ∧
      mid Reg.tail = mem Reg.tail + (if free then 1 else 0) ∧
      mid marked = (if free then 1 else mem marked) ∧
      mid appended = (if free then vertex else mem appended) ∧
      (∀ i, i ≠ Reg.pointer → i ≠ Reg.value → i ≠ Reg.tail →
        i ≠ marked → i ≠ appended → mid i = mem i) := by
    by_cases h : free
    · have hp : registerCount ≤ probed MatchReg.leftSeen := ep.symm ▸ hseen
      have hq : registerCount ≤ probed MatchReg.frontier := ef.symm ▸ hfront
      have em : probed MatchReg.leftSeen + probed MatchReg.left = marked := by rw [ep, ev]
      have ea : probed MatchReg.frontier + probed Reg.tail = appended := by rw [ef, et]
      obtain ⟨mid, hEnq, tEq, hMarked, hAppended, hKeep⟩ :=
        enqueueLeft_correct probed MatchReg.left (by decide) (by decide)
          ((probedLow _ (by decide) (by decide)).trans hone) hp hq (by rw [em, ea]; exact hsep)
      rw [et] at tEq
      rw [em] at hMarked
      rw [ea, ev] at hAppended
      refine ⟨mid, 6, .ifYes (result.trans h) hEnq, le_rfl, ?_, ?_, ?_, ?_⟩
      · rwa [if_pos h]
      · rwa [if_pos h]
      · rwa [if_pos h]
      · intro i hi hv ht hm ha
        exact (hKeep i hi ht (em.symm ▸ hm) (ea.symm ▸ ha)).trans (probedKeep i hi hv)
    · refine ⟨probed, 2, .ifNo (fun hz => h (result.symm.trans hz)) (.skip _) ez,
        by decide, ?_, ?_, ?_, fun i hp hv _ _ _ => probedKeep i hp hv⟩
      · simpa only [if_neg h, Nat.add_zero] using et
      · simpa only [if_neg h] using probedHigh marked markHi
      · simpa only [if_neg h] using probedHigh appended nextHi
  obtain ⟨mid, u, hRun, hu, ht, hm, ha, keep⟩ := hChoice
  let out := advanceLeftOps.foldl Operation.apply mid
  have hAdvance : Executes Reg.jump (.linear advanceLeftOps) mid out 2 := Executes.linear _ _ _
  have hlow (i : ℕ) (hi : i < registerCount) : i ≠ marked ∧ i ≠ appended := by omega
  have keepLow (i : ℕ) (hi : i < registerCount) (hp : i ≠ Reg.pointer)
      (hv : i ≠ Reg.value) (ht : i ≠ Reg.tail) : mid i = mem i :=
    keep i hp hv ht (hlow i hi).1 (hlow i hi).2
  have advKeep (i : ℕ) (hl : i ≠ MatchReg.left) (hr : i ≠ Reg.remaining) : out i = mid i := by
    simp [out, advanceLeftOps, Operation.apply, Function.update_of_ne, hl, hr]
  have advHigh (i : ℕ) (hi : registerCount ≤ i) : out i = mid i := by
    change 38 ≤ i at hi
    exact advKeep i (by change i ≠ 16; omega) (by change i ≠ 9; omega)
  have one : mid Reg.one = 1 := (keepLow _ (by decide) (by decide) (by decide) (by decide)).trans hone
  have left : mid MatchReg.left = mem MatchReg.left := keepLow _ (by decide) (by decide) (by decide) (by decide)
  have remaining : mid Reg.remaining = mem Reg.remaining := keepLow _ (by decide) (by decide) (by decide) (by decide)
  refine ⟨out, 2+(u+2), .seq hProbe (.seq hRun hAdvance), by omega, ?_, ?_,
    (advKeep _ (by decide) (by decide)).trans ht, (advHigh _ markHi).trans hm,
    (advHigh _ nextHi).trans ha, ?_⟩
  · simp [out, advanceLeftOps, Operation.apply, one, left]
  · simp [out, advanceLeftOps, Operation.apply, one, remaining]
  · intro i hp hv ht hl hr hm ha
    exact (advKeep i hl hr).trans (keep i hp hv ht hm ha)


private def searchScratch : List ℕ :=
  [Reg.head, Reg.tail, MatchReg.reachedFree, Reg.pointer, Reg.value, MatchReg.left,
    Reg.remaining, Reg.queued]

def SearchFrame (base n : ℕ) (before after : Memory) : Prop :=
  ∀ i, i ∉ searchScratch → (i < base+2*n ∨ base+5*n ≤ i) → after i = before i

structure Layout (base n : ℕ) (mem : Memory) : Prop where
  floor : registerCount ≤ base
  size : mem Reg.vertices = n
  one : mem Reg.one = 1
  jump : mem Reg.jump = 0
  leftPartner : mem MatchReg.leftPartner = base
  rightPartner : mem MatchReg.rightPartner = base+n
  leftSeen : mem MatchReg.leftSeen = base+2*n
  rightParent : mem MatchReg.rightParent = base+3*n
  frontier : mem MatchReg.frontier = base+4*n
  output : mem MatchReg.out = base+5*n

def layoutRegisters : List ℕ :=
  [Reg.vertices, Reg.one, Reg.jump, MatchReg.leftPartner, MatchReg.rightPartner,
    MatchReg.leftSeen, MatchReg.rightParent, MatchReg.frontier, MatchReg.out]

theorem Layout.congr {base n : ℕ} {mem out : Memory} (w : Layout base n mem)
    (keep : ∀ i ∈ layoutRegisters, out i = mem i) : Layout base n out :=
  ⟨w.floor, (keep _ (by decide)).trans w.size, (keep _ (by decide)).trans w.one,
    (keep _ (by decide)).trans w.jump, (keep _ (by decide)).trans w.leftPartner,
    (keep _ (by decide)).trans w.rightPartner, (keep _ (by decide)).trans w.leftSeen,
    (keep _ (by decide)).trans w.rightParent, (keep _ (by decide)).trans w.frontier,
    (keep _ (by decide)).trans w.output⟩

theorem Layout.still {base n : ℕ} {before after : Memory}
    (w : Layout base n before) (h : SearchFrame base n before after) : Layout base n after := by
  have keep (i : ℕ) (hi : i < registerCount) (hf : i ∉ searchScratch) : after i = before i :=
    h i hf (Or.inl (by have := w.floor; omega))
  exact ⟨w.floor, (keep _ (by decide) (by decide)).trans w.size,
    (keep _ (by decide) (by decide)).trans w.one,
    (keep _ (by decide) (by decide)).trans w.jump,
    (keep _ (by decide) (by decide)).trans w.leftPartner,
    (keep _ (by decide) (by decide)).trans w.rightPartner,
    (keep _ (by decide) (by decide)).trans w.leftSeen,
    (keep _ (by decide) (by decide)).trans w.rightParent,
    (keep _ (by decide) (by decide)).trans w.frontier,
    (keep _ (by decide) (by decide)).trans w.output⟩

private theorem scratch_excludes {i : ℕ} (hi : i ∉ searchScratch) :
    i ≠ Reg.head ∧ i ≠ Reg.tail ∧ i ≠ MatchReg.reachedFree ∧ i ≠ Reg.pointer ∧
      i ≠ Reg.value ∧ i ≠ MatchReg.left ∧ i ≠ Reg.remaining ∧ i ≠ Reg.queued := by
  simpa only [searchScratch, List.mem_cons, List.not_mem_nil, or_false, not_or] using hi

theorem searchScratch_excludes_high {i : ℕ} (hi : registerCount ≤ i) : i ∉ searchScratch := by
  change 38 ≤ i at hi
  simp only [searchScratch, List.mem_cons, List.not_mem_nil, or_false, not_or]
  change i ≠ 24 ∧ i ≠ 25 ∧ i ≠ 34 ∧ i ≠ 11 ∧ i ≠ 12 ∧ i ≠ 16 ∧ i ≠ 9 ∧ i ≠ 37
  omega

private structure ClearScan (base n : ℕ) (input : Memory) (j : ℕ) (mem : Memory) : Prop where
  frame : SearchFrame base n input mem
  head : mem Reg.head = 0
  tail : mem Reg.tail = 0
  reached : mem MatchReg.reachedFree = 0
  cursor : mem MatchReg.left = j
  remaining : mem Reg.remaining = n-j
  left : ∀ i < j, mem (base+2*n+i) = 0
  right : ∀ i < j, mem (base+3*n+i) = 0

private theorem clearScan_step {base n j : ℕ} {input mem : Memory}
    (w : Layout base n input) (hj : j < n) (h : ClearScan base n input j mem) :
    ∃ out t, Executes Reg.jump (.linear clearVisitOps) mem out t ∧
      ClearScan base n input (j+1) out ∧ out Reg.jump = 0 ∧ t ≤ 6 := by
  have w' := w.still h.frame
  have baseLow := w.floor
  have leftLow : registerCount ≤ mem MatchReg.leftSeen := by rw [w'.leftSeen]; omega
  have rightLow : registerCount ≤ mem MatchReg.rightParent := by rw [w'.rightParent]; omega
  obtain ⟨out, hRun, hCursor, hRemaining, hL, hR, hKeep⟩ :=
    clearVisit_correct mem w'.one w'.jump leftLow rightLow (by rw [w'.leftSeen, w'.rightParent]; omega)
  simp only [w'.leftSeen, w'.rightParent, h.cursor] at hL hR hKeep
  have keepLow (i : ℕ) (hi : i < registerCount) (hp : i ≠ Reg.pointer)
      (hl : i ≠ MatchReg.left) (hr : i ≠ Reg.remaining) : out i = mem i :=
    hKeep i hp hl hr (by omega) (by omega)
  have frame : SearchFrame base n input out := by
    intro i hf hrange
    obtain ⟨_, _, _, hPointer, _, hLeft, hRemaining, _⟩ := scratch_excludes hf
    refine (hKeep i hPointer hLeft hRemaining ?_ ?_).trans (h.frame i hf hrange)
    · rcases hrange with hr | hr <;> omega
    · rcases hrange with hr | hr <;> omega
  have past (i : ℕ) (hi : registerCount ≤ i) (hl : i ≠ base+2*n+j) (hr : i ≠ base+3*n+j) :
      out i = mem i := by
    change 38 ≤ i at hi
    exact hKeep i (by change i ≠ 11; omega) (by change i ≠ 16; omega) (by change i ≠ 9; omega) hl hr
  refine ⟨out, 6, hRun, ⟨frame, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    (w.still frame).jump, le_rfl⟩
  · exact (keepLow _ (by decide) (by decide) (by decide) (by decide)).trans h.head
  · exact (keepLow _ (by decide) (by decide) (by decide) (by decide)).trans h.tail
  · exact (keepLow _ (by decide) (by decide) (by decide) (by decide)).trans h.reached
  · exact hCursor.trans (congrArg (·+1) h.cursor)
  · rw [hRemaining, h.remaining]
    omega
  · intro i hi
    by_cases he : i = j
    · subst i
      exact hL
    · rw [past _ (by omega) (by omega) (by omega)]
      exact h.left i (by omega)
  · intro i hi
    by_cases he : i = j
    · subst i
      exact hR
    · rw [past _ (by omega) (by omega) (by omega)]
      exact h.right i (by omega)

def freeLefts (base : ℕ) (mem : Memory) (limit : ℕ) : List ℕ :=
  (List.range limit).filter (fun i => mem (base+i) == 0)

theorem mem_freeLefts {base i limit : ℕ} {mem : Memory} :
    i ∈ freeLefts base mem limit ↔ i < limit ∧ mem (base+i) = 0 := by
  simp [freeLefts]

private theorem freeLefts_succ (base j : ℕ) (mem : Memory) :
    freeLefts base mem (j+1) =
      if mem (base+j) = 0 then freeLefts base mem j ++ [j] else freeLefts base mem j := by
  simp only [freeLefts, List.range_succ, List.filter_append]
  split <;> simp_all

private theorem freeLefts_length (base j : ℕ) (mem : Memory) : (freeLefts base mem j).length ≤ j :=
  (List.length_filter_le _ _).trans_eq List.length_range

private structure SeedScan (base n : ℕ) (input : Memory) (j : ℕ) (mem : Memory) : Prop where
  frame : SearchFrame base n input mem
  head : mem Reg.head = 0
  cursor : mem MatchReg.left = j
  remaining : mem Reg.remaining = n-j
  reached : mem MatchReg.reachedFree = 0
  tail : mem Reg.tail = (freeLefts base input j).length
  seen : ∀ i < n, mem (base+2*n+i) = if i ∈ freeLefts base input j then 1 else 0
  right : ∀ i < n, mem (base+3*n+i) = 0
  queue : ∀ i (hi : i < (freeLefts base input j).length),
    mem (base+4*n+i) = (freeLefts base input j)[i]

private theorem seedScan_step {base n j : ℕ} {input mem : Memory}
    (w : Layout base n input) (hj : j < n) (h : SeedScan base n input j mem) :
    ∃ out t, Executes Reg.jump seedOne mem out t ∧ SeedScan base n input (j+1) out ∧
      out Reg.jump = 0 ∧ t ≤ 10 := by
  have w' := w.still h.frame
  have baseLow := w.floor
  let old := freeLefts base input j
  have hold : old.length ≤ j := freeLefts_length base j input
  have test : mem (base+j) = input (base+j) := by
    have high : 38 ≤ base+j := baseLow.trans (Nat.le_add_right _ _)
    refine h.frame _ ?_ (Or.inl (by omega))
    simp only [searchScratch, List.mem_cons, List.not_mem_nil, or_false, not_or]
    change (base+j ≠ 24 ∧ base+j ≠ 25 ∧ base+j ≠ 34 ∧ base+j ≠ 11 ∧
      base+j ≠ 12 ∧ base+j ≠ 16 ∧ base+j ≠ 9 ∧ base+j ≠ 37)
    omega
  have markLow : registerCount ≤ mem MatchReg.leftSeen := by rw [w'.leftSeen]; omega
  have queueLow : registerCount ≤ mem MatchReg.frontier := by rw [w'.frontier]; omega
  have pLow : registerCount ≤ mem MatchReg.leftPartner := w'.leftPartner.symm ▸ baseLow
  obtain ⟨out, t, hRun, hTime, hCursor, hRemaining, hTail, hMark, hAppend, hKeep⟩ :=
    seedOne_correct mem w'.one w'.jump pLow markLow queueLow (by
      rw [w'.leftSeen, w'.frontier, h.cursor]
      omega)
  simp only [w'.leftPartner, w'.leftSeen, w'.frontier, h.cursor] at hMark hAppend hKeep
  rw [w'.leftPartner, h.cursor] at hTail
  rw [test] at hTail hMark hAppend
  have tailIn : mem Reg.tail = old.length := h.tail
  rw [tailIn] at hAppend hKeep hTail
  have keepLow (i : ℕ) (hi : i < registerCount) (hp : i ≠ Reg.pointer)
      (hv : i ≠ Reg.value) (ht : i ≠ Reg.tail) (hl : i ≠ MatchReg.left) (hr : i ≠ Reg.remaining) :
      out i = mem i :=
    hKeep i hp hv ht hl hr (by omega) (by omega)
  have frame : SearchFrame base n input out := by
    intro i hf hrange
    obtain ⟨_, ht, _, hp, hv, hl, hr, _⟩ := scratch_excludes hf
    refine (hKeep i hp hv ht hl hr ?_ ?_).trans (h.frame i hf hrange)
    · rcases hrange with hs | hs <;> omega
    · rcases hrange with hs | hs <;> omega
  have keepHigh (i : ℕ) (hi : registerCount ≤ i) (hm : i ≠ base+2*n+j)
      (hq : i ≠ base+4*n+old.length) : out i = mem i := by
    change 38 ≤ i at hi
    exact hKeep i (by change i ≠ 11; omega) (by change i ≠ 12; omega)
      (by change i ≠ 25; omega) (by change i ≠ 16; omega) (by change i ≠ 9; omega) hm hq
  refine ⟨out, t, hRun, ⟨frame, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, (w.still frame).jump, hTime⟩
  · exact (keepLow _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.head
  · exact hCursor.trans (congrArg (·+1) h.cursor)
  · rw [hRemaining, h.remaining]
    omega
  · exact (keepLow _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.reached
  · rw [hTail, freeLefts_succ]
    change old.length + _ = _
    split <;> simp [old, *]
  · intro i hi
    by_cases he : i = j
    · subst i
      have hz : mem (base+2*n+j) = 0 := by
        rw [h.seen j hj, if_neg (fun hm => (Nat.lt_irrefl j (mem_freeLefts.1 hm).1))]
      rw [hMark, hz]
      simp [mem_freeLefts]
    · rw [keepHigh _ (by omega) (by omega) (by omega), h.seen i hi]
      have same : i ∈ freeLefts base input j ↔ i ∈ freeLefts base input (j+1) := by
        simp only [mem_freeLefts]
        omega
      simp only [same]
  · intro i hi
    rw [keepHigh _ (by omega) (by omega) (by omega)]
    exact h.right i hi
  · by_cases hf : input (base+j) = 0
    · simp only [freeLefts_succ, if_pos hf, List.length_append, List.length_singleton]
      intro i hi
      change i < old.length+1 at hi
      by_cases hlt : i < old.length
      · rw [keepHigh _ (by omega) (by omega) (by omega), List.getElem_append_left hlt]
        exact h.queue i hlt
      · have he : i = old.length := by omega
        subst i
        rw [hAppend, if_pos hf]
        have last : (old++[j])[old.length]'(by simp) = j := by
          rw [List.getElem_append_right le_rfl]
          simp only [Nat.sub_self, List.getElem_cons_zero]
        exact last.symm
    · simp only [freeLefts_succ, if_neg hf]
      intro i hi
      change i < old.length at hi
      rw [keepHigh _ (by omega) (by omega) (by omega)]
      exact h.queue i hi


structure SearchReady (base n : ℕ) (input mem : Memory) : Prop where
  frame : SearchFrame base n input mem
  head : mem Reg.head = 0
  tail : mem Reg.tail = (freeLefts base input n).length
  queued : mem Reg.queued = (freeLefts base input n).length
  reached : mem MatchReg.reachedFree = 0
  seen : ∀ i < n, mem (base+2*n+i) = if i ∈ freeLefts base input n then 1 else 0
  right : ∀ i < n, mem (base+3*n+i) = 0
  queue : ∀ i (hi : i < (freeLefts base input n).length),
    mem (base+4*n+i) = (freeLefts base input n)[i]

/-- The search starts from all unmatched left vertices, each enqueued once in index order. -/
theorem startSearch_correct {base n : ℕ} {mem : Memory} (w : Layout base n mem) :
    ∃ out t, Executes Reg.jump startSearch mem out t ∧ SearchReady base n mem out ∧ t ≤ 20*n+10 := by
  let init := resetSearchOps.foldl Operation.apply mem
  have begin : Executes Reg.jump (.linear resetSearchOps) mem init 5 := Executes.linear _ _ _
  have hInitFrame : SearchFrame base n mem init := by
    intro i hs _
    obtain ⟨hh, ht, hf, _, _, hl, hr, _⟩ := scratch_excludes hs
    simp [init, resetSearchOps, Operation.apply, Function.update_of_ne, hh, ht, hf, hl, hr]
  have start : ClearScan base n mem 0 init := by
    refine ⟨hInitFrame, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [init, resetSearchOps, Operation.apply]
    · simp [init, resetSearchOps, Operation.apply]
    · simp [init, resetSearchOps, Operation.apply]
    · simp [init, resetSearchOps, Operation.apply]
    · simp [init, resetSearchOps, Operation.apply, w.jump, w.size]
    · intro i hi
      omega
    · intro i hi
      omega
  obtain ⟨cleared, a, hc, hClear, hca⟩ := Executes.counted Reg.jump Reg.remaining n 6
    (.linear clearVisitOps) (ClearScan base n mem) (fun _ _ h => h.remaining)
    (fun _ _ hj h => clearScan_step w hj h) 0 init (Nat.zero_le _) start
  have wc := w.still hClear.frame
  let scan := resetCursorOps.foldl Operation.apply cleared
  have hReset : Executes Reg.jump (.linear resetCursorOps) cleared scan 2 := Executes.linear _ _ _
  have resetKeep (i : ℕ) (hl : i ≠ MatchReg.left) (hr : i ≠ Reg.remaining) : scan i = cleared i := by
    simp [scan, resetCursorOps, Operation.apply, Function.update_of_ne, hl, hr]
  have resetHigh (i : ℕ) (hi : registerCount ≤ i) : scan i = cleared i := by
    change 38 ≤ i at hi
    exact resetKeep i (by change i ≠ 16; omega) (by change i ≠ 9; omega)
  have hFirst : SeedScan base n mem 0 scan := by
    have low := w.floor
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hs hr
      obtain ⟨_, _, _, _, _, hl, he, _⟩ := scratch_excludes hs
      exact (resetKeep i hl he).trans (hClear.frame i hs hr)
    · exact (resetKeep _ (by decide) (by decide)).trans hClear.head
    · simp [scan, resetCursorOps, Operation.apply]
    · simp [scan, resetCursorOps, Operation.apply, wc.jump, wc.size]
    · exact (resetKeep _ (by decide) (by decide)).trans hClear.reached
    · rw [resetKeep _ (by decide) (by decide), hClear.tail]
      simp [freeLefts]
    · intro i hi
      rw [resetHigh _ (by omega), hClear.left i hi]
      simp [freeLefts]
    · intro i hi
      exact (resetHigh _ (by omega)).trans (hClear.right i hi)
    · intro i hi
      simp [freeLefts] at hi
  obtain ⟨seeded, b, hs, hSeed, hsb⟩ := Executes.counted Reg.jump Reg.remaining n 10
    seedOne (SeedScan base n mem) (fun _ _ h => h.remaining) (fun _ _ hj h => seedScan_step w hj h)
    0 scan (Nat.zero_le _) hFirst
  let out := Operation.apply seeded (.add Reg.queued Reg.tail Reg.jump)
  have hEnd : Executes Reg.jump (copy Reg.queued Reg.tail) seeded out 1 := .op _ _
  have endKeep (i : ℕ) (hi : i ≠ Reg.queued) : out i = seeded i := by
    simp [out, Operation.apply, Function.update_of_ne, hi]
  have endHigh (i : ℕ) (hi : registerCount ≤ i) : out i = seeded i := by
    change 38 ≤ i at hi
    exact endKeep i (by change i ≠ 37; omega)
  have baseLow := w.floor
  refine ⟨out, 5+(a+(2+(b+1))), .seq begin (.seq hc (.seq hReset (.seq hs hEnd))),
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i hf hr
    exact (endKeep i (scratch_excludes hf).2.2.2.2.2.2.2).trans (hSeed.frame i hf hr)
  · exact (endKeep _ (by decide)).trans hSeed.head
  · exact (endKeep _ (by decide)).trans hSeed.tail
  · simp [out, Operation.apply, hSeed.tail, (w.still hSeed.frame).jump]
  · exact (endKeep _ (by decide)).trans hSeed.reached
  · intro i hi
    exact (endHigh _ (by omega)).trans (hSeed.seen i hi)
  · intro i hi
    exact (endHigh _ (by omega)).trans (hSeed.right i hi)
  · intro i hi
    exact (endHigh _ (by omega)).trans (hSeed.queue i hi)
  · simp only [Nat.sub_zero] at hca hsb
    omega


private def rowReadOps : List Operation := [
  .add Reg.pointer MatchReg.frontier Reg.head,
  .load MatchReg.left Reg.pointer,
  .const Reg.rowOffset 2,
  .add Reg.rowLeft MatchReg.left Reg.jump
]

private def rowOffsetOps : List Operation := [
  .add Reg.rowOffset Reg.rowOffset Reg.vertices, .sub Reg.rowLeft Reg.rowLeft Reg.one
]

def prepareRow : Code :=
  .seq (.linear rowReadOps) (.whileNonzero Reg.rowLeft (.linear rowOffsetOps))

/-- Read the queue head and compute the offset of its row in the comparison matrix. -/
theorem prepareRow_correct {base n : ℕ} {mem : Memory} (w : Layout base n mem) :
    let left := mem (base+4*n+mem Reg.head)
    ∃ out t, Executes Reg.jump prepareRow mem out t ∧ t ≤ 4*left+5 ∧
      out MatchReg.left = left ∧ out Reg.rowOffset = 2+left*n ∧
      ∀ i, i ≠ Reg.pointer → i ≠ MatchReg.left → i ≠ Reg.rowOffset → i ≠ Reg.rowLeft →
        out i = mem i := by
  let addr := base+4*n+mem Reg.head
  let left := mem addr
  let start := rowReadOps.foldl Operation.apply mem
  have loadSafe : base+4*n+mem Reg.head ≠ Reg.pointer := by
    have floor : 38 ≤ base := w.floor
    change base+4*n+mem Reg.head ≠ 11
    omega
  have startExec : Executes Reg.jump (.linear rowReadOps) mem start 4 := Executes.linear _ _ _
  let Inv (i : ℕ) (s : Memory) : Prop :=
    s MatchReg.left = left ∧ s Reg.rowOffset = 2+i*n ∧ s Reg.rowLeft = left-i ∧
    ∀ a, a ≠ Reg.pointer → a ≠ MatchReg.left → a ≠ Reg.rowOffset → a ≠ Reg.rowLeft → s a = mem a
  have startInv : Inv 0 start := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [start, rowReadOps, Operation.apply, Function.update_of_ne, w.frontier, loadSafe, left, addr]
    · simp [start, rowReadOps, Operation.apply]
    · simp [start, rowReadOps, Operation.apply, Function.update_of_ne, w.frontier, loadSafe, left, addr, w.jump]
    · intro i hp hl ho hr
      simp [start, rowReadOps, Operation.apply, Function.update_of_ne, hp, hl, ho, hr]
  have advance (i : ℕ) (s : Memory) (_hi : i < left) (h : Inv i s) :
      ∃ out t, Executes Reg.jump (.linear rowOffsetOps) s out t ∧
        Inv (i+1) out ∧ out Reg.jump = 0 ∧ t ≤ 2 := by
    obtain ⟨hLeft, hOffset, hRemaining, hFrame⟩ := h
    let out := rowOffsetOps.foldl Operation.apply s
    have keep (j : ℕ) (ho : j ≠ Reg.rowOffset) (hr : j ≠ Reg.rowLeft) : out j = s j := by
      simp [out, rowOffsetOps, Operation.apply, Function.update_of_ne, ho, hr]
    have first : s Reg.one = 1 :=
      (hFrame _ (by decide) (by decide) (by decide) (by decide)).trans w.one
    have size : s Reg.vertices = n :=
      (hFrame _ (by decide) (by decide) (by decide) (by decide)).trans w.size
    have stable j hp hl ho hr := (keep j ho hr).trans (hFrame j hp hl ho hr)
    refine ⟨out, 2, Executes.linear _ _ _,
      ⟨(keep _ (by decide) (by decide)).trans hLeft, ?_, ?_, stable⟩,
      (stable _ (by decide) (by decide) (by decide) (by decide)).trans w.jump, le_rfl⟩
    · simp [out, rowOffsetOps, Operation.apply, hOffset, size, Nat.add_mul, Nat.add_assoc]
    · simp only [out, rowOffsetOps, List.foldl_cons, List.foldl_nil, Operation.apply, Function.update_self]
      simp [hRemaining, first]
      omega
  obtain ⟨out, t, hLoop, ⟨hl, ho, _, hf⟩, ht⟩ := Executes.counted Reg.jump Reg.rowLeft left 2
    (.linear rowOffsetOps) Inv (fun _ _ h => h.2.2.1) advance 0 start (Nat.zero_le _) startInv
  refine ⟨out, 4+t, .seq startExec hLoop, ?_, hl, ho, hf⟩
  change 4+t ≤ 4*left+5
  change t ≤ (left-0)*(2+2)+1 at ht
  omega

end Search

namespace Search

open IdealMachine

private def probeRightOps : List Operation :=
  [.add Reg.pointer MatchReg.rightParent MatchReg.right, .load Reg.value Reg.pointer]

private def recordRightOps : List Operation := [
  .add MatchReg.leftCode MatchReg.left Reg.one,
  .store Reg.pointer MatchReg.leftCode,
  .add Reg.pointer MatchReg.rightPartner MatchReg.right,
  .load Reg.value Reg.pointer
]

private def probeMateOps : List Operation := [
  .sub MatchReg.vertex Reg.value Reg.one,
  .add Reg.pointer MatchReg.leftSeen MatchReg.vertex,
  .load Reg.value Reg.pointer
]

private def followMate : Code := .seq (.linear probeMateOps)
  (.ifZero Reg.value (enqueueLeft MatchReg.vertex) .skip)

private def claimRight : Code := .seq (.linear recordRightOps)
  (.ifZero Reg.value (add MatchReg.reachedFree MatchReg.right Reg.one) followMate)

def visitRight : Code := .seq (.linear probeRightOps)
  (.ifZero Reg.value claimRight .skip)

def visitTemps : List ℕ := [Reg.pointer, Reg.value, MatchReg.leftCode, MatchReg.vertex]

private theorem probeRight_effect {base n : ℕ} {mem : Memory} (w : Layout base n mem) :
    let addr := base+3*n+mem MatchReg.right
    probeRightOps.foldl Operation.apply mem =
      Function.update (Function.update mem Reg.pointer addr) Reg.value (mem addr) := by
  intro addr
  have hHi : 38 ≤ base := w.floor
  have hPtr : base+3*n+mem MatchReg.right ≠ Reg.pointer := by
    change base+3*n+mem MatchReg.right ≠ 11
    omega
  simp [probeRightOps, Operation.apply, Function.update_of_ne, w.rightParent, addr, hPtr]

private theorem recordRight_effect {base n : ℕ} {mem : Memory} (w : Layout base n mem)
    (hn : 0 < n) (ptr : mem Reg.pointer = base+3*n+mem MatchReg.right) :
    let parent := base+3*n+mem MatchReg.right
    let mate := base+n+mem MatchReg.right
    let recorded := Function.update
      (Function.update mem MatchReg.leftCode (mem MatchReg.left+1)) parent (mem MatchReg.left+1)
    recordRightOps.foldl Operation.apply mem =
      Function.update (Function.update recorded Reg.pointer mate) Reg.value (mem mate) := by
  intro parent mate recorded
  have floor : 38 ≤ base := w.floor
  have ht : 38 ≤ parent := by dsimp [parent]; omega
  have hm : 38 ≤ mate := by dsimp [mate]; omega
  have hpBase : MatchReg.rightPartner ≠ parent := by change 8 ≠ parent; omega
  have hpRight : MatchReg.right ≠ parent := by change 10 ≠ parent; omega
  have hmPtr : mate ≠ Reg.pointer := by change mate ≠ 11; omega
  have hmCode : mate ≠ MatchReg.leftCode := by change mate ≠ 29; omega
  have hsep : mate ≠ parent := by dsimp [mate, parent]; omega
  change mem Reg.pointer = parent at ptr
  have hmEq : base+n+mem MatchReg.right = mate := rfl
  simp [recordRightOps, Operation.apply, Function.update_of_ne, ptr, w.one, w.rightPartner,
    hpBase, hpRight, hmEq, hmPtr, hmCode, hsep, recorded]

private theorem probeMate_effect {base n : ℕ} {mem : Memory} (w : Layout base n mem) :
    let mate := mem Reg.value-1
    let addr := base+2*n+mate
    probeMateOps.foldl Operation.apply mem =
      Function.update (Function.update (Function.update mem MatchReg.vertex mate) Reg.pointer addr)
        Reg.value (mem addr) := by
  intro mate addr
  have floor : 38 ≤ base := w.floor
  have hHi : 38 ≤ addr := by dsimp [addr]; omega
  have hp : addr ≠ Reg.pointer := by change addr ≠ 11; omega
  have hv : addr ≠ MatchReg.vertex := by change addr ≠ 31; omega
  have he : base+2*n+(mem Reg.value-1) = addr := rfl
  simp [probeMateOps, Operation.apply, Function.update_of_ne, w.one, w.leftSeen, he, mate, hp, hv]

def writeMateDiscovery (base n : ℕ) (mem : Memory) (mate : ℕ) : Memory :=
  Function.update
    (Function.update (Function.update mem (base+2*n+mate) 1)
      (base+4*n+mem Reg.tail) mate)
    Reg.tail (mem Reg.tail+1)

/-- Processing a matched right vertex either schedules its left partner or leaves the queue alone. -/
private theorem followMate_correct {base n : ℕ} {mem : Memory} (w : Layout base n mem)
    (hmate : 0 < mem Reg.value ∧ mem Reg.value ≤ n) :
    let mate := mem Reg.value-1
    let updated := if mem (base+2*n+mate) = 0 then writeMateDiscovery base n mem mate else mem
    ∃ out t, Executes Reg.jump followMate mem out t ∧ t ≤ 9 ∧
      ∀ i, i ∉ visitTemps → out i = updated i := by
  let mate := mem Reg.value-1
  let addr := base+2*n+mate
  let probed := probeMateOps.foldl Operation.apply mem
  have hpExec : Executes Reg.jump (.linear probeMateOps) mem probed 3 := Executes.linear _ _ _
  have effect : probed =
      Function.update (Function.update (Function.update mem MatchReg.vertex mate) Reg.pointer addr)
        Reg.value (mem addr) := probeMate_effect w
  have hpKeep (i : ℕ) (hv : i ≠ MatchReg.vertex) (hp : i ≠ Reg.pointer) (hd : i ≠ Reg.value) :
      probed i = mem i := by simp [effect, Function.update_of_ne, hv, hp, hd]
  have hv : probed Reg.value = mem addr := by simp [effect]
  have hV : probed MatchReg.vertex = mate := by simp [effect]
  have hj : probed Reg.jump = 0 :=
    (hpKeep _ (by decide) (by decide) (by decide)).trans w.jump
  have eqSeen : probed MatchReg.leftSeen = base+2*n :=
    (hpKeep _ (by decide) (by decide) (by decide)).trans w.leftSeen
  have eqFront : probed MatchReg.frontier = base+4*n :=
    (hpKeep _ (by decide) (by decide) (by decide)).trans w.frontier
  have eqTail : probed Reg.tail = mem Reg.tail := hpKeep _ (by decide) (by decide) (by decide)
  have floor := w.floor
  by_cases unseen : mem addr = 0
  · have aLo : registerCount ≤ probed MatchReg.leftSeen := by rw [eqSeen]; omega
    have bLo : registerCount ≤ probed MatchReg.frontier := by rw [eqFront]; omega
    have seenAddr : probed MatchReg.leftSeen+probed MatchReg.vertex = addr := by rw [eqSeen, hV]
    have qAddr : probed MatchReg.frontier+probed Reg.tail = base+4*n+mem Reg.tail := by rw [eqFront, eqTail]
    have hM : mate < n := by dsimp [mate]; omega
    obtain ⟨out, hExec, ht, hm, hq, keep⟩ :=
      enqueueLeft_correct probed MatchReg.vertex (by decide) (by decide)
        ((hpKeep _ (by decide) (by decide) (by decide)).trans w.one) aLo bLo
        (by rw [seenAddr, qAddr]; dsimp [addr]; omega)
    simp only [eqSeen, eqFront, eqTail, hV] at ht hm hq keep
    refine ⟨out, 9, .seq hpExec (.ifYes (hv.trans unseen) hExec), le_rfl, ?_⟩
    intro i hi
    change out i = (if mem addr = 0 then writeMateDiscovery base n mem mate else mem) i
    rw [if_pos unseen]
    by_cases hT : i = Reg.tail
    · subst i
      simpa [writeMateDiscovery] using ht
    by_cases hQ : i = base+4*n+mem Reg.tail
    · subst i
      simpa [writeMateDiscovery, Function.update_of_ne hT] using hq
    by_cases hM' : i = addr
    · subst i
      simpa [writeMateDiscovery, Function.update_of_ne hT, Function.update_of_ne hQ, addr] using hm
    have notPointer : i ≠ Reg.pointer := fun he => hi (by simp [he, visitTemps])
    have notValue : i ≠ Reg.value := fun he => hi (by simp [he, visitTemps])
    have notVertex : i ≠ MatchReg.vertex := fun he => hi (by simp [he, visitTemps])
    rw [keep i notPointer hT hM' hQ, hpKeep i notVertex notPointer notValue]
    simp [writeMateDiscovery, Function.update_of_ne, hT, hQ, show i ≠ base+2*n+mate from hM']
  · refine ⟨probed, 5, .seq hpExec (.ifNo (fun hz => unseen (hv.symm.trans hz)) (.skip _) hj),
      by decide, ?_⟩
    intro i hi
    change probed i = (if mem addr = 0 then writeMateDiscovery base n mem mate else mem) i
    rw [if_neg unseen]
    exact hpKeep i (fun he => hi (by simp [he, visitTemps])) (fun he => hi (by simp [he, visitTemps]))
      (fun he => hi (by simp [he, visitTemps]))


def VisitAgree (actual expected : Memory) : Prop :=
  ∀ i, i ∉ visitTemps → actual i = expected i

private theorem VisitAgree.update {actual expected : Memory} (h : VisitAgree actual expected)
    (i val : ℕ) : VisitAgree (Function.update actual i val) (Function.update expected i val) := by
  intro j hj
  by_cases he : j = i
  · simp [he]
  · simp [Function.update_of_ne he, h j hj]

theorem outside_visitTemps {i : ℕ} (hi : registerCount ≤ i) : i ∉ visitTemps := by
  change 38 ≤ i at hi
  simp only [visitTemps, List.mem_cons, List.not_mem_nil, or_false, not_or]
  change i ≠ 11 ∧ i ≠ 12 ∧ i ≠ 29 ∧ i ≠ 31
  omega

private theorem Layout.of_visitAgreement {base n : ℕ} {mem actual : Memory}
    (w : Layout base n mem) (h : VisitAgree actual mem) : Layout base n actual :=
  ⟨w.floor, (h _ (by decide)).trans w.size, (h _ (by decide)).trans w.one,
    (h _ (by decide)).trans w.jump, (h _ (by decide)).trans w.leftPartner,
    (h _ (by decide)).trans w.rightPartner, (h _ (by decide)).trans w.leftSeen,
    (h _ (by decide)).trans w.rightParent, (h _ (by decide)).trans w.frontier,
    (h _ (by decide)).trans w.output⟩

private theorem writeMateDiscovery_agree {base n : ℕ} {actual expected : Memory}
    (h : VisitAgree actual expected) (mate : ℕ) :
    VisitAgree (writeMateDiscovery base n actual mate) (writeMateDiscovery base n expected mate) := by
  simp only [writeMateDiscovery, h Reg.tail (by decide)]
  exact ((h.update _ _).update _ _).update _ _

def claimUpdate (base n : ℕ) (mem : Memory) : Memory :=
  let j := mem MatchReg.right
  let updated := Function.update mem (base+3*n+j) (mem MatchReg.left+1)
  let partner := mem (base+n+j)
  if partner = 0 then Function.update updated MatchReg.reachedFree (j+1)
  else
    let mate := partner-1
    if mem (base+2*n+mate) = 0 then writeMateDiscovery base n updated mate else updated

private theorem claimRight_correct {base n : ℕ} {mem mid : Memory} (w : Layout base n mem)
    (hMid : VisitAgree mid mem) (hj : mem MatchReg.right < n)
    (ptr : mid Reg.pointer = base+3*n+mem MatchReg.right)
    (partnerBound : mem (base+n+mem MatchReg.right) ≤ n) :
    ∃ out t, Executes Reg.jump claimRight mid out t ∧ t ≤ 15 ∧
      VisitAgree out (claimUpdate base n mem) := by
  let j := mem MatchReg.right
  let parent := base+3*n+j
  let partnerAt := base+n+j
  let p := mem partnerAt
  let recorded := Function.update mem parent (mem MatchReg.left+1)
  let loaded := recordRightOps.foldl Operation.apply mid
  have hRecord : Executes Reg.jump (.linear recordRightOps) mid loaded 4 := Executes.linear _ _ _
  have hRight := hMid MatchReg.right (by decide)
  have hLeft := hMid MatchReg.left (by decide)
  have floor : 38 ≤ base := w.floor
  have parentHigh : 38 ≤ parent := by dsimp [parent]; omega
  have partnerHigh : 38 ≤ partnerAt := by dsimp [partnerAt]; omega
  have hPartner : mid partnerAt = p := hMid _ (outside_visitTemps partnerHigh)
  have effect : loaded = Function.update (Function.update
      (Function.update (Function.update mid MatchReg.leftCode (mem MatchReg.left+1))
        parent (mem MatchReg.left+1)) Reg.pointer partnerAt) Reg.value p := by
    simpa only [hRight, hLeft, j, parent, partnerAt, hPartner, p] using
      (recordRight_effect (w.of_visitAgreement hMid) (by omega) (by rw [hRight]; exact ptr))
  have loadedCode : loaded Reg.value = p := by simp [effect]
  have recordAgree : VisitAgree loaded recorded := by
    intro i hi
    have hp : i ≠ Reg.pointer := fun he => hi (by simp [he, visitTemps])
    have hv : i ≠ Reg.value := fun he => hi (by simp [he, visitTemps])
    have hc : i ≠ MatchReg.leftCode := fun he => hi (by simp [he, visitTemps])
    by_cases he : i = parent
    · subst i
      simp [effect, recorded, Function.update_of_ne, hp, hv]
    · simp [effect, recorded, Function.update_of_ne, hp, hv, hc, he, hMid i hi]
  have lowKeep (i : ℕ) (hi : i < registerCount) : recorded i = mem i := by
    exact Function.update_of_ne (show i ≠ parent from by change i < 38 at hi; omega) _ _
  have loadedLayout : Layout base n loaded :=
    ⟨w.floor, (recordAgree _ (by decide)).trans ((lowKeep _ (by decide)).trans w.size),
      (recordAgree _ (by decide)).trans ((lowKeep _ (by decide)).trans w.one),
      (recordAgree _ (by decide)).trans ((lowKeep _ (by decide)).trans w.jump),
      (recordAgree _ (by decide)).trans ((lowKeep _ (by decide)).trans w.leftPartner),
      (recordAgree _ (by decide)).trans ((lowKeep _ (by decide)).trans w.rightPartner),
      (recordAgree _ (by decide)).trans ((lowKeep _ (by decide)).trans w.leftSeen),
      (recordAgree _ (by decide)).trans ((lowKeep _ (by decide)).trans w.rightParent),
      (recordAgree _ (by decide)).trans ((lowKeep _ (by decide)).trans w.frontier),
      (recordAgree _ (by decide)).trans ((lowKeep _ (by decide)).trans w.output)⟩
  have loadedRight : loaded MatchReg.right = j :=
    (recordAgree _ (by decide)).trans (lowKeep _ (by decide))
  by_cases free : p = 0
  · let out := Operation.apply loaded (.add MatchReg.reachedFree MatchReg.right Reg.one)
    have hExec : Executes Reg.jump (add MatchReg.reachedFree MatchReg.right Reg.one) loaded out 1 :=
      .op _ _
    refine ⟨out, 6, .seq hRecord (.ifYes (loadedCode.trans free) hExec), by decide, ?_⟩
    have follows := recordAgree.update MatchReg.reachedFree (j+1)
    change VisitAgree (Function.update loaded MatchReg.reachedFree
      (loaded MatchReg.right + loaded Reg.one)) (claimUpdate base n mem)
    rw [loadedRight, loadedLayout.one]
    change VisitAgree (Function.update loaded MatchReg.reachedFree (j+1))
      (if p = 0 then Function.update recorded MatchReg.reachedFree (j+1) else _)
    rw [if_pos free]
    exact follows
  · let mate := p-1
    let seen := base+2*n+mate
    have mateLt : mate < n := by change p ≤ n at partnerBound; dsimp [mate]; omega
    have seenHigh : 38 ≤ seen := by dsimp [seen]; omega
    have beforeSeen : loaded seen = mem seen := by
      rw [recordAgree _ (outside_visitTemps seenHigh)]
      refine Function.update_of_ne ?_ _ _
      dsimp [seen, parent, j]
      omega
    obtain ⟨out, t, hRun, hT, hFollow⟩ :=
      followMate_correct loadedLayout (by rw [loadedCode]; change p ≤ n at partnerBound; omega)
    simp only [loadedCode, show p-1 = mate from rfl, show base+2*n+mate = seen from rfl, beforeSeen] at hFollow
    have finalAgree : VisitAgree out (claimUpdate base n mem) := by
      change VisitAgree out (if p = 0 then Function.update recorded MatchReg.reachedFree (j+1)
        else if mem seen = 0 then writeMateDiscovery base n recorded mate else recorded)
      rw [if_neg free]
      by_cases hm : mem seen = 0
      · rw [if_pos hm]
        intro i hi
        have h := hFollow i hi
        rw [if_pos hm] at h
        exact h.trans (writeMateDiscovery_agree recordAgree mate i hi)
      · rw [if_neg hm]
        intro i hi
        have h := hFollow i hi
        rw [if_neg hm] at h
        exact h.trans (recordAgree i hi)
    have jump : out Reg.jump = 0 := by
      rw [finalAgree _ (by decide)]
      change (if p = 0 then Function.update recorded MatchReg.reachedFree (j+1)
        else if mem seen = 0 then writeMateDiscovery base n recorded mate else recorded) Reg.jump = 0
      rw [if_neg free]
      have hjSeen : Reg.jump ≠ base+2*n+mate := by change 3 ≠ seen; omega
      have hjQueue : Reg.jump ≠ base+4*n+recorded Reg.tail := by change 3 ≠ _; omega
      by_cases hm : mem seen = 0
      · rw [if_pos hm]
        simpa [writeMateDiscovery, Function.update_of_ne hjSeen, Function.update_of_ne hjQueue,
          lowKeep Reg.jump (by decide)] using w.jump
      · rw [if_neg hm, lowKeep _ (by decide)]
        exact w.jump
    exact ⟨out, 4+(1+(t+1)), .seq hRecord (.ifNo (fun hz => free (loadedCode.symm.trans hz)) hRun jump),
      by omega, finalAgree⟩

def visitUpdate (base n : ℕ) (mem : Memory) : Memory :=
  if mem (base+3*n+mem MatchReg.right) = 0 then claimUpdate base n mem else mem

/-- A scan records the first incoming edge to the right vertex and updates the frontier only on discovery. -/
theorem visitRight_correct {base n : ℕ} {mem : Memory} (w : Layout base n mem)
    (hj : mem MatchReg.right < n) (partnerBound : mem (base+n+mem MatchReg.right) ≤ n) :
    ∃ out t, Executes Reg.jump visitRight mem out t ∧ t ≤ 18 ∧
      VisitAgree out (visitUpdate base n mem) := by
  let addr := base+3*n+mem MatchReg.right
  let probed := probeRightOps.foldl Operation.apply mem
  have hExec : Executes Reg.jump (.linear probeRightOps) mem probed 2 := Executes.linear _ _ _
  have effect : probed =
    Function.update (Function.update mem Reg.pointer addr) Reg.value (mem addr) := probeRight_effect w
  have hProbed : VisitAgree probed mem := by
    intro i hi
    have hp : i ≠ Reg.pointer := fun he => hi (by simp [he, visitTemps])
    have hv : i ≠ Reg.value := fun he => hi (by simp [he, visitTemps])
    simp [effect, Function.update_of_ne, hp, hv]
  have hVal : probed Reg.value = mem addr := by simp [effect]
  have hPtr : probed Reg.pointer = addr := by simp [effect]
  by_cases fresh : mem addr = 0
  · obtain ⟨out, t, hRun, hT, hAgree⟩ := claimRight_correct w hProbed hj hPtr partnerBound
    refine ⟨out, 2+(1+t), .seq hExec (.ifYes (hVal.trans fresh) hRun), by omega, ?_⟩
    unfold visitUpdate
    rw [if_pos fresh]
    exact hAgree
  · refine ⟨probed, 4, .seq hExec (.ifNo (fun hz => fresh (hVal.symm.trans hz))
      (.skip _) ((hProbed _ (by decide)).trans w.jump)), by decide, ?_⟩
    unfold visitUpdate
    rw [if_neg fresh]
    exact hProbed


private theorem visitUpdate_agree {base n : ℕ} {actual mem : Memory}
    (floor : registerCount ≤ base) (h : VisitAgree actual mem) :
    VisitAgree (visitUpdate base n actual) (visitUpdate base n mem) := by
  have high (i : ℕ) (hi : base ≤ i) : actual i = mem i :=
    h i (outside_visitTemps (floor.trans hi))
  have right := h MatchReg.right (by decide)
  have left := h MatchReg.left (by decide)
  have hParent := high (base+3*n+mem MatchReg.right) (by omega)
  have hMate := high (base+n+mem MatchReg.right) (by omega)
  let p := mem (base+n+mem MatchReg.right)
  have hSeen := high (base+2*n+(p-1)) (by omega)
  simp only [visitUpdate, claimUpdate, right, left, hParent, hMate]
  by_cases fresh : mem (base+3*n+mem MatchReg.right) = 0
  · rw [if_pos fresh, if_pos fresh]
    let c := base+3*n+mem MatchReg.right
    have put := h.update c (mem MatchReg.left+1)
    by_cases free : p = 0
    · simp only [p] at free
      simp only [if_pos free]
      exact put.update _ _
    · simp only [p] at free
      simp only [if_neg free]
      change VisitAgree
        (if actual (base+2*n+(p-1)) = 0 then
          writeMateDiscovery base n (Function.update actual c (mem MatchReg.left+1)) (p-1)
          else Function.update actual c (mem MatchReg.left+1))
        (if mem (base+2*n+(p-1)) = 0 then
          writeMateDiscovery base n (Function.update mem c (mem MatchReg.left+1)) (p-1)
          else Function.update mem c (mem MatchReg.left+1))
      rw [hSeen]
      split
      · exact writeMateDiscovery_agree put _
      · exact put
  · simp [if_neg fresh, h]

private theorem visitUpdate_keep {base n : ℕ} {mem : Memory} (i : ℕ)
    (hParent : i ≠ base+3*n+mem MatchReg.right)
    (hSeen : i ≠ base+2*n+(mem (base+n+mem MatchReg.right)-1))
    (hQueue : i ≠ base+4*n+mem Reg.tail)
    (hTail : i ≠ Reg.tail) (hFree : i ≠ MatchReg.reachedFree)
    (hLo : registerCount ≤ base) :
    visitUpdate base n mem i = mem i := by
  have e : (Function.update mem (base+3*n+mem MatchReg.right) (mem MatchReg.left+1)) Reg.tail =
      mem Reg.tail := by
    exact Function.update_of_ne (by change 25 ≠ _; change 38 ≤ base at hLo; omega) _ _
  unfold visitUpdate claimUpdate
  dsimp only
  split
  · split
    · simp [Function.update_of_ne, hParent, hFree]
    · split
      · simp [writeMateDiscovery, e, Function.update_of_ne, hParent, hSeen, hQueue, hTail]
      · exact Function.update_of_ne hParent _ _
  · rfl

private theorem visitUpdate_keepLow {base n : ℕ} {mem : Memory} (w : Layout base n mem) (i : ℕ)
    (hi : i < registerCount) (ht : i ≠ Reg.tail) (hf : i ≠ MatchReg.reachedFree) :
    visitUpdate base n mem i = mem i := by
  have low := w.floor
  exact visitUpdate_keep _ (by omega) (by omega) (by omega) ht hf low

private def edgeProbeOps : List Operation := [
  .add Reg.pointer Reg.matrix Reg.rowOffset,
  .add Reg.pointer Reg.pointer MatchReg.right,
  .load Reg.value Reg.pointer
]

private def scanAdvanceOps : List Operation := [
  .add MatchReg.right MatchReg.right Reg.one,
  .sub Reg.remaining Reg.remaining Reg.one
]

private def considerRight : Code := .ifZero MatchReg.reachedFree
  (.seq (.linear edgeProbeOps) (.ifZero Reg.value .skip visitRight)) .skip

def scanRight : Code := .seq considerRight (.linear scanAdvanceOps)

def considerUpdate (base n : ℕ) (mem : Memory) : Memory :=
  if mem MatchReg.reachedFree = 0 ∧
    mem (mem Reg.matrix+mem Reg.rowOffset+mem MatchReg.right) ≠ 0
  then visitUpdate base n mem
  else mem

private theorem considerUpdate_keepLow {base n : ℕ} {mem : Memory} (w : Layout base n mem) (i : ℕ)
    (hi : i < registerCount) (ht : i ≠ Reg.tail) (hf : i ≠ MatchReg.reachedFree) :
    considerUpdate base n mem i = mem i := by
  unfold considerUpdate
  split
  · exact visitUpdate_keepLow w i hi ht hf
  · rfl

private theorem considerRight_correct {base n : ℕ} {mem : Memory} (w : Layout base n mem)
    (hMatrix : registerCount ≤ mem Reg.matrix) (hj : mem MatchReg.right < n)
    (hPartner : mem (base+n+mem MatchReg.right) ≤ n) :
    ∃ out t, Executes Reg.jump considerRight mem out t ∧ t ≤ 24 ∧
      VisitAgree out (considerUpdate base n mem) := by
  by_cases hFree : mem MatchReg.reachedFree = 0
  · let a := mem Reg.matrix+mem Reg.rowOffset+mem MatchReg.right
    let probe := edgeProbeOps.foldl Operation.apply mem
    have hProbe : Executes Reg.jump (.linear edgeProbeOps) mem probe 3 := Executes.linear _ _ _
    have ha : mem Reg.matrix+mem Reg.rowOffset+mem MatchReg.right ≠ Reg.pointer := by
      change 38 ≤ mem Reg.matrix at hMatrix
      change _ ≠ 11
      omega
    have effect : probe = Function.update
        (Function.update (Function.update mem Reg.pointer (mem Reg.matrix+mem Reg.rowOffset)) Reg.pointer a)
        Reg.value (mem a) := by
      simp [probe, edgeProbeOps, Operation.apply, Function.update_of_ne, a, ha]
    have probeAgree : VisitAgree probe mem := by
      intro i hi
      have hp : i ≠ Reg.pointer := fun he => hi (by simp [he, visitTemps])
      have hv : i ≠ Reg.value := fun he => hi (by simp [he, visitTemps])
      simp [effect, Function.update_of_ne, hp, hv]
    have probeValue : probe Reg.value = mem a := by simp [effect]
    by_cases hEdge : mem a = 0
    · refine ⟨probe, 5, .ifYes hFree (.seq hProbe (.ifYes (probeValue.trans hEdge) (.skip _))), by decide, ?_⟩
      have he : ¬(mem MatchReg.reachedFree = 0 ∧ mem a ≠ 0) := fun h => h.2 hEdge
      unfold considerUpdate
      rw [if_neg he]
      exact probeAgree
    · have probeRight : probe MatchReg.right = mem MatchReg.right := probeAgree _ (by decide)
      obtain ⟨out, t, hVisit, hTime, hAgree⟩ :=
        visitRight_correct (w.of_visitAgreement probeAgree) (probeRight.symm ▸ hj)
          (by rw [probeRight]; exact (probeAgree _ (outside_visitTemps (by have := w.floor; omega))).trans_le hPartner)
      have updateAgree := visitUpdate_agree (n := n) w.floor probeAgree
      have agreement : VisitAgree out (visitUpdate base n mem) :=
        fun i hi => (hAgree i hi).trans (updateAgree i hi)
      have jump : out Reg.jump = 0 :=
        (agreement _ (by decide)).trans
          ((visitUpdate_keepLow w _ (by decide) (by decide) (by decide)).trans w.jump)
      refine ⟨out, 1+(3+(1+(t+1))),
        .ifYes hFree (.seq hProbe (.ifNo (fun h => hEdge (probeValue.symm.trans h)) hVisit jump)),
        by omega, ?_⟩
      unfold considerUpdate
      rw [if_pos ⟨hFree, hEdge⟩]
      exact agreement
  · refine ⟨mem, 2, .ifNo hFree (.skip _) w.jump, by decide, ?_⟩
    unfold considerUpdate
    rw [if_neg (fun h => hFree h.1)]
    exact fun _ _ => rfl

def scanUpdate (base n : ℕ) (mem : Memory) : Memory :=
  Function.update
    (Function.update (considerUpdate base n mem) MatchReg.right (mem MatchReg.right+1))
    Reg.remaining (mem Reg.remaining-1)

/-- One step of a matrix row scan advances the cursor and, on a first right discovery, records its edge. -/
theorem scanRight_correct {base n : ℕ} {mem : Memory} (w : Layout base n mem)
    (hMatrix : registerCount ≤ mem Reg.matrix) (hj : mem MatchReg.right < n)
    (hPartner : mem (base+n+mem MatchReg.right) ≤ n) :
    ∃ out t, Executes Reg.jump scanRight mem out t ∧ t ≤ 26 ∧
      VisitAgree out (scanUpdate base n mem) := by
  obtain ⟨mid, t, hExec, hTime, hAgree⟩ := considerRight_correct w hMatrix hj hPartner
  let out := scanAdvanceOps.foldl Operation.apply mid
  have keep (i : ℕ) (hi : i < registerCount) (hta : i ≠ Reg.tail)
      (hf : i ≠ MatchReg.reachedFree) (ht : i ∉ visitTemps) : mid i = mem i :=
    (hAgree i ht).trans (considerUpdate_keepLow w i hi hta hf)
  have one : mid Reg.one = 1 := (keep _ (by decide) (by decide) (by decide) (by decide)).trans w.one
  have right : mid MatchReg.right = mem MatchReg.right := keep _ (by decide) (by decide) (by decide) (by decide)
  have remaining : mid Reg.remaining = mem Reg.remaining := keep _ (by decide) (by decide) (by decide) (by decide)
  have effect : out = Function.update (Function.update mid MatchReg.right (mem MatchReg.right+1))
      Reg.remaining (mem Reg.remaining-1) := by
    simp [out, scanAdvanceOps, Operation.apply, one, right, remaining]
  refine ⟨out, t+2, .seq hExec (Executes.linear _ _ _), by omega, ?_⟩
  unfold scanUpdate
  rw [effect]
  exact (hAgree.update _ _).update _ _


theorem scanUpdate_keep {base n : ℕ} {mem : Memory} (w : Layout base n mem) (i : ℕ)
    (hi : i < base+2*n) (hr : i ≠ MatchReg.right) (hm : i ≠ Reg.remaining)
    (ht : i ≠ Reg.tail) (hf : i ≠ MatchReg.reachedFree) : scanUpdate base n mem i = mem i := by
  rw [scanUpdate, Function.update_of_ne hm, Function.update_of_ne hr]
  unfold considerUpdate
  split
  · exact visitUpdate_keep _ (by omega) (by omega) (by omega) ht hf w.floor
  · rfl

private theorem scanUpdate_agree {base n : ℕ} {actual mem : Memory}
    (floor : registerCount ≤ base) (hMatrix : registerCount ≤ mem Reg.matrix)
    (h : VisitAgree actual mem) : VisitAgree (scanUpdate base n actual) (scanUpdate base n mem) := by
  have hRight := h MatchReg.right (by decide)
  have hFree := h MatchReg.reachedFree (by decide)
  have hMatrixEq := h Reg.matrix (by decide)
  have hRow := h Reg.rowOffset (by decide)
  have hRem := h Reg.remaining (by decide)
  have hEdge := h (mem Reg.matrix+mem Reg.rowOffset+mem MatchReg.right)
    (outside_visitTemps (by omega))
  have consider : VisitAgree (considerUpdate base n actual) (considerUpdate base n mem) := by
    simp only [considerUpdate, hRight, hFree, hMatrixEq, hRow, hEdge]
    split
    · exact visitUpdate_agree floor h
    · exact h
  simp only [scanUpdate, hRight, hRem]
  exact (consider.update _ _).update _ _

def seedRightOps : List Operation :=
  [.const MatchReg.right 0, .add Reg.remaining Reg.vertices Reg.jump]

def scanRow : Code :=
  .seq (.linear seedRightOps) (.whileNonzero Reg.remaining scanRight)

private def scanRowState (base n : ℕ) (input : Memory) : ℕ → Memory
  | 0 => Function.update (Function.update input MatchReg.right 0) Reg.remaining n
  | j+1 => scanUpdate base n (scanRowState base n input j)

private structure RowScan (base n : ℕ) (input : Memory) (j : ℕ) (mem : Memory) : Prop where
  agreement : VisitAgree mem (scanRowState base n input j)
  layout : Layout base n mem
  right : mem MatchReg.right = j
  remaining : mem Reg.remaining = n-j
  matrix : mem Reg.matrix = input Reg.matrix
  partner : ∀ i < n, mem (base+n+i) = input (base+n+i)

/-- The emitted countdown scans exactly the n right-hand positions of the current row. -/
private theorem scanRow_correct {base n : ℕ} {mem : Memory} (w : Layout base n mem)
    (hMatrix : registerCount ≤ mem Reg.matrix) (hPartner : ∀ i<n, mem (base+n+i) ≤ n) :
    ∃ out t, Executes Reg.jump scanRow mem out t ∧ RowScan base n mem n out ∧ t ≤ 28*n+3 := by
  let start := seedRightOps.foldl Operation.apply mem
  have hInit : Executes Reg.jump (.linear seedRightOps) mem start 2 := Executes.linear _ _ _
  have seedEffect : start = scanRowState base n mem 0 := by
    simp [start, scanRowState, seedRightOps, Operation.apply, Function.update_of_ne, w.size, w.jump]
  have seedKeep (i : ℕ) (hr : i ≠ MatchReg.right) (hm : i ≠ Reg.remaining) : start i = mem i := by
    rw [seedEffect]
    exact (Function.update_of_ne hm _ _).trans (Function.update_of_ne hr _ _)
  have layout : Layout base n start :=
    ⟨w.floor, (seedKeep _ (by decide) (by decide)).trans w.size,
      (seedKeep _ (by decide) (by decide)).trans w.one,
      (seedKeep _ (by decide) (by decide)).trans w.jump,
      (seedKeep _ (by decide) (by decide)).trans w.leftPartner,
      (seedKeep _ (by decide) (by decide)).trans w.rightPartner,
      (seedKeep _ (by decide) (by decide)).trans w.leftSeen,
      (seedKeep _ (by decide) (by decide)).trans w.rightParent,
      (seedKeep _ (by decide) (by decide)).trans w.frontier,
      (seedKeep _ (by decide) (by decide)).trans w.output⟩
  have first : RowScan base n mem 0 start := by
    refine ⟨fun i _ => congrFun seedEffect i, layout, ?_, ?_, seedKeep _ (by decide) (by decide), ?_⟩
    · simp [seedEffect, scanRowState]
    · simp [seedEffect, scanRowState]
    · intro i _
      have hi : 38 ≤ base+n+i := (w.floor.trans (by omega))
      exact seedKeep _ (by change _ ≠ 10; omega) (by change _ ≠ 9; omega)
  have next (j : ℕ) (current : Memory) (hj : j < n) (h : RowScan base n mem j current) :
      ∃ out t, Executes Reg.jump scanRight current out t ∧ RowScan base n mem (j+1) out ∧
      out Reg.jump = 0 ∧ t ≤ 26 := by
    have currentMatrix : registerCount ≤ current Reg.matrix := h.matrix.symm ▸ hMatrix
    obtain ⟨out, t, hRun, hT, hAgree⟩ :=
      scanRight_correct h.layout currentMatrix (by rw [h.right]; exact hj) (by rw [h.right, h.partner j hj]; exact hPartner j hj)
    have keep (i : ℕ) (hi : i < registerCount) (hv : i ∉ visitTemps)
        (hr : i ≠ MatchReg.right) (hm : i ≠ Reg.remaining) (ht : i ≠ Reg.tail)
        (hf : i ≠ MatchReg.reachedFree) : out i = current i := by
      exact (hAgree i hv).trans (scanUpdate_keep h.layout _ (by have := w.floor; omega) hr hm ht hf)
    have hjump : out Reg.jump = 0 :=
      (keep _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.layout.jump
    have outLayout : Layout base n out :=
      ⟨w.floor, (keep _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.layout.size,
        (keep _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.layout.one,
        hjump,
        (keep _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.layout.leftPartner,
        (keep _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.layout.rightPartner,
        (keep _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.layout.leftSeen,
        (keep _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.layout.rightParent,
        (keep _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.layout.frontier,
        (keep _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.layout.output⟩
    have hPureMatrix : registerCount ≤ scanRowState base n mem j Reg.matrix := by
      rw [← h.agreement _ (by decide)]
      exact currentMatrix
    refine ⟨out, t, hRun, ⟨?_, outLayout, ?_, ?_,
      (keep _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.matrix,
      ?_⟩, hjump, hT⟩
    · have step := scanUpdate_agree (n := n) w.floor hPureMatrix h.agreement
      exact fun i hi => (hAgree i hi).trans (step i hi)
    · rw [hAgree _ (by decide)]
      simp [scanUpdate, h.right]
    · rw [hAgree _ (by decide)]
      simp only [scanUpdate, Function.update_self, h.remaining]
      omega
    · intro i hi
      have high : 38 ≤ base+n+i := w.floor.trans (by omega)
      rw [hAgree _ (outside_visitTemps high), scanUpdate_keep h.layout _
        (by omega) (by change _ ≠ 10; omega) (by change _ ≠ 9; omega) (by change _ ≠ 25; omega)
        (by change _ ≠ 34; omega)]
      exact h.partner i hi
  obtain ⟨out, t, hScan, hFinal, ht⟩ := Executes.counted Reg.jump Reg.remaining n 26 scanRight
    (RowScan base n mem) (fun _ _ h => h.remaining) next 0 start (Nat.zero_le _) first
  refine ⟨out, 2+t, .seq hInit hScan, hFinal, ?_⟩
  omega


def finishRow : Code :=
  .seq (advance Reg.head)
    (.ifZero MatchReg.reachedFree (sub Reg.queued Reg.tail Reg.head) (set Reg.queued 0))

def finishRowState (mem : Memory) : Memory :=
  Function.update (Function.update mem Reg.head (mem Reg.head+1)) Reg.queued
    (if mem MatchReg.reachedFree = 0 then mem Reg.tail-(mem Reg.head+1) else 0)

theorem finishRow_correct (mem : Memory) (one : mem Reg.one = 1) (zero : mem Reg.jump = 0) :
    ∃ t, Executes Reg.jump finishRow mem (finishRowState mem) t ∧ t ≤ 4 := by
  let mid := Operation.apply mem (.add Reg.head Reg.head Reg.one)
  have advance : Executes Reg.jump (IdealMachine.advance Reg.head) mem mid 1 := .op _ _
  have hMid : mid = Function.update mem Reg.head (mem Reg.head+1) := by simp [mid, Operation.apply, one]
  have found : mid MatchReg.reachedFree = mem MatchReg.reachedFree := by simp [hMid]
  by_cases free : mem MatchReg.reachedFree = 0
  · let out := Operation.apply mid (.sub Reg.queued Reg.tail Reg.head)
    have done : Executes Reg.jump (sub Reg.queued Reg.tail Reg.head) mid out 1 := .op _ _
    have he : out = finishRowState mem := by simp [out, hMid, Operation.apply, finishRowState, free]
    exact ⟨3, he ▸ .seq advance (.ifYes (found.trans free) done), by decide⟩
  · let out := Operation.apply mid (.const Reg.queued 0)
    have done : Executes Reg.jump (set Reg.queued 0) mid out 1 := .op _ _
    have he : out = finishRowState mem := by simp [out, hMid, Operation.apply, finishRowState, free]
    have jump : out Reg.jump = 0 := by simp [out, hMid, Operation.apply, zero]
    exact ⟨4, he ▸ .seq advance (.ifNo (fun hz => free (found.symm.trans hz)) done jump), by decide⟩

def processRow : Code := .seq prepareRow (.seq scanRow finishRow)

def search : Code := .seq startSearch (.whileNonzero Reg.queued processRow)

/-- A queue iteration reads its next left vertex, scans its row, then advances the queue head. -/
private theorem processRow_correct {base n : ℕ} {mem : Memory} (w : Layout base n mem)
    (hMatrix : registerCount ≤ mem Reg.matrix) (hPartner : ∀ i<n, mem (base+n+i) ≤ n) :
    let left := mem (base+4*n+mem Reg.head)
    ∃ prepared scanned t, Executes Reg.jump processRow mem (finishRowState scanned) t ∧
      t ≤ 4*left+28*n+12 ∧
      Layout base n prepared ∧ prepared MatchReg.left = left ∧ prepared Reg.rowOffset = 2+left*n ∧
      (∀ i, i ≠ Reg.pointer → i ≠ MatchReg.left → i ≠ Reg.rowOffset → i ≠ Reg.rowLeft →
        prepared i = mem i) ∧
      RowScan base n prepared n scanned := by
  obtain ⟨prepared, a, hRead, ha, hLeft, hOffset, keep⟩ := prepareRow_correct w
  have preparedLayout : Layout base n prepared :=
    ⟨w.floor, (keep _ (by decide) (by decide) (by decide) (by decide)).trans w.size,
      (keep _ (by decide) (by decide) (by decide) (by decide)).trans w.one,
      (keep _ (by decide) (by decide) (by decide) (by decide)).trans w.jump,
      (keep _ (by decide) (by decide) (by decide) (by decide)).trans w.leftPartner,
      (keep _ (by decide) (by decide) (by decide) (by decide)).trans w.rightPartner,
      (keep _ (by decide) (by decide) (by decide) (by decide)).trans w.leftSeen,
      (keep _ (by decide) (by decide) (by decide) (by decide)).trans w.rightParent,
      (keep _ (by decide) (by decide) (by decide) (by decide)).trans w.frontier,
      (keep _ (by decide) (by decide) (by decide) (by decide)).trans w.output⟩
  have prepMatrix : registerCount ≤ prepared Reg.matrix := by
    rw [keep _ (by decide) (by decide) (by decide) (by decide)]
    exact hMatrix
  have prepPartner (i : ℕ) (hi : i < n) : prepared (base+n+i) ≤ n := by
    have high : 38 ≤ base+n+i := w.floor.trans (by omega)
    rw [keep _ (by change _ ≠ 11; omega) (by change _ ≠ 16; omega)
      (by change _ ≠ 19; omega) (by change _ ≠ 18; omega)]
    exact hPartner i hi
  obtain ⟨scanned, b, hScan, hRow, hb⟩ := scanRow_correct preparedLayout prepMatrix prepPartner
  obtain ⟨c, hFinish, hc⟩ := finishRow_correct scanned hRow.layout.one hRow.layout.jump
  exact ⟨prepared, scanned, a+(b+c), .seq hRead (.seq hScan hFinish),
    by omega, preparedLayout, hLeft, hOffset, keep, hRow⟩

private def tracePartnerOps : List Operation := [
  .sub MatchReg.right MatchReg.rightCode Reg.one,
  .add Reg.pointer MatchReg.rightParent MatchReg.right,
  .load MatchReg.leftCode Reg.pointer,
  .sub MatchReg.left MatchReg.leftCode Reg.one,
  .add Reg.pointer MatchReg.leftPartner MatchReg.left,
  .load MatchReg.nextRight Reg.pointer
]

private def swapPartnerOps : List Operation := [
  .store Reg.pointer MatchReg.rightCode,
  .add Reg.pointer MatchReg.rightPartner MatchReg.right,
  .store Reg.pointer MatchReg.leftCode,
  .add MatchReg.rightCode MatchReg.nextRight Reg.jump
]

private def augmentStep : Code := .seq (.linear tracePartnerOps) (.linear swapPartnerOps)

def augment : Code := .seq (copy MatchReg.rightCode MatchReg.reachedFree)
  (.whileNonzero MatchReg.rightCode augmentStep)

/-- One backwards step flips the two table cells and carries the old right partner to the next step. -/
private theorem augmentStep_correct {base n : ℕ} {mem : Memory} (w : Layout base n mem)
    (hr : 0 < mem MatchReg.rightCode ∧ mem MatchReg.rightCode ≤ n)
    (hp : 0 < mem (base+3*n+(mem MatchReg.rightCode-1)) ∧
      mem (base+3*n+(mem MatchReg.rightCode-1)) ≤ n) :
    let j := mem MatchReg.rightCode-1
    let p := mem (base+3*n+j)
    let left := base+(p-1)
    let right := base+n+j
    ∃ out, Executes Reg.jump augmentStep mem out 10 ∧
      out MatchReg.rightCode = mem left ∧ out left = mem MatchReg.rightCode ∧ out right = p ∧
      ∀ i, i ∉ [MatchReg.right, Reg.pointer, MatchReg.leftCode, MatchReg.left,
          MatchReg.nextRight, MatchReg.rightCode] →
        i ≠ left → i ≠ right → out i = mem i := by
  let j := mem MatchReg.rightCode-1
  let par := base+3*n+j
  let p := mem par
  let left := base+(p-1)
  let right := base+n+j
  have jn : j < n := by dsimp [j]; omega
  have pn : p-1 < n := by change 0 < p ∧ p ≤ n at hp; omega
  have hsep : left ≠ right := by dsimp [left,right]; omega
  have floor : 38 ≤ base := w.floor
  have pHigh : 38 ≤ par := by dsimp [par]; omega
  have lHigh : 38 ≤ left := by dsimp [left]; omega
  have rHigh : 38 ≤ right := by dsimp [right]; omega
  have pPtr : par ≠ Reg.pointer := by change par ≠ 11; omega
  have pRight : par ≠ MatchReg.right := by change par ≠ 10; omega
  have lPtr : left ≠ Reg.pointer := by change left ≠ 11; omega
  have lRight : left ≠ MatchReg.right := by change left ≠ 10; omega
  have lCode : left ≠ MatchReg.leftCode := by change left ≠ 29; omega
  have lLeft : left ≠ MatchReg.left := by change left ≠ 16; omega
  let traced := tracePartnerOps.foldl Operation.apply mem
  have hTrace : Executes Reg.jump (.linear tracePartnerOps) mem traced 6 := Executes.linear _ _ _
  let atParent := Function.update (Function.update mem MatchReg.right j) Reg.pointer par
  let atLeft := Function.update (Function.update
    (Function.update atParent MatchReg.leftCode p) MatchReg.left (p-1)) Reg.pointer left
  have tracedEffect : traced = Function.update atLeft MatchReg.nextRight (mem left) := by
    simp [traced, tracePartnerOps, Operation.apply, Function.update_of_ne, atParent, atLeft,
      w.one, w.rightParent, w.leftPartner, j, par, p, left, pPtr, pRight, lPtr, lRight, lCode, lLeft]
  have traceKeep (i : ℕ) (hr : i ≠ MatchReg.right) (hp : i ≠ Reg.pointer) (hc : i ≠ MatchReg.leftCode)
      (hl : i ≠ MatchReg.left) (hn : i ≠ MatchReg.nextRight) : traced i = mem i := by
    simp [tracedEffect, atLeft, atParent, Function.update_of_ne, hr, hp, hc, hl, hn]
  have tPtr : traced Reg.pointer = left := by simp [tracedEffect, atLeft]
  have tOld : traced MatchReg.nextRight = mem left := by simp [tracedEffect]
  have tRight : traced MatchReg.right = j := by simp [tracedEffect, atLeft, atParent]
  have tCode : traced MatchReg.leftCode = p := by simp [tracedEffect, atLeft, atParent]
  have tCur : traced MatchReg.rightCode = mem MatchReg.rightCode :=
    traceKeep _ (by decide) (by decide) (by decide) (by decide) (by decide)
  have tRightBase : traced MatchReg.rightPartner = base+n :=
    (traceKeep _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans w.rightPartner
  have tZero : traced Reg.jump = 0 :=
    (traceKeep _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans w.jump
  let out := swapPartnerOps.foldl Operation.apply traced
  let leftEdit := Function.update traced left (mem MatchReg.rightCode)
  have lBase : MatchReg.rightPartner ≠ left := by change 8 ≠ left; omega
  have lOld : MatchReg.nextRight ≠ left := by change 30 ≠ left; omega
  have lZero : Reg.jump ≠ left := by change 3 ≠ left; omega
  have rOld : MatchReg.nextRight ≠ right := by change 30 ≠ right; omega
  have rZero : Reg.jump ≠ right := by change 3 ≠ right; omega
  have effect : out = Function.update
      (Function.update (Function.update leftEdit Reg.pointer right) right p)
      MatchReg.rightCode (mem left) := by
    simp [out, swapPartnerOps, Operation.apply, Function.update_of_ne, tPtr, tOld, tRight,
      tCode, tCur, tRightBase, tZero, leftEdit, right, lBase, lOld, lZero,
      lRight.symm, lCode.symm, rOld, rZero]
  have lCur : left ≠ MatchReg.rightCode := by change left ≠ 35; omega
  have rCur : right ≠ MatchReg.rightCode := by change right ≠ 35; omega
  refine ⟨out, .seq hTrace (Executes.linear _ _ _), ?_, ?_, ?_, ?_⟩
  · rw [effect, Function.update_self]
  · change out left = mem MatchReg.rightCode
    rw [effect, Function.update_of_ne lCur, Function.update_of_ne hsep,
      Function.update_of_ne lPtr]
    simp only [leftEdit, Function.update_self]
  · change out right = p
    rw [effect, Function.update_of_ne rCur, Function.update_self]
  · intro i hi hl hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
    obtain ⟨hi, hp, hc, hleft, hn, hu⟩ := hi
    rw [effect, Function.update_of_ne hu, Function.update_of_ne hr, Function.update_of_ne hp]
    change Function.update traced left (mem MatchReg.rightCode) i = mem i
    rw [Function.update_of_ne hl]
    exact traceKeep i hi hp hc hleft hn


/-- The parent and left-partner cells prescribe the order of the backwards updates. -/
inductive StoredTrace (base n : ℕ) (mem : Memory) : ℕ → List (ℕ × ℕ) → Prop where
  | stop : StoredTrace base n mem 0 []
  | step {l r code tail} (hl : l < n) (hr : r < n)
      (parent : mem (base+3*n+r) = l+1) (partner : mem (base+l) = code)
      (distinct : l ∉ tail.map Prod.fst) (rest : StoredTrace base n mem code tail) :
      StoredTrace base n mem (r+1) ((l,r)::tail)

private theorem StoredTrace.left_lt {base n code : ℕ} {mem : Memory} {moves : List (ℕ × ℕ)}
    (trace : StoredTrace base n mem code moves) : ∀ p ∈ moves, p.1 < n := by
  induction trace with
  | stop => simp
  | @step l r code tail hl hr hp hc hf rest ih =>
    intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact hl
    · exact ih p hp

private theorem StoredTrace.congr {base n code : ℕ} {mem out : Memory} {moves : List (ℕ × ℕ)}
    (trace : StoredTrace base n mem code moves)
    (keep : ∀ p ∈ moves, out (base+3*n+p.2) = mem (base+3*n+p.2) ∧
      out (base+p.1) = mem (base+p.1)) : StoredTrace base n out code moves := by
  induction trace with
  | stop => exact .stop
  | @step l r code tail hl hr hp hc hf rest ih =>
    have here := keep (l,r) List.mem_cons_self
    refine .step hl hr (here.1.trans hp) (here.2.trans hc) hf ?_
    exact ih (fun p hp => keep p (List.mem_cons_of_mem _ hp))

def matchPair (base n : ℕ) (mem : Memory) (p : ℕ × ℕ) : Memory :=
  Function.update (Function.update mem (base+p.1) (p.2+1)) (base+n+p.2) (p.1+1)

private theorem matchPair_fold_congr (base n : ℕ) (moves : List (ℕ × ℕ)) (mem other : Memory)
    (i : ℕ) (h : mem i = other i) :
    (moves.foldl (matchPair base n) mem) i = (moves.foldl (matchPair base n) other) i := by
  induction moves generalizing mem other with
  | nil => exact h
  | cons p tail ih =>
    simp only [List.foldl_cons]
    apply ih
    by_cases hr : i = base+n+p.2
    · simp [matchPair, hr]
    by_cases hl : i = base+p.1
    · subst i
      simp [matchPair, hr]
    · simp only [matchPair, Function.update_of_ne hr, Function.update_of_ne hl, h]

/-- Every saved parent on a trace is followed by the emitted loop. Its high-memory effect
is exactly the sequence of paired writes. -/
private theorem augmentLoop_correct {base n code : ℕ} {mem : Memory} {moves : List (ℕ × ℕ)}
    (w : Layout base n mem) (trace : StoredTrace base n mem code moves) (active : mem MatchReg.rightCode = code) :
    ∃ out t, Executes Reg.jump (.whileNonzero MatchReg.rightCode augmentStep) mem out t ∧
      Layout base n out ∧ out MatchReg.rightCode = 0 ∧ t ≤ 12*moves.length+1 ∧
      (∀ i, registerCount ≤ i → out i = (moves.foldl (matchPair base n) mem) i) ∧
      ∀ i, i ∉ [MatchReg.right, Reg.pointer, MatchReg.leftCode, MatchReg.left,
        MatchReg.nextRight, MatchReg.rightCode] → i < registerCount → out i = mem i := by
  induction moves generalizing mem code with
  | nil =>
    cases trace
    exact ⟨mem, 1, .done active, w, active, le_rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩
  | cons move tail ih =>
    cases trace with
    | @step l r code tail hl hr hp hc hf rest =>
      have hj : mem MatchReg.rightCode-1 = r := by omega
      obtain ⟨next, hStep, hCode, hLeft, hRight, hFrame⟩ := augmentStep_correct w
        (by omega) (by rw [hj, hp]; omega)
      simp only [hj, hp, Nat.add_sub_cancel] at hCode hLeft hRight hFrame
      have floor := w.floor
      have hBoundL : registerCount ≤ base+l := by omega
      have hBoundR : registerCount ≤ base+n+r := by omega
      have keepLo (i : ℕ) (hNot : i ∉ [MatchReg.right, Reg.pointer, MatchReg.leftCode,
          MatchReg.left, MatchReg.nextRight, MatchReg.rightCode]) (hi : i < registerCount) :
          next i = mem i :=
        hFrame i hNot (by omega) (by omega)
      have keepHigh (i : ℕ) (hi : registerCount ≤ i) (hL : i ≠ base+l) (hR : i ≠ base+n+r) :
          next i = mem i := by
        change 38 ≤ i at hi
        apply hFrame i _ hL hR
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        change i ≠ 10 ∧ i ≠ 11 ∧ i ≠ 29 ∧ i ≠ 16 ∧ i ≠ 30 ∧ i ≠ 35
        omega
      have layout : Layout base n next :=
        ⟨floor, (keepLo _ (by decide) (by decide)).trans w.size,
          (keepLo _ (by decide) (by decide)).trans w.one,
          (keepLo _ (by decide) (by decide)).trans w.jump,
          (keepLo _ (by decide) (by decide)).trans w.leftPartner,
          (keepLo _ (by decide) (by decide)).trans w.rightPartner,
          (keepLo _ (by decide) (by decide)).trans w.leftSeen,
          (keepLo _ (by decide) (by decide)).trans w.rightParent,
          (keepLo _ (by decide) (by decide)).trans w.frontier,
          (keepLo _ (by decide) (by decide)).trans w.output⟩
      have nextTrace : StoredTrace base n next code tail := rest.congr (fun p hp' => by
        have hP : p.1 < n := rest.left_lt p hp'
        have hDistinct : p.1 ≠ l := fun he => hf (List.mem_map.2 ⟨p, hp', he⟩)
        exact ⟨keepHigh _ (by omega) (by omega) (by omega),
          keepHigh _ (by omega) (by omega) (by omega)⟩)
      obtain ⟨out, t, hRest, hLayout, hZero, hT, hHigh, hLow⟩ := ih layout nextTrace (hCode.trans hc)
      refine ⟨out, 1+(10+(1+t)), .iterate (by omega) hStep layout.jump hRest,
        hLayout, hZero, ?_, ?_, fun i hn hi => (hLow i hn hi).trans (keepLo i hn hi)⟩
      · simp only [List.length_cons]
        omega
      · intro i hi
        rw [hHigh i hi, List.foldl_cons]
        apply matchPair_fold_congr
        by_cases hR : i = base+n+r
        · subst i
          simpa [matchPair] using hRight
        by_cases hL : i = base+l
        · subst i
          simp only [matchPair, Function.update_of_ne hR, Function.update_self]
          exact hLeft.trans active
        simp only [matchPair, Function.update_of_ne hR, Function.update_of_ne hL]
        exact keepHigh i hi hL hR


theorem augment_correct {base n : ℕ} {mem : Memory} {moves : List (ℕ × ℕ)}
    (w : Layout base n mem) (trace : StoredTrace base n mem (mem MatchReg.reachedFree) moves) :
    ∃ out t, Executes Reg.jump augment mem out t ∧ Layout base n out ∧ t ≤ 12*moves.length+2 ∧
      (∀ i, registerCount ≤ i → out i = (moves.foldl (matchPair base n) mem) i) ∧
      ∀ i, i ∉ [MatchReg.right, Reg.pointer, MatchReg.leftCode, MatchReg.left,
        MatchReg.nextRight, MatchReg.rightCode] → i < registerCount → out i = mem i := by
  let seed := Operation.apply mem (.add MatchReg.rightCode MatchReg.reachedFree Reg.jump)
  have begin : Executes Reg.jump (copy MatchReg.rightCode MatchReg.reachedFree) mem seed 1 := .op _ _
  have keep (i : ℕ) (hi : i ≠ MatchReg.rightCode) : seed i = mem i := by
    simp [seed, Operation.apply, Function.update_of_ne, hi]
  have high (i : ℕ) (hi : registerCount ≤ i) : seed i = mem i := by
    change 38 ≤ i at hi
    exact keep i (by change i ≠ 35; omega)
  have layout : Layout base n seed := ⟨w.floor,
    (keep _ (by decide)).trans w.size, (keep _ (by decide)).trans w.one, (keep _ (by decide)).trans w.jump,
    (keep _ (by decide)).trans w.leftPartner, (keep _ (by decide)).trans w.rightPartner,
    (keep _ (by decide)).trans w.leftSeen, (keep _ (by decide)).trans w.rightParent,
    (keep _ (by decide)).trans w.frontier, (keep _ (by decide)).trans w.output⟩
  have seedCode : seed MatchReg.rightCode = mem MatchReg.reachedFree := by
    simp [seed, Operation.apply, w.jump]
  have floor := w.floor
  have seedTrace : StoredTrace base n seed (mem MatchReg.reachedFree) moves :=
    trace.congr (fun p _ => ⟨high _ (by omega), high _ (by omega)⟩)
  obtain ⟨out, t, hLoop, hLayout, _, hT, hHigh, hLow⟩ :=
    augmentLoop_correct layout seedTrace seedCode
  refine ⟨out, 1+t, .seq begin hLoop, hLayout, by omega, ?_, ?_⟩
  · intro i hi
    exact (hHigh i hi).trans (matchPair_fold_congr base n moves seed mem i (high i hi))
  · intro i hn hi
    exact (hLow i hn hi).trans (keep i (fun he => hn (by simp [he])))

end Search

private def matchingSeedOps : List Operation := [
  .add MatchReg.rightPartner MatchReg.leftPartner IdealMachine.Reg.vertices,
  .add MatchReg.leftSeen MatchReg.rightPartner IdealMachine.Reg.vertices,
  .add MatchReg.rightParent MatchReg.leftSeen IdealMachine.Reg.vertices,
  .add MatchReg.frontier MatchReg.rightParent IdealMachine.Reg.vertices,
  .add MatchReg.out MatchReg.frontier IdealMachine.Reg.vertices,
  .const MatchReg.searchAgain 1
]

def initializeMatching : Code := .linear matchingSeedOps

/-- The matching, search and output arrays are disjoint (n)-cell blocks of initially zero memory. -/
theorem initializeMatching_correct {n : ℕ} {P : PartialOrder (Fin n)} (mem : Memory)
    (ready : IdealMachine.PreparedPoset P mem) :
    let b := mem MatchReg.leftPartner
    ∃ out, Executes IdealMachine.Reg.jump initializeMatching mem out 6 ∧
      Search.Layout b n out ∧ IdealMachine.OrderMatrix P out ∧ out MatchReg.searchAgain = 1 ∧
      (∀ i, b ≤ i → out i = 0) := by
  let b := mem MatchReg.leftPartner
  let out := matchingSeedOps.foldl Operation.apply mem
  have hn := ready.workspace.vertices
  have hframe (i : ℕ) (hi : i ∉ [MatchReg.rightPartner, MatchReg.leftSeen, MatchReg.rightParent,
      MatchReg.frontier, MatchReg.out, MatchReg.searchAgain]) : out i = mem i := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
    obtain ⟨hr, hs, hp, hf, ho, ha⟩ := hi
    simp [out, matchingSeedOps, Operation.apply, Function.update_of_ne, hr, hs, hp, hf, ho, ha]
  have hlarge : registerCount ≤ b := ready.workspace.matrixLow.trans (by
    have h := ready.workspace.matrixFits
    change mem IdealMachine.Reg.matrix + (n*n+2) ≤ b at h
    omega)
  have keepHigh i (hi : registerCount ≤ i) : out i = mem i := by
    change 38 ≤ i at hi
    apply hframe
    simp [MatchReg.rightPartner, MatchReg.leftSeen, MatchReg.rightParent, MatchReg.frontier,
      MatchReg.out, MatchReg.searchAgain]
    omega
  have keepMatrix i (h₁ : 1 ≤ i) (h₂ : i ≤ IdealMachine.Reg.counts) : out i = mem i := by
    change i ≤ 7 at h₂
    apply hframe
    simp [MatchReg.rightPartner, MatchReg.leftSeen, MatchReg.rightParent, MatchReg.frontier,
      MatchReg.out, MatchReg.searchAgain]
    omega
  refine ⟨out, Executes.linear _ _ _, ?_,
    ready.toOrderMatrix.congr keepMatrix (fun i hi _ => keepHigh i hi), ?_, ?_⟩
  · refine ⟨hlarge, (hframe _ (by decide)).trans hn,
      (hframe _ (by decide)).trans ready.workspace.one,
      (hframe _ (by decide)).trans ready.workspace.jump, hframe _ (by decide), ?_, ?_, ?_, ?_, ?_⟩
    · simp [out, matchingSeedOps, Operation.apply, hn]
    · simp [out, matchingSeedOps, Operation.apply, hn]; omega
    · simp [out, matchingSeedOps, Operation.apply, hn]; omega
    · simp [out, matchingSeedOps, Operation.apply, hn]; omega
    · simp [out, matchingSeedOps, Operation.apply, hn]; omega
  · simp [out, matchingSeedOps, Operation.apply]
  · intro i hi
    exact (keepHigh i (hlarge.trans hi)).trans (ready.free i hi)

/-- Find a maximum comparison matching by successive alternating searches. -/
def matchRound : Code := .seq Search.search
  (.ifZero MatchReg.reachedFree (set MatchReg.searchAgain 0) Search.augment)

def findMatching : Code := .seq initializeMatching (.whileNonzero MatchReg.searchAgain matchRound)

private def antichainReadOps : List Operation := [
  .add IdealMachine.Reg.pointer MatchReg.leftSeen MatchReg.vertex,
  .load IdealMachine.Reg.value IdealMachine.Reg.pointer,
  .add IdealMachine.Reg.pointer MatchReg.rightParent MatchReg.vertex,
  .load IdealMachine.Reg.oldEdge IdealMachine.Reg.pointer
]

private def antichainWriteOps : List Operation := [
  .add IdealMachine.Reg.pointer MatchReg.out MatchReg.vertex,
  .store IdealMachine.Reg.pointer IdealMachine.Reg.value,
  .add MatchReg.vertex MatchReg.vertex IdealMachine.Reg.one,
  .sub IdealMachine.Reg.remaining IdealMachine.Reg.remaining IdealMachine.Reg.one
]

private def writeAntichainStep : Code :=
  .seq (.linear antichainReadOps)
    (.seq (.ifZero IdealMachine.Reg.oldEdge .skip (set IdealMachine.Reg.value 0))
      (.linear antichainWriteOps))

def writeAntichain : Code := .seq
  (.linear [.const MatchReg.vertex 0, .add IdealMachine.Reg.remaining
    IdealMachine.Reg.vertices IdealMachine.Reg.jump])
  (.whileNonzero IdealMachine.Reg.remaining writeAntichainStep)

namespace AntichainOutput

open IdealMachine

private theorem step_correct (mem : Memory)
    (hone : mem Reg.one = 1) (hjump : mem Reg.jump = 0)
    (hleft : registerCount ≤ mem MatchReg.leftSeen) (hright : registerCount ≤ mem MatchReg.rightParent)
    (hbuf : registerCount ≤ mem MatchReg.out) :
    let v := mem MatchReg.vertex
    let addr := mem MatchReg.out + v
    ∃ out t, Executes Reg.jump writeAntichainStep mem out t ∧ t ≤ 11 ∧
      out MatchReg.vertex = v+1 ∧ out Reg.remaining = mem Reg.remaining-1 ∧
      out addr = (if mem (mem MatchReg.rightParent + v) = 0 then mem (mem MatchReg.leftSeen + v) else 0) ∧
      ∀ i, i ≠ addr → i ≠ Reg.pointer → i ≠ Reg.value → i ≠ Reg.oldEdge →
        i ≠ MatchReg.vertex → i ≠ Reg.remaining → out i = mem i := by
  let v := mem MatchReg.vertex
  let addr := mem MatchReg.out + v
  let scanned := antichainReadOps.foldl Operation.apply mem
  have hs : Executes Reg.jump (.linear antichainReadOps) mem scanned 4 :=
    Executes.linear _ _ _
  have hrightPtr : mem MatchReg.rightParent + v ≠ Reg.pointer := by
    change 38 ≤ mem MatchReg.rightParent at hright
    change mem MatchReg.rightParent + v ≠ 11
    omega
  have hrightVal : mem MatchReg.rightParent + v ≠ Reg.value := by
    change 38 ≤ mem MatchReg.rightParent at hright
    change mem MatchReg.rightParent + v ≠ 12
    omega
  have hleftPtr : mem MatchReg.leftSeen + v ≠ Reg.pointer := by
    change 38 ≤ mem MatchReg.leftSeen at hleft
    change mem MatchReg.leftSeen + v ≠ 11
    omega
  have scanFrame i (hp : i ≠ Reg.pointer) (hv : i ≠ Reg.value) (he : i ≠ Reg.oldEdge) :
      scanned i = mem i := by
    simp [scanned, antichainReadOps, Operation.apply, Function.update_of_ne, hp, hv, he]
  have scanRight : scanned Reg.oldEdge = mem (mem MatchReg.rightParent+v) := by
    simp [scanned, antichainReadOps, Operation.apply, Function.update_of_ne, hrightPtr, hrightVal, v]
  have scanLeft : scanned Reg.value = mem (mem MatchReg.leftSeen+v) := by
    simp [scanned, antichainReadOps, Operation.apply, Function.update_of_ne, hleftPtr, v]
  let wanted := if mem (mem MatchReg.rightParent + v) = 0 then mem (mem MatchReg.leftSeen + v) else 0
  have branch :
      ∃ next t, Executes Reg.jump (.ifZero Reg.oldEdge .skip (set Reg.value 0)) scanned next t ∧
        t ≤ 3 ∧ next Reg.value = wanted ∧
        ∀ i, i ≠ Reg.pointer → i ≠ Reg.value → i ≠ Reg.oldEdge → next i = mem i := by
    by_cases h : mem (mem MatchReg.rightParent+v) = 0
    · exact ⟨scanned, 1, .ifYes (scanRight.trans h) (.skip scanned), by decide,
        scanLeft.trans (if_pos h).symm, scanFrame⟩
    · let next := Function.update scanned Reg.value 0
      have hf i (hp : i ≠ Reg.pointer) (hv : i ≠ Reg.value) (he : i ≠ Reg.oldEdge) :
          next i = mem i := by
        rw [show next i = scanned i from Function.update_of_ne hv _ _, scanFrame i hp hv he]
      refine ⟨next, 3, .ifNo (fun hz => h (scanRight.symm.trans hz)) (.op _ _) ?_,
        le_rfl, ?_, hf⟩
      · exact (hf Reg.jump (by decide) (by decide) (by decide)).trans hjump
      · simp [wanted, h, next]
  obtain ⟨next, t, ht, ht₀, hv, hFrame⟩ := branch
  let out := antichainWriteOps.foldl Operation.apply next
  have hOut : Executes Reg.jump (.linear antichainWriteOps) next out 4 := Executes.linear _ _ _
  have buf : next MatchReg.out = mem MatchReg.out := hFrame _ (by decide) (by decide) (by decide)
  have vertex : next MatchReg.vertex = v := hFrame _ (by decide) (by decide) (by decide)
  have one : next Reg.one = 1 := (hFrame _ (by decide) (by decide) (by decide)).trans hone
  have left : next Reg.remaining = mem Reg.remaining := hFrame _ (by decide) (by decide) (by decide)
  have neqLow (i : ℕ) (hi : i < registerCount) : i ≠ addr := by
    dsimp [addr]
    omega
  have hVertex : MatchReg.vertex ≠ mem MatchReg.out+v := neqLow _ (by decide)
  have hOne : Reg.one ≠ mem MatchReg.out+v := neqLow _ (by decide)
  have hLeft : Reg.remaining ≠ mem MatchReg.out+v := neqLow _ (by decide)
  have hAV : mem MatchReg.out+v ≠ MatchReg.vertex := hVertex.symm
  have hAL : mem MatchReg.out+v ≠ Reg.remaining := hLeft.symm
  refine ⟨out, 4+(t+4), .seq hs (.seq ht hOut), by omega, ?_, ?_, ?_, ?_⟩
  · change out MatchReg.vertex = v+1
    simp [out, antichainWriteOps, Operation.apply, Function.update_of_ne, buf, vertex, one, hVertex, hOne]
  · simp [out, antichainWriteOps, Operation.apply, Function.update_of_ne, buf, vertex, one, left,
      hLeft, hOne]
  · change out (mem MatchReg.out+v) = wanted
    simp [out, antichainWriteOps, Operation.apply, Function.update_of_ne, buf, vertex, hv, hAV, hAL]
  · intro i ha hp hl he hm hr
    change i ≠ mem MatchReg.out+v at ha
    simp [out, antichainWriteOps, Operation.apply, Function.update_of_ne, buf, vertex,
      ha, hp, hm, hr, hFrame i hp hl he]


def preserves (base n i : ℕ) : Prop :=
  (i < base ∨ base+n ≤ i) ∧ i ≠ Reg.pointer ∧ i ≠ Reg.value ∧ i ≠ Reg.oldEdge ∧
    i ≠ MatchReg.vertex ∧ i ≠ Reg.remaining

/-- Write the indicator of the left vertices reached without their right copy. -/
theorem correct (mem : Memory) (hone : mem Reg.one = 1) (hjump : mem Reg.jump = 0)
    (hleft : registerCount ≤ mem MatchReg.leftSeen) (hright : registerCount ≤ mem MatchReg.rightParent)
    (hbuf : registerCount ≤ mem MatchReg.out)
    (leftBefore : mem MatchReg.leftSeen+mem Reg.vertices ≤ mem MatchReg.out)
    (rightBefore : mem MatchReg.rightParent+mem Reg.vertices ≤ mem MatchReg.out) :
    let n := mem Reg.vertices
    let base := mem MatchReg.out
    ∃ out t, Executes Reg.jump writeAntichain mem out t ∧ t ≤ 13*n+3 ∧
      (∀ i < n, out (base+i) =
        if mem (mem MatchReg.rightParent+i) = 0 then mem (mem MatchReg.leftSeen+i) else 0) ∧
      ∀ i, preserves base n i → out i = mem i := by
  let n := mem Reg.vertices
  let base := mem MatchReg.out
  let ops : List Operation := [.const MatchReg.vertex 0, .add Reg.remaining Reg.vertices Reg.jump]
  let seed := ops.foldl Operation.apply mem
  have hSeed : Executes Reg.jump (.linear ops) mem seed 2 := Executes.linear _ _ _
  let Inv (j : ℕ) (s : Memory) :=
    s MatchReg.vertex = j ∧ s Reg.remaining = n-j ∧
    (∀ i, preserves base n i → s i = mem i) ∧
    ∀ i < j, s (base+i) =
      if mem (mem MatchReg.rightParent+i) = 0 then mem (mem MatchReg.leftSeen+i) else 0
  have low (i : ℕ) (hi : i < registerCount) (hp : i ≠ Reg.pointer) (hv : i ≠ Reg.value)
      (he : i ≠ Reg.oldEdge) (hm : i ≠ MatchReg.vertex) (hr : i ≠ Reg.remaining) :
      preserves base n i :=
    ⟨Or.inl (hi.trans_le hbuf), hp, hv, he, hm, hr⟩
  have high (i : ℕ) (hi : registerCount ≤ i) (hb : i < base) : preserves base n i := by
    change 38 ≤ i at hi
    refine ⟨Or.inl hb, ?_, ?_, ?_, ?_, ?_⟩
    · change i ≠ 11; omega
    · change i ≠ 12; omega
    · change i ≠ 23; omega
    · change i ≠ 31; omega
    · change i ≠ 9; omega
  have initial : Inv 0 seed := by
    refine ⟨by simp [seed, ops, Operation.apply], by simp [seed, ops, Operation.apply, hjump, n], ?_, ?_⟩
    · intro i hi
      obtain ⟨_, _, _, _, hm, hr⟩ := hi
      simp [seed, ops, Operation.apply, Function.update_of_ne, hm, hr]
    · intro i hi
      omega
  have step (j : ℕ) (s : Memory) (hj : j < n) (hs : Inv j s) :
      ∃ next t, Executes Reg.jump writeAntichainStep s next t ∧
        Inv (j+1) next ∧ next Reg.jump = 0 ∧ t ≤ 11 := by
    obtain ⟨hVertex, hRemain, hKeep, hWritten⟩ := hs
    have one : s Reg.one = 1 :=
      (hKeep _ (low _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))).trans hone
    have hJumpKeep : preserves base n Reg.jump :=
      low _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have jump : s Reg.jump = 0 := (hKeep _ hJumpKeep).trans hjump
    have bEq : s MatchReg.out = base :=
      hKeep _ (low _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    have lEq : s MatchReg.leftSeen = mem MatchReg.leftSeen :=
      hKeep _ (low _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    have rEq : s MatchReg.rightParent = mem MatchReg.rightParent :=
      hKeep _ (low _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    obtain ⟨out, t, hRun, hTime, hVertex', hRemain', hCell, hFrame⟩ :=
      step_correct s one jump (lEq.symm ▸ hleft) (rEq.symm ▸ hright) (bEq.symm ▸ hbuf)
    rw [bEq, hVertex, lEq, rEq] at hCell
    have keep i (hi : preserves base n i) : out i = mem i := by
      obtain ⟨hrange, hp, hv, he, hm, hr⟩ := hi
      refine (hFrame i ?_ hp hv he hm hr).trans (hKeep i ⟨hrange, hp, hv, he, hm, hr⟩)
      rw [bEq, hVertex]
      rcases hrange with hl | hh <;> omega
    refine ⟨out, t, hRun, ⟨hVertex'.trans (congrArg (·+1) hVertex), ?_, keep, ?_⟩,
      (keep _ hJumpKeep).trans hjump, hTime⟩
    · rw [hRemain', hRemain]
      omega
    · intro i hi
      by_cases he : i = j
      · subst i
        have hRightKeep := hKeep (mem MatchReg.rightParent+j)
          (high _ (hright.trans (Nat.le_add_right _ _)) (by change mem MatchReg.rightParent+n ≤ base at rightBefore; omega))
        have hLeftKeep := hKeep (mem MatchReg.leftSeen+j)
          (high _ (hleft.trans (Nat.le_add_right _ _)) (by change mem MatchReg.leftSeen+n ≤ base at leftBefore; omega))
        rw [hCell, hRightKeep, hLeftKeep]
      · have hi' : i < j := by omega
        have hge : 38 ≤ base+i := hbuf.trans (Nat.le_add_right _ _)
        rw [hFrame _ (by rw [bEq, hVertex]; omega) (by change _ ≠ 11; omega)
          (by change _ ≠ 12; omega) (by change _ ≠ 23; omega) (by change _ ≠ 31; omega)
          (by change _ ≠ 9; omega)]
        exact hWritten i hi'
  obtain ⟨out, t, hRun, ⟨_, _, hKeep, hWritten⟩, ht⟩ :=
    Executes.counted Reg.jump Reg.remaining n 11 writeAntichainStep Inv
      (fun _ _ hs => hs.2.1) step 0 seed (Nat.zero_le _) initial
  refine ⟨out, 2+t, .seq hSeed hRun, ?_, hWritten, hKeep⟩
  omega

end AntichainOutput


namespace LabelOutput

open IdealMachine

def chainCellOps : List Operation := [
  .sub MatchReg.left MatchReg.leftCode Reg.one,
  .add Reg.pointer MatchReg.out Reg.vertices,
  .add Reg.pointer Reg.pointer MatchReg.left,
  .store Reg.pointer MatchReg.label,
  .add Reg.pointer MatchReg.leftPartner MatchReg.left,
  .load MatchReg.leftCode Reg.pointer
]

def walkChain : Code := .whileNonzero MatchReg.leftCode (.linear chainCellOps)

def labelChain : Code := .seq (add MatchReg.leftCode MatchReg.vertex Reg.one)
  (.seq walkChain (advance MatchReg.label))

def rootReadOps : List Operation := [
  .add Reg.pointer MatchReg.rightPartner MatchReg.vertex, .load Reg.value Reg.pointer
]

def nextRootOps : List Operation :=
  [.add MatchReg.vertex MatchReg.vertex Reg.one, .sub Reg.remaining Reg.remaining Reg.one]

def scanRoot : Code :=
  .seq (.linear rootReadOps) (.seq (.ifZero Reg.value labelChain .skip) (.linear nextRootOps))

def rootSeedOps : List Operation :=
  [.const MatchReg.label 0, .const MatchReg.vertex 0, .add Reg.remaining Reg.vertices Reg.jump]

def writeLabels : Code := .seq (.linear rootSeedOps) (.whileNonzero Reg.remaining scanRoot)

def chainTemps : List ℕ := [MatchReg.left, Reg.pointer, MatchReg.leftCode]

theorem chainTemps_below {a : ℕ} (ha : a ∈ chainTemps) : a < registerCount := by
  simp only [chainTemps, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl <;> decide

/-- Write one chain label and read the code of the next vertex in that chain. -/
theorem chainCell_correct {base n : ℕ} {mem : Memory} (w : Search.Layout base n mem)
    (i : ℕ) (hi : i < n) (code : mem MatchReg.leftCode = i+1) :
    ∃ out, Executes Reg.jump (.linear chainCellOps) mem out 6 ∧
      out MatchReg.leftCode = mem (base+i) ∧ out (base+6*n+i) = mem MatchReg.label ∧
      ∀ a, a ∉ chainTemps → a ≠ base+6*n+i → out a = mem a := by
  let written := base+6*n+i
  let next := base+i
  let cursor := Function.update mem MatchReg.left i
  let saved := Function.update (Function.update cursor Reg.pointer written) written (mem MatchReg.label)
  let out := chainCellOps.foldl Operation.apply mem
  have floor : 38 ≤ base := w.floor
  have hOutput : (base+5*n)+n+i = written := by dsimp [written]; omega
  have sep : next ≠ written := by dsimp [next,written]; omega
  have writeBase : MatchReg.leftPartner ≠ written := by dsimp [written]; change 7 ≠ _; omega
  have writeLeft : MatchReg.left ≠ written := by dsimp [written]; change 16 ≠ _; omega
  have nextPtr : next ≠ Reg.pointer := by dsimp [next]; change _ ≠ 11; omega
  have nextLeft : next ≠ MatchReg.left := by dsimp [next]; change _ ≠ 16; omega
  have nextEq : base+i = next := rfl
  have effect : out =
      Function.update (Function.update saved Reg.pointer next) MatchReg.leftCode (mem next) := by
    simp [out, chainCellOps, Operation.apply, Function.update_of_ne, code, w.one, w.output,
      w.size, w.leftPartner, hOutput, cursor, saved, writeBase, writeLeft, nextEq, sep, nextPtr, nextLeft]
  refine ⟨out,Executes.linear _ _ _,?_,?_,?_⟩
  · rw [effect, Function.update_self]
  · change out written = mem MatchReg.label
    have nc : written ≠ MatchReg.leftCode := by dsimp [written]; change _ ≠ 29; omega
    have np : written ≠ Reg.pointer := by dsimp [written]; change _ ≠ 11; omega
    rw [effect, Function.update_of_ne nc, Function.update_of_ne np]
    simp only [saved, Function.update_self]
  · intro a ha hw
    change a ≠ written at hw
    simp only [chainTemps, List.mem_cons, List.not_mem_nil, or_false, not_or] at ha
    obtain ⟨hl,hp,hc⟩ := ha
    simp [effect, saved, cursor, Function.update_of_ne, hl, hp, hc, hw]

theorem rootRead_correct {base n : ℕ} {mem : Memory} (w : Search.Layout base n mem) :
    ∃ out, Executes Reg.jump (.linear rootReadOps) mem out 2 ∧
      out Reg.value = mem (base+n+mem MatchReg.vertex) ∧
      ∀ a, a ≠ Reg.pointer → a ≠ Reg.value → out a = mem a := by
  let out := rootReadOps.foldl Operation.apply mem
  let addr := base+n+mem MatchReg.vertex
  have floor : 38 ≤ base := w.floor
  have hPtr : base+n+mem MatchReg.vertex ≠ Reg.pointer := by change _ ≠ 11; omega
  have effect : out = Function.update (Function.update mem Reg.pointer addr) Reg.value (mem addr) := by
    simp [out, rootReadOps, Operation.apply, Function.update_of_ne, w.rightPartner, addr, hPtr]
  refine ⟨out,Executes.linear _ _ _,?_,?_⟩
  · rw [effect, Function.update_self]
  · intro a hp hv
    simp [effect, Function.update_of_ne, hp, hv]

end LabelOutput

namespace Output

open IdealMachine

private def lowCellOps (i : ℕ) : List Operation :=
  [.const Reg.pointer i, .add Reg.pointer MatchReg.out Reg.pointer, .load i Reg.pointer]

private theorem lowCell_effect (mem : Memory) (i base : ℕ) (hbase : mem MatchReg.out = base)
    (hlarge : registerCount ≤ base) :
    (lowCellOps i).foldl Operation.apply mem =
      Function.update (Function.update mem Reg.pointer (base+i)) i (mem (base+i)) := by
  have hne : base + i ≠ Reg.pointer := by
    change 38 ≤ base at hlarge
    change _ ≠ 11
    omega
  simp [lowCellOps, Operation.apply, hbase, Function.update_of_ne, Function.update_idem, hne]

private def copyLowCells (targets : List ℕ) : Code :=
  block (targets.map fun i => .linear (lowCellOps i))

private theorem copyLowCells_correct (mem : Memory) (base : ℕ) (targets : List ℕ)
    (hbase : mem MatchReg.out = base) (hlarge : registerCount ≤ base)
    (hTargets : ∀ i ∈ targets, i < registerCount ∧ i ≠ MatchReg.out ∧ i ≠ Reg.pointer) :
    ∃ out, Executes Reg.jump (copyLowCells targets) mem out (3*targets.length) ∧
      out MatchReg.out = base ∧
      (∀ i ∈ targets, out i = mem (base+i)) ∧
      ∀ i, i ≠ Reg.pointer → i ∉ targets → out i = mem i := by
  induction targets generalizing mem with
  | nil => exact ⟨mem, .skip mem, hbase, by simp, fun _ _ _ => rfl⟩
  | cons i targets ih =>
    obtain ⟨hi, hiBase, hiPtr⟩ := hTargets i (by simp)
    let mid := (lowCellOps i).foldl Operation.apply mem
    have eff : mid = Function.update (Function.update mem Reg.pointer (base+i)) i (mem (base+i)) :=
      lowCell_effect mem i base hbase hlarge
    have midBase : mid MatchReg.out = base := by
      rw [eff]
      simp [hbase, Function.update_of_ne, hiBase.symm]
    have midKeep (a : ℕ) (ha : a ≠ Reg.pointer) (hai : a ≠ i) : mid a = mem a := by
      rw [eff]
      simp [Function.update_of_ne, ha, hai]
    have midHigh (j : ℕ) : mid (base+j) = mem (base+j) := by
      refine midKeep _ ?_ (by omega)
      change 38 ≤ base at hlarge
      change _ ≠ 11
      omega
    have midValue : mid i = mem (base+i) := by rw [eff]; simp
    obtain ⟨out, he, ho, hwrite, hframe⟩ :=
      ih mid midBase (fun j hj => hTargets j (List.mem_cons_of_mem _ hj))
    refine ⟨out, ?_, ho, ?_, ?_⟩
    · have hSeq := Executes.seq (Executes.linear Reg.jump (lowCellOps i) mem) he
      have hNum : 3 + 3*targets.length = 3*(targets.length+1) := by omega
      simpa [copyLowCells, block, lowCellOps, hNum] using hSeq
    · intro j hj
      rcases List.mem_cons.1 hj with h | hj
      · subst j
        by_cases hr : i ∈ targets
        · exact (hwrite i hr).trans (midHigh i)
        · exact (hframe i hiPtr hr).trans midValue
      · exact (hwrite j hj).trans (midHigh j)
    · intro j hp hj
      exact (hframe j hp (fun h => hj (List.mem_cons_of_mem _ h))).trans
        (midKeep _ hp (fun h => hj (h.symm ▸ List.mem_cons_self)))

private def lowTargets : List ℕ :=
  (List.range registerCount).filter (fun i => i != MatchReg.out && i != Reg.pointer)

private def finishLowOps : List Operation :=
  lowCellOps Reg.pointer ++ [.load MatchReg.out MatchReg.out]

private def publishLow : Code :=
  .seq (copyLowCells lowTargets) (.linear finishLowOps)

/-- The last instructions overwrite every low output register using the buffered values. -/
private theorem publishLow_correct (mem : Memory) (base : ℕ) (hbase : mem MatchReg.out = base)
    (hlarge : registerCount ≤ base) :
    ∃ out t, Executes Reg.jump publishLow mem out t ∧
      (∀ i < registerCount, out i = mem (base+i)) ∧
      (∀ i, registerCount ≤ i → out i = mem i) ∧ t ≤ 3*registerCount + 4 := by
  have hTargets (i : ℕ) (hi : i ∈ lowTargets) :
      i < registerCount ∧ i ≠ MatchReg.out ∧ i ≠ Reg.pointer := by
    simpa [lowTargets] using hi
  obtain ⟨mid, he, hmidBase, hwrite, hframe⟩ :=
    copyLowCells_correct mem base lowTargets hbase hlarge hTargets
  have midHigh (i : ℕ) (hi : registerCount ≤ i) : mid i = mem i := by
    refine hframe i ?_ (fun h => (not_lt_of_ge hi) (hTargets _ h).1)
    change 38 ≤ i at hi
    change i ≠ 11
    omega
  let out := finishLowOps.foldl Operation.apply mid
  have hptr := lowCell_effect mid Reg.pointer base hmidBase hlarge
  have hneq : base ≠ Reg.pointer := by
    change 38 ≤ base at hlarge
    change _ ≠ 11
    omega
  have eff : out = Function.update (Function.update mid Reg.pointer (mem (base+Reg.pointer)))
      MatchReg.out (mem base) := by
    have hKeepBase : mid base = mem base := midHigh _ hlarge
    have hKeepPtr : mid (base+Reg.pointer) = mem (base+Reg.pointer) := midHigh _ (by omega)
    simp [out, finishLowOps, List.foldl_append, hptr, Operation.apply, Function.update_of_ne,
      Function.update_idem, hmidBase, hneq, hKeepBase, hKeepPtr]
  refine ⟨out, 3*lowTargets.length+4, .seq he (Executes.linear _ _ _), ?_, ?_, ?_⟩
  · intro i hi
    rw [eff]
    by_cases h0 : i = MatchReg.out
    · subst i
      simp [MatchReg.out]
    · by_cases hp : i = Reg.pointer
      · subst i
        simp
      · have ht : i ∈ lowTargets := by simp [lowTargets, hi, h0, hp]
        simp [Function.update_of_ne, h0, hp, hwrite _ ht]
  · intro i hi
    rw [eff]
    have h0 : i ≠ MatchReg.out := by change 38 ≤ i at hi; change i ≠ 0; omega
    have hp : i ≠ Reg.pointer := by change 38 ≤ i at hi; change i ≠ 11; omega
    simp [Function.update_of_ne, h0, hp, midHigh i hi]
  · have hlen := List.length_filter_le (l := List.range registerCount)
      (p := fun i => i != MatchReg.out && i != Reg.pointer)
    simp only [List.length_range] at hlen
    unfold lowTargets
    omega



private def suffixSeedOps : List Operation := [
  .add Reg.remaining Reg.vertices Reg.vertices,
  .const Reg.index registerCount,
  .sub Reg.remaining Reg.remaining Reg.index
]

private def suffixStepOps : List Operation := [
  .add Reg.pointer MatchReg.out Reg.index,
  .load Reg.value Reg.pointer,
  .store Reg.index Reg.value,
  .add Reg.index Reg.index Reg.one,
  .sub Reg.remaining Reg.remaining Reg.one
]

private def publishSuffix : Code :=
  .seq (.linear suffixSeedOps) (.whileNonzero Reg.remaining (.linear suffixStepOps))

private theorem suffixStep_effect (mem : Memory) (hlarge : registerCount ≤ mem Reg.index)
    (hone : mem Reg.one = 1) :
    let i := mem Reg.index
    let addr := mem MatchReg.out + i
    let value := mem addr
    suffixStepOps.foldl Operation.apply mem =
      Function.update
        (Function.update
          (Function.update (Function.update (Function.update mem Reg.pointer addr) Reg.value value) i value)
          Reg.index (i+1))
        Reg.remaining (mem Reg.remaining-1) := by
  have hi : Reg.index ≠ mem Reg.index := by change 38 ≤ mem Reg.index at hlarge; change 10 ≠ _; omega
  have ho : Reg.one ≠ mem Reg.index := by change 38 ≤ mem Reg.index at hlarge; change 2 ≠ _; omega
  have hr : Reg.remaining ≠ mem Reg.index := by change 38 ≤ mem Reg.index at hlarge; change 9 ≠ _; omega
  have hp : mem MatchReg.out + mem Reg.index ≠ Reg.pointer := by
    change 38 ≤ mem Reg.index at hlarge
    change _ ≠ 11
    omega
  simp [suffixStepOps, Operation.apply, Function.update_of_ne, hp, hi, ho, hr, hone]

private theorem publishSuffix_correct (mem : Memory) (hz : mem Reg.jump = 0)
    (hone : mem Reg.one = 1) (hlarge : registerCount ≤ mem MatchReg.out)
    (hsize : 2 * mem Reg.vertices ≤ mem MatchReg.out) :
    let base := mem MatchReg.out
    let len := 2 * mem Reg.vertices
    ∃ out t, Executes Reg.jump publishSuffix mem out t ∧
      out MatchReg.out = base ∧
      (∀ i, registerCount ≤ i → i < len → out i = mem (base+i)) ∧
      (∀ i, base ≤ i → out i = mem i) ∧ t ≤ 7*len + 4 := by
  let base := mem MatchReg.out
  let len := 2 * mem Reg.vertices
  let last := max len registerCount
  change registerCount ≤ base at hlarge
  change len ≤ base at hsize
  have hlast : last ≤ base := max_le hsize hlarge
  let Frame (s : Memory) (stop : ℕ) :=
    ∀ i, i ≠ Reg.pointer → i ≠ Reg.value → i ≠ Reg.index → i ≠ Reg.remaining →
      (i < registerCount ∨ stop ≤ i) → s i = mem i
  let Inv (s : Memory) :=
    registerCount ≤ s Reg.index ∧ s Reg.index ≤ last ∧ s Reg.remaining = last - s Reg.index ∧
      (∀ i, registerCount ≤ i → i < s Reg.index → s i = mem (base+i)) ∧ Frame s (s Reg.index)
  let start := suffixSeedOps.foldl Operation.apply mem
  have hIndex : start Reg.index = registerCount := by simp [start, suffixSeedOps, Operation.apply]
  have hRemaining : start Reg.remaining = len - registerCount := by
    simp [start, suffixSeedOps, Operation.apply, len, Nat.two_mul]
  have hInit : Inv start := by
    refine ⟨hIndex.ge, by rw [hIndex]; exact le_max_right _ _, ?_, ?_, ?_⟩
    · rw [hRemaining, hIndex]
      dsimp [last]
      omega
    · intro i hi h
      rw [hIndex] at h
      omega
    · intro i hp hv hi hr _
      simp [start, suffixSeedOps, Operation.apply, Function.update_of_ne, hi, hr]
  have low (s : Memory) (hs : Inv s) (i : ℕ) (hi : i < registerCount)
      (hp : i ≠ Reg.pointer) (hv : i ≠ Reg.value) (hj : i ≠ Reg.index)
      (hr : i ≠ Reg.remaining) : s i = mem i := hs.2.2.2.2 i hp hv hj hr (Or.inl hi)
  have high (s : Memory) (hs : Inv s) (i : ℕ) (hi : base ≤ i) : s i = mem i := by
    apply hs.2.2.2.2 i
    · change 38 ≤ base at hlarge; change i ≠ 11; omega
    · change 38 ≤ base at hlarge; change i ≠ 12; omega
    · change 38 ≤ base at hlarge; change i ≠ 10; omega
    · change 38 ≤ base at hlarge; change i ≠ 9; omega
    · exact Or.inr (hs.2.1.trans (hlast.trans hi))
  have step (s : Memory) (hs : Inv s) (hr : s Reg.remaining ≠ 0) :
      ∃ out t, Executes Reg.jump (.linear suffixStepOps) s out t ∧ Inv out ∧
        out Reg.jump = 0 ∧ out Reg.remaining < s Reg.remaining ∧ t ≤ 5 := by
    let i := s Reg.index
    have hi : i < last := by have := hs.2.2.1; omega
    have hB : s MatchReg.out = base :=
      low s hs _ (by decide) (by decide) (by decide) (by decide) (by decide)
    have hOne :=
      (low s hs Reg.one (by decide) (by decide) (by decide) (by decide) (by decide)).trans hone
    let out := suffixStepOps.foldl Operation.apply s
    have eff : out =
        Function.update
          (Function.update
            (Function.update (Function.update (Function.update s Reg.pointer (base+i))
              Reg.value (mem (base+i))) i (mem (base+i))) Reg.index (i+1))
          Reg.remaining (s Reg.remaining-1) := by
      have hread := high s hs (base+i) (by omega)
      simpa [out, hB, i, hread] using suffixStep_effect s hs.1 hOne
    have outIndex : out Reg.index = i+1 := by rw [eff]; simp
    have outRemaining : out Reg.remaining = s Reg.remaining-1 := by rw [eff]; simp
    have highCopy (a : ℕ) (ha : registerCount ≤ a) :
        out a = if a = i then mem (base+i) else s a := by
      change 38 ≤ a at ha
      have hp : a ≠ Reg.pointer := by change a ≠ 11; omega
      have hv : a ≠ Reg.value := by change a ≠ 12; omega
      have hj : a ≠ Reg.index := by change a ≠ 10; omega
      have hr : a ≠ Reg.remaining := by change a ≠ 9; omega
      rw [eff]
      simp only [Function.update_of_ne hj, Function.update_of_ne hr]
      by_cases h : a = i <;> simp [Function.update_of_ne, hp, hv, h]
    have outFrame : Frame out (out Reg.index) := by
      intro a hp hv hj hr hloc
      rw [outIndex] at hloc
      have hnot : a ≠ i := by have := hs.1; omega
      have hbefore : a < registerCount ∨ s Reg.index ≤ a := by change a < registerCount ∨ i ≤ a; omega
      rw [eff]
      simp [Function.update_of_ne, hp, hv, hj, hr, hnot, hs.2.2.2.2 a hp hv hj hr hbefore]
    refine ⟨out, 5, Executes.linear _ _ _, ⟨?_, ?_, ?_, ?_, outFrame⟩, ?_, ?_, le_rfl⟩
    · rw [outIndex]
      have := hs.1
      omega
    · rw [outIndex]
      omega
    · rw [outRemaining, outIndex]
      have := hs.2.2.1
      change s Reg.remaining - 1 = last - (s Reg.index + 1)
      omega
    · intro j hj hlt
      rw [outIndex] at hlt
      rw [highCopy _ hj]
      by_cases h : j = i
      · subst j; simp
      · simp [h, hs.2.2.2.1 j hj (by change j < i; omega)]
    · exact (outFrame _ (by decide) (by decide) (by decide) (by decide) (Or.inl (by decide))).trans hz
    · rw [outRemaining]; omega
  obtain ⟨out, t, he, hs, hZero, hTime⟩ :=
    Executes.while_bounded Reg.jump Reg.remaining (.linear suffixStepOps) Inv
      (fun s => s Reg.remaining) 5 step start hInit
  have hEnd : out Reg.index = last := by
    have := hs.2.1
    have := hs.2.2.1
    omega
  refine ⟨out, 3+t, .seq (Executes.linear _ _ _) he,
    low out hs _ (by decide) (by decide) (by decide) (by decide) (by decide), ?_, high out hs, ?_⟩
  · intro i hi hlt
    exact hs.2.2.2.1 i hi (by rw [hEnd]; exact hlt.trans_le (le_max_left _ _))
  · change t ≤ start Reg.remaining * (5+2) + 1 at hTime
    rw [hRemaining] at hTime
    omega

/-- Copy the buffered result back to the first (2n) registers. -/
def publish : Code := .seq publishSuffix publishLow

theorem publish_correct (mem : Memory) (hz : mem Reg.jump = 0) (hone : mem Reg.one = 1)
    (hlarge : registerCount ≤ mem MatchReg.out) (hsize : 2 * mem Reg.vertices ≤ mem MatchReg.out) :
    ∃ out t, Executes Reg.jump publish mem out t ∧
      (∀ i < 2 * mem Reg.vertices, out i = mem (mem MatchReg.out + i)) ∧
      t ≤ 14 * mem Reg.vertices + 3*registerCount + 8 := by
  obtain ⟨mid, t, hSuffix, hBase, hWritten, hHigh, hCost⟩ :=
    publishSuffix_correct mem hz hone hlarge hsize
  obtain ⟨out, u, hLow, hLowCopy, hLowFrame, hLowCost⟩ :=
    publishLow_correct mid (mem MatchReg.out) hBase hlarge
  refine ⟨out, t+u, .seq hSuffix hLow, ?_, by omega⟩
  intro i hi
  by_cases h : i < registerCount
  · exact (hLowCopy i h).trans (hHigh _ (by omega))
  · exact (hLowFrame i (by omega)).trans (hWritten i (by omega) hi)


end Output

def code : Code :=
  .seq (.seq prepareInput closeOrder)
    (.seq findMatching (.seq writeAntichain (.seq LabelOutput.writeLabels Output.publish)))

def program : List MinrankTW.Instr := code.compile IdealMachine.Reg.jump 0

end CountingLinExt33.MatchingMachine

namespace CountingLinExt33

open CountingLinExt33.Main

/-- A matching between the two copies of the poset in the strict-comparison bipartite graph. -/
private structure ComparisonMatching {n : ℕ} (P : PartialOrder (Fin n)) where
  edges : Finset (Fin n × Fin n)
  strict : ∀ p ∈ edges, P.lt p.1 p.2
  leftUnique : Set.InjOn Prod.fst (edges : Set (Fin n × Fin n))
  rightUnique : Set.InjOn Prod.snd (edges : Set (Fin n × Fin n))

private def ComparisonMatching.roots {n : ℕ} {P : PartialOrder (Fin n)}
    (M : ComparisonMatching P) : Finset (Fin n) :=
  Finset.univ \ M.edges.image Prod.snd

private def ComparisonMatching.Edge {n : ℕ} {P : PartialOrder (Fin n)}
    (M : ComparisonMatching P) (x y : Fin n) : Prop := (x,y) ∈ M.edges

private theorem ComparisonMatching.root_exists {n : ℕ} {P : PartialOrder (Fin n)}
    (M : ComparisonMatching P) (x : Fin n) :
    ∃ r ∈ M.roots, Relation.ReflTransGen M.Edge r x := by
  classical
  let ancestors := Finset.univ.filter fun a => Relation.ReflTransGen M.Edge a x
  have hne : ancestors.Nonempty := ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ x, .refl⟩⟩
  let transitive : IsTrans (Fin n) (fun a b => P.le b a) := ⟨fun _ _ _ hab hbc => P.le_trans _ _ _ hbc hab⟩
  obtain ⟨r, hr, hmin⟩ := @Finset.exists_minimal _ P.toLE transitive ancestors hne
  have hrx := (Finset.mem_filter.1 hr).2
  refine ⟨r, Finset.mem_sdiff.2 ⟨Finset.mem_univ r, ?_⟩, hrx⟩
  intro hm
  obtain ⟨⟨a,b⟩, hab, he⟩ := Finset.mem_image.1 hm
  change b = r at he
  subst b
  have ha : a ∈ ancestors := Finset.mem_filter.2 ⟨Finset.mem_univ a, hrx.head hab⟩
  obtain ⟨hle, hnle⟩ := (P.lt_iff_le_not_ge a r).1 (M.strict _ hab)
  exact hnle (hmin ha hle)

private theorem ComparisonMatching.le_of_path {n : ℕ} {P : PartialOrder (Fin n)}
    (M : ComparisonMatching P) {x y : Fin n} (h : Relation.ReflTransGen M.Edge x y) :
    P.le x y := by
  induction h with
  | refl => exact P.le_refl x
  | tail _ h ih =>
    exact P.le_trans _ _ _ ih ((P.lt_iff_le_not_ge _ _).1 (M.strict _ h)).1



private theorem ComparisonMatching.root_unique {n : ℕ} {P : PartialOrder (Fin n)}
    (M : ComparisonMatching P) {r s x : Fin n} (hr : r ∈ M.roots) (hs : s ∈ M.roots)
    (hx : Relation.ReflTransGen M.Edge r x) (hy : Relation.ReflTransGen M.Edge s x) : r = s := by
  have unique : Relator.RightUnique (Function.swap M.Edge) := by
    intro y a b ha hb
    exact congrArg Prod.fst (M.rightUnique ha hb (show (a,y).2 = (b,y).2 from rfl))
  have noStep {a b : Fin n} (ha : a ∈ M.roots)
      (hab : Relation.ReflTransGen (Function.swap M.Edge) a b) : a = b := by
    rcases hab.cases_head with he | ⟨z, hz, _⟩
    · exact he
    · exact ((Finset.mem_sdiff.1 ha).2 (Finset.mem_image.2 ⟨(z,a), hz, rfl⟩)).elim
  rcases Relation.ReflTransGen.total_of_right_unique unique
      (Relation.reflTransGen_swap.2 hx) (Relation.reflTransGen_swap.2 hy) with h | h
  · exact noStep hr h
  · exact (noStep hs h).symm

private noncomputable def chainFuel {n : ℕ} (P : PartialOrder (Fin n)) (v : Fin n) : ℕ :=
  letI := Classical.propDecidable
  n - (Finset.univ.filter (fun i => P.lt i v)).card

private theorem ComparisonMatching.chainFuel_decreases {n : ℕ} {P : PartialOrder (Fin n)}
    (M : ComparisonMatching P) {x y : Fin n} (he : M.Edge x y) :
    chainFuel P y < chainFuel P x := by
  classical
  let below (v : Fin n) := Finset.univ.filter (fun i => P.lt i v)
  have hxy : P.lt x y := M.strict _ he
  have hsub : below x ⊆ below y := by
    intro i hi
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
      @lt_trans _ P.toPreorder i x y (Finset.mem_filter.1 hi).2 hxy⟩
  have hx : x ∉ below x := fun hi => @lt_irrefl _ P.toPreorder x (Finset.mem_filter.1 hi).2
  have hy : x ∈ below y := Finset.mem_filter.2 ⟨Finset.mem_univ _, hxy⟩
  have hcard : (below x).card < (below y).card :=
    Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).2 ⟨x, hy, hx⟩)
  have hn : (below y).card ≤ n := by simpa using Finset.card_le_univ (below y)
  change n-(below y).card < n-(below x).card
  omega

private def ComparisonMatching.rootsBefore {n : ℕ} {P : PartialOrder (Fin n)}
    (M : ComparisonMatching P) (limit : ℕ) : Finset (Fin n) :=
  M.roots.filter (fun v => v.val < limit)

/-- The machine numbers roots in the order in which it visits their vertices. -/
private noncomputable def ComparisonMatching.rootRank {n : ℕ} {P : PartialOrder (Fin n)}
    (M : ComparisonMatching P) (r : Fin n) : ℕ :=
  (M.rootsBefore r.val).card

private theorem ComparisonMatching.rootsBefore_succ {n : ℕ} {P : PartialOrder (Fin n)}
    (M : ComparisonMatching P) (i : Fin n) :
    (M.rootsBefore (i.val+1)).card =
      (M.rootsBefore i.val).card + (if i ∈ M.roots then 1 else 0) := by
  classical
  have sameOrBefore v : v ∈ M.rootsBefore (i.val+1) ↔
      v = i ∧ i ∈ M.roots ∨ v ∈ M.rootsBefore i.val := by
    simp only [ComparisonMatching.rootsBefore, Finset.mem_filter]
    constructor
    · rintro ⟨hv, hbound⟩
      by_cases he : v.val = i.val
      · have e := Fin.ext he
        exact Or.inl ⟨e, e ▸ hv⟩
      · exact Or.inr ⟨hv, by omega⟩
    · rintro (⟨rfl, hm⟩ | ⟨hm, hbound⟩)
      · exact ⟨hm, Nat.lt_succ_self _⟩
      · exact ⟨hm, by omega⟩
  by_cases hi : i ∈ M.roots
  · have he : M.rootsBefore (i.val+1) = insert i (M.rootsBefore i.val) := by
      ext v
      rw [sameOrBefore, Finset.mem_insert]
      simp [hi]
    rw [he, if_pos hi, Finset.card_insert_of_notMem]
    exact fun hp => Nat.lt_irrefl i.val (Finset.mem_filter.1 hp).2
  · have he : M.rootsBefore (i.val+1) = M.rootsBefore i.val := by
      ext v
      rw [sameOrBefore]
      simp [hi]
    simp [he, hi]

private theorem ComparisonMatching.rootRank_lt_card {n : ℕ} {P : PartialOrder (Fin n)}
    (M : ComparisonMatching P) {r : Fin n} (hr : r ∈ M.roots) :
    M.rootRank r < M.roots.card := by
  classical
  apply Finset.card_lt_card
  apply (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).2
  exact ⟨r, hr, fun hm => Nat.lt_irrefl r.val (Finset.mem_filter.1 hm).2⟩

private theorem ComparisonMatching.rootRank_inj {n : ℕ} {P : PartialOrder (Fin n)}
    (M : ComparisonMatching P) {r s : Fin n} (hr : r ∈ M.roots) (hs : s ∈ M.roots)
    (he : M.rootRank r = M.rootRank s) : r = s := by
  classical
  have hlt {a b : Fin n} (ha : a ∈ M.roots) (hab : a < b) :
      M.rootRank a < M.rootRank b := by
    apply Finset.card_lt_card
    have hsub : M.roots.filter (fun v => v < a) ⊆ M.roots.filter (fun v => v < b) := by
      intro v hv
      obtain ⟨hv, h⟩ := Finset.mem_filter.1 hv
      exact Finset.mem_filter.2 ⟨hv, Nat.lt_trans h hab⟩
    exact (Finset.ssubset_iff_of_subset hsub).2
      ⟨a, Finset.mem_filter.2 ⟨ha, hab⟩, fun hm => Nat.lt_irrefl a.val (Finset.mem_filter.1 hm).2⟩
  rcases lt_trichotomy r s with h | h | h
  · exact ((hlt hr h).ne he).elim
  · exact h
  · exact ((hlt hs h).ne he.symm).elim

private theorem ComparisonMatching.chain_of_root_ranks {n : ℕ} {P : PartialOrder (Fin n)}
    (M : ComparisonMatching P) (ch : Fin n → ℕ)
    (hch : ∀ i, ∃ r ∈ M.roots, Relation.ReflTransGen M.Edge r i ∧ ch i = M.rootRank r) :
    (∀ i, ch i < M.roots.card) ∧
      ∀ i j, ch i = ch j → i ≠ j → P.lt i j ∨ P.lt j i := by
  constructor
  · intro i
    obtain ⟨r, hr, _, he⟩ := hch i
    rw [he]
    exact M.rootRank_lt_card hr
  · have unique : Relator.RightUnique M.Edge := by
      intro x y z hxy hxz
      exact congrArg Prod.snd (M.leftUnique hxy hxz (show (x,y).1 = (x,z).1 from rfl))
    intro i j hLabel hne
    obtain ⟨r, hr, hi, eri⟩ := hch i
    obtain ⟨s, hs, hj, esj⟩ := hch j
    have he : r = s := M.rootRank_inj hr hs (eri.symm.trans (hLabel.trans esj))
    subst s
    rcases Relation.ReflTransGen.total_of_right_unique unique hi hj with h | h
    · exact Or.inl ((@lt_or_eq_of_le _ P i j (M.le_of_path h)).resolve_right hne)
    · exact Or.inr ((@lt_or_eq_of_le _ P j i (M.le_of_path h)).resolve_right hne.symm)

private theorem ComparisonMatching.chain_labels {n : ℕ} {P : PartialOrder (Fin n)}
    (M : ComparisonMatching P) :
    ∃ ch : Fin n → ℕ, (∀ i, ch i < M.roots.card) ∧
      ∀ i j, ch i = ch j → i ≠ j → P.lt i j ∨ P.lt j i := by
  classical
  let ch (i : Fin n) := M.rootRank (M.root_exists i).choose
  exact ⟨ch, M.chain_of_root_ranks ch (fun i => ⟨_, (M.root_exists i).choose_spec.1,
    (M.root_exists i).choose_spec.2, rfl⟩)⟩

private theorem antichain_size_le_labels {n k : ℕ} {P : PartialOrder (Fin n)}
    (ch : Fin n → ℕ) (hbound : ∀ i, ch i < k)
    (hchain : ∀ i j, ch i = ch j → i ≠ j → P.lt i j ∨ P.lt j i)
    (A : Finset (Fin n)) (hA : Antichain P A) : A.card ≤ k := by
  let label (x : A) : Fin k := ⟨ch x.1, hbound x.1⟩
  have hinj : Function.Injective label := by
    intro x y h
    apply Subtype.ext
    by_contra hn
    have hv : ch x.1 = ch y.1 := congrArg (fun i : Fin k => i.val) h
    exact (hchain x.1 y.1 hv hn).elim (hA x.1 x.2 y.1 y.2) (hA y.1 y.2 x.1 x.2)
  have h := Fintype.card_le_of_injective label hinj
  rwa [Fintype.card_coe, Fintype.card_fin] at h

/-- A matching and a vertex cover of the same cardinality certify both output properties. -/
private theorem matching_cover_certificate {n : ℕ} (P : PartialOrder (Fin n))
    (M : ComparisonMatching P) (L R : Finset (Fin n))
    (hcover : ∀ i j, P.lt i j → i ∈ L ∨ j ∈ R)
    (hcard : L.card + R.card = M.edges.card) :
    IsMaximumAntichain P (Finset.univ \ (L ∪ R)) ∧
      M.roots.card ≤ (Finset.univ \ (L ∪ R)).card := by
  classical
  let B := Finset.univ \ (L ∪ R)
  have hB : Antichain P B := by
    intro x hx y hy hxy
    rcases hcover x y hxy with h | h
    · exact (Finset.mem_sdiff.1 hx).2 (Finset.mem_union_left _ h)
    · exact (Finset.mem_sdiff.1 hy).2 (Finset.mem_union_right _ h)
  obtain ⟨ch, hbound, hchain⟩ := M.chain_labels
  have hroot : M.roots.card = n - M.edges.card := by
    unfold ComparisonMatching.roots
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_image_of_injOn M.rightUnique]
  have hBcard : B.card = n - (L ∪ R).card := by
    dsimp [B]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  have hsize : M.roots.card ≤ B.card := by
    rw [hroot, hBcard]
    have h := Finset.card_union_le L R
    omega
  have hwidth : width P ≤ M.roots.card := by
    unfold width
    apply Finset.sup_le
    intro A hA
    exact antichain_size_le_labels ch hbound hchain A (Finset.mem_filter.1 hA).2
  have hBwidth : B.card ≤ width P := by
    unfold width
    exact Finset.le_sup (f := Finset.card)
      (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.subset_univ _), hB⟩)
  exact ⟨⟨hB, le_antisymm hBwidth (hwidth.trans hsize)⟩, hsize⟩


/-- The exhausted alternating search gives a cover of the matching's cardinality. -/
private theorem search_cover_card {n : ℕ} {P : PartialOrder (Fin n)}
    (M : ComparisonMatching P) (seenLeft seenRight : Finset (Fin n))
    (closed : ∀ i ∈ seenLeft, ∀ j, P.lt i j → j ∈ seenRight)
    (startFree : ∀ i, i ∉ seenLeft → ∃ j, M.Edge i j)
    (rightMatched : ∀ j ∈ seenRight, ∃ i ∈ seenLeft, M.Edge i j) :
    (Finset.univ \ seenLeft).card + seenRight.card = M.edges.card := by
  classical
  let visited := M.edges.filter (fun p => p.1 ∈ seenLeft)
  let outside := M.edges.filter (fun p => p.1 ∉ seenLeft)
  have hright : visited.image Prod.snd = seenRight := by
    ext j
    constructor
    · intro hj
      obtain ⟨⟨i,z⟩, hpair, rfl⟩ := Finset.mem_image.1 hj
      obtain ⟨hedge, hi⟩ := Finset.mem_filter.1 hpair
      exact closed i hi z (M.strict _ hedge)
    · intro hj
      obtain ⟨i, hi, hedge⟩ := rightMatched j hj
      exact Finset.mem_image.2 ⟨(i,j), Finset.mem_filter.2 ⟨hedge, hi⟩, rfl⟩
  have hleft : outside.image Prod.fst = Finset.univ \ seenLeft := by
    ext i
    constructor
    · intro hi
      obtain ⟨⟨v,j⟩, hpair, rfl⟩ := Finset.mem_image.1 hi
      exact Finset.mem_sdiff.2 ⟨Finset.mem_univ v, (Finset.mem_filter.1 hpair).2⟩
    · intro hi
      have hv := (Finset.mem_sdiff.1 hi).2
      obtain ⟨j,h⟩ := startFree i hv
      exact Finset.mem_image.2 ⟨(i,j), Finset.mem_filter.2 ⟨h,hv⟩, rfl⟩
  have hcv : visited.card = seenRight.card := by
    rw [← hright, Finset.card_image_of_injOn (M.rightUnique.mono (fun p hp => (Finset.mem_filter.1 hp).1))]
  have hco : outside.card = (Finset.univ \ seenLeft).card := by
    rw [← hleft, Finset.card_image_of_injOn (M.leftUnique.mono (fun p hp => (Finset.mem_filter.1 hp).1))]
  have hpartition : visited.card + outside.card = M.edges.card :=
    Finset.card_filter_add_card_filter_not (s := M.edges) (fun p => p.1 ∈ seenLeft)
  omega

private theorem exhausted_search_certificate {n : ℕ} (P : PartialOrder (Fin n))
    (M : ComparisonMatching P) (seenLeft seenRight : Finset (Fin n))
    (closed : ∀ i ∈ seenLeft, ∀ j, P.lt i j → j ∈ seenRight)
    (startFree : ∀ i, i ∉ seenLeft → ∃ j, M.Edge i j)
    (rightMatched : ∀ j ∈ seenRight, ∃ i ∈ seenLeft, M.Edge i j) :
    IsMaximumAntichain P (seenLeft \ seenRight) ∧
      M.roots.card ≤ (seenLeft \ seenRight).card := by
  classical
  have hcover (i j : Fin n) (h : P.lt i j) : i ∈ Finset.univ \ seenLeft ∨ j ∈ seenRight := by
    by_cases hi : i ∈ seenLeft
    · exact Or.inr (closed i hi j h)
    · exact Or.inl (Finset.mem_sdiff.2 ⟨Finset.mem_univ i, hi⟩)
  have h :=
    matching_cover_certificate P M _ _ hcover (search_cover_card M _ _ closed startFree rightMatched)
  have he : Finset.univ \ ((Finset.univ \ seenLeft) ∪ seenRight) = seenLeft \ seenRight := by
    ext i
    simp
  rwa [he] at h



private theorem ComparisonMatching.card_le {n : ℕ} {P : PartialOrder (Fin n)}
    (M : ComparisonMatching P) : M.edges.card ≤ n := by
  rw [← Finset.card_image_of_injOn M.leftUnique]
  simpa using Finset.card_le_univ (M.edges.image Prod.fst)

/-- Flipping an augmenting path replaces one matching by a matching with one more edge. -/
private theorem ComparisonMatching.replace_augmenting_path {n : ℕ} {P : PartialOrder (Fin n)}
    (M fresh : ComparisonMatching P) (removed : Finset (Fin n × Fin n))
    (hsub : removed ⊆ M.edges) (hsize : fresh.edges.card = removed.card + 1)
    (hdistinct : ∀ e ∈ M.edges \ removed, ∀ f ∈ fresh.edges, e.1 ≠ f.1 ∧ e.2 ≠ f.2) :
    ∃ M' : ComparisonMatching P,
      M'.edges = (M.edges \ removed) ∪ fresh.edges ∧ M'.edges.card = M.edges.card + 1 := by
  classical
  have hdisj : Disjoint (M.edges \ removed) fresh.edges := by
    rw [Finset.disjoint_left]
    intro e h₁ h₂
    exact (hdistinct e h₁ e h₂).1 rfl
  let M' : ComparisonMatching P := {
    edges := (M.edges \ removed) ∪ fresh.edges
    strict := by
      intro p hp
      rcases Finset.mem_union.1 hp with h | h
      · exact M.strict p (Finset.mem_sdiff.1 h).1
      · exact fresh.strict p h
    leftUnique := by
      intro p hp q hq he
      rcases Finset.mem_union.1 hp with hp | hp <;> rcases Finset.mem_union.1 hq with hq | hq
      · exact M.leftUnique (Finset.mem_sdiff.1 hp).1 (Finset.mem_sdiff.1 hq).1 he
      · exact ((hdistinct p hp q hq).1 he).elim
      · exact ((hdistinct q hq p hp).1 he.symm).elim
      · exact fresh.leftUnique hp hq he
    rightUnique := by
      intro p hp q hq he
      rcases Finset.mem_union.1 hp with hp | hp <;> rcases Finset.mem_union.1 hq with hq | hq
      · exact M.rightUnique (Finset.mem_sdiff.1 hp).1 (Finset.mem_sdiff.1 hq).1 he
      · exact ((hdistinct p hp q hq).2 he).elim
      · exact ((hdistinct q hq p hp).2 he.symm).elim
      · exact fresh.rightUnique hp hq he }
  refine ⟨M', rfl, ?_⟩
  change ((M.edges \ removed) ∪ fresh.edges).card = M.edges.card + 1
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_sdiff_of_subset hsub, hsize]
  have hle := Finset.card_le_card hsub
  omega



/-- A backwards trace starts at a discovered right vertex and ends at an unmatched left vertex. -/
private inductive Backtrack {n : ℕ} {P : PartialOrder (Fin n)} (M : ComparisonMatching P)
    (parent : Fin n → Option (Fin n)) (position : Fin n → ℕ) :
    Fin n → Fin n → List (Fin n × Fin n) → Prop where
  | root {left right} (recorded : parent right = some left) (unmatched : ∀ j, ¬M.Edge left j) :
      Backtrack M parent position left right [(left,right)]
  | step {left right prev oldRight moves} (recorded : parent right = some left)
      (oldEdge : M.Edge left oldRight) (earlier : position prev < position left)
      (rest : Backtrack M parent position prev oldRight moves) :
      Backtrack M parent position left right ((left,right)::moves)

private theorem backtrack_exists {n : ℕ} {P : PartialOrder (Fin n)} (M : ComparisonMatching P)
    (parent : Fin n → Option (Fin n)) (position : Fin n → ℕ)
    (earlier : ∀ l r, parent r = some l → ∀ j, M.Edge l j →
      ∃ p, parent j = some p ∧ position p < position l)
    {l r : Fin n} (recorded : parent r = some l) :
    ∃ moves, Backtrack M parent position l r moves := by
  classical
  have h (k : ℕ) : ∀ l r, position l = k → parent r = some l →
      ∃ moves, Backtrack M parent position l r moves := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro l r hpos hrec
      by_cases he : ∃ j, M.Edge l j
      · obtain ⟨j, hj⟩ := he
        obtain ⟨p, hp, hpEarlier⟩ := earlier l r hrec j hj
        obtain ⟨moves, hm⟩ := ih (position p) (hpos ▸ hpEarlier) p j rfl hp
        exact ⟨(l,r)::moves, .step hrec hj hpEarlier hm⟩
      · exact ⟨[(l,r)], .root hrec (fun j hj => he ⟨j,hj⟩)⟩
  exact h (position l) l r rfl recorded

private theorem Backtrack.records {n : ℕ} {P : PartialOrder (Fin n)} {M : ComparisonMatching P}
    {parent : Fin n → Option (Fin n)} {position : Fin n → ℕ} {l r : Fin n}
    {moves : List (Fin n × Fin n)} (path : Backtrack M parent position l r moves) :
    ∀ e ∈ moves, parent e.2 = some e.1 := by
  induction path with
  | @root left right recorded _ =>
    intro e he
    have : e = (left,right) := List.mem_singleton.1 he
    exact this ▸ recorded
  | @step left right prev oldRight rest recorded _ _ _ ih =>
    intro e he
    rcases List.mem_cons.1 he with he | he
    · exact he ▸ recorded
    · exact ih _ he

private theorem Backtrack.positions_le {n : ℕ} {P : PartialOrder (Fin n)}
    {M : ComparisonMatching P} {parent : Fin n → Option (Fin n)} {position : Fin n → ℕ}
    {l r : Fin n} {moves : List (Fin n × Fin n)} (path : Backtrack M parent position l r moves) :
    ∀ e ∈ moves, position e.1 ≤ position l := by
  induction path with
  | @root left right _ _ =>
    intro e he
    have eEq : e = (left,right) := List.mem_singleton.1 he
    subst e
    exact le_rfl
  | @step left right prev oldRight rest _ _ earlier _ ih =>
    intro e he
    rcases List.mem_cons.1 he with he | he
    · subst e
      exact le_rfl
    · exact (ih _ he).trans earlier.le

private theorem Backtrack.distinct {n : ℕ} {P : PartialOrder (Fin n)} {M : ComparisonMatching P}
    {parent : Fin n → Option (Fin n)} {position : Fin n → ℕ} {l r : Fin n}
    {moves : List (Fin n × Fin n)} (path : Backtrack M parent position l r moves) :
    (moves.map Prod.fst).Nodup ∧ (moves.map Prod.snd).Nodup := by
  induction path with
  | root => simp
  | @step left right prev oldRight rest recorded _ earlier trail ih =>
    have noLeft (e : Fin n × Fin n) (h : e ∈ rest) : e.1 ≠ left := by
      intro he
      have hl := trail.positions_le e h
      rw [he] at hl
      exact Nat.not_lt_of_ge hl earlier
    have noRight (e : Fin n × Fin n) (h : e ∈ rest) : e.2 ≠ right := by
      intro he
      have hh := trail.records e h
      rw [he, recorded] at hh
      exact noLeft e h (Option.some.inj hh).symm
    constructor
    · apply List.nodup_cons.2
      refine ⟨?_, ih.1⟩
      intro h
      obtain ⟨e, he, hv⟩ := List.mem_map.1 h
      exact noLeft e he hv
    · apply List.nodup_cons.2
      refine ⟨?_, ih.2⟩
      intro h
      obtain ⟨e, he, hv⟩ := List.mem_map.1 h
      exact noRight e he hv


private theorem Backtrack.length_le {n : ℕ} {P : PartialOrder (Fin n)} {M : ComparisonMatching P}
    {parent : Fin n → Option (Fin n)} {position : Fin n → ℕ} {l r : Fin n}
    {moves : List (Fin n × Fin n)} (path : Backtrack M parent position l r moves) :
    moves.length ≤ n := by
  have h := Finset.card_le_univ (moves.map Prod.fst).toFinset
  simpa only [List.toFinset_card_of_nodup path.distinct.1, List.length_map, Fintype.card_fin] using h

private def oldEdges {n : ℕ} (moves : List (Fin n × Fin n)) : List (Fin n × Fin n) :=
  moves.zipWith (fun a b => (a.1,b.2)) moves.tail

private theorem Backtrack.first {n : ℕ} {P : PartialOrder (Fin n)} {M : ComparisonMatching P}
    {parent : Fin n → Option (Fin n)} {position : Fin n → ℕ} {l r : Fin n}
    {moves : List (Fin n × Fin n)} (path : Backtrack M parent position l r moves) :
    ∃ rest, moves = (l,r)::rest := by
  cases path with
  | root => exact ⟨[], rfl⟩
  | step => exact ⟨_, rfl⟩

private structure RouteChanges {n : ℕ} {P : PartialOrder (Fin n)} (M : ComparisonMatching P)
    (right : Fin n) (moves : List (Fin n × Fin n)) : Prop where
  removed : ∀ e ∈ oldEdges moves, e ∈ M.edges
  size : (oldEdges moves).length + 1 = moves.length
  distinct : (oldEdges moves).Nodup
  sources : ∀ e ∈ oldEdges moves, e.1 ∈ moves.map Prod.fst
  coverLeft : ∀ e ∈ M.edges, e.1 ∈ moves.map Prod.fst → e ∈ oldEdges moves
  coverRight : ∀ e ∈ M.edges, e.2 ∈ moves.map Prod.snd → e.2 = right ∨ e ∈ oldEdges moves

private theorem Backtrack.changes {n : ℕ} {P : PartialOrder (Fin n)}
    {M : ComparisonMatching P} {parent : Fin n → Option (Fin n)} {position : Fin n → ℕ}
    {l r : Fin n} {moves : List (Fin n × Fin n)} (path : Backtrack M parent position l r moves) :
    RouteChanges M r moves := by
  induction path with
  | @root left right _ unmatched =>
    refine ⟨?_, rfl, List.nodup_nil, ?_, ?_, ?_⟩
    · intro e he
      simp [oldEdges] at he
    · intro e he
      simp [oldEdges] at he
    · intro e he hl
      have eEq : e.1 = left := List.mem_singleton.1 hl
      change M.Edge e.1 e.2 at he
      exact (unmatched e.2 (eEq ▸ he)).elim
    · intro e _ h
      exact Or.inl (List.mem_singleton.1 h)
  | @step left right prev oldRight rest recorded old earlier trail ih =>
    have hOld : oldEdges ((left,right)::rest) = (left,oldRight)::oldEdges rest := by
      obtain ⟨tail, he⟩ := trail.first
      rw [he]
      rfl
    have noLeft : left ∉ rest.map Prod.fst := by
      intro hm
      obtain ⟨e, he, hv⟩ := List.mem_map.1 hm
      have hl := trail.positions_le e he
      rw [hv] at hl
      exact Nat.not_lt_of_ge hl earlier
    constructor
    · intro e he
      rw [hOld] at he
      rcases List.mem_cons.1 he with rfl | he
      · exact old
      · exact ih.removed _ he
    · rw [hOld, List.length_cons, List.length_cons, ← ih.size]
    · rw [hOld, List.nodup_cons]
      exact ⟨fun he => noLeft (ih.sources _ he), ih.distinct⟩
    · intro e he
      rw [hOld] at he
      rcases List.mem_cons.1 he with rfl | he
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih.sources _ he)
    · intro e he hm
      rw [List.map_cons, List.mem_cons] at hm
      rw [hOld, List.mem_cons]
      rcases hm with h | h
      · exact Or.inl (M.leftUnique he old h)
      · exact Or.inr (ih.coverLeft _ he h)
    · intro e he hm
      rw [List.map_cons, List.mem_cons] at hm
      rw [hOld, List.mem_cons]
      rcases hm with h | h
      · exact Or.inl h
      · rcases ih.coverRight _ he h with heq | hh
        · exact Or.inr (Or.inl (M.rightUnique he old heq))
        · exact Or.inr (Or.inr hh)

private theorem Backtrack.augment {n : ℕ} {P : PartialOrder (Fin n)}
    {M : ComparisonMatching P} {parent : Fin n → Option (Fin n)} {position : Fin n → ℕ}
    {l r : Fin n} {moves : List (Fin n × Fin n)} (path : Backtrack M parent position l r moves)
    (valid : ∀ b a, parent b = some a → P.lt a b)
    (free : ∀ a, ¬M.Edge a r) :
    ∃ next : ComparisonMatching P,
      next.edges = (M.edges \ (oldEdges moves).toFinset) ∪ moves.toFinset ∧
      next.edges.card = M.edges.card+1 := by
  have distinct := path.distinct
  let new : ComparisonMatching P :=
    { edges := moves.toFinset
      strict := fun p hp => valid _ _ (path.records _ (List.mem_toFinset.1 hp))
      leftUnique := by
        intro a ha b hb he
        exact List.inj_on_of_nodup_map distinct.1 (List.mem_toFinset.1 ha) (List.mem_toFinset.1 hb) he
      rightUnique := by
        intro a ha b hb he
        exact List.inj_on_of_nodup_map distinct.2 (List.mem_toFinset.1 ha) (List.mem_toFinset.1 hb) he }
  have delta := path.changes
  have hNew : moves.Nodup := distinct.1.of_map _
  have removed : (oldEdges moves).toFinset ⊆ M.edges :=
    fun e he => delta.removed e (List.mem_toFinset.1 he)
  have gain : new.edges.card = (oldEdges moves).toFinset.card+1 := by
    change moves.toFinset.card = _
    rw [List.toFinset_card_of_nodup hNew, List.toFinset_card_of_nodup delta.distinct, delta.size]
  refine M.replace_augmenting_path new _ removed gain ?_
  intro a ha b hb
  obtain ⟨haa, haOld⟩ := Finset.mem_sdiff.1 ha
  change b ∈ moves.toFinset at hb
  have hb' := List.mem_toFinset.1 hb
  constructor
  · intro he
    exact haOld (List.mem_toFinset.2 (delta.coverLeft _ haa (List.mem_map.2 ⟨b, hb', he.symm⟩)))
  · intro he
    rcases delta.coverRight _ haa (List.mem_map.2 ⟨b, hb', he.symm⟩) with hf | hm
    · change M.Edge a.1 a.2 at haa
      exact free a.1 (hf ▸ haa)
    · exact haOld (List.mem_toFinset.2 hm)


private theorem member_at {α : Type} {q : List α} {i : ℕ} {v : α}
    (h : q[i]? = some v) : i < q.length ∧ v ∈ q := by
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.1 h
  exact ⟨hi, he ▸ List.getElem_mem hi⟩

/-- The queue and parent table keep the evidence needed for both outcomes of an alternating search. -/
private structure AlternatingSearch {n : ℕ} {P : PartialOrder (Fin n)} (M : ComparisonMatching P)
    (q : List (Fin n)) (parent : Fin n → Option (Fin n)) (free : Option (Fin n)) : Prop where
  nodup : q.Nodup
  roots : ∀ i, (∀ j, ¬M.Edge i j) → i ∈ q
  edge : ∀ j i, parent j = some i → i ∈ q ∧ P.lt i j
  mate : ∀ j i, (parent j).isSome → M.Edge i j → i ∈ q
  earlier : ∀ (k : ℕ) (i j : Fin n), q[k]? = some i → M.Edge i j →
    ∃ (p : ℕ) (a : Fin n), p < k ∧ q[p]? = some a ∧ parent j = some a
  stopped : ∀ j, free = some j → (parent j).isSome ∧ ∀ i, ¬M.Edge i j
  terminal : ∀ j, (parent j).isSome → (∀ i, ¬M.Edge i j) → free = some j

private theorem AlternatingSearch.initial {n : ℕ} {P : PartialOrder (Fin n)} (M : ComparisonMatching P)
    (q : List (Fin n)) (hn : q.Nodup)
    (hRoots : ∀ l, l ∈ q ↔ ∀ r, ¬M.Edge l r) :
    AlternatingSearch M q (fun _ => none) none := by
  refine ⟨hn, fun i hi => (hRoots i).2 hi, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · intro k i j hk he
    exact ((hRoots i).1 (member_at hk).2 j he).elim
  · simp
  · simp

private theorem AlternatingSearch.discover {n : ℕ} {P : PartialOrder (Fin n)}
    {M : ComparisonMatching P} {q extra : List (Fin n)} {parent : Fin n → Option (Fin n)}
    (h : AlternatingSearch M q parent none) {left right : Fin n} {index : ℕ}
    (atLeft : q[index]? = some left) (edge : P.lt left right) (fresh : parent right = none)
    (distinct : (q++extra).Nodup) (added : ∀ i ∈ extra, M.Edge i right)
    (marked : ∀ i, M.Edge i right → i ∈ q++extra)
    (free : Option (Fin n)) (hFree : ∀ j, free = some j ↔ j = right ∧ (∀ i, ¬M.Edge i j)) :
    AlternatingSearch M (q++extra) (Function.update parent right (some left)) free := by
  classical
  have keep (j : Fin n) (hj : j ≠ right) :
      Function.update parent right (some left) j = parent j := Function.update_of_ne hj _ _
  have chosen : Function.update parent right (some left) right = some left := by simp
  have liftMember (i : Fin n) (hi : i ∈ q) : i ∈ q++extra := List.mem_append_left extra hi
  have liftIndex (k : ℕ) (i : Fin n) (hi : q[k]? = some i) : (q++extra)[k]? = some i := by
    rw [List.getElem?_append_left (member_at hi).1]
    exact hi
  refine ⟨distinct, fun i hi => liftMember i (h.roots i hi), ?_, ?_, ?_, ?_, ?_⟩
  · intro j i hj
    by_cases he : j = right
    · subst j
      rw [chosen] at hj
      have equ : left = i := Option.some.inj hj
      exact equ ▸ ⟨liftMember left (member_at atLeft).2, edge⟩
    · rw [keep _ he] at hj
      exact ⟨liftMember i (h.edge j i hj).1, (h.edge j i hj).2⟩
  · intro j i hj hi
    by_cases he : j = right
    · subst j
      exact marked i hi
    · rw [keep _ he] at hj
      exact liftMember i (h.mate j i hj hi)
  · intro k i j hk hi
    by_cases before : k < q.length
    · rw [List.getElem?_append_left before] at hk
      obtain ⟨p, a, hp, ha, hPrev⟩ := h.earlier k i j hk hi
      have neq : j ≠ right := by
        intro he
        subst j
        rw [fresh] at hPrev
        cases hPrev
      exact ⟨p, a, hp, liftIndex p a ha, (keep j neq).trans hPrev⟩
    · have hk' : q.length ≤ k := by omega
      rw [List.getElem?_append_right hk'] at hk
      have hOld : M.Edge i right := added i (member_at hk).2
      have e : j = right :=
        congrArg Prod.snd (M.leftUnique hi hOld (show (i,j).1 = (i,right).1 from rfl))
      subst j
      exact ⟨index, left, (member_at atLeft).1.trans_le hk', liftIndex _ _ atLeft, chosen⟩
  · intro j hj
    obtain ⟨rfl, hf⟩ := (hFree j).1 hj
    simp only [chosen, Option.isSome_some]
    exact ⟨trivial, hf⟩
  · intro j hj he
    by_cases e : j = right
    · exact (hFree j).2 ⟨e, he⟩
    · rw [keep j e] at hj
      have impossible := h.terminal j hj he
      cases impossible

private theorem AlternatingSearch.reached_precedes {n : ℕ} {P : PartialOrder (Fin n)}
    {M : ComparisonMatching P} {q : List (Fin n)} {parent : Fin n → Option (Fin n)} {free}
    (h : AlternatingSearch M q parent free) :
    ∀ l r, parent r = some l → ∀ j, M.Edge l j →
      ∃ p, parent j = some p ∧ q.idxOf p < q.idxOf l := by
  intro l r hr j hj
  have hm := (h.edge r l hr).1
  have hi : q.idxOf l < q.length := List.idxOf_lt_length_iff.2 hm
  have atLeft : q[q.idxOf l]? = some l := by
    exact List.getElem?_eq_some_iff.2 ⟨hi, List.getElem_idxOf hi⟩
  obtain ⟨k, p, hk, hp, hpParent⟩ := h.earlier _ _ _ atLeft hj
  have eq : q.idxOf p = k := by
    obtain ⟨hBound, hElem⟩ := List.getElem?_eq_some_iff.1 hp
    rw [← hElem]
    exact h.nodup.idxOf_getElem k hBound
  exact ⟨p, hpParent, eq ▸ hk⟩


private theorem AlternatingSearch.succeeded {n : ℕ} {P : PartialOrder (Fin n)}
    {M : ComparisonMatching P} {q : List (Fin n)} {parent : Fin n → Option (Fin n)}
    {free : Option (Fin n)} (h : AlternatingSearch M q parent free)
    {right : Fin n} (found : free = some right) :
    ∃ (left : Fin n) (moves : List (Fin n × Fin n)),
      Backtrack M parent (fun i => q.idxOf i) left right moves ∧ moves.length ≤ n ∧
      ∃ next : ComparisonMatching P,
        next.edges = (M.edges \ (oldEdges moves).toFinset) ∪ moves.toFinset ∧
        next.edges.card = M.edges.card+1 := by
  obtain ⟨hSome, hFree⟩ := h.stopped right found
  cases he : parent right with
  | none => simp [he] at hSome
  | some left =>
    obtain ⟨moves, route⟩ := backtrack_exists M parent (fun i => q.idxOf i) h.reached_precedes he
    exact ⟨left, moves, route, route.length_le, route.augment (fun j i hj => (h.edge j i hj).2) hFree⟩

private theorem AlternatingSearch.exhausted {n : ℕ} {P : PartialOrder (Fin n)}
    {M : ComparisonMatching P} {q : List (Fin n)} {parent : Fin n → Option (Fin n)}
    (h : AlternatingSearch M q parent none)
    (all : ∀ i ∈ q, ∀ j, P.lt i j → (parent j).isSome) :
    let right := Finset.univ.filter (fun j => (parent j).isSome)
    IsMaximumAntichain P (q.toFinset \ right) ∧ M.roots.card ≤ (q.toFinset \ right).card := by
  classical
  intro right
  apply exhausted_search_certificate P M
  · intro i hi j hj
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, all i (List.mem_toFinset.1 hi) j hj⟩
  · intro i hi
    by_contra hNone
    exact hi (List.mem_toFinset.2 (h.roots _ (fun j hj => hNone ⟨j,hj⟩)))
  · intro j hj
    have seen : (parent j).isSome := (Finset.mem_filter.1 hj).2
    by_cases hm : ∃ i, M.Edge i j
    · obtain ⟨i, hi⟩ := hm
      exact ⟨i, List.mem_toFinset.2 (h.mate _ _ seen hi), hi⟩
    · have impossible := h.terminal j seen (fun i hi => hm ⟨i,hi⟩)
      cases impossible


private theorem AlternatingSearch.freshMate_notQueued {n : ℕ} {P : PartialOrder (Fin n)}
    {M : ComparisonMatching P} {q : List (Fin n)} {parent : Fin n → Option (Fin n)}
    {free : Option (Fin n)} (h : AlternatingSearch M q parent free) {right mate : Fin n}
    (fresh : parent right = none) (paired : M.Edge mate right) :
    mate ∉ q := by
  intro hm
  have hi : q.idxOf mate < q.length := List.idxOf_lt_length_iff.2 hm
  have hAt : q[q.idxOf mate]? = some mate := List.getElem?_eq_some_iff.2 ⟨hi, List.getElem_idxOf hi⟩
  obtain ⟨p, left, _, _, hc⟩ := h.earlier _ _ _ hAt paired
  rw [fresh] at hc
  cases hc

private theorem AlternatingSearch.discoverMatched {n : ℕ} {P : PartialOrder (Fin n)}
    {M : ComparisonMatching P} {q : List (Fin n)} {parent : Fin n → Option (Fin n)}
    (h : AlternatingSearch M q parent none) {left right mate : Fin n} {index : ℕ}
    (atLeft : q[index]? = some left) (edge : P.lt left right) (fresh : parent right = none)
    (paired : M.Edge mate right) :
    AlternatingSearch M (q++[mate]) (Function.update parent right (some left)) none := by
  have notQueued := h.freshMate_notQueued fresh paired
  apply h.discover atLeft edge fresh
  · refine List.nodup_append.2 ⟨h.nodup, by simp, ?_⟩
    intro a ha b hb e
    exact notQueued ((e.trans (List.mem_singleton.1 hb)) ▸ ha)
  · intro i hi
    have he : i = mate := List.mem_singleton.1 hi
    exact he ▸ paired
  · intro i hi
    have he : i = mate := congrArg Prod.fst
      (M.rightUnique hi paired (show (i,right).2 = (mate,right).2 from rfl))
    exact List.mem_append.2 (Or.inr (List.mem_singleton.2 he))
  · intro j
    constructor
    · intro hi
      cases hi
    · intro hi
      exact False.elim (hi.2 mate (hi.1 ▸ paired))

private theorem AlternatingSearch.discoverFree {n : ℕ} {P : PartialOrder (Fin n)}
    {M : ComparisonMatching P} {q : List (Fin n)} {parent : Fin n → Option (Fin n)}
    (h : AlternatingSearch M q parent none) {left right : Fin n} {index : ℕ}
    (atLeft : q[index]? = some left) (edge : P.lt left right) (fresh : parent right = none)
    (unmatched : ∀ mate, ¬M.Edge mate right) :
    AlternatingSearch M q (Function.update parent right (some left)) (some right) := by
  have result := h.discover (extra := []) atLeft edge fresh
    (by simpa using h.nodup) (by simp) (fun i hi => (unmatched i hi).elim) (some right) (by
      intro j
      constructor
      · intro he
        have e : j = right := (Option.some.inj he).symm
        exact ⟨e, e.symm ▸ unmatched⟩
      · intro he
        rw [he.1])
  simpa using result


open MatchingMachine IdealMachine RAM

private def encodeVertex {n : ℕ} : Option (Fin n) → ℕ
  | none => 0
  | some i => i.val+1

private structure PartnerMemory {n : ℕ} {P : PartialOrder (Fin n)} (base : ℕ)
    (M : ComparisonMatching P) (mem : Memory) : Prop where
  leftBound : ∀ i : Fin n, mem (base+i.val) ≤ n
  rightBound : ∀ j : Fin n, mem (base+n+j.val) ≤ n
  leftEdge : ∀ i j : Fin n, mem (base+i.val) = j.val+1 ↔ M.Edge i j
  rightEdge : ∀ i j : Fin n, mem (base+n+j.val) = i.val+1 ↔ M.Edge i j

private structure SearchEncoding {n : ℕ} (base : ℕ) (q : List (Fin n))
    (parent : Fin n → Option (Fin n)) (found : Option (Fin n)) (mem : Memory) : Prop where
  tail : mem Reg.tail = q.length
  queue : ∀ (k : ℕ) (hk : k < q.length), mem (base+4*n+k) = q[k].val
  leftSeen : ∀ i : Fin n, mem (base+2*n+i.val) = if i ∈ q then 1 else 0
  rightParent : ∀ j : Fin n, mem (base+3*n+j.val) = encodeVertex (parent j)
  reached : mem MatchReg.reachedFree = encodeVertex found

private theorem SearchEncoding.record {base n : ℕ} {q : List (Fin n)} {parent : Fin n → Option (Fin n)}
    {found : Option (Fin n)} {mem : Memory} (h : SearchEncoding base q parent found mem)
    (floor : registerCount ≤ base) (left right : Fin n) :
    SearchEncoding base q (Function.update parent right (some left)) found
      (Function.update mem (base+3*n+right.val) (left.val+1)) := by
  have low : 38 ≤ base := floor
  have ri := right.isLt
  have keep (i : ℕ) (hi : i ≠ base+3*n+right.val) :
      Function.update mem (base+3*n+right.val) (left.val+1) i = mem i :=
    Function.update_of_ne hi _ _
  refine ⟨(keep _ (by change 25 ≠ _; omega)).trans h.tail, ?_, ?_, ?_,
    (keep _ (by change 34 ≠ _; omega)).trans h.reached⟩
  · intro k hk
    exact (keep _ (by omega)).trans (h.queue k hk)
  · intro i
    have hi := i.isLt
    exact (keep _ (by omega)).trans (h.leftSeen i)
  · intro j
    by_cases he : j = right
    · subst j
      simp [encodeVertex]
    · rw [Function.update_of_ne he, keep, h.rightParent]
      intro eq
      exact he (Fin.ext (by omega))

private theorem SearchEncoding.markFree {base n : ℕ} {q : List (Fin n)} {parent : Fin n → Option (Fin n)}
    {found : Option (Fin n)} {mem : Memory} (h : SearchEncoding base q parent found mem)
    (floor : registerCount ≤ base) (right : Fin n) :
    SearchEncoding base q parent (some right)
      (Function.update mem MatchReg.reachedFree (right.val+1)) := by
  have low : 38 ≤ base := floor
  have keep (i : ℕ) (hi : i ≠ MatchReg.reachedFree) :
      Function.update mem MatchReg.reachedFree (right.val+1) i = mem i :=
    Function.update_of_ne hi _ _
  exact ⟨(keep _ (by decide)).trans h.tail,
    fun k hk => (keep _ (by change _ ≠ 34; omega)).trans (h.queue k hk),
    fun i => (keep _ (by change _ ≠ 34; omega)).trans (h.leftSeen i),
    fun j => (keep _ (by change _ ≠ 34; omega)).trans (h.rightParent j),
    Function.update_self _ _ _⟩

private theorem SearchEncoding.enqueue {base n : ℕ} {q : List (Fin n)} {parent : Fin n → Option (Fin n)}
    {found : Option (Fin n)} {mem : Memory} (h : SearchEncoding base q parent found mem)
    (floor : registerCount ≤ base) (mate : Fin n) :
    SearchEncoding base (q++[mate]) parent found (Search.writeMateDiscovery base n mem mate.val) := by
  let marked := base+2*n+mate.val
  let appended := base+4*n+q.length
  let out := Search.writeMateDiscovery base n mem mate.val
  have effect : out = Function.update (Function.update (Function.update mem marked 1) appended mate.val)
      Reg.tail (q.length+1) := by
    simp [out, Search.writeMateDiscovery, marked, appended, h.tail]
  have low : 38 ≤ base := floor
  have hMate := mate.isLt
  have keep (i : ℕ) (hT : i ≠ Reg.tail) (hM : i ≠ marked) (hA : i ≠ appended) : out i = mem i := by
    rw [effect, Function.update_of_ne hT, Function.update_of_ne hA, Function.update_of_ne hM]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change out Reg.tail = (q++[mate]).length
    rw [effect, Function.update_self]
    simp
  · intro k hk
    change out (base+4*n+k) = ((q++[mate])[k]'hk).val
    by_cases old : k < q.length
    · have hT : base+4*n+k ≠ Reg.tail := by change _ ≠ 25; omega
      have hM : base+4*n+k ≠ marked := by dsimp [marked]; omega
      have hA : base+4*n+k ≠ appended := by dsimp [appended]; omega
      rw [keep _ hT hM hA, List.getElem_append_left old]
      exact h.queue k old
    · have hIndex : k = q.length := by simp only [List.length_append, List.length_singleton] at hk; omega
      subst k
      have hT : appended ≠ Reg.tail := by dsimp [appended]; change _ ≠ 25; omega
      change out appended = ((q++[mate])[q.length]'hk).val
      rw [effect, Function.update_of_ne hT, Function.update_self]
      simp only [List.getElem_append_right (show q.length ≤ q.length from le_rfl), Nat.sub_self, List.getElem_cons_zero]
  · intro i
    change out (base+2*n+i.val) = if i ∈ q++[mate] then 1 else 0
    have hi := i.isLt
    have hT : base+2*n+i.val ≠ Reg.tail := by change _ ≠ 25; omega
    have hA : base+2*n+i.val ≠ appended := by dsimp [appended]; omega
    by_cases he : i = mate
    · subst i
      rw [effect, Function.update_of_ne hT, Function.update_of_ne hA]
      change Function.update mem marked 1 marked = _
      simp
    · have hM : base+2*n+i.val ≠ marked := by
        dsimp [marked]
        intro e
        exact he (Fin.ext (by omega))
      rw [keep _ hT hM hA, h.leftSeen]
      simp [he]
  · intro j
    have hj := j.isLt
    refine (keep _ (by change _ ≠ 25; omega) (by dsimp [marked]; omega)
      (by dsimp [appended]; omega)).trans (h.rightParent j)
  · refine (keep _ (by decide) (by dsimp [marked]; change 34 ≠ _; omega)
      (by dsimp [appended]; change 34 ≠ _; omega)).trans h.reached

private theorem visitDiscovery {base n : ℕ} {P : PartialOrder (Fin n)} {M : ComparisonMatching P}
    {q : List (Fin n)} {parent : Fin n → Option (Fin n)} {mem : Memory}
    (floor : registerCount ≤ base) (enc : SearchEncoding base q parent none mem)
    (table : PartnerMemory base M mem) (current : AlternatingSearch M q parent none)
    {left right : Fin n} {atIndex : ℕ} (atLeft : q[atIndex]? = some left) (edge : P.lt left right)
    (hLeft : mem MatchReg.left = left.val) (hRight : mem MatchReg.right = right.val) :
    ∃ (extra : List (Fin n)) (nextParent : Fin n → Option (Fin n)) (found : Option (Fin n)),
      AlternatingSearch M (q++extra) nextParent found ∧
      SearchEncoding base (q++extra) nextParent found (Search.visitUpdate base n mem) ∧
      (nextParent right).isSome ∧
      ∀ j i, parent j = some i → nextParent j = some i := by
  classical
  cases hOld : parent right with
  | some old =>
    have hSeen : mem (base+3*n+right.val) ≠ 0 := by
      rw [enc.rightParent right, hOld]
      simp [encodeVertex]
    refine ⟨[], parent, none, by simpa using current, ?_, by simp [hOld], fun _ _ h => h⟩
    simpa only [Search.visitUpdate, hRight, if_neg hSeen, List.append_nil] using enc
  | none =>
    let nextParent := Function.update parent right (some left)
    have hSeen : mem (base+3*n+right.val) = 0 := by
      rw [enc.rightParent right, hOld]
      rfl
    have unchanged (j i : Fin n) (hi : parent j = some i) : nextParent j = some i := by
      have he : j ≠ right := by
        intro he
        subst j
        rw [hOld] at hi
        cases hi
      exact (Function.update_of_ne he _ _).trans hi
    let recorded := Function.update mem (base+3*n+right.val) (left.val+1)
    have hRecorded : SearchEncoding base q nextParent none recorded := enc.record floor left right
    let code := mem (base+n+right.val)
    by_cases zero : code = 0
    · have free (i : Fin n) : ¬M.Edge i right := by
        intro hp
        have hi := (table.rightEdge i right).2 hp
        change code = i.val+1 at hi
        exact Nat.succ_ne_zero i.val (hi.symm.trans zero)
      refine ⟨[], nextParent, some right, by simpa using current.discoverFree atLeft edge hOld free,
        ?_, by simp [nextParent], unchanged⟩
      have he : Search.visitUpdate base n mem =
          Function.update recorded MatchReg.reachedFree (right.val+1) := by
        simp [Search.visitUpdate, Search.claimUpdate, hLeft, hRight, hSeen, show mem (base+n+right.val) = 0 from zero,
          recorded]
      simpa only [he, List.append_nil] using hRecorded.markFree floor right
    · have hBound : code ≤ n := table.rightBound right
      have pos : 0 < code := Nat.pos_of_ne_zero zero
      let mate : Fin n := ⟨code-1, (Nat.sub_lt pos (by decide)).trans_le hBound⟩
      have hMate : code = mate.val+1 := (Nat.sub_add_cancel pos).symm
      have paired : M.Edge mate right := (table.rightEdge mate right).1 hMate
      have notQueued := current.freshMate_notQueued hOld paired
      have hUnseen : mem (base+2*n+mate.val) = 0 := by rw [enc.leftSeen mate, if_neg notQueued]
      have hNotZero : mem (base+n+right.val) ≠ 0 := zero
      have hIndex : mem (base+n+right.val)-1 = mate.val := rfl
      have he : Search.visitUpdate base n mem = Search.writeMateDiscovery base n recorded mate.val := by
        simp [Search.visitUpdate, Search.claimUpdate, hLeft, hRight, hSeen, hNotZero, hIndex, hUnseen, recorded]
      exact ⟨[mate], nextParent, none, current.discoverMatched atLeft edge hOld paired,
        he.symm ▸ hRecorded.enqueue floor mate, by simp [nextParent], unchanged⟩


private theorem SearchEncoding.of_agreement {base n : ℕ} {q : List (Fin n)}
    {parent : Fin n → Option (Fin n)} {found : Option (Fin n)} {mem actual : Memory}
    (floor : registerCount ≤ base) (enc : SearchEncoding base q parent found mem)
    (h : Search.VisitAgree actual mem) :
    SearchEncoding base q parent found actual := by
  refine ⟨(h _ (by decide)).trans enc.tail, ?_, ?_, ?_, (h _ (by decide)).trans enc.reached⟩
  · intro k hk
    exact (h _ (Search.outside_visitTemps (by omega))).trans (enc.queue k hk)
  · intro i
    exact (h _ (Search.outside_visitTemps (by omega))).trans (enc.leftSeen i)
  · intro j
    exact (h _ (Search.outside_visitTemps (by omega))).trans (enc.rightParent j)

/-- A machine discovery preserves the alternating-search invariant and realizes its new tables. -/
private theorem discoverRight_exec {base n : ℕ} {P : PartialOrder (Fin n)} {M : ComparisonMatching P}
    {q : List (Fin n)} {parent : Fin n → Option (Fin n)} {mem : Memory}
    (layout : Search.Layout base n mem) (enc : SearchEncoding base q parent none mem)
    (table : PartnerMemory base M mem) (current : AlternatingSearch M q parent none)
    {left right : Fin n} {atIndex : ℕ} (atLeft : q[atIndex]? = some left) (edge : P.lt left right)
    (hLeft : mem MatchReg.left = left.val) (hRight : mem MatchReg.right = right.val) :
    ∃ (out : Memory) (t : ℕ) (extra : List (Fin n)) (nextParent : Fin n → Option (Fin n))
      (found : Option (Fin n)),
      Executes Reg.jump Search.visitRight mem out t ∧ t ≤ 18 ∧
      AlternatingSearch M (q++extra) nextParent found ∧ SearchEncoding base (q++extra) nextParent found out ∧
      (nextParent right).isSome ∧ ∀ j i, parent j = some i → nextParent j = some i := by
  obtain ⟨out, t, hRun, ht, agree⟩ := Search.visitRight_correct layout
    (hRight.symm ▸ right.isLt) (by rw [hRight]; exact table.rightBound right)
  obtain ⟨extra, nextParent, found, valid, encoding, marked, same⟩ :=
    visitDiscovery layout.floor enc table current atLeft edge hLeft hRight
  exact ⟨out, t, extra, nextParent, found, hRun, ht, valid, encoding.of_agreement layout.floor agree,
    marked, same⟩


private theorem PartnerMemory.congr {base n : ℕ} {P : PartialOrder (Fin n)} {M : ComparisonMatching P}
    {mem out : Memory} (h : PartnerMemory base M mem)
    (keepLeft : ∀ i : Fin n, out (base+i.val) = mem (base+i.val))
    (keepRight : ∀ j : Fin n, out (base+n+j.val) = mem (base+n+j.val)) :
    PartnerMemory base M out :=
  ⟨fun i => (keepLeft i).trans_le (h.leftBound i), fun j => (keepRight j).trans_le (h.rightBound j),
    fun i j => by rw [keepLeft i]; exact h.leftEdge i j,
    fun i j => by rw [keepRight j]; exact h.rightEdge i j⟩

private theorem PartnerMemory.leftZero {base n : ℕ} {P : PartialOrder (Fin n)} {M : ComparisonMatching P}
    {mem : Memory} (table : PartnerMemory base M mem) (i : Fin n) :
    mem (base+i.val) = 0 ↔ ∀ j, ¬M.Edge i j := by
  constructor
  · intro zero j he
    exact Nat.succ_ne_zero j.val (((table.leftEdge i j).2 he).symm.trans zero)
  · intro free
    by_contra zero
    let code := mem (base+i.val)
    have pos : 0 < code := Nat.pos_of_ne_zero zero
    let j : Fin n := ⟨code-1, (Nat.sub_lt pos (by decide)).trans_le (table.leftBound i)⟩
    exact free j ((table.leftEdge i j).1 (Nat.sub_add_cancel pos).symm)

private theorem startSearch_exec {base n : ℕ} {P : PartialOrder (Fin n)} {M : ComparisonMatching P}
    {mem : Memory} (layout : Search.Layout base n mem) (table : PartnerMemory base M mem) :
    ∃ (out : Memory) (t : ℕ) (q : List (Fin n)),
      Executes Reg.jump Search.startSearch mem out t ∧ t ≤ 20*n+10 ∧
      Search.Layout base n out ∧ PartnerMemory base M out ∧
      AlternatingSearch M q (fun _ => none) none ∧ SearchEncoding base q (fun _ => none) none out ∧
      out Reg.head = 0 ∧ out Reg.queued = q.length ∧ Search.SearchFrame base n mem out := by
  obtain ⟨out, t, hRun, ready, hT⟩ := Search.startSearch_correct layout
  let raw := Search.freeLefts base mem n
  have bounded (i : ℕ) (hi : i ∈ raw) : i < n := (Search.mem_freeLefts.1 hi).1
  let q : List (Fin n) := raw.pmap (fun i hi => ⟨i,hi⟩) bounded
  have values : q.map Fin.val = raw := by
    simp only [q, List.map_pmap, List.pmap_eq_map]
    change raw.map id = raw
    simp
  have size : raw.length = q.length := by rw [← values, List.length_map]
  have rawNodup : raw.Nodup := List.Nodup.filter _ List.nodup_range
  have nodup : q.Nodup := List.Nodup.of_map Fin.val (values.symm ▸ rawNodup)
  have memEq (i : Fin n) : i ∈ q ↔ i.val ∈ raw := by
    rw [← values, List.mem_map]
    exact ⟨fun hi => ⟨i,hi,rfl⟩, fun ⟨v,hv,he⟩ => (Fin.ext he : v = i) ▸ hv⟩
  have roots (i : Fin n) : i ∈ q ↔ ∀ j, ¬M.Edge i j := by
    rw [memEq, Search.mem_freeLefts, and_iff_right i.isLt, table.leftZero i]
  have newTable : PartnerMemory base M out := table.congr
    (fun i => ready.frame _ (by
      have hi : 38 ≤ base+i.val := layout.floor.trans (by omega)
      exact Search.searchScratch_excludes_high hi) (Or.inl (by have := i.isLt; omega)))
    (fun j => ready.frame _ (by
      have hi : 38 ≤ base+n+j.val := layout.floor.trans (by omega)
      exact Search.searchScratch_excludes_high hi) (Or.inl (by have := j.isLt; omega)))
  refine ⟨out, t, q, hRun, hT, layout.still ready.frame, newTable,
    AlternatingSearch.initial M q nodup roots, ?_, ready.head, ready.queued.trans size, ready.frame⟩
  refine ⟨ready.tail.trans size, ?_, ?_, ?_, ready.reached⟩
  · intro k hk
    have hk' : k < raw.length := by rw [size]; exact hk
    have rawAt := ready.queue k hk'
    have valueAt : raw[k]'hk' = q[k].val := by
      have hAt : (q.map Fin.val)[k]? = some (q[k].val) := by
        simp [List.getElem?_map, List.getElem?_eq_getElem hk]
      rw [values] at hAt
      exact (List.getElem?_eq_some_iff.1 hAt).2
    exact rawAt.trans valueAt
  · intro i
    have seen := ready.seen i.val i.isLt
    change out (base+2*n+i.val) = (if i.val ∈ raw then 1 else 0) at seen
    simpa only [← memEq i] using seen
  · intro j
    exact ready.right j.val j.isLt


private theorem SearchEncoding.setCursors {base n : ℕ} {q : List (Fin n)}
    {parent : Fin n → Option (Fin n)} {found : Option (Fin n)} {mem : Memory}
    (floor : registerCount ≤ base) (enc : SearchEncoding base q parent found mem) (i j : ℕ) :
    SearchEncoding base q parent found
      (Function.update (Function.update mem MatchReg.right i) Reg.remaining j) := by
  let out := Function.update (Function.update mem MatchReg.right i) Reg.remaining j
  have keep (a : ℕ) (h₁ : a ≠ MatchReg.right) (h₂ : a ≠ Reg.remaining) : out a = mem a :=
    (Function.update_of_ne h₂ _ _).trans (Function.update_of_ne h₁ _ _)
  have high (a : ℕ) (h : base ≤ a) : out a = mem a := by
    have low : 38 ≤ a := floor.trans h
    exact keep a (by change a ≠ 10; omega) (by change a ≠ 9; omega)
  exact ⟨(keep _ (by decide) (by decide)).trans enc.tail,
    fun k hk => (high _ (by omega)).trans (enc.queue k hk),
    fun v => (high _ (by omega)).trans (enc.leftSeen v),
    fun v => (high _ (by omega)).trans (enc.rightParent v),
    (keep _ (by decide) (by decide)).trans enc.reached⟩

private theorem scanDiscovery {base n : ℕ} {P : PartialOrder (Fin n)} {M : ComparisonMatching P}
    {q : List (Fin n)} {parent : Fin n → Option (Fin n)} {found : Option (Fin n)} {mem : Memory}
    (floor : registerCount ≤ base) (enc : SearchEncoding base q parent found mem)
    (table : PartnerMemory base M mem) (current : AlternatingSearch M q parent found)
    {left right : Fin n} {idx : ℕ} (atLeft : q[idx]? = some left)
    (edgeTest : mem (mem Reg.matrix+mem Reg.rowOffset+mem MatchReg.right) ≠ 0 ↔ P.lt left right)
    (hLeft : mem MatchReg.left = left.val) (hRight : mem MatchReg.right = right.val) :
    ∃ (extra : List (Fin n)) (nextParent : Fin n → Option (Fin n)) (nextFound : Option (Fin n)),
      AlternatingSearch M (q++extra) nextParent nextFound ∧
      SearchEncoding base (q++extra) nextParent nextFound (Search.scanUpdate base n mem) ∧
      (found = none → P.lt left right → (nextParent right).isSome) ∧
      (found ≠ none → nextFound = found) ∧ ∀ j i, parent j = some i → nextParent j = some i := by
  let edgeValue := mem (mem Reg.matrix+mem Reg.rowOffset+mem MatchReg.right)
  have skip (h : ¬(mem MatchReg.reachedFree = 0 ∧ edgeValue ≠ 0)) :
      SearchEncoding base (q++[]) parent found (Search.scanUpdate base n mem) := by
    have hCond : ¬(mem MatchReg.reachedFree = 0 ∧
        mem (mem Reg.matrix+mem Reg.rowOffset+mem MatchReg.right) ≠ 0) := h
    rw [Search.scanUpdate, Search.considerUpdate, if_neg hCond, List.append_nil]
    exact enc.setCursors floor (mem MatchReg.right+1) (mem Reg.remaining-1)
  by_cases hInactive : found = none
  · have inactive : mem MatchReg.reachedFree = 0 := enc.reached.trans (by simp [hInactive, encodeVertex])
    by_cases missing : edgeValue = 0
    · refine ⟨[], parent, found, by simpa using current, skip (fun h => h.2 missing), ?_,
        fun _ => rfl, fun _ _ h => h⟩
      exact fun _ he => (edgeTest.2 he missing).elim
    · obtain ⟨extra, nextParent, nextFound, after, encoded, valid, same⟩ :=
        visitDiscovery floor (hInactive ▸ enc) table (hInactive ▸ current)
          atLeft (edgeTest.1 missing) hLeft hRight
      refine ⟨extra, nextParent, nextFound, after, ?_, fun _ _ => valid, ?_, same⟩
      · have hCond : mem MatchReg.reachedFree = 0 ∧
            mem (mem Reg.matrix+mem Reg.rowOffset+mem MatchReg.right) ≠ 0 := ⟨inactive, missing⟩
        rw [Search.scanUpdate, Search.considerUpdate, if_pos hCond]
        exact encoded.setCursors floor (mem MatchReg.right+1) (mem Reg.remaining-1)
      · exact fun h => (h hInactive).elim
  · have nonzero : mem MatchReg.reachedFree ≠ 0 := by
      rw [enc.reached]
      cases hf : found with
      | none => exact (hInactive hf).elim
      | some hit => exact Nat.succ_ne_zero hit.val
    exact ⟨[], parent, found, by simpa using current, skip (fun h => nonzero h.1),
      fun he => (hInactive he).elim, fun _ => rfl, fun _ _ h => h⟩

/-- A full scan instruction realizes discovery and preserves the matching and comparison matrix. -/
private theorem scanDiscovery_exec {base n : ℕ} {P : PartialOrder (Fin n)} {M : ComparisonMatching P}
    {q : List (Fin n)} {parent : Fin n → Option (Fin n)} {found : Option (Fin n)} {mem : Memory}
    (layout : Search.Layout base n mem) (matrix : OrderMatrix P mem)
    (enc : SearchEncoding base q parent found mem) (table : PartnerMemory base M mem)
    (current : AlternatingSearch M q parent found)
    {left right : Fin n} {idx : ℕ} (atLeft : q[idx]? = some left)
    (edgeTest : mem (mem Reg.matrix+mem Reg.rowOffset+mem MatchReg.right) ≠ 0 ↔ P.lt left right)
    (hLeft : mem MatchReg.left = left.val) (hRight : mem MatchReg.right = right.val) :
    ∃ (out : Memory) (t : ℕ) (extra : List (Fin n)) (nextParent : Fin n → Option (Fin n))
      (nextFound : Option (Fin n)),
      Executes Reg.jump Search.scanRight mem out t ∧ t ≤ 26 ∧
      AlternatingSearch M (q++extra) nextParent nextFound ∧ SearchEncoding base (q++extra) nextParent nextFound out ∧
      OrderMatrix P out ∧ PartnerMemory base M out ∧
      Search.VisitAgree out (Search.scanUpdate base n mem) ∧
      (found = none → P.lt left right → (nextParent right).isSome) ∧
      (found ≠ none → nextFound = found) ∧ ∀ j i, parent j = some i → nextParent j = some i := by
  obtain ⟨out, t, hRun, ht, agree⟩ := Search.scanRight_correct layout matrix.workspace.matrixLow
    (hRight.symm ▸ right.isLt) (by rw [hRight]; exact table.rightBound right)
  obtain ⟨extra, nextParent, nextFound, after, encoded, discovered, stopped, same⟩ :=
    scanDiscovery layout.floor enc table current atLeft edgeTest hLeft hRight
  have unchangedHigh (a : ℕ) (high : registerCount ≤ a) (before : a < base+2*n) : out a = mem a := by
    change 38 ≤ a at high
    exact (agree a (Search.outside_visitTemps high)).trans (Search.scanUpdate_keep layout a before
      (by change a ≠ 10; omega) (by change a ≠ 9; omega) (by change a ≠ 25; omega) (by change a ≠ 34; omega))
  have unchangedStatic (i : ℕ) (_hi : 1 ≤ i) (hl : i ≤ Reg.counts) : out i = mem i := by
    change i ≤ 7 at hl
    have b : 38 ≤ base := layout.floor
    refine (agree i ?_).trans (Search.scanUpdate_keep layout i
      (by omega) (by change i ≠ 10; omega) (by change i ≠ 9; omega) (by change i ≠ 25; omega)
      (by change i ≠ 34; omega))
    simp only [Search.visitTemps, List.mem_cons, List.not_mem_nil, or_false, not_or]
    change i ≠ 11 ∧ i ≠ 12 ∧ i ≠ 29 ∧ i ≠ 31
    omega
  have matrix' : OrderMatrix P out := matrix.congr unchangedStatic (fun a hh hb => by
    change a < mem MatchReg.leftPartner at hb
    rw [layout.leftPartner] at hb
    exact unchangedHigh a hh (by omega))
  have floor := layout.floor
  have table' : PartnerMemory base M out := table.congr
    (fun i => unchangedHigh _ (by omega) (by have := i.isLt; omega))
    (fun i => unchangedHigh _ (by omega) (by have := i.isLt; omega))
  exact ⟨out, t, extra, nextParent, nextFound, hRun, ht, after, encoded.of_agreement floor agree,
    matrix', table', agree, discovered, stopped, same⟩


private abbrev searchCell (i : ℕ) : Prop :=
  i ∈ Search.layoutRegisters ∨ (1 ≤ i ∧ i ≤ Reg.counts) ∨
    i = Reg.tail ∨ i = MatchReg.reachedFree ∨ i = MatchReg.searchAgain ∨ registerCount ≤ i

private structure SearchSnapshot {n : ℕ} {P : PartialOrder (Fin n)} (base again : ℕ)
    (M : ComparisonMatching P) (q : List (Fin n)) (parent : Fin n → Option (Fin n))
    (found : Option (Fin n)) (mem : Memory) : Prop where
  layout : Search.Layout base n mem
  matrix : OrderMatrix P mem
  partner : PartnerMemory base M mem
  frontier : AlternatingSearch M q parent found
  encoding : SearchEncoding base q parent found mem
  again : mem MatchReg.searchAgain = again

/-- Scratch writes that leave the tables and their layout untouched preserve the search snapshot. -/
private theorem SearchSnapshot.congr {base again n : ℕ} {P : PartialOrder (Fin n)}
    {M : ComparisonMatching P} {q : List (Fin n)} {parent : Fin n → Option (Fin n)}
    {found : Option (Fin n)} {mem out : Memory} (h : SearchSnapshot base again M q parent found mem)
    (keep : ∀ i, searchCell i → out i = mem i) : SearchSnapshot base again M q parent found out := by
  have high (i : ℕ) (hi : base ≤ i) : out i = mem i :=
    keep i (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h.layout.floor.trans hi))))))
  have layout := h.layout.congr (fun i hi => keep i (Or.inl hi))
  have matrix := h.matrix.congr (fun i hi hle => keep i (Or.inr (Or.inl ⟨hi, hle⟩)))
    (fun i hi _ => keep i (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hi))))))
  have table := h.partner.congr (fun i => high _ (by omega)) (fun i => high _ (by omega))
  refine ⟨layout, matrix, table, h.frontier, ⟨?_, ?_, ?_, ?_, ?_⟩,
    (keep _ (by decide)).trans h.again⟩
  · exact (keep _ (by decide)).trans h.encoding.tail
  · intro k hk
    exact (high _ (by omega)).trans (h.encoding.queue k hk)
  · intro i
    exact (high _ (by omega)).trans (h.encoding.leftSeen i)
  · intro j
    exact (high _ (by omega)).trans (h.encoding.rightParent j)
  · exact (keep _ (by decide)).trans h.encoding.reached

private def RowsScanned {n : ℕ} (P : PartialOrder (Fin n)) (q : List (Fin n))
    (parent : Fin n → Option (Fin n)) (found : Option (Fin n)) (head : ℕ) : Prop :=
  found = none → ∀ (k : ℕ), k < head → ∀ i : Fin n, q[k]? = some i →
    ∀ j : Fin n, P.lt i j → (parent j).isSome

private theorem still_marked {n : ℕ} {parent next : Fin n → Option (Fin n)} {j : Fin n}
    (same : ∀ i p, parent i = some p → next i = some p) (marked : (parent j).isSome) :
    (next j).isSome := by
  cases he : parent j with
  | none => simp [he] at marked
  | some x => rw [same j x he]; rfl

private theorem RowsScanned.extend {n head : ℕ} {P : PartialOrder (Fin n)}
    {q extra : List (Fin n)} {parent next : Fin n → Option (Fin n)}
    {found last : Option (Fin n)} (h : RowsScanned P q parent found head)
    (hHead : head ≤ q.length) (empty : last = none → found = none)
    (same : ∀ i p, parent i = some p → next i = some p) :
    RowsScanned P (q++extra) next last head := by
  intro hz k hk i hp j he
  rw [List.getElem?_append_left (hk.trans_le hHead)] at hp
  exact still_marked same (h (empty hz) k hk i hp j he)

private structure RowInvariant {n : ℕ} {P : PartialOrder (Fin n)} (base again head : ℕ)
    (M : ComparisonMatching P) (left : Fin n) (j : ℕ) (mem : Memory) : Prop where
  position : mem Reg.head = head
  leftRegister : mem MatchReg.left = left.val
  rowOffset : mem Reg.rowOffset = 2+left.val*n
  rightRegister : mem MatchReg.right = j
  remaining : mem Reg.remaining = n-j
  witness : ∃ (q : List (Fin n)) (parent : Fin n → Option (Fin n)) (found : Option (Fin n)),
    SearchSnapshot base again M q parent found mem ∧ q[head]? = some left ∧
    RowsScanned P q parent found head ∧
    (found = none → ∀ r : Fin n, r.val < j → P.lt left r → (parent r).isSome)

private theorem RowInvariant.step {n base again head j : ℕ} {P : PartialOrder (Fin n)}
    {M : ComparisonMatching P} {left : Fin n} {mem : Memory}
    (h : RowInvariant base again head M left j mem) (hj : j < n) :
    ∃ out t, Executes Reg.jump Search.scanRight mem out t ∧
      RowInvariant base again head M left (j+1) out ∧ out Reg.jump = 0 ∧ t ≤ 26 := by
  obtain ⟨q, parent, found, state, hLeft, hRows, hPrefix⟩ := h.witness
  let right : Fin n := ⟨j, hj⟩
  have address : mem Reg.matrix+mem Reg.rowOffset+mem MatchReg.right =
      matrixAddr (mem Reg.matrix) left right := by
    simp only [h.rowOffset, h.rightRegister, matrixAddr, ← Nat.add_assoc, right]
  have edgeTest : mem (mem Reg.matrix+mem Reg.rowOffset+mem MatchReg.right) ≠ 0 ↔ P.lt left right := by
    rw [address, ← state.matrix.order left right]
    have hBound := state.matrix.binary left right
    omega
  obtain ⟨out, t, extra, nextParent, nextFound, hRun, ht, frontier, encoding, matrix, table,
    agree, discovered, stopped, same⟩ :=
    scanDiscovery_exec state.layout state.matrix state.encoding state.partner state.frontier
      hLeft edgeTest h.leftRegister h.rightRegister
  have low (i : ℕ) (hi : i < registerCount) (hm : i ∉ Search.visitTemps)
      (hr : i ≠ MatchReg.right) (hn : i ≠ Reg.remaining) (ht : i ≠ Reg.tail) (hf : i ≠ MatchReg.reachedFree) :
      out i = mem i :=
    (agree i hm).trans (Search.scanUpdate_keep state.layout i (by have := state.layout.floor; omega) hr hn ht hf)
  have outLayout : Search.Layout base n out := state.layout.congr (fun i hi => by
    simp only [Search.layoutRegisters, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact low _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have hAgain := (low MatchReg.searchAgain (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)).trans state.again
  have after : SearchSnapshot base again M (q++extra) nextParent nextFound out :=
    ⟨outLayout, matrix, table, frontier, encoding, hAgain⟩
  have headLt := (member_at hLeft).1
  have noFound (hz : nextFound = none) : found = none := by
    by_contra he
    exact he ((stopped he).symm.trans hz)
  have hNextLeft : (q++extra)[head]? = some left := by rw [List.getElem?_append_left headLt]; exact hLeft
  have hNextRows := hRows.extend (extra := extra) headLt.le noFound same
  have hNextPrefix (hz : nextFound = none) (r : Fin n) (hr : r.val < j+1)
      (he : P.lt left r) : (nextParent r).isSome := by
    by_cases here : r.val = j
    · have e : r = right := Fin.ext here
      subst r
      exact discovered (noFound hz) he
    · have earlier : r.val < j := lt_of_le_of_ne (Nat.lt_succ_iff.1 hr) here
      exact still_marked same (hPrefix (noFound hz) r earlier he)
  refine ⟨out,t,hRun, ⟨?_, ?_, ?_, ?_, ?_, ⟨_,_,_,after,hNextLeft,hNextRows,hNextPrefix⟩⟩,
    outLayout.jump, ht⟩
  · exact (low _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.position
  · exact (low _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.leftRegister
  · exact (low _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.rowOffset
  · rw [agree _ (by decide)]
    simp [Search.scanUpdate, h.rightRegister]
  · rw [agree _ (by decide)]
    simp only [Search.scanUpdate, Function.update_self, h.remaining, Nat.sub_sub]


private structure QueueInvariant {n : ℕ} {P : PartialOrder (Fin n)} (base again : ℕ)
    (M : ComparisonMatching P) (mem : Memory) : Prop where
  witness : ∃ (q : List (Fin n)) (parent : Fin n → Option (Fin n)) (found : Option (Fin n)),
    SearchSnapshot base again M q parent found mem ∧ mem Reg.head ≤ q.length ∧
    mem Reg.queued = (if found = none then q.length-mem Reg.head else 0) ∧
    RowsScanned P q parent found (mem Reg.head)

private theorem search_queue_bound {n : ℕ} {P : PartialOrder (Fin n)} {M : ComparisonMatching P}
    {q : List (Fin n)} {parent : Fin n → Option (Fin n)} {found : Option (Fin n)}
    (h : AlternatingSearch M q parent found) : q.length ≤ n := by
  have hCard := Finset.card_le_univ q.toFinset
  simpa only [List.toFinset_card_of_nodup h.nodup, Fintype.card_fin] using hCard

private theorem QueueInvariant.step {n base again : ℕ} {P : PartialOrder (Fin n)}
    {M : ComparisonMatching P} {mem : Memory} (h : QueueInvariant base again M mem)
    (active : mem Reg.queued ≠ 0) :
    ∃ out t, Executes Reg.jump Search.processRow mem out t ∧ QueueInvariant base again M out ∧
      out Reg.jump = 0 ∧ n-out Reg.head < n-mem Reg.head ∧ t ≤ 32*n+12 := by
  obtain ⟨q, parent, found, state, hHead, hQueued, hRows⟩ := h.witness
  have foundNone : found = none := by
    by_contra ne
    exact active (by rw [hQueued, if_neg ne])
  rw [if_pos foundNone] at hQueued
  let head := mem Reg.head
  have headLt : head < q.length := by dsimp [head]; omega
  let left := q[head]'headLt
  have hAt : q[head]? = some left := List.getElem?_eq_some_iff.2 ⟨headLt, rfl⟩
  have hBound : head < n := headLt.trans_le (search_queue_bound state.frontier)
  have headRead : mem (base+4*n+mem Reg.head) = left.val := state.encoding.queue head headLt
  obtain ⟨prepared, a, hRead, aBound, hLeft, hOffset, keepRead⟩ := Search.prepareRow_correct state.layout
  have aBound' : a ≤ 4*left.val+5 := by rwa [headRead] at aBound
  have prepLeft : prepared MatchReg.left = left.val := hLeft.trans headRead
  have prepOffset : prepared Reg.rowOffset = 2+left.val*n := by rwa [headRead] at hOffset
  have preparedSnapshot : SearchSnapshot base again M q parent found prepared := state.congr (fun i hi =>
    keepRead i (fun e => (by decide : ¬searchCell Reg.pointer) (e ▸ hi))
      (fun e => (by decide : ¬searchCell MatchReg.left) (e ▸ hi))
      (fun e => (by decide : ¬searchCell Reg.rowOffset) (e ▸ hi))
      (fun e => (by decide : ¬searchCell Reg.rowLeft) (e ▸ hi)))
  let seeded := Function.update (Function.update prepared MatchReg.right 0) Reg.remaining n
  have seedRun : Executes Reg.jump (.linear Search.seedRightOps) prepared seeded 2 := by
    simpa [Search.seedRightOps, seeded, Operation.apply, preparedSnapshot.layout.size, preparedSnapshot.layout.jump]
      using Executes.linear Reg.jump Search.seedRightOps prepared
  have keepSeed (i : ℕ) (hr : i ≠ MatchReg.right) (hm : i ≠ Reg.remaining) : seeded i = prepared i :=
    (Function.update_of_ne hm _ _).trans (Function.update_of_ne hr _ _)
  have seededSnapshot : SearchSnapshot base again M q parent found seeded := preparedSnapshot.congr (fun i hi =>
    keepSeed i (fun e => (by decide : ¬searchCell MatchReg.right) (e ▸ hi))
      (fun e => (by decide : ¬searchCell Reg.remaining) (e ▸ hi)))
  have initial : RowInvariant base again head M left 0 seeded :=
    ⟨(keepSeed _ (by decide) (by decide)).trans (keepRead _ (by decide) (by decide) (by decide) (by decide)),
      (keepSeed _ (by decide) (by decide)).trans prepLeft,
      (keepSeed _ (by decide) (by decide)).trans prepOffset,
      by simp [seeded], by simp [seeded],
      ⟨q,parent,found,seededSnapshot,hAt,hRows,fun _ _ hn _ => (Nat.not_lt_zero _ hn).elim⟩⟩
  obtain ⟨scanned, b, hScan, hFinal, hb⟩ := Executes.counted Reg.jump Reg.remaining n 26 Search.scanRight
    (RowInvariant base again head M left) (fun _ _ hi => hi.remaining)
    (fun _ _ hj hi => hi.step hj) 0 seeded (Nat.zero_le _) initial
  obtain ⟨lastQueue, lastParent, lastFound, last, lastAt, lastRows, finished⟩ := hFinal.witness
  obtain ⟨c, hFinish, hc⟩ := Search.finishRow_correct scanned last.layout.one last.layout.jump
  let out := Search.finishRowState scanned
  have keepFinish (i : ℕ) (hh : i ≠ Reg.head) (hq : i ≠ Reg.queued) : out i = scanned i := by
    simp [out, Search.finishRowState, Function.update_of_ne, hh, hq]
  have outSnapshot : SearchSnapshot base again M lastQueue lastParent lastFound out := last.congr (fun i hi =>
    keepFinish i (fun e => (by decide : ¬searchCell Reg.head) (e ▸ hi))
      (fun e => (by decide : ¬searchCell Reg.queued) (e ▸ hi)))
  have outHead : out Reg.head = head+1 := by simp [out, Search.finishRowState, hFinal.position]
  have outGuard : out Reg.queued = if lastFound = none then lastQueue.length-out Reg.head else 0 := by
    rw [outHead]
    have foundTest : scanned MatchReg.reachedFree = 0 ↔ lastFound = none := by
      rw [last.encoding.reached]
      cases lastFound <;> simp [encodeVertex]
    simp [out, Search.finishRowState, last.encoding.tail, hFinal.position, foundTest]
  have covered : RowsScanned P lastQueue lastParent lastFound (out Reg.head) := by
    rw [outHead]
    intro no k hk v hv j he
    by_cases old : k < head
    · exact lastRows no k old v hv j he
    · have hkEq : k = head := by omega
      subst k
      have hvEq : v = left := Option.some.inj (hv.symm.trans lastAt)
      subst v
      exact finished no j j.isLt he
  have nextHead : out Reg.head ≤ lastQueue.length := by
    rw [outHead]
    exact (member_at lastAt).1
  refine ⟨out, a+((2+b)+c), .seq hRead (.seq (.seq seedRun hScan) hFinish),
    ⟨lastQueue,lastParent,lastFound,outSnapshot,nextHead,outGuard,covered⟩, outSnapshot.layout.jump, ?_, ?_⟩
  · rw [outHead]
    change n-(head+1)<n-head
    omega
  · have leftBound := left.isLt
    change b ≤ (n-0)*28+1 at hb
    rw [Nat.sub_zero] at hb
    omega

/-- Run the alternating search to its first augmenting endpoint or to exhaustion of the queue. -/
private theorem matchingSearch_exec {n base again : ℕ} {P : PartialOrder (Fin n)}
    {M : ComparisonMatching P} {mem : Memory}
    (layout : Search.Layout base n mem) (table : PartnerMemory base M mem)
    (matrix : OrderMatrix P mem) (againEq : mem MatchReg.searchAgain = again) :
    ∃ (out : Memory) (t : ℕ) (q : List (Fin n)) (parent : Fin n → Option (Fin n))
      (found : Option (Fin n)),
      Executes Reg.jump Search.search mem out t ∧ t ≤ 20*n+11+n*(32*n+14) ∧
      SearchSnapshot base again M q parent found out ∧
      (found = none → ∀ i ∈ q, ∀ j, P.lt i j → (parent j).isSome) := by
  obtain ⟨start, a, q, hInit, ha, hLayout, hTable, hFrontier, hEncoding, hHead, hQueued, hFrame⟩ :=
    startSearch_exec layout table
  have floor : 38 ≤ base := layout.floor
  have high (i : ℕ) (hi : registerCount ≤ i) (hb : i < mem Reg.counts) : start i = mem i := by
    change i < mem MatchReg.leftPartner at hb
    rw [layout.leftPartner] at hb
    exact hFrame i (Search.searchScratch_excludes_high hi) (Or.inl (by omega))
  have fixed (i : ℕ) (hi : 1 ≤ i) (hl : i ≤ Reg.counts) : start i = mem i := by
    change i ≤ 7 at hl
    refine hFrame i ?_ (Or.inl (by omega))
    interval_cases i <;> decide
  have initialAgain : start MatchReg.searchAgain = again :=
    (hFrame _ (by decide) (Or.inl (by change 36 < _; omega))).trans againEq
  have snapshot : SearchSnapshot base again M q (fun _ => none) none start :=
    ⟨hLayout, matrix.congr fixed high, hTable, hFrontier, hEncoding, initialAgain⟩
  have hStart : QueueInvariant base again M start := by
    refine ⟨q, (fun _ => none), none, snapshot, ?_, ?_, ?_⟩
    · rw [hHead]; exact Nat.zero_le _
    · simp [hHead, hQueued]
    · rw [hHead]
      intro _ _ h
      exact (Nat.not_lt_zero _ h).elim
  obtain ⟨out, b, hRun, hDone, hStop, hb⟩ := Executes.while_bounded Reg.jump Reg.queued
    Search.processRow (QueueInvariant base again M) (fun m => n-m Reg.head) (32*n+12)
    (fun _ h active => h.step active) start hStart
  obtain ⟨q', parent, found, state, hHead', hGuard, covered⟩ := hDone.witness
  refine ⟨out,a+b,q',parent,found,.seq hInit hRun,?_,state,?_⟩
  · rw [hHead, Nat.sub_zero] at hb
    change b ≤ n*(32*n+14)+1 at hb
    omega
  · intro hFound i hi j hEdge
    have exhausted : out Reg.head = q'.length := by rw [hStop, if_pos hFound] at hGuard; omega
    have iBound : q'.idxOf i < q'.length := List.idxOf_lt_length_iff.2 hi
    have iAt : q'[q'.idxOf i]? = some i := List.getElem?_eq_some_iff.2 ⟨iBound,List.getElem_idxOf iBound⟩
    exact covered hFound _ (exhausted.symm ▸ iBound) _ iAt _ hEdge


private def ramPair {n : ℕ} (p : Fin n × Fin n) : ℕ × ℕ := (p.1.val,p.2.val)

private theorem Backtrack.storedTrace {base n : ℕ} {P : PartialOrder (Fin n)}
    {M : ComparisonMatching P} {q : List (Fin n)} {parent : Fin n → Option (Fin n)}
    {found : Option (Fin n)} {pos : Fin n → ℕ} {mem : Memory}
    {l r : Fin n} {moves : List (Fin n × Fin n)} (h : Backtrack M parent pos l r moves)
    (enc : SearchEncoding base q parent found mem) (table : PartnerMemory base M mem) :
    Search.StoredTrace base n mem (r.val+1) (moves.map ramPair) := by
  induction h with
  | @root l r parentEq noMate =>
    have hParent := enc.rightParent r
    rw [parentEq] at hParent
    have leftZero := (table.leftZero l).2 noMate
    exact .step l.isLt r.isLt hParent leftZero (by simp) .stop
  | @step l r prev oldRight tail parentEq paired earlier trail ih =>
    have hParent := enc.rightParent r
    rw [parentEq] at hParent
    have leftVal := (table.leftEdge l oldRight).2 paired
    have fresh : l.val ∉ (tail.map ramPair).map Prod.fst := by
      intro hi
      obtain ⟨p, hp, he⟩ := List.mem_map.1 hi
      obtain ⟨e, heMem, eq⟩ := List.mem_map.1 hp
      have eqL : e.1 = l := Fin.ext ((congrArg Prod.fst eq).trans he)
      have hpos := trail.positions_le e heMem
      rw [eqL] at hpos
      exact (Nat.not_lt_of_ge hpos) earlier
    exact .step l.isLt r.isLt hParent leftVal fresh ih

private theorem Backtrack.removedTarget {n : ℕ} {P : PartialOrder (Fin n)} {M : ComparisonMatching P}
    {parent : Fin n → Option (Fin n)} {pos : Fin n → ℕ} {l r : Fin n} {moves : List (Fin n × Fin n)}
    (h : Backtrack M parent pos l r moves) {e : Fin n × Fin n} (he : e ∈ oldEdges moves) :
    e.2 ∈ moves.map Prod.snd := by
  induction h with
  | root => simp [oldEdges] at he
  | @step l r prev oldRight tail parentEq paired earlier trail ih =>
    have oldEq : oldEdges ((l,r)::tail) = (l,oldRight)::oldEdges tail := by
      obtain ⟨rest,eq⟩ := trail.first
      rw [eq]
      rfl
    rw [oldEq, List.mem_cons] at he
    rcases he with rfl | he
    · have hm : oldRight ∈ tail.map Prod.snd := by
        obtain ⟨rest,eq⟩ := trail.first
        rw [eq]
        simp
      exact List.mem_cons_of_mem _ hm
    · exact List.mem_cons_of_mem _ (ih he)

private def applyPairs {n : ℕ} (base : ℕ) (moves : List (Fin n × Fin n)) (mem : Memory) : Memory :=
  (moves.map ramPair).foldl (Search.matchPair base n) mem

private theorem applyPairs_keep {base n : ℕ} (moves : List (Fin n × Fin n)) (mem : Memory)
    (a : ℕ) (keep : ∀ p ∈ moves, ∀ before, Search.matchPair base n before (ramPair p) a = before a) :
    applyPairs base moves mem a = mem a := by
  induction moves generalizing mem with
  | nil => rfl
  | cons p tail ih =>
    change applyPairs base tail (Search.matchPair base n mem (ramPair p)) a = mem a
    rw [ih _ (fun j hj => keep j (List.mem_cons_of_mem _ hj))]
    exact keep p List.mem_cons_self _

private theorem applyPairs_write {base n : ℕ} (moves : List (Fin n × Fin n)) (mem : Memory)
    (a value : ℕ) (target : Fin n × Fin n) (member : target ∈ moves) (nd : moves.Nodup)
    (write : ∀ before, Search.matchPair base n before (ramPair target) a = value)
    (keep : ∀ p ∈ moves, p ≠ target → ∀ before, Search.matchPair base n before (ramPair p) a = before a) :
    applyPairs base moves mem a = value := by
  induction moves generalizing mem with
  | nil => simp at member
  | cons p tail ih =>
    obtain ⟨hNot,hNodup⟩ := List.nodup_cons.1 nd
    change applyPairs base tail (Search.matchPair base n mem (ramPair p)) a = value
    by_cases eq : p = target
    · subst p
      rw [applyPairs_keep tail _ _ (fun j hj => keep j (List.mem_cons_of_mem _ hj)
        (fun e => hNot (e ▸ hj)))]
      exact write _
    · have inTail : target ∈ tail := (List.mem_cons.1 member).resolve_left (fun e => eq e.symm)
      exact ih _ inTail hNodup (fun j hj => keep j (List.mem_cons_of_mem _ hj))

private theorem applyPairs_left {base n : ℕ} {moves : List (Fin n × Fin n)} {mem : Memory}
    (unique : (moves.map Prod.fst).Nodup) (i j : Fin n) (h : (i,j) ∈ moves) :
    applyPairs base moves mem (base+i.val) = j.val+1 := by
  have sep (p : Fin n × Fin n) : base+i.val ≠ base+n+p.2.val := by have := i.isLt; omega
  apply applyPairs_write moves mem _ _ (i,j) h (List.Nodup.of_map Prod.fst unique)
  · intro before
    simp [Search.matchPair, ramPair, Function.update_of_ne (sep (i,j))]
  · intro p hp other before
    have hNe : base+i.val ≠ base+p.1.val := by
      intro he
      have eq : p.1 = i := Fin.ext (by omega)
      exact other (List.inj_on_of_nodup_map unique hp h eq)
    simp [Search.matchPair, ramPair, Function.update_of_ne (sep p), Function.update_of_ne hNe]

private theorem applyPairs_right {base n : ℕ} {moves : List (Fin n × Fin n)} {mem : Memory}
    (unique : (moves.map Prod.snd).Nodup) (i j : Fin n) (h : (i,j) ∈ moves) :
    applyPairs base moves mem (base+n+j.val) = i.val+1 := by
  apply applyPairs_write moves mem _ _ (i,j) h (List.Nodup.of_map Prod.snd unique)
  · intro before
    simp [Search.matchPair, ramPair]
  · intro p hp other before
    have sep : base+n+j.val ≠ base+p.1.val := by have := p.1.isLt; omega
    have hNe : base+n+j.val ≠ base+n+p.2.val := by
      intro he
      have eq : p.2 = j := Fin.ext (by omega)
      exact other (List.inj_on_of_nodup_map unique hp h eq)
    simp [Search.matchPair, ramPair, Function.update_of_ne sep, Function.update_of_ne hNe]

private theorem Backtrack.tableAfter {n base : ℕ} {P : PartialOrder (Fin n)}
    {M next : ComparisonMatching P} {parent : Fin n → Option (Fin n)} {pos : Fin n → ℕ}
    {l r : Fin n} {moves : List (Fin n × Fin n)} {mem : Memory}
    (path : Backtrack M parent pos l r moves) (table : PartnerMemory base M mem)
    (edges : next.edges = (M.edges \ (oldEdges moves).toFinset) ∪ moves.toFinset) :
    PartnerMemory base next (applyPairs base moves mem) := by
  classical
  have liveOrNew (p : Fin n × Fin n) :
      p ∈ next.edges ↔ (p ∈ M.edges ∧ p ∉ oldEdges moves) ∨ p ∈ moves := by
    rw [edges]
    simp only [Finset.mem_union, Finset.mem_sdiff, List.mem_toFinset]
  have left (i : Fin n) :
      (applyPairs base moves mem (base+i.val) ≤ n) ∧
      ∀ j, applyPairs base moves mem (base+i.val) = j.val+1 ↔ next.Edge i j := by
    by_cases listed : ∃ j, (i,j) ∈ moves
    · obtain ⟨k,hk⟩ := listed
      have code := applyPairs_left (base := base) (mem := mem) path.distinct.1 i k hk
      have newEdge : next.Edge i k := (liveOrNew _).2 (Or.inr hk)
      refine ⟨code ▸ Nat.succ_le_of_lt k.isLt, fun j => ?_⟩
      rw [code]
      constructor
      · intro he
        have e : k = j := Fin.ext (Nat.add_right_cancel he)
        exact e ▸ newEdge
      · intro he
        have e : j = k := congrArg Prod.snd (next.leftUnique he newEdge rfl)
        rw [e]
    · have keep : applyPairs base moves mem (base+i.val) = mem (base+i.val) := by
        apply applyPairs_keep
        intro p hp before
        have hLeft : base+i.val ≠ base+p.1.val := by
          intro he
          have e : i = p.1 := Fin.ext (by omega)
          exact listed ⟨p.2, e.symm ▸ hp⟩
        have hRight : base+i.val ≠ base+n+p.2.val := by have := i.isLt; omega
        simp [Search.matchPair, ramPair, Function.update_of_ne hLeft, Function.update_of_ne hRight]
      refine ⟨keep.trans_le (table.leftBound i), fun j => ?_⟩
      rw [keep, table.leftEdge i j]
      change (i,j) ∈ M.edges ↔ (i,j) ∈ next.edges
      rw [liveOrNew]
      have neverRemoved : (i,j) ∉ oldEdges moves := by
        intro he
        obtain ⟨p,hp,hEq⟩ := List.mem_map.1 (path.changes.sources _ he)
        change p.1 = i at hEq
        exact listed ⟨p.2, hEq ▸ hp⟩
      simp [neverRemoved, show (i,j) ∉ moves from fun he => listed ⟨j,he⟩]
  have right (j : Fin n) :
      (applyPairs base moves mem (base+n+j.val) ≤ n) ∧
      ∀ i, applyPairs base moves mem (base+n+j.val) = i.val+1 ↔ next.Edge i j := by
    by_cases listed : ∃ i, (i,j) ∈ moves
    · obtain ⟨k,hk⟩ := listed
      have code := applyPairs_right (base := base) (mem := mem) path.distinct.2 k j hk
      have newEdge : next.Edge k j := (liveOrNew _).2 (Or.inr hk)
      refine ⟨code ▸ Nat.succ_le_of_lt k.isLt, fun i => ?_⟩
      rw [code]
      constructor
      · intro he
        have e : k = i := Fin.ext (Nat.add_right_cancel he)
        exact e ▸ newEdge
      · intro he
        have e : i = k := congrArg Prod.fst (next.rightUnique he newEdge rfl)
        rw [e]
    · have keep : applyPairs base moves mem (base+n+j.val) = mem (base+n+j.val) := by
        apply applyPairs_keep
        intro p hp before
        have hLeft : base+n+j.val ≠ base+p.1.val := by have := p.1.isLt; omega
        have hRight : base+n+j.val ≠ base+n+p.2.val := by
          intro he
          have e : j = p.2 := Fin.ext (by omega)
          exact listed ⟨p.1, e.symm ▸ hp⟩
        simp [Search.matchPair, ramPair, Function.update_of_ne hLeft, Function.update_of_ne hRight]
      refine ⟨keep.trans_le (table.rightBound j), fun i => ?_⟩
      rw [keep, table.rightEdge i j]
      change (i,j) ∈ M.edges ↔ (i,j) ∈ next.edges
      rw [liveOrNew]
      have neverRemoved : (i,j) ∉ oldEdges moves := by
        intro he
        obtain ⟨p,hp,hEq⟩ := List.mem_map.1 (path.removedTarget he)
        change p.2 = j at hEq
        exact listed ⟨p.1, hEq ▸ hp⟩
      simp [neverRemoved, show (i,j) ∉ moves from fun he => listed ⟨i,he⟩]
  exact ⟨fun i => (left i).1, fun j => (right j).1, fun i j => (left i).2 j, fun i j => (right j).2 i⟩

/-- Execute the augmenting trace and realize the new abstract matching. -/
private theorem augmentSearch_exec {n base again : ℕ} {P : PartialOrder (Fin n)} {M : ComparisonMatching P}
    {mem : Memory} {q : List (Fin n)} {parent : Fin n → Option (Fin n)} {r : Fin n}
    (state : SearchSnapshot base again M q parent (some r) mem) :
    ∃ (out : Memory) (t : ℕ) (next : ComparisonMatching P),
      Executes Reg.jump Search.augment mem out t ∧ t ≤ 12*n+2 ∧ next.edges.card = M.edges.card+1 ∧
      Search.Layout base n out ∧ OrderMatrix P out ∧ PartnerMemory base next out ∧
      out MatchReg.searchAgain = again := by
  obtain ⟨l,moves,path,moveBound,next,edges,increased⟩ := state.frontier.succeeded rfl
  have trace := path.storedTrace state.encoding state.partner
  have hTrace : Search.StoredTrace base n mem (mem MatchReg.reachedFree) (moves.map ramPair) := by
    rw [state.encoding.reached]
    exact trace
  obtain ⟨out,t,hExec,hLayout,ht,high,low⟩ := Search.augment_correct state.layout hTrace
  have floor := state.layout.floor
  have memBelow (i : ℕ) (hh : registerCount ≤ i) (hb : i < mem Reg.counts) : out i = mem i := by
    rw [high i hh]
    change applyPairs base moves mem i = _
    change i < mem MatchReg.leftPartner at hb
    rw [state.layout.leftPartner] at hb
    apply applyPairs_keep
    intro p _ before
    have hL : i ≠ base+p.1.val := by omega
    have hR : i ≠ base+n+p.2.val := by omega
    simp [Search.matchPair, ramPair, Function.update_of_ne hL, Function.update_of_ne hR]
  have keepLow (i : ℕ) (hi : 1 ≤ i) (hle : i ≤ Reg.counts) : out i = mem i := by
    change i ≤ 7 at hle
    interval_cases i <;> exact low _ (by decide) (by decide)
  have hMat := state.matrix.congr keepLow memBelow
  have hTable := (path.tableAfter state.partner edges).congr
    (fun i => high _ (by omega)) (fun j => high _ (by omega))
  refine ⟨out,t,next,hExec,?_,increased,hLayout,hMat,hTable,(low _ (by decide) (by decide)).trans state.again⟩
  rw [List.length_map] at ht
  omega


private def ComparisonMatching.empty {n : ℕ} (P : PartialOrder (Fin n)) : ComparisonMatching P :=
  ⟨∅, by simp, by simp [Set.InjOn], by simp [Set.InjOn]⟩

private theorem emptyPartnerMemory {base n : ℕ} {P : PartialOrder (Fin n)} {mem : Memory}
    (zero : ∀ i, base ≤ i → mem i = 0) : PartnerMemory base (ComparisonMatching.empty P) mem := by
  refine ⟨fun i => ?_, fun j => ?_, fun i j => ?_, fun i j => ?_⟩
  · rw [zero _ (by omega)]
    exact Nat.zero_le _
  · rw [zero _ (by omega)]
    exact Nat.zero_le _
  · rw [zero _ (by omega)]
    simp [ComparisonMatching.Edge, ComparisonMatching.empty]
  · rw [zero _ (by omega)]
    simp [ComparisonMatching.Edge, ComparisonMatching.empty]

private def numberMatchedLeft (base n : ℕ) (mem : Memory) : ℕ :=
  ((Finset.univ : Finset (Fin n)).filter fun i => mem (base+i.val) ≠ 0).card

private theorem PartnerMemory.matchedCount {base n : ℕ} {P : PartialOrder (Fin n)}
    {M : ComparisonMatching P} {mem : Memory} (table : PartnerMemory base M mem) :
    numberMatchedLeft base n mem = M.edges.card := by
  have he : (Finset.univ : Finset (Fin n)).filter (fun i => mem (base+i.val) ≠ 0) =
      M.edges.image Prod.fst := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro nonzero
      let code := mem (base+i.val)
      have pos : 0 < code := Nat.pos_of_ne_zero nonzero
      let j : Fin n := ⟨code-1, (Nat.sub_lt pos (by decide)).trans_le (table.leftBound i)⟩
      exact ⟨(i,j), (table.leftEdge i j).1 (Nat.sub_add_cancel pos).symm, rfl⟩
    · rintro ⟨⟨l,r⟩, he, p⟩
      change l = i at p
      subst l
      exact fun hz => Nat.succ_ne_zero r.val (((table.leftEdge i r).2 he).symm.trans hz)
  rw [numberMatchedLeft, he, Finset.card_image_of_injOn M.leftUnique]

private def selectedAntichain {n : ℕ} (q : List (Fin n)) (parent : Fin n → Option (Fin n)) :
    Finset (Fin n) :=
  q.toFinset \ Finset.univ.filter (fun j => (parent j).isSome)

private structure MatchingInvariant {n : ℕ} (base : ℕ) (P : PartialOrder (Fin n)) (mem : Memory) : Prop where
  witness : ∃ M : ComparisonMatching P,
    Search.Layout base n mem ∧ OrderMatrix P mem ∧ PartnerMemory base M mem ∧
    (mem MatchReg.searchAgain = 0 →
      ∃ (q : List (Fin n)) (parent : Fin n → Option (Fin n)),
        SearchEncoding base q parent none mem ∧
        IsMaximumAntichain P (selectedAntichain q parent) ∧
        M.roots.card ≤ (selectedAntichain q parent).card)

private def matchingFuel (base n : ℕ) (mem : Memory) : ℕ :=
  if mem MatchReg.searchAgain = 0 then 0 else n+1-numberMatchedLeft base n mem

private def roundLimit (n : ℕ) : ℕ := 20*n+11+n*(32*n+14)+12*n+4

private theorem MatchingInvariant.step {base n : ℕ} {P : PartialOrder (Fin n)} {mem : Memory}
    (h : MatchingInvariant base P mem) (active : mem MatchReg.searchAgain ≠ 0) :
    ∃ out t, Executes Reg.jump matchRound mem out t ∧ MatchingInvariant base P out ∧
      out Reg.jump = 0 ∧ matchingFuel base n out < matchingFuel base n mem ∧ t ≤ roundLimit n := by
  obtain ⟨M, layout, matrix, table, _⟩ := h.witness
  obtain ⟨scanned,s,q,parent,found,hSearch,hs,state,exhausted⟩ :=
    matchingSearch_exec layout table matrix rfl
  have fuelCurrent : matchingFuel base n mem = n+1-M.edges.card := by
    rw [matchingFuel, if_neg active, table.matchedCount]
  have hCard := M.card_le
  cases hx : found with
  | some r =>
    have activeState : SearchSnapshot base (mem MatchReg.searchAgain) M q parent (some r) scanned := hx ▸ state
    obtain ⟨out,t,next,hAug,ht,gain,outLayout,outMatrix,outTable,outAgain⟩ :=
      augmentSearch_exec activeState
    have foundReg : scanned MatchReg.reachedFree ≠ 0 := by
      rw [activeState.encoding.reached]
      exact Nat.succ_ne_zero r.val
    have outActive : out MatchReg.searchAgain ≠ 0 := fun hz => active (outAgain.symm.trans hz)
    refine ⟨out,s+(1+(t+1)),.seq hSearch (.ifNo foundReg hAug outLayout.jump),
      ⟨next,outLayout,outMatrix,outTable,fun hz => (outActive hz).elim⟩,outLayout.jump,?_,?_⟩
    · rw [matchingFuel, if_neg outActive, outTable.matchedCount, gain, fuelCurrent]
      omega
    · unfold roundLimit
      omega
  | none =>
    have inactiveState : SearchSnapshot base (mem MatchReg.searchAgain) M q parent none scanned := hx ▸ state
    have ⟨maximal, rootBound⟩ := inactiveState.frontier.exhausted (exhausted hx)
    let out := Function.update scanned MatchReg.searchAgain 0
    have hStop : Executes Reg.jump (set MatchReg.searchAgain 0) scanned out 1 := .op _ _
    have keep (i : ℕ) (hi : i ≠ MatchReg.searchAgain) : out i = scanned i := Function.update_of_ne hi _ _
    have high (i : ℕ) (hi : registerCount ≤ i) : out i = scanned i := by
      change 38 ≤ i at hi
      exact keep i (by change i ≠ 36; omega)
    have outLayout : Search.Layout base n out := inactiveState.layout.congr (fun i hi => by
      refine keep i fun e => ?_
      exact (by decide : MatchReg.searchAgain ∉ Search.layoutRegisters) (e ▸ hi))
    have outMatrix := inactiveState.matrix.congr (fun i _ hi => keep i (by change i ≤ 7 at hi; change i ≠ 36; omega))
      (fun i hi _ => high i hi)
    have floor := layout.floor
    have outTable := inactiveState.partner.congr (fun i => high _ (by omega)) (fun i => high _ (by omega))
    have outEncoding : SearchEncoding base q parent none out :=
      ⟨(keep _ (by decide)).trans inactiveState.encoding.tail,
        fun i hi => (high _ (by omega)).trans (inactiveState.encoding.queue i hi),
        fun i => (high _ (by omega)).trans (inactiveState.encoding.leftSeen i),
        fun i => (high _ (by omega)).trans (inactiveState.encoding.rightParent i),
        (keep _ (by decide)).trans inactiveState.encoding.reached⟩
    refine ⟨out,s+2,.seq hSearch (.ifYes inactiveState.encoding.reached hStop),
      ⟨M,outLayout,outMatrix,outTable,fun _ => ⟨q,parent,outEncoding,maximal,rootBound⟩⟩,outLayout.jump,?_,?_⟩
    · rw [fuelCurrent, matchingFuel]
      simp [out]
      omega
    · unfold roundLimit
      omega

/-- The emitted matching loop terminates with both a matching and a certified maximum antichain. -/
private theorem findMatching_exec {n : ℕ} {P : PartialOrder (Fin n)} {mem : Memory}
    (ready : PreparedPoset P mem) :
    let base := mem MatchReg.leftPartner
    ∃ (out : Memory) (t : ℕ) (M : ComparisonMatching P) (q : List (Fin n))
      (parent : Fin n → Option (Fin n)),
      Executes Reg.jump findMatching mem out t ∧ t ≤ 7+(n+1)*(roundLimit n+2) ∧
      Search.Layout base n out ∧ OrderMatrix P out ∧ PartnerMemory base M out ∧
      SearchEncoding base q parent none out ∧
      IsMaximumAntichain P (selectedAntichain q parent) ∧ M.roots.card ≤ (selectedAntichain q parent).card := by
  let base := mem MatchReg.leftPartner
  obtain ⟨seed,hSeed,layout,matrix,flag,free⟩ := initializeMatching_correct mem ready
  have table : PartnerMemory base (ComparisonMatching.empty P) seed := emptyPartnerMemory free
  have hStart : MatchingInvariant base P seed :=
    ⟨ComparisonMatching.empty P,layout,matrix,table,fun h => (by omega : False).elim⟩
  obtain ⟨out,t,hLoop,hDone,hZero,ht⟩ := Executes.while_bounded Reg.jump MatchReg.searchAgain
    matchRound (MatchingInvariant base P) (matchingFuel base n) (roundLimit n)
    (fun _ inv active => inv.step active) seed hStart
  obtain ⟨M,hLayout,hMatrix,hTable,hFinished⟩ := hDone.witness
  obtain ⟨q,parent,hSearch,hMax,hRoot⟩ := hFinished hZero
  refine ⟨out,6+t,M,q,parent,.seq hSeed hLoop,?_,hLayout,hMatrix,hTable,hSearch,hMax,hRoot⟩
  have hfuel : matchingFuel base n seed ≤ n+1 := by
    unfold matchingFuel
    split
    · exact Nat.zero_le _
    · exact Nat.sub_le _ _
  have hFinal := (Nat.add_le_add_right (Nat.mul_le_mul_right (roundLimit n+2) hfuel) 1)
  omega


private theorem chainFuel_positive {n : ℕ} (P : PartialOrder (Fin n)) (v : Fin n) :
    0 < chainFuel P v := by
  classical
  let below := (Finset.univ : Finset (Fin n)).filter (fun i => P.lt i v)
  have hp : below ⊂ (Finset.univ : Finset (Fin n)) :=
    (Finset.ssubset_iff_of_subset (Finset.subset_univ _)).2
      ⟨v, Finset.mem_univ _, fun h => @lt_irrefl _ P.toPreorder v (Finset.mem_filter.1 h).2⟩
  have hc : below.card < n := by simpa using Finset.card_lt_card hp
  change 0 < n-below.card
  omega

private abbrev labelAddress (base n : ℕ) (i : Fin n) : ℕ := base+6*n+i.val

/-- The chain walk visits precisely the vertices reachable from its first vertex by matching edges. -/
private theorem walkChain_exec {n base : ℕ} {P : PartialOrder (Fin n)} (M : ComparisonMatching P)
    {mem : Memory} {x : Fin n} (layout : Search.Layout base n mem) (table : PartnerMemory base M mem)
    (code : mem MatchReg.leftCode = x.val+1) :
    ∃ out t, Executes Reg.jump LabelOutput.walkChain mem out t ∧
      t ≤ 8*chainFuel P x+1 ∧ Search.Layout base n out ∧ PartnerMemory base M out ∧
      (∀ v, Relation.ReflTransGen M.Edge x v → out (labelAddress base n v) = mem MatchReg.label) ∧
      ∀ a, a ∉ LabelOutput.chainTemps →
        (∀ v, Relation.ReflTransGen M.Edge x v → a ≠ labelAddress base n v) → out a = mem a := by
  have walk (k : ℕ) : ∀ (mem : Memory) (x : Fin n), chainFuel P x = k →
      Search.Layout base n mem → PartnerMemory base M mem → mem MatchReg.leftCode = x.val+1 →
      ∃ out t, Executes Reg.jump LabelOutput.walkChain mem out t ∧ t ≤ 8*k+1 ∧
        Search.Layout base n out ∧ PartnerMemory base M out ∧
        (∀ v, Relation.ReflTransGen M.Edge x v → out (labelAddress base n v) = mem MatchReg.label) ∧
        ∀ a, a ∉ LabelOutput.chainTemps →
          (∀ v, Relation.ReflTransGen M.Edge x v → a ≠ labelAddress base n v) → out a = mem a := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro mem x hk w tab code
      obtain ⟨mid, body, nextCode, wrote, frame⟩ := LabelOutput.chainCell_correct w x.val x.isLt code
      have floor : 38 ≤ base := w.floor
      have small (i : ℕ) (hi : i < registerCount) (ht : i ∉ LabelOutput.chainTemps) : mid i = mem i := by
        exact frame i ht (by change i < 38 at hi; change i ≠ base+6*n+x.val; omega)
      have wMid : Search.Layout base n mid := w.congr (fun i hi => by
        simp only [Search.layoutRegisters, List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals exact small _ (by decide) (by decide))
      have tabMid : PartnerMemory base M mid := tab.congr
        (fun i => frame _ (fun h => by have hf := LabelOutput.chainTemps_below h; change _ < 38 at hf; omega)
          (by have := i.isLt; change base+i.val ≠ base+6*n+x.val; omega))
        (fun i => frame _ (fun h => by have hf := LabelOutput.chainTemps_below h; change _ < 38 at hf; omega)
          (by have := i.isLt; change base+n+i.val ≠ base+6*n+x.val; omega))
      have hLabel : mid MatchReg.label = mem MatchReg.label := small _ (by decide) (by decide)
      have active : mem MatchReg.leftCode ≠ 0 := fun e => Nat.succ_ne_zero x.val (code.symm.trans e)
      let next := mem (base+x.val)
      by_cases noNext : next = 0
      · have zero : mid MatchReg.leftCode = 0 := nextCode.trans noNext
        have kPos : 0 < k := hk ▸ chainFuel_positive P x
        refine ⟨mid,9,.iterate active body wMid.jump (.done zero),by omega,wMid,tabMid,?_,?_⟩
        · intro v reached
          rcases reached.cases_head with e | ⟨z,edge,rest⟩
          · subst v
            exact wrote
          · exact (((tab.leftZero x).1 noNext) z edge).elim
        · intro i hi hEx
          exact frame i hi (hEx x .refl)
      · have pos : 0 < next := Nat.pos_of_ne_zero noNext
        let y : Fin n := ⟨next-1, (Nat.sub_lt pos (by decide)).trans_le (tab.leftBound x)⟩
        have yCode : next = y.val+1 := (Nat.sub_add_cancel pos).symm
        have edge : M.Edge x y := (tab.leftEdge x y).1 yCode
        have earlier : chainFuel P y < k := hk ▸ M.chainFuel_decreases edge
        obtain ⟨out,t,tail,hT,wo,tailTable,writes,keeps⟩ :=
          ih (chainFuel P y) earlier mid y rfl wMid tabMid (nextCode.trans yCode)
        have back : ¬Relation.ReflTransGen M.Edge y x := by
          intro reached
          exact ((P.lt_iff_le_not_ge _ _).1 (M.strict _ edge)).2 (M.le_of_path reached)
        have scratch : labelAddress base n x ∉ LabelOutput.chainTemps := by
          intro hm
          have small := LabelOutput.chainTemps_below hm
          change base+6*n+x.val < 38 at small
          omega
        refine ⟨out,1+(6+(1+t)),.iterate active body wMid.jump tail,by omega,wo,tailTable,?_,?_⟩
        · intro v reaches
          rcases reaches.cases_head with he | ⟨z,first,rest⟩
          · subst v
            refine (keeps _ scratch ?_).trans wrote
            intro z hz same
            have eq : x = z := Fin.ext (Nat.add_left_cancel same)
            exact back (eq.symm ▸ hz)
          · have eq : z = y := congrArg Prod.snd (M.leftUnique first edge rfl)
            subst z
            exact (writes v rest).trans hLabel
        · intro i hi hEx
          exact (keeps i hi (fun v hv => hEx v (hv.head edge))).trans (frame i hi (hEx x .refl))
  exact walk (chainFuel P x) mem x rfl layout table code


private theorem chainFuel_le {n : ℕ} (P : PartialOrder (Fin n)) (x : Fin n) : chainFuel P x ≤ n := by
  unfold chainFuel
  exact Nat.sub_le _ _

private theorem labelChain_exec {n base : ℕ} {P : PartialOrder (Fin n)} {M : ComparisonMatching P}
    {mem : Memory} {x : Fin n} (layout : Search.Layout base n mem) (table : PartnerMemory base M mem)
    (vertex : mem MatchReg.vertex = x.val) :
    ∃ out t, Executes Reg.jump LabelOutput.labelChain mem out t ∧ t ≤ 8*n+3 ∧
      Search.Layout base n out ∧ PartnerMemory base M out ∧ out MatchReg.label = mem MatchReg.label+1 ∧
      (∀ v, Relation.ReflTransGen M.Edge x v → out (labelAddress base n v) = mem MatchReg.label) ∧
      ∀ a, a ∉ LabelOutput.chainTemps → a ≠ MatchReg.label →
        (∀ v, Relation.ReflTransGen M.Edge x v → a ≠ labelAddress base n v) → out a = mem a := by
  let seeded := Function.update mem MatchReg.leftCode (x.val+1)
  have seedRun : Executes Reg.jump (add MatchReg.leftCode MatchReg.vertex Reg.one) mem seeded 1 := by
    have he : Operation.apply mem (.add MatchReg.leftCode MatchReg.vertex Reg.one) = seeded := by
      simp [Operation.apply, seeded, vertex, layout.one]
    exact he ▸ .op _ _
  have keep (a : ℕ) (ha : a ≠ MatchReg.leftCode) : seeded a = mem a := Function.update_of_ne ha _ _
  have floor : 38 ≤ base := layout.floor
  have seedLayout := layout.congr (fun a ha =>
    keep a (fun he => (by decide : MatchReg.leftCode ∉ Search.layoutRegisters) (he ▸ ha)))
  have seedTable := table.congr (fun i => keep _ (by change _ ≠ 29; omega))
    (fun j => keep _ (by change _ ≠ 29; omega))
  have code : seeded MatchReg.leftCode = x.val+1 := by simp [seeded]
  obtain ⟨walked,t,walk,ht,wLayout,wTable,writes,frame⟩ := walkChain_exec M seedLayout seedTable code
  let out := Function.update walked MatchReg.label (mem MatchReg.label+1)
  have hLabel : walked MatchReg.label = mem MatchReg.label :=
    (frame _ (by decide) (fun v _ => by change 32 ≠ base+6*n+v.val; omega)).trans (keep _ (by decide))
  have advanceRun : Executes Reg.jump (advance MatchReg.label) walked out 1 := by
    have he : Operation.apply walked (.add MatchReg.label MatchReg.label Reg.one) = out := by
      simp [Operation.apply, out, hLabel, wLayout.one]
    exact he ▸ .op _ _
  have keepLabel (i : ℕ) (hi : i ≠ MatchReg.label) : out i = walked i := Function.update_of_ne hi _ _
  have outLayout := wLayout.congr (fun i hi => keepLabel i
    (fun he => (by decide : MatchReg.label ∉ Search.layoutRegisters) (he ▸ hi)))
  have outTable := wTable.congr (fun i => keepLabel _ (by change _ ≠ 32; omega))
    (fun i => keepLabel _ (by change _ ≠ 32; omega))
  have fuel := chainFuel_le P x
  refine ⟨out,1+(t+1),.seq seedRun (.seq walk advanceRun),by omega,outLayout,outTable,by simp [out],?_,?_⟩
  · intro v hv
    exact (keepLabel _ (by change base+6*n+v.val ≠ 32; omega)).trans
      ((writes v hv).trans (keep _ (by decide)))
  · intro i hScratch hLabel hAvoid
    exact (keepLabel i hLabel).trans ((frame i hScratch hAvoid).trans
      (keep i (fun he => hScratch (by simp [he, LabelOutput.chainTemps]))))

private theorem PartnerMemory.rightZero {n base : ℕ} {P : PartialOrder (Fin n)} {M : ComparisonMatching P}
    {mem : Memory} (table : PartnerMemory base M mem) (x : Fin n) :
    mem (base+n+x.val) = 0 ↔ x ∈ M.roots := by
  have roots : x ∈ M.roots ↔ ∀ y, ¬M.Edge y x := by
    simp only [ComparisonMatching.roots, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h y edge
      exact h ⟨(y,x),edge,rfl⟩
    · intro h he
      obtain ⟨⟨y,v⟩,edge,eq⟩ := he
      change v = x at eq
      subst v
      exact h y edge
  rw [roots]
  constructor
  · intro zero y edge
    exact Nat.succ_ne_zero y.val (((table.rightEdge y x).2 edge).symm.trans zero)
  · intro root
    by_contra nonzero
    let code := mem (base+n+x.val)
    have pos : 0 < code := Nat.pos_of_ne_zero nonzero
    let y : Fin n := ⟨code-1, (Nat.sub_lt pos (by decide)).trans_le (table.rightBound x)⟩
    exact root y ((table.rightEdge y x).1 (Nat.sub_add_cancel pos).symm)

/-- The register zero test starts a chain walk exactly at the roots of the matching. -/
private theorem selectRoot_exec {n base : ℕ} {P : PartialOrder (Fin n)} {M : ComparisonMatching P}
    {mem : Memory} {x : Fin n} (layout : Search.Layout base n mem) (table : PartnerMemory base M mem)
    (hVertex : mem MatchReg.vertex = x.val) :
    ∃ out t, Executes Reg.jump (.ifZero Reg.value LabelOutput.labelChain .skip) mem out t ∧
      t ≤ 8*n+4 ∧ Search.Layout base n out ∧ PartnerMemory base M out ∧
      out MatchReg.label = mem MatchReg.label+(if mem Reg.value=0 then 1 else 0) ∧
      (mem Reg.value=0 → ∀ v, Relation.ReflTransGen M.Edge x v →
        out (labelAddress base n v) = mem MatchReg.label) ∧
      ∀ a, a ∉ LabelOutput.chainTemps → a ≠ MatchReg.label →
        (mem Reg.value=0 → ∀ v, Relation.ReflTransGen M.Edge x v → a ≠ labelAddress base n v) →
        out a = mem a := by
  by_cases zero : mem Reg.value=0
  · obtain ⟨out,t,hExec,ht,w,tab,hCount,writes,frame⟩ := labelChain_exec layout table hVertex
    exact ⟨out,1+t,.ifYes zero hExec,by omega,w,tab,by rw [if_pos zero]; exact hCount,
      fun _ => writes, fun i hi hl keep => frame i hi hl (keep zero)⟩
  · exact ⟨mem,2,.ifNo zero (.skip _) layout.jump,by omega,layout,table,by simp [zero],
      fun h => (zero h).elim, fun _ _ _ _ => rfl⟩


private def rootStepTemps : List ℕ :=
  LabelOutput.chainTemps ++ [Reg.value,MatchReg.label,MatchReg.vertex,Reg.remaining]

private theorem scanRoot_exec {n base : ℕ} {P : PartialOrder (Fin n)} {M : ComparisonMatching P}
    {mem : Memory} {x : Fin n} (layout : Search.Layout base n mem) (table : PartnerMemory base M mem)
    (hVertex : mem MatchReg.vertex = x.val) :
    ∃ out t, Executes Reg.jump LabelOutput.scanRoot mem out t ∧ t ≤ 8*n+8 ∧
      Search.Layout base n out ∧ PartnerMemory base M out ∧
      out MatchReg.vertex = x.val+1 ∧ out Reg.remaining = mem Reg.remaining-1 ∧
      out MatchReg.label = mem MatchReg.label+(if x ∈ M.roots then 1 else 0) ∧
      (x ∈ M.roots → ∀ v, Relation.ReflTransGen M.Edge x v →
        out (labelAddress base n v) = mem MatchReg.label) ∧
      ∀ a, a ∉ rootStepTemps →
        (x ∈ M.roots → ∀ v, Relation.ReflTransGen M.Edge x v → a ≠ labelAddress base n v) →
        out a = mem a := by
  obtain ⟨read, hRead, value, keepRead⟩ := LabelOutput.rootRead_correct layout
  have floor : 38 ≤ base := layout.floor
  have readLayout := layout.congr (fun i hi => by
    simp only [Search.layoutRegisters, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact keepRead _ (by decide) (by decide))
  have readTable := table.congr
    (fun i => keepRead _ (by change _ ≠ 11; omega) (by change _ ≠ 12; omega))
    (fun j => keepRead _ (by change _ ≠ 11; omega) (by change _ ≠ 12; omega))
  have readVertex : read MatchReg.vertex = x.val := (keepRead _ (by decide) (by decide)).trans hVertex
  have readLabel : read MatchReg.label = mem MatchReg.label := keepRead _ (by decide) (by decide)
  have readRemaining : read Reg.remaining = mem Reg.remaining := keepRead _ (by decide) (by decide)
  have test : read Reg.value = 0 ↔ x ∈ M.roots := by
    rw [value,hVertex]
    exact table.rightZero x
  obtain ⟨mid,t,hBranch,ht,midLayout,midTable,midCount,hWrite,frame⟩ :=
    selectRoot_exec readLayout readTable readVertex
  have lowFrame (a : ℕ) (ha : a < registerCount) (hs : a ∉ LabelOutput.chainTemps)
      (hl : a ≠ MatchReg.label) : mid a = read a :=
    frame a hs hl (fun _ v _ => by change a < 38 at ha; change a ≠ base+6*n+v.val; omega)
  have midVertex : mid MatchReg.vertex = x.val :=
    (lowFrame _ (by decide) (by decide) (by decide)).trans readVertex
  have midRemaining : mid Reg.remaining = mem Reg.remaining :=
    (lowFrame _ (by decide) (by decide) (by decide)).trans readRemaining
  let out := LabelOutput.nextRootOps.foldl Operation.apply mid
  have effect : out = Function.update (Function.update mid MatchReg.vertex (x.val+1))
      Reg.remaining (mem Reg.remaining-1) := by
    simp [out, LabelOutput.nextRootOps, Operation.apply, midVertex, midRemaining, midLayout.one]
  have keepNext (a : ℕ) (hv : a ≠ MatchReg.vertex) (hr : a ≠ Reg.remaining) : out a = mid a := by
    rw [effect, Function.update_of_ne hr, Function.update_of_ne hv]
  have nextLayout := midLayout.congr (fun i hi => by
    simp only [Search.layoutRegisters, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact keepNext _ (by decide) (by decide))
  have nextTable := midTable.congr
    (fun i => keepNext _ (by change _ ≠ 31; omega) (by change _ ≠ 9; omega))
    (fun i => keepNext _ (by change _ ≠ 31; omega) (by change _ ≠ 9; omega))
  refine ⟨out,2+(t+2),.seq hRead (.seq hBranch (Executes.linear _ _ _)),by omega,
    nextLayout,nextTable,?_,?_,?_,?_,?_⟩
  · rw [effect, Function.update_of_ne (by decide : MatchReg.vertex ≠ Reg.remaining), Function.update_self]
  · rw [effect, Function.update_self]
  · rw [keepNext _ (by decide) (by decide), midCount, readLabel]
    simp only [test]
  · intro root v hv
    exact (keepNext _ (by change base+6*n+v.val ≠ 31; omega) (by change base+6*n+v.val ≠ 9; omega)).trans
      ((hWrite (test.2 root) v hv).trans readLabel)
  · intro a ha hAvoid
    simp only [rootStepTemps, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or] at ha
    obtain ⟨ht,hReg,hLabel,hVertex,hRemaining⟩ := ha
    have hp : a ≠ Reg.pointer := fun he => ht (by simp [he, LabelOutput.chainTemps])
    exact (keepNext a hVertex hRemaining).trans
      ((frame a ht hLabel (fun h => hAvoid (test.1 h))).trans (keepRead a hp hReg))

private structure LabelInvariant {n : ℕ} {P : PartialOrder (Fin n)} (base : ℕ)
    (M : ComparisonMatching P) (input : Memory) (j : ℕ) (mem : Memory) : Prop where
  layout : Search.Layout base n mem
  table : PartnerMemory base M mem
  index : mem MatchReg.vertex = j
  remaining : mem Reg.remaining = n-j
  count : mem MatchReg.label = (M.rootsBefore j).card
  labels : ∀ r ∈ M.rootsBefore j, ∀ v, Relation.ReflTransGen M.Edge r v →
    mem (labelAddress base n v) = M.rootRank r
  indicator : ∀ i < n, mem (base+5*n+i) = input (base+5*n+i)

private theorem LabelInvariant.step {n base j : ℕ} {P : PartialOrder (Fin n)}
    {M : ComparisonMatching P} {input mem : Memory} (h : LabelInvariant base M input j mem)
    (hj : j < n) :
    ∃ out t, Executes Reg.jump LabelOutput.scanRoot mem out t ∧
      LabelInvariant base M input (j+1) out ∧ out Reg.jump = 0 ∧ t ≤ 8*n+8 := by
  let x : Fin n := ⟨j,hj⟩
  obtain ⟨out,t,hRun,ht,hLayout,hTable,hIndex,hRemaining,hCount,hWrite,hKeep⟩ :=
    scanRoot_exec h.layout h.table (x := x) h.index
  have high (a : ℕ) (ha : registerCount ≤ a) : a ∉ rootStepTemps := by
    change 38 ≤ a at ha
    simp only [rootStepTemps, LabelOutput.chainTemps, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false, not_or]
    change a ≠ 16 ∧ a ≠ 11 ∧ a ≠ 29 ∧ a ≠ 12 ∧ a ≠ 32 ∧ a ≠ 31 ∧ a ≠ 9
    omega
  have low := h.layout.floor
  refine ⟨out,t,hRun,⟨hLayout,hTable,hIndex,?_,?_,?_,?_⟩,hLayout.jump,ht⟩
  · rw [hRemaining,h.remaining,Nat.sub_sub]
  · rw [hCount,h.count]
    exact (M.rootsBefore_succ x).symm
  · intro r hr v path
    have ⟨rRoot,rBefore⟩ := Finset.mem_filter.1 hr
    by_cases same : r = x
    · subst r
      exact (hWrite rRoot v path).trans h.count
    · have hBefore : r.val < j := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.1 rBefore)
        (fun he => same (Fin.ext he))
      have hEarlier : r ∈ M.rootsBefore j := Finset.mem_filter.2 ⟨rRoot, hBefore⟩
      refine (hKeep _ (high _ (by change registerCount ≤ base+6*n+v.val; omega)) ?_).trans
        (h.labels r hEarlier v path)
      intro xRoot u reachable eq
      have valEq : v = u := Fin.ext (Nat.add_left_cancel eq)
      subst u
      exact same (M.root_unique rRoot xRoot path reachable)
  · intro i hi
    refine (hKeep _ (high _ (by omega)) ?_).trans (h.indicator i hi)
    intro _ v _ eq
    change base+5*n+i = base+6*n+v.val at eq
    omega

/-- The output buffer holds the label of the unique root of each vertex, numbered in root order. -/
private theorem writeLabels_exec {n base : ℕ} {P : PartialOrder (Fin n)} {M : ComparisonMatching P}
    {mem : Memory} (layout : Search.Layout base n mem) (table : PartnerMemory base M mem) :
    ∃ out t, Executes Reg.jump LabelOutput.writeLabels mem out t ∧ t ≤ n*(8*n+10)+4 ∧
      Search.Layout base n out ∧
      (∀ i < n, out (base+5*n+i) = mem (base+5*n+i)) ∧
      ∀ v, ∃ root ∈ M.roots, Relation.ReflTransGen M.Edge root v ∧
        out (labelAddress base n v) = M.rootRank root := by
  let start := LabelOutput.rootSeedOps.foldl Operation.apply mem
  have hSeed : Executes Reg.jump (.linear LabelOutput.rootSeedOps) mem start 3 := Executes.linear _ _ _
  have keep (a : ℕ) (hl : a ≠ MatchReg.label) (hv : a ≠ MatchReg.vertex)
      (hr : a ≠ Reg.remaining) : start a = mem a := by
    simp [start,LabelOutput.rootSeedOps,Operation.apply,Function.update_of_ne,hl,hv,hr]
  have seedLayout := layout.congr (fun i hi => by
    simp only [Search.layoutRegisters, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact keep _ (by decide) (by decide) (by decide))
  have floor : 38 ≤ base := layout.floor
  have high (a : ℕ) (ha : base ≤ a) : start a = mem a :=
    keep a (by change a ≠ 32; omega) (by change a ≠ 31; omega) (by change a ≠ 9; omega)
  have seedTable := table.congr (fun i => high _ (by omega)) (fun j => high _ (by omega))
  have empty : M.rootsBefore 0 = ∅ := by simp [ComparisonMatching.rootsBefore]
  have init : LabelInvariant base M mem 0 start := by
    refine ⟨seedLayout,seedTable,?_,?_,?_,?_,fun i _ => high _ (by omega)⟩
    · simp [start,LabelOutput.rootSeedOps,Operation.apply]
    · simp [start,LabelOutput.rootSeedOps,Operation.apply,layout.size,layout.jump]
    · simp [start,LabelOutput.rootSeedOps,Operation.apply,empty]
    · rw [empty]
      simp
  obtain ⟨out,t,loop,state,ht⟩ := Executes.counted Reg.jump Reg.remaining n (8*n+8) LabelOutput.scanRoot
    (LabelInvariant base M mem) (fun _ _ h => h.remaining) (fun _ _ hj h => h.step hj)
    0 start (Nat.zero_le _) init
  refine ⟨out,3+t,.seq hSeed loop,?_,state.layout,state.indicator,?_⟩
  · change t ≤ (n-0)*((8*n+8)+2)+1 at ht
    rw [Nat.sub_zero, show (8*n+8)+2=8*n+10 by omega] at ht
    omega
  · intro v
    obtain ⟨r,hr,route⟩ := M.root_exists v
    exact ⟨r,hr,route,state.labels r (Finset.mem_filter.2 ⟨hr,r.isLt⟩) v route⟩


private theorem writeAntichain_exec {n base : ℕ} {P : PartialOrder (Fin n)} {M : ComparisonMatching P}
    {q : List (Fin n)} {parent : Fin n → Option (Fin n)} {mem : Memory}
    (layout : Search.Layout base n mem) (table : PartnerMemory base M mem)
    (encoding : SearchEncoding base q parent none mem) :
    ∃ out t, Executes Reg.jump writeAntichain mem out t ∧ t ≤ 13*n+3 ∧
      Search.Layout base n out ∧ PartnerMemory base M out ∧
      ∀ i : Fin n, out (base+5*n+i.val) = if i ∈ selectedAntichain q parent then 1 else 0 := by
  have floor := layout.floor
  have floorNumber : 38 ≤ base := layout.floor
  obtain ⟨out,t,hRun,ht,writes,frame⟩ := AntichainOutput.correct mem layout.one layout.jump
    (by rw [layout.leftSeen]; omega) (by rw [layout.rightParent]; omega)
    (by rw [layout.output]; omega)
    (by rw [layout.leftSeen,layout.size,layout.output]; omega)
    (by rw [layout.rightParent,layout.size,layout.output]; omega)
  simp only [layout.size,layout.output,layout.leftSeen,layout.rightParent] at ht writes frame
  have low (i : ℕ) (hi : i < registerCount) (hp : i ≠ Reg.pointer) (hv : i ≠ Reg.value)
      (he : i ≠ Reg.oldEdge) (hm : i ≠ MatchReg.vertex) (hr : i ≠ Reg.remaining) : out i = mem i := by
    exact frame i ⟨Or.inl (by change i < 38 at hi; omega),hp,hv,he,hm,hr⟩
  have high (i : ℕ) (hi : registerCount ≤ i) (hb : i < base+5*n) : out i = mem i := by
    change 38 ≤ i at hi
    exact frame i ⟨Or.inl hb, by change i ≠ 11; omega, by change i ≠ 12; omega,
      by change i ≠ 23; omega, by change i ≠ 31; omega, by change i ≠ 9; omega⟩
  have after := layout.congr (fun i hi => by
    simp only [Search.layoutRegisters, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact low _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have tab := table.congr (fun i => high _ (by omega) (by have := i.isLt; omega))
    (fun i => high _ (by omega) (by have := i.isLt; omega))
  refine ⟨out,t,hRun,ht,after,tab,?_⟩
  intro i
  rw [writes i.val i.isLt, encoding.leftSeen i, encoding.rightParent i]
  cases hx : parent i <;> simp [hx, encodeVertex, selectedAntichain, List.mem_toFinset]

private theorem publishMatching_exec {n base : ℕ} {mem : Memory} (layout : Search.Layout base n mem)
    (B : Finset (Fin n)) (ch : Fin n → ℕ)
    (flags : ∀ i : Fin n, mem (base+5*n+i.val) = if i ∈ B then 1 else 0)
    (labels : ∀ i : Fin n, mem (base+6*n+i.val) = ch i) :
    ∃ out t, Executes Reg.jump Output.publish mem out t ∧ t ≤ 14*n+3*registerCount+8 ∧
      OutputIs out (indicator B ++ tabulate ch) := by
  have floor := layout.floor
  obtain ⟨out,t,hRun,copy,ht⟩ := Output.publish_correct mem layout.jump layout.one
    (by rw [layout.output]; omega) (by rw [layout.output,layout.size]; omega)
  simp only [layout.output,layout.size] at copy ht
  refine ⟨out,t,hRun,ht,?_⟩
  intro i hi
  have leftLen : (indicator B).length = n := by simp [indicator]
  have rightLen : (tabulate ch).length = n := by simp [tabulate]
  have both : i < 2*n := by
    rw [List.length_append,leftLen,rightLen] at hi
    omega
  rw [copy i both, List.getD_eq_getElem _ _ hi]
  by_cases less : i < n
  · have inLeft : i < (indicator B).length := leftLen.symm ▸ less
    rw [List.getElem_append_left inLeft, flags ⟨i,less⟩]
    simp [indicator]
  · have inRight : (indicator B).length ≤ i := leftLen.symm ▸ (by omega : n ≤ i)
    let j : Fin n := ⟨i-n,by omega⟩
    have addr : base+5*n+i = base+6*n+j.val := by dsimp [j]; omega
    rw [addr, labels j, List.getElem_append_right inRight]
    simp [tabulate,leftLen,j]

private theorem lemma3_verified :
    ∃ (prog : List MinrankTW.Instr) (c d : ℕ),
      ∀ (n : ℕ) (P : PartialOrder (Fin n)) (a : OrderInput n), ValidInput P a →
        RunsWithin prog (encodeOrder a) (polyBound c d n)
          (fun mem => ∃ (B : Finset (Fin n)) (ch : Fin n → ℕ),
            OutputIs mem (indicator B ++ tabulate ch) ∧
            IsMaximumAntichain P B ∧
            (∀ i, ch i < B.card) ∧
            ∀ i j, ch i = ch j → i ≠ j → P.lt i j ∨ P.lt j i) := by
  obtain ⟨c,d,account⟩ := polynomial_order_runsWithin_of_steps MatchingMachine.program 1000 3
  refine ⟨MatchingMachine.program,c,d,?_⟩
  intro n P a valid
  obtain ⟨ready,s,hPrep,hReady,hs⟩ := preparePoset_correct P a valid
  let base := ready MatchReg.leftPartner
  obtain ⟨matched,t,M,q,parent,hMatch,ht,hLayout,_,table,encoding,maximal,rootBound⟩ :=
    findMatching_exec hReady
  obtain ⟨flags,u,hFlags,hu,fLayout,fTable,fReads⟩ := writeAntichain_exec hLayout table encoding
  obtain ⟨labelled,v,hLabels,hv,lLayout,keptFlags,rootLabels⟩ := writeLabels_exec fLayout fTable
  let B := selectedAntichain q parent
  let ch : Fin n → ℕ := fun i => labelled (labelAddress base n i)
  have ⟨below,chains⟩ := M.chain_of_root_ranks ch rootLabels
  have finalFlags (i : Fin n) : labelled (base+5*n+i.val) = if i ∈ B then 1 else 0 :=
    (keptFlags _ i.isLt).trans (fReads i)
  obtain ⟨out,w,hOutput,hw,outputs⟩ := publishMatching_exec lLayout B ch finalFlags (fun _ => rfl)
  have hRun : Executes Reg.jump MatchingMachine.code (inputMem (encodeOrder a)) out
      (s+(t+(u+(v+w)))) := .seq hPrep (.seq hMatch (.seq hFlags (.seq hLabels hOutput)))
  have steps : s+(t+(u+(v+w))) ≤ 1000*(n+1)^3 := by
    unfold roundLimit at ht
    change w ≤ 14*n+122 at hw
    nlinarith only [hs,ht,hu,hv,hw,Nat.zero_le n,Nat.zero_le (n*n),Nat.zero_le (n*n*n)]
  obtain ⟨hRunRaw,hHalted⟩ := hRun.halts
  change MinrankTW.run MatchingMachine.program ⟨0,inputMem (encodeOrder a)⟩ (s+(t+(u+(v+w)))) = _ at hRunRaw
  refine account n a _ _ steps (hRunRaw.symm ▸ hHalted) ?_
  rw [hRunRaw]
  exact ⟨B,ch,outputs,maximal,fun i => (below i).trans_le rootBound,chains⟩

end CountingLinExt33

open CountingLinExt33 CountingLinExt33.Main MinrankTW

theorem solution :
    ∃ (prog : List Instr) (c d : ℕ),
      ∀ (n : ℕ) (P : PartialOrder (Fin n)) (a : OrderInput n), ValidInput P a →
        RunsWithin prog (encodeOrder a) (polyBound c d n)
          (fun mem => ∃ (B : Finset (Fin n)) (ch : Fin n → ℕ),
            OutputIs mem (indicator B ++ tabulate ch) ∧
            IsMaximumAntichain P B ∧
            (∀ i, ch i < B.card) ∧
            ∀ i j, ch i = ch j → i ≠ j → P.lt i j ∨ P.lt j i) :=
  CountingLinExt33.lemma3_verified
