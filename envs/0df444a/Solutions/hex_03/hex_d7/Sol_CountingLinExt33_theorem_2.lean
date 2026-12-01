-- Prove2me | solution 1 for CountingLinExt33.theorem_2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Helton
-- created : 2026-12-01T05:57:55.865449+00:00
-- url     : https://prove2.me/submissions/68b11eaa-29bb-40d1-b41e-4abc758a7a67
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Theorems.hex_f6.hex_10.Thm_CountingLinExt33_eq_2
import Theorems.hex_9f.hex_63.Thm_CountingLinExt33_order_ideal_dp
import Theorems.hex_15.hex_18.Thm_CountingLinExt33_lemma_3
import Theorems.hex_d4.hex_25.Thm_CountingLinExt33_deadline_dp_time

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

end CountingLinExt33.IdealMachine

open MinrankTW CountingLinExt33.RAM

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

namespace CountingLinExt33.VirtualRAM

abbrev baseReg : ℕ := 7
abbrev indexReg : ℕ := 11
abbrev firstReg : ℕ := 12
abbrev secondReg : ℕ := 13
abbrev resultReg : ℕ := 14

/-- Two disjoint copies of RAM memory fit at consecutive choices of `base`. -/
def address (base cell : ℕ) : ℕ := base + 2 * cell

def memory (base : ℕ) (mem : Memory) : Memory := fun cell => mem (address base cell)

theorem address_injective (base : ℕ) : Function.Injective (address base) := by
  intro i j h
  unfold address at h
  omega

theorem address_disjoint (base i j : ℕ) : address base i ≠ address (base + 1) j := by
  unfold address
  omega

theorem update_small (base reg value : ℕ) (mem : Memory) (hreg : reg < base) :
    memory base (Function.update mem reg value) = memory base mem := by
  funext cell
  apply Function.update_of_ne
  unfold address
  omega

theorem update_address (base cell value : ℕ) (mem : Memory) :
    memory base (Function.update mem (address base cell) value) =
      Function.update (memory base mem) cell value := by
  funext next
  by_cases h : next = cell
  · subst next
    simp [memory]
  · simp [memory, Function.update_of_ne h, Function.update_of_ne ((address_injective base).ne h)]

theorem update_other (base cell value : ℕ) (mem : Memory) :
    memory (base + 1) (Function.update mem (address base cell) value) = memory (base + 1) mem := by
  funext next
  apply Function.update_of_ne
  exact (address_disjoint base cell next).symm

theorem update_other' (base cell value : ℕ) (mem : Memory) :
    memory base (Function.update mem (address (base + 1) cell) value) = memory base mem := by
  funext next
  apply Function.update_of_ne
  exact address_disjoint base next cell

/-- Address additions charge at most the sum of the operands' binary lengths. -/
theorem logLen_add (a b : ℕ) : logLen (a + b) ≤ logLen a + logLen b := by
  let n := max (Nat.size a) (Nat.size b)
  have ha : a < 2 ^ n := (Nat.lt_size_self a).trans_le
    (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
  have hb : b < 2 ^ n := (Nat.lt_size_self b).trans_le
    (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  have hab : a + b < 2 ^ (n + 1) := by
    rw [pow_succ]
    omega
  have hsize := Nat.size_le.mpr hab
  unfold logLen
  dsimp [n] at hsize
  omega

theorem logLen_address (base cell : ℕ) :
    logLen (address base cell) ≤ logLen base + 2 * logLen cell := by
  rw [address, two_mul]
  have h := logLen_add base (cell + cell)
  have hi := logLen_add cell cell
  omega

private def addressOps (cell : ℕ) : List Operation := [
  .const indexReg cell,
  .add indexReg indexReg indexReg,
  .add indexReg baseReg indexReg]

def readOps (dst cell : ℕ) : List Operation := addressOps cell ++ [.load dst indexReg]

def writeOps (cell src : ℕ) : List Operation := addressOps cell ++ [.store indexReg src]

def readIndirectOps (dst ptr : ℕ) : List Operation := [
  .add indexReg ptr ptr,
  .add indexReg baseReg indexReg,
  .load dst indexReg]

def writeIndirectOps (ptr src : ℕ) : List Operation := [
  .add indexReg ptr ptr,
  .add indexReg baseReg indexReg,
  .store indexReg src]

private theorem addressOps_effect (mem : Memory) (cell : ℕ) :
    (addressOps cell).foldl Operation.apply mem =
      Function.update mem indexReg (address (mem baseReg) cell) := by
  simp [addressOps, Operation.apply, address, two_mul]

theorem readOps_effect (mem : Memory) (dst cell : ℕ) (hbase : 38 ≤ mem baseReg) :
    (readOps dst cell).foldl Operation.apply mem =
      Function.update (Function.update mem indexReg (address (mem baseReg) cell)) dst
        (memory (mem baseReg) mem cell) := by
  rw [readOps, List.foldl_append, addressOps_effect]
  have haddress : address (mem baseReg) cell ≠ indexReg := by
    unfold address indexReg
    omega
  simp [Operation.apply, memory, Function.update_of_ne haddress]

theorem writeOps_effect (mem : Memory) (cell src : ℕ) (hsrc : src ≠ indexReg) :
    (writeOps cell src).foldl Operation.apply mem =
      Function.update (Function.update mem indexReg (address (mem baseReg) cell))
        (address (mem baseReg) cell) (mem src) := by
  rw [writeOps, List.foldl_append, addressOps_effect]
  simp [Operation.apply, Function.update_of_ne hsrc]

theorem readIndirectOps_effect (mem : Memory) (dst ptr : ℕ) (hbase : 38 ≤ mem baseReg) :
    (readIndirectOps dst ptr).foldl Operation.apply mem =
      Function.update (Function.update mem indexReg (address (mem baseReg) (mem ptr))) dst
        (memory (mem baseReg) mem (mem ptr)) := by
  have haddress : address (mem baseReg) (mem ptr) ≠ indexReg := by
    unfold address indexReg
    omega
  simp only [address, two_mul] at haddress
  simp [readIndirectOps, Operation.apply, memory, address, two_mul, Function.update_of_ne haddress]

theorem writeIndirectOps_effect (mem : Memory) (ptr src : ℕ) (hsrc : src ≠ indexReg) :
    (writeIndirectOps ptr src).foldl Operation.apply mem =
      Function.update (Function.update mem indexReg (address (mem baseReg) (mem ptr)))
        (address (mem baseReg) (mem ptr)) (mem src) := by
  simp [writeIndirectOps, Operation.apply, address, two_mul, Function.update_of_ne hsrc]

def operations (instr : Instr) : List Operation :=
  match instr with
  | .const i v => [.const resultReg v] ++ writeOps i resultReg
  | .add i j k => readOps firstReg j ++ readOps secondReg k ++
      [.add resultReg firstReg secondReg] ++ writeOps i resultReg
  | .sub i j k => readOps firstReg j ++ readOps secondReg k ++
      [.sub resultReg firstReg secondReg] ++ writeOps i resultReg
  | .half i j => readOps firstReg j ++ [.half resultReg firstReg] ++ writeOps i resultReg
  | .load i j => readOps firstReg j ++ readIndirectOps resultReg firstReg ++ writeOps i resultReg
  | .store i j => readOps firstReg i ++ readOps secondReg j ++ writeIndirectOps firstReg secondReg
  | .jz i _ => readOps resultReg i
  | .halt => []

def writeVirtual (instr : Instr) (mem : Memory) : Memory :=
  match instr with
  | .const i v => Function.update mem i v
  | .add i j k => Function.update mem i (mem j + mem k)
  | .sub i j k => Function.update mem i (mem j - mem k)
  | .half i j => Function.update mem i (mem j / 2)
  | .load i j => Function.update mem i (mem (mem j))
  | .store i j => Function.update mem (mem i) (mem j)
  | .jz _ _ | .halt => mem

theorem length_operations (instr : Instr) : (operations instr).length ≤ 13 := by
  cases instr <;> norm_num [operations, readOps, writeOps, addressOps, readIndirectOps, writeIndirectOps]

private theorem address_avoids_scratch (base r cell : ℕ) (hbase : 38 ≤ base) (hr : r < 38) :
    r ≠ base + (cell + cell) := by omega

set_option linter.unusedSimpArgs false in
theorem operations_virtual_effect (instr : Instr) (mem : Memory) (hbase : 38 ≤ mem baseReg) :
    let out := (operations instr).foldl Operation.apply mem
    memory (mem baseReg) out = writeVirtual instr (memory (mem baseReg) mem) := by
  intro out
  have hindex : ∀ i, mem baseReg + (i + i) ≠ indexReg := fun i =>
    (address_avoids_scratch _ _ i hbase (by decide)).symm
  have hfirst : ∀ i, mem baseReg + (i + i) ≠ firstReg := fun i =>
    (address_avoids_scratch _ _ i hbase (by decide)).symm
  have hsecond : ∀ i, mem baseReg + (i + i) ≠ secondReg := fun i =>
    (address_avoids_scratch _ _ i hbase (by decide)).symm
  have hresult : ∀ i, mem baseReg + (i + i) ≠ resultReg := fun i =>
    (address_avoids_scratch _ _ i hbase (by decide)).symm
  have hinj (i j : ℕ) : i + i = j + j ↔ i = j := by omega
  change memory (mem baseReg) ((operations instr).foldl Operation.apply mem) = _
  funext cell
  cases instr <;> simp [operations, writeVirtual, readOps, writeOps, addressOps, readIndirectOps,
    writeIndirectOps, List.foldl_append, Operation.apply, memory, address, two_mul,
    Function.update_apply, hindex, hfirst, hsecond, hresult, hinj]

set_option linter.unusedSimpArgs false in
theorem operations_frame (instr : Instr) (mem : Memory) (hbase : 38 ≤ mem baseReg)
    (r : ℕ) (hi : r ≠ indexReg) (hf : r ≠ firstReg) (hs : r ≠ secondReg) (hr : r ≠ resultReg)
    (hvirt : ∀ cell, r ≠ address (mem baseReg) cell) :
    (operations instr).foldl Operation.apply mem r = mem r := by
  have hindex : ∀ i, mem baseReg + (i + i) ≠ indexReg := fun i =>
    (address_avoids_scratch _ _ i hbase (by decide)).symm
  have hfirst : ∀ i, mem baseReg + (i + i) ≠ firstReg := fun i =>
    (address_avoids_scratch _ _ i hbase (by decide)).symm
  have hsecond : ∀ i, mem baseReg + (i + i) ≠ secondReg := fun i =>
    (address_avoids_scratch _ _ i hbase (by decide)).symm
  have hresult : ∀ i, mem baseReg + (i + i) ≠ resultReg := fun i =>
    (address_avoids_scratch _ _ i hbase (by decide)).symm
  have hvirt' : ∀ i, r ≠ mem baseReg + (i + i) := by simpa [address, two_mul] using hvirt
  cases instr <;> simp [operations, readOps, writeOps, addressOps, readIndirectOps, writeIndirectOps,
    List.foldl_append, Operation.apply, Function.update_apply, hi, hf, hs, hr, hvirt',
    hindex, hfirst, hsecond, hresult]

abbrev jumpReg : ℕ := 3
abbrev blockSize : ℕ := 16

def entry (p : List Instr) (start pos : ℕ) : ℕ := start + blockSize * min pos p.length

def control (p : List Instr) (start exit pos : ℕ) : Instr → List Instr
  | .jz _ dest => [.jz resultReg (entry p start dest), .jz jumpReg (entry p start (pos + 1))]
  | .halt => [.jz jumpReg exit]
  | _ => [.jz jumpReg (entry p start (pos + 1))]

def block (p : List Instr) (start exit pos : ℕ) (instr : Instr) : List Instr :=
  let body := (operations instr).map Operation.instruction ++ control p start exit pos instr
  body ++ List.replicate (blockSize - body.length) .halt

@[simp] theorem block_length (p : List Instr) (start exit pos : ℕ) (instr : Instr) :
    (block p start exit pos instr).length = blockSize := by
  cases instr <;> norm_num [block, operations, control, readOps, writeOps, addressOps,
    readIndirectOps, writeIndirectOps]

/-- Compile successive virtual instructions and an exit for falling past the last instruction. -/
def compileFrom (p : List Instr) (start exit : ℕ) (pos : ℕ) : List Instr → List Instr
  | [] => [.jz jumpReg exit]
  | i :: tail => block p start exit pos i ++ compileFrom p start exit (pos + 1) tail

theorem block_occupies {p program remaining : List Instr} {start exit pos offset : ℕ}
    {instr : Instr}
    (h : Occupies program (start + blockSize * pos) (compileFrom p start exit pos remaining))
    (hlookup : remaining[offset]? = some instr) :
    Occupies program (start + blockSize * (pos + offset)) (block p start exit (pos + offset) instr) := by
  induction remaining generalizing pos offset with
  | nil => simp at hlookup
  | cons head tail ih =>
    change Occupies program (start + blockSize * pos)
      (block p start exit pos head ++ compileFrom p start exit (pos + 1) tail) at h
    cases offset with
    | zero =>
      have eq : head = instr := by simpa using hlookup
      subst head
      simpa using h.left
    | succ offset =>
      have htail : Occupies program (start + blockSize * (pos + 1))
          (compileFrom p start exit (pos + 1) tail) := by
        have hright := h.right
        simp only [block_length] at hright
        convert hright using 1 <;> simp [Nat.mul_add, Nat.add_assoc]
      have hrest := ih htail (by simpa using hlookup : tail[offset]? = some instr)
      have heq : pos + 1 + offset = pos + (offset + 1) := by omega
      simpa only [Nat.succ_eq_add_one, heq] using hrest

theorem past_occupies {p program remaining : List Instr} {start exit pos : ℕ}
    (h : Occupies program (start + blockSize * pos) (compileFrom p start exit pos remaining)) :
    Occupies program (start + blockSize * (pos + remaining.length)) [.jz jumpReg exit] := by
  induction remaining generalizing pos with
  | nil => simpa [compileFrom] using h
  | cons head tail ih =>
    change Occupies program (start + blockSize * pos)
      (block p start exit pos head ++ compileFrom p start exit (pos + 1) tail) at h
    have htail : Occupies program (start + blockSize * (pos + 1))
        (compileFrom p start exit (pos + 1) tail) := by
      have hright := h.right
      simp only [block_length] at hright
      convert hright using 1 <;> simp [Nat.mul_add, Nat.add_assoc]
    have heq : pos + 1 + tail.length = pos + (tail.length + 1) := by omega
    simpa only [List.length_cons, Nat.succ_eq_add_one, heq] using ih htail

@[simp] theorem linear_compile (ops : List Operation) (jump pc : ℕ) :
    (Code.linear ops).compile jump pc = ops.map Operation.instruction := by
  induction ops generalizing pc with
  | nil => rfl
  | cons i tail ih =>
    change (Code.seq (.op i) (Code.linear tail)).compile jump pc = _
    simp [Code.compile, ih, Code.size]

private theorem block_run {program : List Instr} {pc : ℕ} {ops : List Operation}
    (h : Occupies program pc (ops.map Operation.instruction)) (mem : Memory) :
    run program ⟨pc, mem⟩ ops.length = ⟨pc + ops.length, ops.foldl Operation.apply mem⟩ := by
  have hp : Occupies program pc ((Code.linear ops).compile jumpReg pc) := by simpa using h
  have hlen : (Code.linear ops).size = ops.length := by
    rw [← Code.compile_length (Code.linear ops) jumpReg pc, linear_compile, List.length_map]
  simpa only [hlen] using (Executes.linear jumpReg ops mem).compiled program pc hp

def linearCost : List Operation → Memory → ℕ
  | [], _ => 0
  | op :: tail, mem => stepCost [op.instruction] ⟨0, mem⟩ + linearCost tail (op.apply mem)

theorem block_cost {program : List Instr} {pc : ℕ} {ops : List Operation}
    (h : Occupies program pc (ops.map Operation.instruction)) (mem : Memory) :
    runCost program ⟨pc, mem⟩ ops.length = linearCost ops mem := by
  induction ops generalizing pc mem with
  | nil => rfl
  | cons op tail ih =>
    change Occupies program pc ([op.instruction] ++ tail.map Operation.instruction) at h
    have hinstr : program[pc]? = some op.instruction := h.left.single
    have hstep : step program ⟨pc, mem⟩ = ⟨pc + 1, op.apply mem⟩ := by
      cases op <;> simp [step, hinstr, Operation.instruction, Operation.apply]
    have hcost : stepCost program ⟨pc, mem⟩ = stepCost [op.instruction] ⟨0, mem⟩ := by
      cases op <;> simp [stepCost, hinstr, Operation.instruction]
    have hrest : Occupies program (pc + 1) (tail.map Operation.instruction) := h.right
    simp only [List.length_cons, runCost, linearCost, hstep, hcost, ih hrest]

private theorem logLen_le_logLen {a b : ℕ} (h : a ≤ b) : logLen a ≤ logLen b :=
  Nat.add_le_add_right (Nat.size_le_size h) _

set_option linter.unusedSimpArgs false in
theorem operations_cost (instr : Instr) (mem : Memory) (hbase : 38 ≤ mem baseReg) :
    linearCost (operations instr) mem ≤
      90 * (logLen (mem baseReg) + stepCost [instr] ⟨0, memory (mem baseReg) mem⟩) := by
  have hindex : ∀ i, mem baseReg + (i + i) ≠ indexReg := fun i =>
    (address_avoids_scratch _ _ i hbase (by decide)).symm
  have hfirst : ∀ i, mem baseReg + (i + i) ≠ firstReg := fun i =>
    (address_avoids_scratch _ _ i hbase (by decide)).symm
  have hsecond : ∀ i, mem baseReg + (i + i) ≠ secondReg := fun i =>
    (address_avoids_scratch _ _ i hbase (by decide)).symm
  have hresult : ∀ i, mem baseReg + (i + i) ≠ resultReg := fun i =>
    (address_avoids_scratch _ _ i hbase (by decide)).symm
  have haddress (i : ℕ) : logLen (mem baseReg + (i + i)) ≤ logLen (mem baseReg) + 2 * logLen i := by
    simpa [address, two_mul] using logLen_address (mem baseReg) i
  have hdouble (i : ℕ) : logLen (i + i) ≤ 2 * logLen i := by
    simpa [two_mul] using logLen_add i i
  have cbase : logLen baseReg = 4 := by decide
  have cindex : logLen indexReg = 5 := by decide
  have cfirst : logLen firstReg = 5 := by decide
  have csecond : logLen secondReg = 5 := by decide
  have cresult : logLen resultReg = 5 := by decide
  cases instr <;> simp [operations, readOps, writeOps, addressOps, readIndirectOps, writeIndirectOps,
    linearCost, Operation.apply, Operation.instruction, stepCost, memory, address, two_mul,
    Function.update_apply, hindex, hfirst, hsecond, hresult, cbase, cindex, cfirst, csecond, cresult]
  case const i v =>
    have ha := haddress i
    have hd := hdouble i
    have hn : 1 ≤ logLen (mem baseReg) := by simp [logLen]
    omega
  case add i j k =>
    have hai := haddress i
    have haj := haddress j
    have hak := haddress k
    have hdi := hdouble i
    have hdj := hdouble j
    have hdk := hdouble k
    have hn : 1 ≤ logLen (mem baseReg) := by simp [logLen]
    omega
  case sub i j k =>
    have hai := haddress i
    have haj := haddress j
    have hak := haddress k
    have hdi := hdouble i
    have hdj := hdouble j
    have hdk := hdouble k
    have hn : 1 ≤ logLen (mem baseReg) := by simp [logLen]
    omega
  case half i j =>
    have hai := haddress i
    have haj := haddress j
    have hdi := hdouble i
    have hdj := hdouble j
    have hn : 1 ≤ logLen (mem baseReg) := by simp [logLen]
    omega
  case load i j =>
    have hai := haddress i
    have haj := haddress j
    have hax := haddress (mem (mem baseReg + (j + j)))
    have hdi := hdouble i
    have hdj := hdouble j
    have hdx := hdouble (mem (mem baseReg + (j + j)))
    have hn : 1 ≤ logLen (mem baseReg) := by simp [logLen]
    omega
  case store i j =>
    have hai := haddress i
    have haj := haddress j
    have hax := haddress (mem (mem baseReg + (i + i)))
    have hdi := hdouble i
    have hdj := hdouble j
    have hdx := hdouble (mem (mem baseReg + (i + i)))
    have hn : 1 ≤ logLen (mem baseReg) := by simp [logLen]
    omega
  case jz i l =>
    have ha := haddress i
    have hd := hdouble i
    have hn : 1 ≤ logLen (mem baseReg) := by simp [logLen]
    omega

private theorem run_jump {program : List Instr} {pc reg dest : ℕ} {mem : Memory}
    (h : Occupies program pc [.jz reg dest]) :
    run program ⟨pc, mem⟩ 1 = ⟨if mem reg = 0 then dest else pc + 1, mem⟩ := by
  by_cases hzero : mem reg = 0 <;> simp [run, step, h.single, hzero]

private theorem jump_cost {program : List Instr} {pc reg dest : ℕ} {mem : Memory}
    (h : Occupies program pc [.jz reg dest]) :
    runCost program ⟨pc, mem⟩ 1 = 1 + logLen reg + logLen dest + logLen (mem reg) := by
  simp [runCost, stepCost, h.single]

def codeCost (p : List Instr) (start exit : ℕ) : ℕ :=
  logLen (max (start + blockSize * p.length) exit)

def simScale (p : List Instr) (start exit base : ℕ) : ℕ :=
  100 * (logLen base + codeCost p start exit + 2)

theorem entry_cost (p : List Instr) (start exit target : ℕ) :
    logLen (entry p start target) ≤ codeCost p start exit := by
  apply logLen_le_logLen
  unfold entry
  apply le_trans _ (le_max_left (start + blockSize * p.length) exit)
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (min_le_right _ _)) _

theorem one_le_stepCost (p : List Instr) (cfg : Config) : 1 ≤ stepCost p cfg := by
  unfold stepCost
  split <;> omega

theorem step_memory {p : List Instr} {cfg : Config} {instr : Instr}
    (h : p[cfg.pc]? = some instr) : (step p cfg).mem = writeVirtual instr cfg.mem := by
  cases instr <;> simp [step, h, writeVirtual]
  all_goals split <;> rfl

/-- Simulate one step of the original code while preserving the base and jump registers. -/
theorem simulate_step {p program : List Instr} {start exit pc : ℕ}
    (hcode : Occupies program start (compileFrom p start exit 0 p))
    (mem : Memory) (hbase : 38 ≤ mem baseReg) (hjump : mem jumpReg = 0)
    (instr : Instr) (hlookup : p[pc]? = some instr) (hnothalt : instr ≠ .halt) :
    let cfg : Config := ⟨pc, memory (mem baseReg) mem⟩
    let out := (operations instr).foldl Operation.apply mem
    ∃ t ≤ 15,
      run program ⟨entry p start pc, mem⟩ t = ⟨entry p start (step p cfg).pc, out⟩ ∧
      runCost program ⟨entry p start pc, mem⟩ t ≤
        simScale p start exit (mem baseReg) * stepCost p cfg ∧
      memory (mem baseReg) out = (step p cfg).mem ∧
      out baseReg = mem baseReg ∧ out jumpReg = 0 := by
  intro cfg out
  have hpc : pc < p.length := (List.getElem?_eq_some_iff.mp hlookup).1
  have hplace : Occupies program (entry p start pc) (block p start exit pc instr) := by
    have hcode' : Occupies program (start + blockSize * 0) (compileFrom p start exit 0 p) := by
      simpa using hcode
    simpa [entry, min_eq_left hpc.le] using block_occupies hcode' hlookup
  have hbody : Occupies program (entry p start pc)
      ((operations instr).map Operation.instruction ++ control p start exit pc instr) := hplace.left
  let middle := entry p start pc + (operations instr).length
  have hr : run program ⟨entry p start pc, mem⟩ (operations instr).length = ⟨middle, out⟩ :=
    block_run hbody.left mem
  have hcontrol : Occupies program middle (control p start exit pc instr) := by
    simpa only [List.length_map] using hbody.right
  have hframe (r : ℕ) (hr : r ≤ 7) : out r = mem r := by
    apply operations_frame instr mem hbase r
    · unfold indexReg; omega
    · unfold firstReg; omega
    · unfold secondReg; omega
    · unfold resultReg; omega
    · intro cell
      unfold address
      omega
  have hjump' : out jumpReg = 0 := (hframe jumpReg (by decide)).trans hjump
  have hbase' : out baseReg = mem baseReg := hframe baseReg (by decide)
  have hmem : memory (mem baseReg) out = (step p cfg).mem := by
    rw [step_memory (show p[cfg.pc]? = some instr from hlookup)]
    exact operations_virtual_effect instr mem hbase
  have hlim := length_operations instr
  let v := stepCost p cfg
  let j := codeCost p start exit
  have hlookupCost : stepCost [instr] ⟨0, cfg.mem⟩ = v := by
    cases instr <;> simp [v, stepCost, cfg, hlookup]
  have hopCost : runCost program ⟨entry p start pc, mem⟩ (operations instr).length ≤
      90 * (logLen (mem baseReg) + v) := by
    rw [block_cost hbody.left]
    simpa only [← hlookupCost] using operations_cost instr mem hbase
  have finish (u : ℕ) (hu : u ≤ 2)
      (h : run program ⟨middle, out⟩ u = ⟨entry p start (step p cfg).pc, out⟩)
      (hc : runCost program ⟨middle, out⟩ u ≤ 11 + 2 * j + v) :
      ∃ t ≤ 15,
        run program ⟨entry p start pc, mem⟩ t = ⟨entry p start (step p cfg).pc, out⟩ ∧
        runCost program ⟨entry p start pc, mem⟩ t ≤
          simScale p start exit (mem baseReg) * stepCost p cfg ∧
        memory (mem baseReg) out = (step p cfg).mem ∧
        out baseReg = mem baseReg ∧ out jumpReg = 0 := by
    refine ⟨(operations instr).length + u, by omega, ?_, ?_, hmem, hbase', hjump'⟩
    · rw [run_add_steps, hr, h]
    · rw [runCost_add_steps, hr]
      have hprod := Nat.mul_le_mul_left (logLen (mem baseReg) + j + 1) (one_le_stepCost p cfg)
      change _ ≤ 100 * (logLen (mem baseReg) + j + 2) * v
      rw [Nat.mul_assoc]
      have hlt : logLen (mem baseReg) + j + 1 + v ≤ (logLen (mem baseReg) + j + 2) * v := by
        rw [show logLen (mem baseReg) + j + 2 = (logLen (mem baseReg) + j + 1) + 1 by omega,
          Nat.add_mul, Nat.one_mul]
        change (logLen (mem baseReg) + j + 1) * 1 ≤ (logLen (mem baseReg) + j + 1) * v at hprod
        rw [Nat.mul_one] at hprod
        omega
      exact (by omega : _ ≤ 100 * (logLen (mem baseReg) + j + 1 + v)).trans
        (Nat.mul_le_mul_left 100 hlt)
  let next := entry p start (pc + 1)
  have nextCost : logLen next ≤ j := entry_cost p start exit (pc + 1)
  have zeroCost (wherePC : ℕ) (h : Occupies program wherePC [.jz jumpReg next]) :
      runCost program ⟨wherePC, out⟩ 1 ≤ 5 + j := by
    rw [jump_cost h, hjump']
    have cj : logLen jumpReg = 3 := by decide
    have cz : logLen 0 = 1 := by decide
    omega
  have regular (hjumpInst : control p start exit pc instr = [.jz jumpReg next])
      (hnext : (step p cfg).pc = pc + 1) :
      ∃ t ≤ 15,
        run program ⟨entry p start pc, mem⟩ t = ⟨entry p start (step p cfg).pc, out⟩ ∧
        runCost program ⟨entry p start pc, mem⟩ t ≤
          simScale p start exit (mem baseReg) * stepCost p cfg ∧
        memory (mem baseReg) out = (step p cfg).mem ∧ out baseReg = mem baseReg ∧ out jumpReg = 0 := by
    rw [hjumpInst] at hcontrol
    apply finish 1 (by decide)
    · rw [run_jump hcontrol, hjump', if_pos rfl, hnext]
    · have hc := zeroCost middle hcontrol
      omega
  cases instr with
  | jz i dest =>
    change Occupies program middle
      ([.jz resultReg (entry p start dest)] ++ [.jz jumpReg next]) at hcontrol
    have hov : out resultReg = cfg.mem i := by
      have hread := readOps_effect mem resultReg i hbase
      change ((readOps resultReg i).foldl Operation.apply mem) resultReg = _
      rw [hread]
      simp [cfg]
    have hstep : (step p cfg).pc = if cfg.mem i = 0 then dest else pc + 1 := by
      change (step p ⟨pc, cfg.mem⟩).pc = _
      by_cases h : cfg.mem i = 0 <;> simp [step, hlookup, h]
    have hc : runCost program ⟨middle, out⟩ 1 ≤ 6 + j + v := by
      rw [jump_cost hcontrol.left, hov]
      have cr : logLen resultReg = 5 := by decide
      have hd : logLen (entry p start dest) ≤ j := entry_cost p start exit dest
      have hm : logLen (cfg.mem i) ≤ v := by
        simp [v, stepCost, cfg, hlookup] <;> omega
      omega
    by_cases hzero : cfg.mem i = 0
    · apply finish 1 (by decide)
      · rw [run_jump hcontrol.left, hov, if_pos hzero, hstep, if_pos hzero]
      · omega
    · have hsecond : Occupies program (middle + 1) [.jz jumpReg next] := hcontrol.right
      apply finish 2 (by decide)
      · rw [show (2 : ℕ) = 1 + 1 by rfl, run_add_steps, run_jump hcontrol.left, hov, if_neg hzero,
          run_jump hsecond, hjump', if_pos rfl, hstep, if_neg hzero]
      · rw [show (2 : ℕ) = 1 + 1 by rfl, runCost_add_steps, run_jump hcontrol.left, hov, if_neg hzero]
        have hsecondCost := zeroCost (middle + 1) hsecond
        omega
  | halt => exact (hnothalt rfl).elim
  | _ => apply regular rfl; simp [step, cfg, hlookup]

theorem simulate_exit {p program : List Instr} {start exit pc : ℕ}
    (hcode : Occupies program start (compileFrom p start exit 0 p))
    (mem original : Memory) (hjump : mem jumpReg = 0)
    (hhalt : IsHalted p ⟨pc, original⟩) :
    run program ⟨entry p start pc, mem⟩ 1 = ⟨exit, mem⟩ ∧
      runCost program ⟨entry p start pc, mem⟩ 1 ≤ simScale p start exit (mem baseReg) := by
  have hcode' : Occupies program (start + blockSize * 0) (compileFrom p start exit 0 p) := by
    simpa using hcode
  have hplace : Occupies program (entry p start pc) [.jz jumpReg exit] := by
    rcases hhalt with hhalt | hhalt
    · have hpc := (List.getElem?_eq_some_iff.mp hhalt).1
      have hp : Occupies program (entry p start pc) (block p start exit pc .halt) := by
        simpa [entry, min_eq_left hpc.le] using block_occupies hcode' hhalt
      have h' : Occupies program (entry p start pc) ([.jz jumpReg exit] ++
          List.replicate (blockSize - 1) .halt) := hp
      exact h'.left
    · have hpc := List.getElem?_eq_none_iff.mp hhalt
      simpa [entry, min_eq_right hpc] using past_occupies hcode'
  constructor
  · rw [run_jump hplace, hjump, if_pos rfl]
  · rw [jump_cost hplace, hjump, simScale]
    have hj : logLen jumpReg = 3 := by decide
    have hz : logLen 0 = 1 := by decide
    have hx : logLen exit ≤ codeCost p start exit := logLen_le_logLen (le_max_right _ _)
    omega

/-- Simulated arithmetic and addressing leave all designated caller registers untouched. -/
def Preserved (base r : ℕ) : Prop :=
  r ≠ indexReg ∧ r ≠ firstReg ∧ r ≠ secondReg ∧ r ≠ resultReg ∧
    ∀ cell, r ≠ address base cell

theorem operations_preserved (instr : Instr) (mem : Memory) (hbase : 38 ≤ mem baseReg)
    (r : ℕ) (hr : Preserved (mem baseReg) r) :
    (operations instr).foldl Operation.apply mem r = mem r :=
  operations_frame instr mem hbase r hr.1 hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2

theorem simulate_until_halt {p program : List Instr} {start exit : ℕ}
    (hcode : Occupies program start (compileFrom p start exit 0 p))
    (steps pc : ℕ) (mem : Memory) (hbase : 38 ≤ mem baseReg) (hjump : mem jumpReg = 0)
    (hhalt : IsHalted p (run p ⟨pc, memory (mem baseReg) mem⟩ steps)) :
    ∃ t out, t ≤ 15 * steps + 1 ∧ run program ⟨entry p start pc, mem⟩ t = ⟨exit, out⟩ ∧
      runCost program ⟨entry p start pc, mem⟩ t ≤
        simScale p start exit (mem baseReg) * (runCost p ⟨pc, memory (mem baseReg) mem⟩ steps + 1) ∧
      memory (mem baseReg) out = (run p ⟨pc, memory (mem baseReg) mem⟩ steps).mem ∧
      out baseReg = mem baseReg ∧ out jumpReg = 0 ∧
      ∀ r, Preserved (mem baseReg) r → out r = mem r := by
  let cfg : Config := ⟨pc, memory (mem baseReg) mem⟩
  induction steps generalizing mem pc with
  | zero =>
    obtain ⟨hexit, hbudget⟩ := simulate_exit hcode mem cfg.mem hjump hhalt
    refine ⟨1, mem, by decide, hexit, ?_, rfl, rfl, hjump, fun _ _ => rfl⟩
    simpa [runCost] using hbudget
  | succ steps ih =>
    cases hlookup : p[pc]? with
    | none =>
      have hhalted : IsHalted p cfg := Or.inr hlookup
      have hr (k : ℕ) : run p cfg k = cfg := by
        induction k with
        | zero => rfl
        | succ k hk => rw [run]; simpa [step, cfg, hlookup] using hk
      obtain ⟨hexit, hbudget⟩ := simulate_exit hcode mem cfg.mem hjump hhalted
      refine ⟨1, mem, by omega, hexit, ?_, ?_, rfl, hjump, fun _ _ => rfl⟩
      · exact hbudget.trans (by
          simpa only [Nat.mul_one] using
            Nat.mul_le_mul_left (simScale p start exit (mem baseReg))
              (show 1 ≤ runCost p cfg (steps + 1) + 1 by omega))
      · change cfg.mem = (run p cfg (steps + 1)).mem
        rw [hr]
    | some instr =>
      by_cases hIsHalt : instr = .halt
      · subst instr
        have hhalted : IsHalted p cfg := Or.inl hlookup
        have hr (k : ℕ) : run p cfg k = cfg := by
          induction k with
          | zero => rfl
          | succ k hk => rw [run]; simpa [step, cfg, hlookup] using hk
        obtain ⟨hexit, hbudget⟩ := simulate_exit hcode mem cfg.mem hjump hhalted
        refine ⟨1, mem, by omega, hexit, ?_, ?_, rfl, hjump, fun _ _ => rfl⟩
        · exact hbudget.trans (by
            simpa only [Nat.mul_one] using
              Nat.mul_le_mul_left (simScale p start exit (mem baseReg))
                (show 1 ≤ runCost p cfg (steps + 1) + 1 by omega))
        · change cfg.mem = (run p cfg (steps + 1)).mem
          rw [hr]
      · let mid := (operations instr).foldl Operation.apply mem
        obtain ⟨s, hs, hr, hsCost, hmem, hbase', hjump'⟩ :=
          simulate_step hcode mem hbase hjump instr hlookup hIsHalt
        change mid baseReg = mem baseReg at hbase'
        change memory (mem baseReg) mid = (step p cfg).mem at hmem
        change run program ⟨entry p start pc, mem⟩ s = ⟨entry p start (step p cfg).pc, mid⟩ at hr
        have hcfg : (⟨(step p cfg).pc, memory (mid baseReg) mid⟩ : Config) = step p cfg := by
          rw [hbase', hmem]
        have hhalt' : IsHalted p (run p ⟨(step p cfg).pc, memory (mid baseReg) mid⟩ steps) := by
          rw [hcfg]
          exact hhalt
        have hbaseMid : 38 ≤ mid baseReg := by rwa [hbase']
        obtain ⟨u, out, hu, ho, huCost, hsout, hbout, hjout, hframe⟩ :=
          ih (step p cfg).pc mid hbaseMid hjump' hhalt'
        refine ⟨s + u, out, by omega, ?_, ?_, ?_, hbout.trans hbase', hjout, ?_⟩
        · rw [run_add_steps, hr, ho]
        · rw [runCost_add_steps, hr]
          rw [hcfg, hbase'] at huCost
          have hw := Nat.add_le_add hsCost huCost
          rw [← Nat.mul_add] at hw
          change _ ≤ simScale p start exit (mem baseReg) * (runCost p cfg (steps + 1) + 1)
          simpa [runCost, Nat.add_assoc] using hw
        · calc
            memory (mem baseReg) out = memory (mid baseReg) out :=
              congrArg (fun base => memory base out) hbase'.symm
            _ = (run p (step p cfg) steps).mem := hsout.trans (by rw [hcfg])
            _ = _ := rfl
        · intro r hp
          have hmid : Preserved (mid baseReg) r := by rwa [hbase']
          exact (hframe r hmid).trans (operations_preserved instr mem hbase r hp)

end CountingLinExt33.VirtualRAM

namespace CountingLinExt33.VirtualRAM.Input

open CountingLinExt33.Main CountingLinExt33.IdealMachine

abbrev srcReg := Reg.matrix
abbrev sizeReg := Reg.vertices
abbrev lenReg := Reg.inputLength
abbrev oneReg := Reg.one
abbrev remainingReg := Reg.remaining
abbrev offsetReg := Reg.index

private def initializeOps : List Operation := [
  .store srcReg sizeReg,
  .const offsetReg 0,
  .add remainingReg lenReg jumpReg]

private def copyOps : List Operation := [
  .add indexReg srcReg offsetReg,
  .load firstReg indexReg,
  .add indexReg offsetReg offsetReg,
  .add indexReg baseReg indexReg,
  .store indexReg firstReg,
  .add indexReg indexReg oneReg,
  .store indexReg firstReg,
  .add offsetReg offsetReg oneReg,
  .sub remainingReg remainingReg oneReg]

private structure CopyState (src base len n k : ℕ) (input mem : Memory) : Prop where
  size : mem sizeReg = n
  source : mem srcReg = src
  baseValue : mem baseReg = base
  one : mem oneReg = 1
  jump : mem jumpReg = 0
  offset : mem offsetReg = k
  remaining : mem remainingReg = len - k
  old : ∀ i < len, mem (src + i) = input i
  even : ∀ i, memory base mem i = if i < k then input i else 0
  odd : ∀ i, memory (base + 1) mem i = if i < k then input i else 0

private theorem odd_address (base i : ℕ) : address (base + 1) i = address base i + 1 := by
  simp [address, Nat.add_right_comm]

set_option linter.unusedSimpArgs false in
private theorem copyStep {src base len n k : ℕ} {input mem : Memory}
    (hsrc : 38 ≤ src) (hspace : src + len ≤ base) (hk : k < len)
    (h : CopyState src base len n k input mem) :
    ∃ out, Executes jumpReg (.linear copyOps) mem out 9 ∧
      CopyState src base len n (k + 1) input out := by
  let dst := address base k
  have hsrcAddr : src + k ≠ indexReg := by unfold indexReg; omega
  have hd : 38 ≤ dst := by unfold dst address; omega
  have hdPtr : indexReg ≠ dst := by unfold indexReg; omega
  have hdOne : oneReg ≠ dst := by unfold oneReg Reg.one; omega
  have hdRead : firstReg ≠ dst := by unfold firstReg; omega
  have hdOff : offsetReg ≠ dst := by unfold offsetReg Reg.index; omega
  have hdRem : remainingReg ≠ dst := by unfold remainingReg Reg.remaining; omega
  have hdOne' : oneReg ≠ dst + 1 := by unfold oneReg Reg.one; omega
  have hdOff' : offsetReg ≠ dst + 1 := by unfold offsetReg Reg.index; omega
  have hdRem' : remainingReg ≠ dst + 1 := by unfold remainingReg Reg.remaining; omega
  let out := copyOps.foldl Operation.apply mem
  have hstep (r : ℕ) : out r =
      if r = remainingReg then len - (k + 1) else
      if r = offsetReg then k + 1 else
      if r = dst + 1 then input k else
      if r = indexReg then dst + 1 else
      if r = dst then input k else
      if r = firstReg then input k else mem r := by
    have hdst : base + (k + k) = dst := by simp [dst, address, two_mul]
    have hr : len - k - 1 = len - (k + 1) := by omega
    by_cases hp : r = indexReg <;> simp [out, copyOps, Operation.apply, Function.update_apply, hp,
      hsrcAddr, h.source, h.offset, h.baseValue, h.one, h.remaining, h.old k hk,
      hdst, hdPtr, hdOne, hdRead, hdOff, hdRem, hdOne', hdOff', hdRem', hr]
  have low (r : ℕ) (hr : r < 38) (hrm : r ≠ remainingReg) (ho : r ≠ offsetReg)
      (hi : r ≠ indexReg) (hf : r ≠ firstReg) : out r = mem r := by
    simp [hstep, hrm, ho, hi, hf, show r ≠ dst + 1 by omega, show r ≠ dst by omega]
  have oldFrame (i : ℕ) (hi : i < len) : out (src+i) = mem (src+i) := by
    have hlarge : 38 ≤ src + i := by omega
    have hsmall : src + i < dst := by unfold dst address; omega
    simp [hstep, show src+i ≠ remainingReg by unfold remainingReg Reg.remaining; omega,
      show src+i ≠ offsetReg by unfold offsetReg Reg.index; omega,
      show src+i ≠ indexReg by unfold indexReg; omega,
      show src+i ≠ firstReg by unfold firstReg; omega,
      show src+i ≠ dst + 1 by omega, show src+i ≠ dst by omega]
  refine ⟨out, Executes.linear _ _ _, ?_⟩
  refine ⟨(low _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.size,
    (low _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.source,
    (low _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.baseValue,
    (low _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.one,
    (low _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.jump,
    ?_, ?_, fun i hi => (oldFrame i hi).trans (h.old i hi), ?_, ?_⟩
  · have hne : offsetReg ≠ remainingReg := by decide
    simp [hstep, hne]
  · simp [hstep]
  · intro i
    let a := address base i
    change out a = _
    have hlarge : 38 ≤ a := by unfold a address; omega
    have ha : a ≠ dst + 1 := by
      rw [← odd_address]
      exact address_disjoint base i k
    have ha' : a = dst ↔ i = k := ⟨fun eq => address_injective base eq, congrArg (address base)⟩
    by_cases he : i = k
    · subst i
      simp [a, dst, hstep, show address base k ≠ remainingReg by unfold address remainingReg Reg.remaining; omega,
        show address base k ≠ offsetReg by unfold address offsetReg Reg.index; omega,
        show address base k ≠ indexReg by unfold address indexReg; omega]
    · have hsame : i < k + 1 ↔ i < k := by omega
      simp [hstep, ha, ha'.not.mpr he, show a ≠ remainingReg by unfold remainingReg Reg.remaining; omega,
        show a ≠ offsetReg by unfold offsetReg Reg.index; omega,
        show a ≠ indexReg by unfold indexReg; omega, show a ≠ firstReg by unfold firstReg; omega,
        show mem a = _ from h.even i, hsame]
  · intro i
    let a := address (base+1) i
    change out a = _
    have hlarge : 38 ≤ a := by unfold a address; omega
    have ha : a ≠ dst := (address_disjoint base k i).symm
    have ha' : a = dst + 1 ↔ i = k := by
      rw [show dst + 1 = address (base+1) k from (odd_address base k).symm]
      exact ⟨fun eq => address_injective (base+1) eq, congrArg (address (base+1))⟩
    have haReg : a ≠ remainingReg := by unfold remainingReg Reg.remaining; omega
    have haOff : a ≠ offsetReg := by unfold offsetReg Reg.index; omega
    by_cases he : i = k
    · simp [hstep, ha'.mpr he, he, hdRem'.symm, hdOff'.symm]
    · have hsame : i < k+1 ↔ i < k := by omega
      simp [hstep, haReg, haOff, ha, ha'.not.mpr he, show a ≠ indexReg by unfold indexReg; omega,
        show a ≠ firstReg by unfold firstReg; omega, show mem a = _ from h.odd i, hsame]

def duplicateInput : Code := .seq (.linear initializeOps) (.whileNonzero remainingReg (.linear copyOps))

private theorem input_length {n : ℕ} (a : OrderInput n) :
    (encodeOrder a).length = n * n + 2 := by
  simp [encodeOrder, List.length_flatMap, Nat.add_comm]
  omega

theorem duplicateInput_correct {n : ℕ} (a : OrderInput n) {mem : Memory}
    (h : PreparedInput (inputMem (encodeOrder a)) mem) :
    ∃ out t, Executes jumpReg duplicateInput mem out t ∧ t ≤ 11 * (n*n+2) + 4 ∧
      out jumpReg = 0 ∧ out sizeReg = n ∧ out baseReg = 3 * (38 + (n*n+2)) ∧
      memory (out baseReg) out = inputMem (encodeOrder a) ∧
      memory (out baseReg + 1) out = inputMem (encodeOrder a) := by
  let len := n*n+2
  let src := 38+len
  let base := 3*src
  let input := inputMem (encodeOrder a)
  have hn : input 0 = n := rfl
  have hnreg : mem sizeReg = n := h.vertices.trans hn
  have hlen : mem lenReg = len := by
    have hl := h.length
    change mem lenReg = input 0 * input 0 + 2 at hl
    rw [hl, hn]
  have hsrc : mem srcReg = src := by simpa [src, hlen, registerCount] using h.matrix
  have hbase : mem baseReg = base := by simpa [base, hsrc] using h.counts
  have hsrcBig : 38 ≤ src := by unfold src; omega
  have hbBig : src + len ≤ base := by unfold base src; omega
  let init := initializeOps.foldl Operation.apply mem
  have hinit (r : ℕ) : init r =
      if r = remainingReg then len else if r = offsetReg then 0 else
      if r = src then n else mem r := by
    have hsLen : lenReg ≠ src := by unfold lenReg Reg.inputLength; omega
    have hsJump : jumpReg ≠ src := by unfold jumpReg; omega
    simp [init, initializeOps, Operation.apply, Function.update_apply,
      hsrc, hnreg, h.jump, hlen, hsLen, hsJump]
  have low (r : ℕ) (hr : r < 38) (hrem : r ≠ remainingReg) (hoff : r ≠ offsetReg) :
      init r = mem r := by simp [hinit, hrem, hoff, show r ≠ src by omega]
  have hinit' : CopyState src base len n 0 input init := by
    refine ⟨(low _ (by decide) (by decide) (by decide)).trans hnreg,
      (low _ (by decide) (by decide) (by decide)).trans hsrc,
      (low _ (by decide) (by decide) (by decide)).trans hbase,
      (low _ (by decide) (by decide) (by decide)).trans h.one,
      (low _ (by decide) (by decide) (by decide)).trans h.jump,
      ?_, ?_, ?_, ?_, ?_⟩
    · simp [hinit, show offsetReg ≠ remainingReg by decide]
    · simp [hinit]
    · intro i hi
      have hlarge : 38 ≤ src + i := by omega
      have hx : src + i ≠ remainingReg := by unfold remainingReg Reg.remaining; omega
      have hy : src + i ≠ offsetReg := by unfold offsetReg Reg.index; omega
      by_cases hz : i = 0
      · subst i
        simp only [Nat.add_zero] at hx hy
        simp [hinit, hx, hy, hn]
      · have hz' : 0 < i := Nat.pos_of_ne_zero hz
        have hd : src + i ≠ src := by omega
        rw [hinit, if_neg hx, if_neg hy, if_neg hd]
        have hc := h.copied i hz' (show i < mem lenReg by rwa [hlen])
        rwa [hsrc] at hc
    · intro i
      let cell := address base i
      have hlarge : 2 * src ≤ cell := by unfold cell address base; omega
      have hzero : mem cell = 0 := h.trailingZero (by rwa [hsrc])
      change init cell = _
      simp [hinit, hzero, show cell ≠ remainingReg by unfold remainingReg Reg.remaining; omega,
        show cell ≠ offsetReg by unfold offsetReg Reg.index; omega, show cell ≠ src by omega]
    · intro i
      let cell := address (base+1) i
      have hlarge : 2 * src ≤ cell := by unfold cell address base; omega
      have hzero : mem cell = 0 := h.trailingZero (by rwa [hsrc])
      change init cell = _
      simp [hinit, hzero, show cell ≠ remainingReg by unfold remainingReg Reg.remaining; omega,
        show cell ≠ offsetReg by unfold offsetReg Reg.index; omega, show cell ≠ src by omega]
  have advance (k : ℕ) (s : Memory) (hk : k < len) (hs : CopyState src base len n k input s) :
      ∃ out t, Executes jumpReg (.linear copyOps) s out t ∧
        CopyState src base len n (k+1) input out ∧ out jumpReg = 0 ∧ t ≤ 9 := by
    obtain ⟨out, he, hnext⟩ := copyStep hsrcBig hbBig hk hs
    exact ⟨out, 9, he, hnext, hnext.jump, le_rfl⟩
  obtain ⟨out, t, he, hout, ht⟩ := Executes.counted jumpReg remainingReg len 9 (.linear copyOps)
    (fun k s => CopyState src base len n k input s) (fun _ _ hs => hs.remaining) advance
    0 init (Nat.zero_le _) hinit'
  have hzero (i : ℕ) (hi : len ≤ i) : input i = 0 :=
    List.getD_eq_default _ _ (by rw [input_length a]; exact hi)
  refine ⟨out, 3+t, .seq (Executes.linear _ _ _) he, by omega, hout.jump, hout.size,
    hout.baseValue, ?_, ?_⟩
  · rw [hout.baseValue]
    funext i
    change memory base out i = input i
    by_cases hi : i < len
    · simpa [hi] using hout.even i
    · simpa [hi, hzero i (Nat.le_of_not_gt hi)] using hout.even i
  · rw [hout.baseValue]
    funext i
    change memory (base+1) out i = input i
    by_cases hi : i < len
    · simpa [hi] using hout.odd i
    · simpa [hi, hzero i (Nat.le_of_not_gt hi)] using hout.odd i

end CountingLinExt33.VirtualRAM.Input

namespace CountingLinExt33.VirtualRAM.Select

open CountingLinExt33 CountingLinExt33.Main CountingLinExt33.VirtualRAM.Input

abbrev sumReg : ℕ := 25
abbrev thresholdReg : ℕ := 26
abbrev widthCostReg : ℕ := 27
abbrev deficitReg : ℕ := 28
abbrev decisionReg : ℕ := 29
abbrev doubleReg : ℕ := 30

private def seedScan : List Operation := [
  .const oneReg 1,
  .const offsetReg 0,
  .add remainingReg sizeReg jumpReg,
  .const sumReg 0]

private def scanOps : List Operation := readIndirectOps firstReg offsetReg ++ [
  .add sumReg sumReg firstReg,
  .add offsetReg offsetReg oneReg,
  .sub remainingReg remainingReg oneReg]

private structure ScanState (n base k : ℕ) (before mem : Memory) : Prop where
  size : mem sizeReg = n
  baseValue : mem baseReg = base
  one : mem oneReg = 1
  zero : mem jumpReg = 0
  offset : mem offsetReg = k
  guard : mem remainingReg = n - k
  sum : mem sumReg = ∑ i ∈ Finset.range k, memory base before i
  frame : ∀ i, 38 ≤ i → mem i = before i

private def countWidth : Code := .seq (.linear seedScan) (.whileNonzero remainingReg (.linear scanOps))

set_option linter.unusedSimpArgs false in
private theorem scanStep {n base k : ℕ} {before mem : Memory} (hbase : 38 ≤ base) (hk : k < n)
    (h : ScanState n base k before mem) :
    ∃ out, Executes jumpReg (.linear scanOps) mem out 6 ∧ ScanState n base (k+1) before out := by
  let out := scanOps.foldl Operation.apply mem
  have haddr : 38 ≤ address base k := by unfold address; omega
  have hbase' : 38 ≤ mem baseReg := by rwa [h.baseValue]
  have heffect (r : ℕ) : out r =
      if r = remainingReg then n - (k + 1) else if r = offsetReg then k + 1 else
      if r = sumReg then (∑ i ∈ Finset.range k, memory base before i) + memory base before k else
      if r = firstReg then memory base before k else if r = indexReg then address base k else mem r := by
    have hread := readIndirectOps_effect mem firstReg offsetReg hbase'
    have hval : memory base mem k = memory base before k := h.frame _ haddr
    have hrem : n - k - 1 = n - (k+1) := by omega
    simp [out, scanOps, List.foldl_append, hread, hval, Operation.apply, Function.update_apply,
      h.baseValue, h.offset, h.one, h.guard, h.sum, hrem]
  have untouched (r : ℕ) (hrm : r ≠ remainingReg) (ho : r ≠ offsetReg) (hs : r ≠ sumReg)
      (hf : r ≠ firstReg) (hi : r ≠ indexReg) : out r = mem r := by
    simp [heffect, hrm, ho, hs, hf, hi]
  refine ⟨out, Executes.linear _ _ _, ?_⟩
  refine ⟨(untouched _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.size,
    (untouched _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.baseValue,
    (untouched _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.one,
    (untouched _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.zero,
    ?_, ?_, ?_, ?_⟩
  · simp [heffect, show offsetReg ≠ remainingReg by decide]
  · simp [heffect]
  · rw [Finset.sum_range_succ]
    simp [heffect, show sumReg ≠ remainingReg by decide, show sumReg ≠ offsetReg by decide]
  · intro i hi
    refine (untouched _ ?_ ?_ ?_ ?_ ?_).trans (h.frame _ hi)
    · unfold remainingReg CountingLinExt33.IdealMachine.Reg.remaining; omega
    · unfold offsetReg CountingLinExt33.IdealMachine.Reg.index; omega
    · unfold sumReg; omega
    · unfold firstReg; omega
    · unfold indexReg; omega

private theorem countWidth_correct (mem : Memory) (n base : ℕ) (hbase : 38 ≤ base)
    (hn : mem sizeReg = n) (hb : mem baseReg = base) (hz : mem jumpReg = 0) :
    ∃ out t, Executes jumpReg countWidth mem out t ∧ ScanState n base n mem out ∧ t ≤ 8*n+5 := by
  let init := seedScan.foldl Operation.apply mem
  have hinit (r : ℕ) : init r =
      if r = sumReg then 0 else if r = remainingReg then n else
      if r = offsetReg then 0 else if r = oneReg then 1 else mem r := by
    simp [init, seedScan, Operation.apply, Function.update_apply, hn, hz]
  have hstate : ScanState n base 0 mem init := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [hinit, hn, show sizeReg ≠ sumReg by decide, show sizeReg ≠ remainingReg by decide,
        show sizeReg ≠ offsetReg by decide, show sizeReg ≠ oneReg by decide]
    · simp [hinit, hb, show baseReg ≠ sumReg by decide, show baseReg ≠ remainingReg by decide,
        show baseReg ≠ offsetReg by decide, show baseReg ≠ oneReg by decide]
    · simp [hinit, show oneReg ≠ sumReg by decide, show oneReg ≠ remainingReg by decide,
        show oneReg ≠ offsetReg by decide]
    · simp [hinit, hz, show jumpReg ≠ sumReg by decide, show jumpReg ≠ remainingReg by decide,
        show jumpReg ≠ offsetReg by decide, show jumpReg ≠ oneReg by decide]
    · simp [hinit, show offsetReg ≠ sumReg by decide, show offsetReg ≠ remainingReg by decide]
    · simp [hinit, show remainingReg ≠ sumReg by decide]
    · simp [hinit]
    · intro i hi
      simp [hinit, show i ≠ sumReg by unfold sumReg; omega,
        show i ≠ remainingReg by unfold remainingReg CountingLinExt33.IdealMachine.Reg.remaining; omega,
        show i ≠ offsetReg by unfold offsetReg CountingLinExt33.IdealMachine.Reg.index; omega,
        show i ≠ oneReg by unfold oneReg CountingLinExt33.IdealMachine.Reg.one; omega]
  have advance (k : ℕ) (state : Memory) (hk : k < n) (hs : ScanState n base k mem state) :
      ∃ out t, Executes jumpReg (.linear scanOps) state out t ∧ ScanState n base (k+1) mem out ∧
        out jumpReg = 0 ∧ t ≤ 6 := by
    obtain ⟨out, he, hs⟩ := scanStep hbase hk hs
    exact ⟨out, 6, he, hs, hs.zero, le_rfl⟩
  obtain ⟨out, t, he, hs, ht⟩ := Executes.counted jumpReg remainingReg n 6 (.linear scanOps)
    (fun k state => ScanState n base k mem state) (fun _ _ hs => hs.guard) advance 0 init (Nat.zero_le _) hstate
  exact ⟨out, 4+t, .seq (Executes.linear _ _ _) he, hs, by omega⟩

private theorem indicator_value {n : ℕ} {B : Finset (Fin n)} {ch : Fin n → ℕ} {mem : Memory}
    (h : OutputIs mem (indicator B ++ tabulate ch)) (i : Fin n) :
    mem i.val = if i ∈ B then 1 else 0 := by
  have hi : i.val < (indicator B).length := by simp [indicator, i.isLt]
  have ht : i.val < (indicator B ++ tabulate ch).length := by simp [List.length_append]; omega
  rw [h _ ht, List.getD_append _ _ _ _ hi, List.getD_eq_getElem _ _ hi]
  simp [indicator, List.getElem_finRange]

theorem indicator_sum {n : ℕ} {B : Finset (Fin n)} {ch : Fin n → ℕ} {mem : Memory}
    (h : OutputIs mem (indicator B ++ tabulate ch)) :
    (∑ i ∈ Finset.range n, mem i) = B.card := by
  have hfin : (∑ i : Fin n, mem i.val) = (∑ i ∈ Finset.range n, mem i) := by
    rw [Finset.sum_fin_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i hi
    simp [Finset.mem_range.mp hi]
  rw [← hfin]
  calc
    _ = ∑ i : Fin n, if i ∈ B then 1 else 0 := Finset.sum_congr rfl (fun i _ => indicator_value h i)
    _ = _ := by rw [Finset.sum_ite]; simp

private def finishSelect : List Operation := [
  .sub deficitReg sizeReg sumReg,
  -- Accumulate 99n as (64 + 32 + 2 + 1)n.
  .add thresholdReg sizeReg sizeReg,
  .add doubleReg thresholdReg thresholdReg,
  .add doubleReg doubleReg doubleReg,
  .add doubleReg doubleReg doubleReg,
  .add doubleReg doubleReg doubleReg,
  .add thresholdReg thresholdReg doubleReg,
  .add doubleReg doubleReg doubleReg,
  .add thresholdReg thresholdReg doubleReg,
  .add thresholdReg thresholdReg sizeReg,
  -- Accumulate 500k as (512 - 12)k.
  .add widthCostReg deficitReg deficitReg,
  .add doubleReg widthCostReg widthCostReg,
  .add widthCostReg widthCostReg doubleReg,
  .add widthCostReg widthCostReg widthCostReg,
  .add doubleReg doubleReg doubleReg,
  .add doubleReg doubleReg doubleReg,
  .add doubleReg doubleReg doubleReg,
  .add doubleReg doubleReg doubleReg,
  .add doubleReg doubleReg doubleReg,
  .add doubleReg doubleReg doubleReg,
  .add doubleReg doubleReg doubleReg,
  .sub widthCostReg doubleReg widthCostReg,
  .sub decisionReg thresholdReg widthCostReg,
  .add baseReg baseReg oneReg]

def chooseBranch : Code := .seq countWidth (.linear finishSelect)

private theorem finishSelect_length : finishSelect.length = 24 := rfl

set_option linter.unusedSimpArgs false in
private theorem finishSelect_effect {mem : Memory} {n widthValue base : ℕ}
    (hn : mem sizeReg = n) (hw : mem sumReg = widthValue)
    (hb : mem baseReg = base) (ho : mem oneReg = 1) :
    ∀ i, finishSelect.foldl Operation.apply mem i =
      if i = baseReg then base+1 else if i = decisionReg then 99*n - 500*(n-widthValue) else
      if i = widthCostReg then 500*(n-widthValue) else if i = thresholdReg then 99*n else
      if i = doubleReg then 512*(n-widthValue) else if i = deficitReg then n-widthValue else mem i := by
  intro i
  simp [finishSelect, Operation.apply, Function.update_apply, hn, hw, hb, ho]
  unfold baseReg decisionReg widthCostReg thresholdReg doubleReg deficitReg
  split_ifs <;> omega

theorem chooseBranch_correct {n : ℕ} {P : PartialOrder (Fin n)} {B : Finset (Fin n)}
    {ch : Fin n → ℕ} (mem : Memory) (base : ℕ) (hbase : 38 ≤ base)
    (hb : mem baseReg = base) (hn : mem sizeReg = n) (hz : mem jumpReg = 0)
    (hmax : IsMaximumAntichain P B) (hind : OutputIs (memory base mem) (indicator B ++ tabulate ch)) :
    ∃ out t, Executes jumpReg chooseBranch mem out t ∧ t ≤ 8*n+609 ∧
      out decisionReg = 99*n - 500*(n-width P) ∧ out baseReg = base+1 ∧ out jumpReg = 0 ∧
      memory (base+1) out = memory (base+1) mem := by
  obtain ⟨scanned, t, hrun, hscanned, ht⟩ := countWidth_correct mem n base hbase hn hb hz
  let out := finishSelect.foldl Operation.apply scanned
  have hwidth : scanned sumReg = width P := (hscanned.sum.trans (indicator_sum hind)).trans hmax.2
  have heffect := finishSelect_effect hscanned.size hwidth hscanned.baseValue hscanned.one
  have hfinish : Executes jumpReg (.linear finishSelect) scanned out 24 := by
    rw [← finishSelect_length]
    exact Executes.linear jumpReg finishSelect scanned
  refine ⟨out, t+24, .seq hrun hfinish, by omega, ?_, ?_, ?_, ?_⟩
  · simp [out, heffect, show decisionReg ≠ baseReg by decide]
  · simp [out, heffect]
  · have hne₁ : jumpReg ≠ baseReg := by decide
    have hne₂ : jumpReg ≠ decisionReg := by decide
    have hne₃ : jumpReg ≠ widthCostReg := by decide
    have hne₄ : jumpReg ≠ thresholdReg := by decide
    have hne₅ : jumpReg ≠ deficitReg := by decide
    have hne₆ : jumpReg ≠ doubleReg := by decide
    simp [out, heffect, hne₁, hne₂, hne₃, hne₄, hne₅, hne₆, hscanned.zero]
  · funext i
    let cell := address (base+1) i
    change out cell = mem cell
    have hi : 38 ≤ cell := by unfold cell address; omega
    simp [out, heffect, show cell ≠ baseReg by unfold baseReg; omega,
      show cell ≠ decisionReg by unfold decisionReg; omega,
      show cell ≠ widthCostReg by unfold widthCostReg; omega,
      show cell ≠ thresholdReg by unfold thresholdReg; omega,
      show cell ≠ doubleReg by unfold doubleReg; omega,
      show cell ≠ deficitReg by unfold deficitReg; omega, hscanned.frame _ hi]

end CountingLinExt33.VirtualRAM.Select

namespace CountingLinExt33.VirtualRAM.Wrapper

open CountingLinExt33 CountingLinExt33.Main CountingLinExt33.IdealMachine
open CountingLinExt33.VirtualRAM.Input CountingLinExt33.VirtualRAM.Select

def setup : Code := .seq prepareInput duplicateInput
def setupCode : List Instr := setup.compile jumpReg 0
def widthEntry : ℕ := setupCode.length
def selectorEntry (widthProgram : List Instr) : ℕ := widthEntry + blockSize * widthProgram.length + 1
def selectorCode (widthProgram : List Instr) : List Instr :=
  chooseBranch.compile jumpReg (selectorEntry widthProgram)
def dispatchEntry (widthProgram : List Instr) : ℕ := selectorEntry widthProgram + (selectorCode widthProgram).length
def idealEntry (widthProgram : List Instr) : ℕ := dispatchEntry widthProgram + 2
def deadlineEntry (widthProgram idealProgram : List Instr) : ℕ :=
  idealEntry widthProgram + blockSize * idealProgram.length + 1
def returnEntry (widthProgram idealProgram deadlineProgram : List Instr) : ℕ :=
  deadlineEntry widthProgram idealProgram + blockSize * deadlineProgram.length + 1

def widthCode (widthProgram : List Instr) : List Instr :=
  compileFrom widthProgram widthEntry (selectorEntry widthProgram) 0 widthProgram
def dispatchCode (widthProgram idealProgram : List Instr) : List Instr :=
  [.jz decisionReg (idealEntry widthProgram), .jz jumpReg (deadlineEntry widthProgram idealProgram)]
def idealCode (widthProgram idealProgram deadlineProgram : List Instr) : List Instr :=
  compileFrom idealProgram (idealEntry widthProgram) (returnEntry widthProgram idealProgram deadlineProgram) 0 idealProgram
def deadlineCode (widthProgram idealProgram deadlineProgram : List Instr) : List Instr :=
  compileFrom deadlineProgram (deadlineEntry widthProgram idealProgram)
    (returnEntry widthProgram idealProgram deadlineProgram) 0 deadlineProgram
def returnCode : List Instr := [.load 0 baseReg, .halt]

def program (widthProgram idealProgram deadlineProgram : List Instr) : List Instr :=
  setupCode ++ widthCode widthProgram ++ selectorCode widthProgram ++ dispatchCode widthProgram idealProgram ++
    idealCode widthProgram idealProgram deadlineProgram ++ deadlineCode widthProgram idealProgram deadlineProgram ++ returnCode

theorem compileFrom_length (p tail : List Instr) (start exit pos : ℕ) :
    (compileFrom p start exit pos tail).length = blockSize * tail.length + 1 := by
  induction tail generalizing pos with
  | nil => simp [compileFrom]
  | cons i tail ih =>
    simp [compileFrom, ih, Nat.mul_add, Nat.add_left_comm, Nat.add_comm]

theorem placement (w p q : List Instr) :
    Occupies (program w p q) 0 setupCode ∧
    Occupies (program w p q) widthEntry (widthCode w) ∧
    Occupies (program w p q) (selectorEntry w) (selectorCode w) ∧
    Occupies (program w p q) (dispatchEntry w) (dispatchCode w p) ∧
    Occupies (program w p q) (idealEntry w) (idealCode w p q) ∧
    Occupies (program w p q) (deadlineEntry w p) (deadlineCode w p q) ∧
    Occupies (program w p q) (returnEntry w p q) returnCode := by
  have h : Occupies (program w p q) 0
      (setupCode ++ widthCode w ++ selectorCode w ++ dispatchCode w p ++
        idealCode w p q ++ deadlineCode w p q ++ returnCode) := ⟨[], [], rfl, by simp [program]⟩
  simp only [List.append_assoc] at h
  have hwidth := h.right
  have hselect := hwidth.right
  have hdispatch := hselect.right
  have hides := hdispatch.right
  have hdeadline := hides.right
  have hret := hdeadline.right
  refine ⟨h.left, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [widthEntry] using hwidth.left
  · have hc := hselect.left
    simpa [selectorEntry, widthEntry, widthCode, compileFrom_length, Nat.add_assoc] using hc
  · have hc := hdispatch.left
    simpa [dispatchEntry, selectorEntry, widthEntry, widthCode, compileFrom_length, Nat.add_assoc] using hc
  · have hc := hides.left
    simpa [idealEntry, dispatchEntry, selectorEntry, widthEntry, widthCode, dispatchCode,
      compileFrom_length, Nat.add_assoc] using hc
  · have hc := hdeadline.left
    simpa [deadlineEntry, idealEntry, dispatchEntry, selectorEntry, widthEntry, widthCode, dispatchCode,
      idealCode, compileFrom_length, Nat.add_assoc] using hc
  · simpa [returnEntry, deadlineEntry, idealEntry, dispatchEntry, selectorEntry, widthEntry, widthCode,
      dispatchCode, idealCode, deadlineCode, compileFrom_length, Nat.add_assoc] using hret

theorem steps_le_runCost (p : List Instr) (cfg : Config) (t : ℕ) : t ≤ runCost p cfg t := by
  induction t generalizing cfg with
  | zero => rfl
  | succ t ih =>
    have h := one_le_stepCost p cfg
    have ht := ih (step p cfg)
    rw [runCost]
    omega

private theorem dispatch {w p q : List Instr} (mem : Memory) (hz : mem jumpReg = 0) :
    ∃ steps ≤ 2, run (program w p q) ⟨dispatchEntry w, mem⟩ steps =
      ⟨if mem decisionReg = 0 then idealEntry w else deadlineEntry w p, mem⟩ := by
  have h := (placement w p q).2.2.2.1
  change Occupies (program w p q) (dispatchEntry w)
    ([.jz decisionReg (idealEntry w)] ++ [.jz jumpReg (deadlineEntry w p)]) at h
  have hFirst : Occupies (program w p q) (dispatchEntry w) [.jz decisionReg (idealEntry w)] := h.left
  have hFRun : run (program w p q) ⟨dispatchEntry w, mem⟩ 1 =
      ⟨if mem decisionReg = 0 then idealEntry w else dispatchEntry w+1, mem⟩ := run_jump (mem := mem) hFirst
  by_cases h0 : mem decisionReg = 0
  · refine ⟨1, by decide, ?_⟩
    simpa only [if_pos h0] using hFRun
  · refine ⟨2, by decide, ?_⟩
    have hnext : Occupies (program w p q) (dispatchEntry w+1) [.jz jumpReg (deadlineEntry w p)] := h.right
    have hNRun := run_jump (mem := mem) hnext
    rw [show (2 : ℕ) = 1+1 by rfl, run_add_steps, hFRun, if_neg h0,
      hNRun, hz, if_pos rfl, if_neg h0]

theorem preparedRun {n : ℕ} {P : PartialOrder (Fin n)} (a : OrderInput n) (w p q : List Instr)
    (s : ℕ) (hwHalt : IsHalted w (run w ⟨0, inputMem (encodeOrder a)⟩ s))
    (hWidth : ∃ (B : Finset (Fin n)) (ch : Fin n → ℕ),
      OutputIs (run w ⟨0, inputMem (encodeOrder a)⟩ s).mem (indicator B ++ tabulate ch) ∧
      IsMaximumAntichain P B) :
    ∃ t out, t ≤ 1016 + 12*n + 18*(n*n+2) + 15*s ∧
      run (program w p q) ⟨0, inputMem (encodeOrder a)⟩ t =
        ⟨if 99*n ≤ 500*(n-width P) then idealEntry w else deadlineEntry w p, out⟩ ∧
      out baseReg = 3*(38+(n*n+2))+1 ∧ out jumpReg = 0 ∧
      memory (out baseReg) out = inputMem (encodeOrder a) := by
  let input := inputMem (encodeOrder a)
  obtain ⟨prep, t0, hp, hprep, ht0⟩ := prepareOrder_correct a
  obtain ⟨copied, t1, hc, ht1, h0, hn, hb, ha, hd⟩ := duplicateInput_correct a hprep
  have hplace := placement w p q
  have hpreRun : run (program w p q) ⟨0, input⟩ (t0+t1) = ⟨widthEntry, copied⟩ := by
    have hsetup : Executes jumpReg setup input copied (t0+t1) := .seq hp hc
    simpa only [widthEntry, setupCode, Code.compile_length, Nat.zero_add] using
      hsetup.compiled (program w p q) 0 hplace.1
  have hbase : 38 ≤ copied baseReg := by rw [hb]; omega
  have hwHalt' : IsHalted w (run w ⟨0, memory (copied baseReg) copied⟩ s) := by rwa [ha]
  obtain ⟨tw, widthOut, htw, hwr, _, hwRes, hwb, hwZ, hwFrame⟩ :=
    simulate_until_halt (p := w) hplace.2.1 s 0 copied hbase h0 hwHalt'
  have hwr' : run (program w p q) ⟨widthEntry, copied⟩ tw = ⟨selectorEntry w, widthOut⟩ := by
    simpa [entry] using hwr
  have hframeSize : Preserved (copied baseReg) sizeReg := by
    refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    intro i
    unfold sizeReg Reg.vertices address
    omega
  have hsize : widthOut sizeReg = n := (hwFrame _ hframeSize).trans hn
  have hframeOdd (i : ℕ) : Preserved (copied baseReg) (address (copied baseReg+1) i) := by
    have hbig : 38 ≤ address (copied baseReg+1) i := by unfold address; omega
    refine ⟨?_, ?_, ?_, ?_, fun j => (address_disjoint (copied baseReg) j i).symm⟩
    · unfold indexReg; omega
    · unfold firstReg; omega
    · unfold secondReg; omega
    · unfold resultReg; omega
  have hodd : memory (copied baseReg+1) widthOut = input := by
    change memory (copied baseReg+1) copied = input at hd
    rw [← hd]
    funext i
    exact hwFrame _ (hframeOdd i)
  obtain ⟨B, ch, ho, hmax⟩ := hWidth
  have how : OutputIs (memory (copied baseReg) widthOut) (indicator B ++ tabulate ch) := by
    rw [hwRes, ha]
    exact ho
  obtain ⟨dispatchMem, tSel, he, htSel, hflag, hnewBase, hnewZero, hnewMem⟩ :=
    chooseBranch_correct widthOut (copied baseReg) hbase hwb hsize hwZ hmax how
  have hselr : run (program w p q) ⟨selectorEntry w, widthOut⟩ tSel = ⟨dispatchEntry w, dispatchMem⟩ := by
    simpa only [dispatchEntry, selectorCode, Code.compile_length] using
      he.compiled (program w p q) (selectorEntry w) hplace.2.2.1
  obtain ⟨td, htd, hdr⟩ := dispatch (w := w) (p := p) (q := q) dispatchMem hnewZero
  refine ⟨t0+t1+tw+tSel+td, dispatchMem, by omega, ?_, hnewBase.trans (by rw [hb]), hnewZero, ?_⟩
  · rw [run_add_steps, run_add_steps, run_add_steps, hpreRun, hwr', hselr, hdr, hflag]
    simp only [Nat.sub_eq_zero_iff_le]
  · rw [hnewBase, hnewMem]
    exact hodd

theorem returnResult (w p q : List Instr) (mem : Memory) :
    let final := run (program w p q) ⟨returnEntry w p q, mem⟩ 1
    IsHalted (program w p q) final ∧ final.mem 0 = memory (mem baseReg) mem 0 ∧
      runCost (program w p q) ⟨returnEntry w p q, mem⟩ 1 =
        6 + logLen (mem baseReg) + logLen (memory (mem baseReg) mem 0) := by
  intro final
  have hp := (placement w p q).2.2.2.2.2.2
  change Occupies (program w p q) (returnEntry w p q) ([.load 0 baseReg] ++ [.halt]) at hp
  have hread := hp.left.single
  have hhalt : (program w p q)[returnEntry w p q + 1]? = some .halt := hp.right.single
  have hresult : final = ⟨returnEntry w p q+1, Function.update mem 0 (mem (mem baseReg))⟩ := by
    simp [final, run, step, hread]
  have hb : logLen baseReg = 4 := by decide
  have hz : logLen 0 = 1 := by decide
  refine ⟨Or.inl (by simpa only [hresult] using hhalt), ?_, ?_⟩
  · simp [hresult, memory, address]
  · simp [runCost, stepCost, hread, hb, hz, memory, address]

theorem bitCost_of_space (p : List Instr) (mem : Memory) (budget t i : ℕ)
    (hs : SpaceWithin p mem budget) : logLen ((run p ⟨0,mem⟩ t).mem i) ≤ budget + 1 := by
  obtain ⟨cells, bound, hmem, hvalues, hsum⟩ := hs
  by_cases hzero : (run p ⟨0,mem⟩ t).mem i = 0
  · rw [hzero, show logLen 0 = 1 by decide]
    omega
  · have hi := hmem t i hzero
    have hw := logLen_le_logLen (hvalues t i)
    have hc : logLen i + logLen (bound i) ≤ ∑ j ∈ cells, (logLen j + logLen (bound j)) :=
      Finset.single_le_sum (f := fun j => logLen j + logLen (bound j)) (fun _ _ => Nat.zero_le _) hi
    omega

/-- Polynomially many initial instructions cost polynomially many bits on order inputs. -/
theorem setupBudget (p : List Instr) (c d : ℕ) :
    ∃ c' d', ∀ n (a : OrderInput n) t, t ≤ c*(n+1)^d →
      initialBits (encodeOrder a) + runCost p ⟨0, inputMem (encodeOrder a)⟩ t ≤ c'*(n+1)^d' := by
  obtain ⟨k, hcode⟩ := operand_bound_exists p
  let e := max d 1
  let cStep := 1+6*(k+c+4)
  let deg := max 4 (e+e)
  refine ⟨10+c*cStep, deg, ?_⟩
  intro n a t ht
  let s := n+1
  let pow := s^e
  let bits := k+s
  have hs : 0 < s := Nat.succ_pos n
  have hsp : s ≤ pow := by
    simpa only [pow, pow_one] using Nat.pow_le_pow_right hs (le_max_right d 1)
  have hone : 1 ≤ pow := hs.trans_le hsp
  have hcPow : t ≤ c*pow := ht.trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_right hs (le_max_left d 1)))
  have hK : k ≤ 2^bits := (Nat.le_add_right k s).trans bits.lt_two_pow_self.le
  have hS : s ≤ 2^bits := (Nat.le_add_left s k).trans bits.lt_two_pow_self.le
  have hlen := (order_input_bounds a).1
  have hval := (order_input_bounds a).2
  have hcost := run_cost_of_steps p ⟨0,inputMem (encodeOrder a)⟩ t bits
    (fun instr hi => operandsWithin_mono hK _ (hcode instr hi)) (fun i => (hval i).trans hS)
  have hs2 : s ≤ s^2 := by
    simpa only [pow_one] using Nat.pow_le_pow_right hs (show 1 ≤ 2 by decide)
  have hinput : initialBits (encodeOrder a) ≤ 10*s^4 := calc
    _ ≤ (encodeOrder a).length * (logLen (2*s^2) + logLen s) := initialBits_le _ _ _ hlen hval
    _ ≤ 2*s^2 * ((2*s^2+1)+(s+1)) := Nat.mul_le_mul hlen
      (Nat.add_le_add (logLen_le_succ _) (logLen_le_succ _))
    _ ≤ 2*s^2 * (5*s^2) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring
  have hkPow : k ≤ k*pow := by simpa using Nat.mul_le_mul_left k hone
  have hf : bits+t+3 ≤ (k+c+4)*pow := by
    have h3 : 3 ≤ 3*pow := by simpa using Nat.mul_le_mul_left 3 hone
    dsimp [bits]
    rw [Nat.add_mul, Nat.add_mul, show 4*pow = pow + 3*pow by ring]
    omega
  have hstep : 1+6*(bits+t+3) ≤ cStep*pow := calc
    _ ≤ pow+6*((k+c+4)*pow) := Nat.add_le_add hone (Nat.mul_le_mul_left _ hf)
    _ = cStep*pow := by dsimp [cStep]; ring
  have htRun : runCost p ⟨0,inputMem (encodeOrder a)⟩ t ≤ c*cStep*s^(e+e) := calc
    _ ≤ t * (1+6*(bits+t+3)) := hcost
    _ ≤ (c*pow)*(cStep*pow) := Nat.mul_le_mul hcPow hstep
    _ = _ := by simp only [pow, pow_add]; ring
  calc
    _ ≤ 10*s^4+c*cStep*s^(e+e) := Nat.add_le_add hinput htRun
    _ ≤ 10*s^deg+c*cStep*s^deg := Nat.add_le_add
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs (le_max_left _ _)))
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs (le_max_right _ _)))
    _ = _ := by change _ = (10+c*cStep)*s^deg; ring

theorem preparation_poly (c d : ℕ) :
    ∀ n s t : ℕ, s ≤ c*(n+1)^d → t ≤ 1016+12*n+18*(n*n+2)+15*s →
      t ≤ (1064+15*c)*(n+1)^(max 2 d) := by
  intro n s t hs ht
  let u := (n+1)^(max 2 d)
  have h2 : (n+1)^2 ≤ u := Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_left _ _)
  have hd : s ≤ c*u := hs.trans (Nat.mul_le_mul_left c
    (Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_right _ _)))
  have hbase : 1016+12*n+18*(n*n+2) ≤ 1064*(n+1)^2 := by nlinarith
  have hconst : 1064*(n+1)^2 ≤ 1064*u := Nat.mul_le_mul_left _ h2
  change _ ≤ (1064+15*c)*u
  rw [Nat.add_mul, Nat.mul_assoc]
  omega

theorem simulation_poly (p : List Instr) (start exit n : ℕ) :
    simScale p start exit (3*(38+(n*n+2))+1) ≤ (100*(124+codeCost p start exit))*(n+1)^2 := by
  have hlog := logLen_le_succ (3*(38+(n*n+2))+1)
  have hbase : 3*(38+(n*n+2))+1 + 1 ≤ 122*(n+1)^2 := by nlinarith
  have hone : 1 ≤ (n+1)^2 := one_le_pow₀ (show 1 ≤ n+1 by omega)
  have hconst : codeCost p start exit + 2 ≤ (codeCost p start exit + 2)*(n+1)^2 := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (codeCost p start exit + 2) hone
  unfold simScale
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  rw [show 124+codeCost p start exit = 122+(codeCost p start exit+2) by omega, Nat.add_mul]
  omega

noncomputable def targetRate (n : ℕ) : ℝ := (1.89 : ℝ)^n

theorem rate_ge_one (n : ℕ) : 1 ≤ targetRate n := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 1.89)

theorem poly_mono {c c' d d' n : ℕ} (hc : c ≤ c') (hd : d ≤ d') :
    polyBound c d n ≤ polyBound c' d' n := by
  have hn : 1 ≤ (n : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg n)
  unfold polyBound
  exact mul_le_mul (by exact_mod_cast hc) (pow_le_pow_right₀ hn hd)
    (by positivity) (by positivity)

theorem runs_mono {p : List Instr} {input : List ℕ} {a b : ℝ} {Q : Memory → Prop}
    (hab : a ≤ b) (ha : RunsWithin p input a Q) : RunsWithin p input b Q := by
  obtain ⟨⟨t, hhalt, hcost, hq⟩, ⟨s, m, hs, hm, hsum⟩⟩ := ha
  have hw : ⌊a⌋₊ ≤ ⌊b⌋₊ := Nat.floor_mono hab
  exact ⟨⟨t, hhalt, hcost.trans hw, hq⟩, ⟨s, m, hs, hm, hsum.trans hw⟩⟩

private theorem addFloor_le (c d n : ℕ) :
    ((⌊polyBound c d n * targetRate n⌋₊ + 1 : ℕ) : ℝ) ≤ polyBound (c+1) d n * targetRate n := by
  have hr := rate_ge_one n
  have hpos : 0 ≤ polyBound c d n * targetRate n :=
    mul_nonneg (by unfold polyBound; positivity) (by linarith)
  have hpow : 1 ≤ ((n : ℝ)+1)^d := one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg n))
  have hextra : 1 ≤ ((n : ℝ)+1)^d * targetRate n := by
    simpa only [one_mul] using mul_le_mul hpow hr (by norm_num) (by linarith)
  push_cast
  have hfloor := Nat.floor_le hpos
  unfold polyBound at *
  push_cast
  nlinarith only [hfloor, hextra]

/-- Form one counting program by computing the maximum antichain, then invoking the applicable algorithm. -/
theorem compose {w p q : List Instr} {cw dw c d : ℕ}
    (hwidth : ∀ n (P : PartialOrder (Fin n)) (a : OrderInput n), ValidInput P a →
      RunsWithin w (encodeOrder a) (polyBound cw dw n)
        (fun mem => ∃ (B : Finset (Fin n)) (ch : Fin n → ℕ),
          OutputIs mem (indicator B ++ tabulate ch) ∧ IsMaximumAntichain P B))
    (hideal : ∀ n (P : PartialOrder (Fin n)) (a : OrderInput n), ValidInput P a →
      99*n ≤ 500*(n-width P) → RunsWithin p (encodeOrder a) (polyBound c d n * targetRate n)
        (fun mem => mem 0 = extensionCount P))
    (hdeadline : ∀ n (P : PartialOrder (Fin n)) (a : OrderInput n), ValidInput P a →
      500*(n-width P) < 99*n → RunsWithin q (encodeOrder a) (polyBound c d n * targetRate n)
        (fun mem => mem 0 = extensionCount P)) : CountsInStarTime (fun _ _ => True) (fun n _ => targetRate n) := by
  let actual := program w p q
  let ret := returnEntry w p q
  let pi := idealEntry w
  let pd := deadlineEntry w p
  let K := 100*(124+max (codeCost p pi ret) (codeCost q pd ret))
  obtain ⟨c0, d0, hPrep⟩ := setupBudget actual (1064+15*cw) (max 2 dw)
  let C := (2*K+7)*(c+1)
  let D := max d0 (d+2)
  refine ⟨actual, c0+C, D, ?_⟩
  intro n P a hv _
  let input := encodeOrder a
  let initial : Config := ⟨0, inputMem input⟩
  let budget := ⌊polyBound c d n * targetRate n⌋₊
  let base := 3*(38+(n*n+2))+1
  obtain ⟨⟨s, hsHalt, hsCost, hsOut⟩, _⟩ := hwidth n P a hv
  have hFloor : ⌊polyBound cw dw n⌋₊ = cw*(n+1)^dw := by
    unfold polyBound
    rw [← Nat.cast_one, ← Nat.cast_add, ← Nat.cast_pow, ← Nat.cast_mul, Nat.floor_natCast]
  have hSteps := (steps_le_runCost w initial s).trans hsCost
  rw [hFloor] at hSteps
  obtain ⟨t, start, ht, hRun, hbase, hzero, hinput⟩ := preparedRun a w p q s hsHalt hsOut
  have ht0 := preparation_poly cw dw n s t hSteps ht
  have hSetupCost := hPrep n a t ht0
  have hSetupRate : ((initialBits input + runCost actual initial t : ℕ) : ℝ) ≤
      polyBound c0 D n * targetRate n := by
    have hcoerce : ((initialBits input + runCost actual initial t : ℕ) : ℝ) ≤ polyBound c0 d0 n := by
      unfold polyBound
      exact_mod_cast hSetupCost
    have he := poly_mono (n := n) (le_refl c0) (le_max_left d0 (d+2))
    exact (hcoerce.trans he).trans (le_mul_of_one_le_right (by unfold polyBound; positivity) (rate_ge_one n))
  have hbig : 38 ≤ start baseReg := by rw [hbase]; omega
  have hpK : 100 * (124 + codeCost p pi ret) ≤ K := by
    exact Nat.mul_le_mul_left 100 (Nat.add_le_add_left (le_max_left _ _) 124)
  have hqK : 100 * (124 + codeCost q pd ret) ≤ K := by
    exact Nat.mul_le_mul_left 100 (Nat.add_le_add_left (le_max_right _ _) 124)
  have finish (orig : List Instr) (pc : ℕ)
      (hblock : Occupies actual pc (compileFrom orig pc ret 0 orig))
      (hstart : run actual initial t = ⟨pc, start⟩)
      (hK : 100*(124+codeCost orig pc ret) ≤ K)
      (hcount : RunsWithin orig input (polyBound c d n * targetRate n) (fun mem => mem 0 = extensionCount P)) :
      RunsWithin actual input (polyBound (c0+C) D n * targetRate n) (fun mem => mem 0 = extensionCount P) := by
    obtain ⟨⟨u, huHalt, huCost, huOut⟩, hspace⟩ := hcount
    have huHalt' : IsHalted orig (run orig ⟨0,memory (start baseReg) start⟩ u) := by rwa [hinput]
    obtain ⟨v, done, _, hSim, hSimCost, hSimMem, hSimBase, _⟩ :=
      simulate_until_halt (p := orig) hblock u 0 start hbig hzero huHalt'
    have hSim' : run actual ⟨pc,start⟩ v = ⟨ret,done⟩ := by simpa [entry] using hSim
    have hSimCost' : runCost actual ⟨pc,start⟩ v ≤ simScale orig pc ret base * (budget+1) := by
      rw [hinput, hbase] at hSimCost
      have hc := Nat.mul_le_mul_left (simScale orig pc ret base) (Nat.add_le_add_right huCost 1)
      simpa [entry] using hSimCost.trans hc
    have hscale : simScale orig pc ret base ≤ K*(n+1)^2 :=
      (simulation_poly orig pc ret n).trans (Nat.mul_le_mul_right _ hK)
    have hlen : logLen (done baseReg) ≤ K*(n+1)^2 := by
      rw [hSimBase, hbase]
      exact (Nat.le_trans (by unfold simScale; omega : logLen base ≤ simScale orig pc ret base) hscale)
    have hvalue : memory (done baseReg) done 0 = (run orig initial u).mem 0 := by
      rw [hSimBase, hSimMem, hinput]
    have hresult : memory (done baseReg) done 0 = extensionCount P := hvalue.trans huOut
    obtain ⟨hhalt, hreturned, hRetCost⟩ := returnResult w p q done
    have hvalCost : logLen ((run orig initial u).mem 0) ≤ budget+1 :=
      bitCost_of_space orig (inputMem input) budget u 0 hspace
    let B := K*(n+1)^2
    have hcostSum : runCost actual ⟨pc,start⟩ v + runCost actual ⟨ret,done⟩ 1 ≤
        (2*K+7)*(n+1)^2*(budget+1) := by
      have hsim : runCost actual ⟨pc,start⟩ v ≤ B*(budget+1) :=
        hSimCost'.trans (Nat.mul_le_mul_right _ hscale)
      have hret : runCost actual ⟨ret,done⟩ 1 ≤ 7+B+budget := by
        rw [hRetCost, hvalue]
        change logLen (done baseReg) ≤ B at hlen
        omega
      have h1 : B ≤ B*(budget+1) := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      have h2 : 1 ≤ (n+1)^2 := one_le_pow₀ (show 1 ≤ n+1 by omega)
      have h3 : 7 ≤ 7*(n+1)^2 := by simpa using Nat.mul_le_mul_left 7 h2
      calc
        _ ≤ (2*B+7)*(budget+1) := by
          have hc : runCost actual ⟨ret,done⟩ 1 ≤ (B+7)*(budget+1) := by
            rw [Nat.add_mul]
            omega
          rw [show 2*B+7 = B+(B+7) by omega, Nat.add_mul]
          exact Nat.add_le_add hsim hc
        _ ≤ _ := by
          apply Nat.mul_le_mul_right
          rw [Nat.add_mul, Nat.mul_assoc]
          dsimp only [B] at *
          omega
    have hCountRate : ((runCost actual ⟨pc,start⟩ v + runCost actual ⟨ret,done⟩ 1 : ℕ) : ℝ) ≤
        polyBound C D n * targetRate n := by
      have hReal : ((runCost actual ⟨pc,start⟩ v + runCost actual ⟨ret,done⟩ 1 : ℕ) : ℝ) ≤
          ((2*K+7 : ℕ) : ℝ) * ((n : ℝ)+1)^2 * ((budget+1 : ℕ) : ℝ) := by exact_mod_cast hcostSum
      have hbound := mul_le_mul_of_nonneg_left (addFloor_le c d n)
        (show 0 ≤ ((2*K+7 : ℕ) : ℝ) * ((n : ℝ)+1)^2 by positivity)
      have hRate : ((2*K+7 : ℕ) : ℝ) * ((n : ℝ)+1)^2 * (polyBound (c+1) d n * targetRate n) =
          polyBound C (d+2) n * targetRate n := by
        unfold polyBound
        dsimp [C]
        push_cast
        rw [pow_add]
        ring
      rw [hRate] at hbound
      exact (hReal.trans hbound).trans (mul_le_mul_of_nonneg_right
        (poly_mono (le_refl C) (le_max_right d0 (d+2))) (by linarith [rate_ge_one n]))
    have hActual : run actual initial (t+v+1) = run actual ⟨ret,done⟩ 1 := by
      rw [run_add_steps, run_add_steps, hstart, hSim']
    have hTotal : runCost actual initial (t+v+1) =
        runCost actual initial t + runCost actual ⟨pc,start⟩ v + runCost actual ⟨ret,done⟩ 1 := by
      rw [runCost_add_steps, runCost_add_steps, run_add_steps, hstart, hSim']
    apply runsWithin_of_budget actual input _ _ (t+v+1)
    · rw [hActual]
      exact hhalt
    · rw [hActual]
      exact hreturned.trans hresult
    · rw [hTotal]
      have hadd : polyBound c0 D n * targetRate n + polyBound C D n * targetRate n =
          polyBound (c0+C) D n * targetRate n := by unfold polyBound; push_cast; ring
      rw [← hadd]
      push_cast at hSetupRate hCountRate ⊢
      linarith only [hSetupRate, hCountRate]
  by_cases hcase : 99*n ≤ 500*(n-width P)
  · exact finish p pi (placement w p q).2.2.2.2.1
      (by simpa only [if_pos hcase] using hRun) hpK (hideal n P a hv hcase)
  · exact finish q pd (placement w p q).2.2.2.2.2.1
      (by simpa only [if_neg hcase] using hRun) hqK (hdeadline n P a hv (Nat.lt_of_not_ge hcase))

end CountingLinExt33.VirtualRAM.Wrapper

open CountingLinExt33 CountingLinExt33.Main MinrankTW

namespace CountingLinExt33.Threshold

set_option exponentiation.threshold 1000
set_option maxRecDepth 2048

/-- Increasing the exponent of a number in `[0, 1]` decreases its powers. -/
private theorem pow_antitone {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    {i j : ℕ} (h : i ≤ j) : x ^ j ≤ x ^ i := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add]
  exact mul_le_of_le_one_right (pow_nonneg hx _) (pow_le_one₀ hx hx')

theorem ideal_bound (n k : ℕ) (hk : 99 * n ≤ 500 * k) :
    (2 : ℝ) ^ n * (3 / 4 : ℝ) ^ k ≤ (189 / 100 : ℝ) ^ n := by
  apply le_of_pow_le_pow_left₀ (n := 500) (by decide) (by positivity)
  have hbase : (2 : ℝ) ^ 500 * (3 / 4 : ℝ) ^ 99 ≤ (189 / 100 : ℝ) ^ 500 := by
    norm_num
  calc
    ((2 : ℝ) ^ n * (3 / 4 : ℝ) ^ k) ^ 500 =
        2 ^ (500 * n) * (3 / 4 : ℝ) ^ (500 * k) := by
      rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm n, Nat.mul_comm k]
    _ ≤ 2 ^ (500 * n) * (3 / 4 : ℝ) ^ (99 * n) := by
      exact mul_le_mul_of_nonneg_left (pow_antitone (by norm_num) (by norm_num) hk)
        (by positivity)
    _ = ((2 : ℝ) ^ 500 * (3 / 4 : ℝ) ^ 99) ^ n := by
      rw [mul_pow, ← pow_mul, ← pow_mul]
    _ ≤ ((189 / 100 : ℝ) ^ 500) ^ n := pow_le_pow_left₀ (by positivity) hbase _
    _ = ((189 / 100 : ℝ) ^ n) ^ 500 := by
      rw [← pow_mul, ← pow_mul, Nat.mul_comm 500]

theorem deadline_bound (n k : ℕ) (hkn : k ≤ n) (hk : 500 * k ≤ 99 * n) :
    (2 : ℝ) ^ k * (Nat.choose n k : ℝ) ≤ (189 / 100 : ℝ) ^ n := by
  let x : ℝ := 99 / 802
  have hx : 0 < x := by norm_num [x]
  have hx' : x ≤ 1 := by norm_num [x]
  have hterm : ((2 * x) ^ k) * (Nat.choose n k : ℝ) ≤ (2 * x + 1) ^ n := by
    rw [add_pow]
    simpa only [one_pow, mul_one] using
      (Finset.single_le_sum (s := Finset.range (n + 1))
        (f := fun j => (2 * x) ^ j * (1 : ℝ) ^ (n - j) * (Nat.choose n j : ℝ))
        (fun _ _ => by positivity) (Finset.mem_range.mpr (by omega : k < n + 1)))
  have hweighted : (2 : ℝ) ^ k * (Nat.choose n k : ℝ) * x ^ k ≤ (2 * x + 1) ^ n := by
    convert hterm using 1
    rw [mul_pow, mul_right_comm]
  have hbase : (2 * x + 1) ^ 500 ≤ (189 / 100 : ℝ) ^ 500 * x ^ 99 := by
    norm_num [x]
  apply le_of_pow_le_pow_left₀ (n := 500) (by decide) (by positivity)
  apply (mul_le_mul_iff_of_pos_right (pow_pos hx (99 * n))).mp
  calc
    ((2 : ℝ) ^ k * (Nat.choose n k : ℝ)) ^ 500 * x ^ (99 * n)
        ≤ ((2 : ℝ) ^ k * (Nat.choose n k : ℝ)) ^ 500 * x ^ (500 * k) := by
      have hnonneg : 0 ≤ (2 : ℝ) ^ k * (Nat.choose n k : ℝ) := by positivity
      exact mul_le_mul_of_nonneg_left (pow_antitone hx.le hx' hk) (pow_nonneg hnonneg 500)
    _ = ((2 : ℝ) ^ k * (Nat.choose n k : ℝ) * x ^ k) ^ 500 := by
      conv_rhs => rw [mul_pow, ← pow_mul]
      rw [Nat.mul_comm 500 k]
    _ ≤ ((2 * x + 1) ^ n) ^ 500 := pow_le_pow_left₀ (by positivity) hweighted _
    _ = ((2 * x + 1) ^ 500) ^ n := by
      rw [← pow_mul, ← pow_mul, Nat.mul_comm n]
    _ ≤ ((189 / 100 : ℝ) ^ 500 * x ^ 99) ^ n := pow_le_pow_left₀ (by positivity) hbase _
    _ = ((189 / 100 : ℝ) ^ n) ^ 500 * x ^ (99 * n) := by
      rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, Nat.mul_comm 500 n]

theorem dispatch_ideal {n : ℕ} (P : PartialOrder (Fin n))
    (hk : 99 * n ≤ 500 * (n - width P)) : (idealCount P Finset.univ : ℝ) ≤ (1.89 : ℝ) ^ n := by
  rw [show (1.89 : ℝ) = 189 / 100 by norm_num]
  exact (CountingLinExt33.eq_2 n P).trans (ideal_bound n (n - width P) hk)

theorem dispatch_deadline {n : ℕ} (P : PartialOrder (Fin n))
    (hk : 500 * (n - width P) < 99 * n) :
    2 * (n - width P) < n ∧
      (2 : ℝ) ^ (n - width P) * (Nat.choose n (n - width P) : ℝ) ≤ (1.89 : ℝ) ^ n := by
  rw [show (1.89 : ℝ) = 189 / 100 by norm_num]
  exact ⟨by omega, deadline_bound n _ (Nat.sub_le _ _) hk.le⟩

end CountingLinExt33.Threshold

open CountingLinExt33 CountingLinExt33.Main CountingLinExt33.Threshold MinrankTW

theorem solution :
    CountsInStarTime (fun _ _ => True) (fun n _ => (1.89 : ℝ) ^ n) := by
  obtain ⟨w, cw, dw, hw⟩ := CountingLinExt33.lemma_3
  obtain ⟨p, cp, dp, hp⟩ := CountingLinExt33.order_ideal_dp
  obtain ⟨q, cq, dq, hq⟩ := CountingLinExt33.deadline_dp_time
  refine CountingLinExt33.VirtualRAM.Wrapper.compose (w := w) (p := p) (q := q)
    (cw := cw) (dw := dw) (c := cp+cq) (d := max dp dq) ?_ ?_ ?_
  · intro n P a ha
    obtain ⟨⟨t, hhalt, hcost, houtput⟩, hs⟩ := hw n P a ha
    refine ⟨⟨t, hhalt, hcost, ?_⟩, hs⟩
    obtain ⟨B, ch, hcode, hmax, _, _⟩ := houtput
    exact ⟨B, ch, hcode, hmax⟩
  · intro n P a ha hcase
    apply CountingLinExt33.VirtualRAM.Wrapper.runs_mono _ (hp n P a ha trivial)
    have hr : 0 ≤ (1.89 : ℝ) ^ n := by positivity
    have hc : polyBound cp dp n ≤ polyBound (cp+cq) (max dp dq) n :=
      CountingLinExt33.VirtualRAM.Wrapper.poly_mono (Nat.le_add_right _ _) (le_max_left _ _)
    exact (mul_le_mul_of_nonneg_left (dispatch_ideal P hcase) (by unfold polyBound; positivity)).trans
      (mul_le_mul_of_nonneg_right hc hr)
  · intro n P a ha hcase
    obtain ⟨hdomain, hsize⟩ := dispatch_deadline P hcase
    apply CountingLinExt33.VirtualRAM.Wrapper.runs_mono _ (hq n P a ha hdomain)
    have hr : 0 ≤ (1.89 : ℝ) ^ n := by positivity
    have hc : polyBound cq dq n ≤ polyBound (cp+cq) (max dp dq) n :=
      CountingLinExt33.VirtualRAM.Wrapper.poly_mono (Nat.le_add_left _ _) (le_max_right _ _)
    exact (mul_le_mul_of_nonneg_left hsize (by unfold polyBound; positivity)).trans
      (mul_le_mul_of_nonneg_right hc hr)
