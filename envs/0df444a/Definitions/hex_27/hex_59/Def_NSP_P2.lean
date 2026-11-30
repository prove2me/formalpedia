-- Prove2me | Definitions.hex_27.hex_59.Def_NSP_P2
-- name    : NSP_P2
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T15:20:06.663714+00:00
-- url     : https://prove2.me/theorems/2759528a-89d8-57b3-8541-7a7f889f9694
-- title:
--   NSP program unit 2: compiler correctness
-- statement:
--   Support library for the Nondual Stable Movement mission (program side, unit 2). It proves correctness of the compiler from the structured high-level language to the platform real-RAM machine: the compiled code simulates the denotational semantics step by step, with an explicit clock bound, and running the compiled main program yields the high-level result (compile_correct, run_main).
-- source:
--   Martinez-Rubio, Guzman: Stable Movement for Nondual Lipschitz Convex Optimization (mission resource); formalization support library

import Definitions.hex_4e.hex_02.Def_NSP_P1

section
open NondualStable.Optimization

namespace NSI.Comp

variable {d : ℕ}

def CodeAt' (P : Program) (b : ℕ) (l : List Instruction) : Prop :=
  ∀ j (h : j < l.length), P[b + j]? = some l[j]

theorem codeAt_append {P : Program} {b : ℕ} {l₁ l₂ : List Instruction} :
    CodeAt' P b (l₁ ++ l₂) ↔ CodeAt' P b l₁ ∧ CodeAt' P (b + l₁.length) l₂ := by
  constructor
  · intro h
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · have := h j (by simp; omega)
      rw [this, List.getElem_append_left hj]
    · have := h (l₁.length + j) (by simp; omega)
      rw [← Nat.add_assoc] at this
      rw [this, List.getElem_append_right (by omega)]
      simp
  · rintro ⟨h₁, h₂⟩ j hj
    by_cases hj' : j < l₁.length
    · rw [h₁ j hj', List.getElem_append_left hj']
    · have := h₂ (j - l₁.length) (by simp at hj; omega)
      rw [show b + l₁.length + (j - l₁.length) = b + j by omega] at this
      rw [this, List.getElem_append_right (by omega)]

theorem CodeAt'.left {P : Program} {b : ℕ} {l₁ l₂ : List Instruction}
    (h : CodeAt' P b (l₁ ++ l₂)) : CodeAt' P b l₁ := (codeAt_append.1 h).1

theorem CodeAt'.right {P : Program} {b : ℕ} {l₁ l₂ : List Instruction}
    (h : CodeAt' P b (l₁ ++ l₂)) : CodeAt' P (b + l₁.length) l₂ := (codeAt_append.1 h).2

theorem CodeAt'.right' {P : Program} {b b' : ℕ} {l₁ l₂ : List Instruction}
    (h : CodeAt' P b (l₁ ++ l₂)) (hb : b' = b + l₁.length) : CodeAt' P b' l₂ :=
  hb ▸ (codeAt_append.1 h).2

theorem fetch {P : Program} {b : ℕ} {l : List Instruction} (h : CodeAt' P b l) (j : ℕ)
    {ins : Instruction} (hc : l[j]? = some ins) {p : ℕ} (hp : p = b + j) : P[p]? = some ins := by
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 hc
  rw [hp]; exact h j hj

def updR (M : MachineState d) (dst : ℕ) (v : ℝ) : MachineState d :=
  {M with pc := M.pc + 1, operations := M.operations + 1, realReg := Function.update M.realReg dst v}

def updN (M : MachineState d) (dst : ℕ) (v : ℕ) : MachineState d :=
  {M with pc := M.pc + 1, operations := M.operations + 1, natReg := Function.update M.natReg dst v}

def updJ (M : MachineState d) (p : ℕ) : MachineState d :=
  {M with pc := p, operations := M.operations + 1}

section upd
variable (M : MachineState d)
@[simp] theorem updR_pc (a v) : (updR M a v).pc = M.pc + 1 := rfl
@[simp] theorem updR_ops (a v) : (updR M a v).operations = M.operations + 1 := rfl
@[simp] theorem updR_realReg (a v) : (updR M a v).realReg = Function.update M.realReg a v := rfl
@[simp] theorem updR_natReg (a v) : (updR M a v).natReg = M.natReg := rfl
@[simp] theorem updR_cursor (a v) : (updR M a v).cursor = M.cursor := rfl
@[simp] theorem updR_history (a v) : (updR M a v).history = M.history := rfl
@[simp] theorem updR_stopped (a v) : (updR M a v).stopped = M.stopped := rfl
@[simp] theorem updR_fault (a v) : (updR M a v).fault = M.fault := rfl
@[simp] theorem updN_pc (a v) : (updN M a v).pc = M.pc + 1 := rfl
@[simp] theorem updN_ops (a v) : (updN M a v).operations = M.operations + 1 := rfl
@[simp] theorem updN_realReg (a v) : (updN M a v).realReg = M.realReg := rfl
@[simp] theorem updN_natReg (a v) : (updN M a v).natReg = Function.update M.natReg a v := rfl
@[simp] theorem updN_cursor (a v) : (updN M a v).cursor = M.cursor := rfl
@[simp] theorem updN_history (a v) : (updN M a v).history = M.history := rfl
@[simp] theorem updN_stopped (a v) : (updN M a v).stopped = M.stopped := rfl
@[simp] theorem updN_fault (a v) : (updN M a v).fault = M.fault := rfl
@[simp] theorem updJ_pc (p) : (updJ M p).pc = p := rfl
@[simp] theorem updJ_ops (p) : (updJ M p).operations = M.operations + 1 := rfl
@[simp] theorem updJ_realReg (p) : (updJ M p).realReg = M.realReg := rfl
@[simp] theorem updJ_natReg (p) : (updJ M p).natReg = M.natReg := rfl
@[simp] theorem updJ_cursor (p) : (updJ M p).cursor = M.cursor := rfl
@[simp] theorem updJ_history (p) : (updJ M p).history = M.history := rfl
@[simp] theorem updJ_stopped (p) : (updJ M p).stopped = M.stopped := rfl
@[simp] theorem updJ_fault (p) : (updJ M p).fault = M.fault := rfl
end upd

section steps
variable {P : Program} {O : Oracle d} {ω : Tape} {M : MachineState d}

theorem st_const {dst : ℕ} {v : ℝ} (hs : M.stopped = false)
    (h : P[M.pc]? = some (.const dst v)) : machineStep P O ω M = updR M dst v := by
  simp [machineStep, hs, h, updR]

theorem st_natConst {dst v : ℕ} (hs : M.stopped = false)
    (h : P[M.pc]? = some (.natConst dst v)) : machineStep P O ω M = updN M dst v := by
  simp [machineStep, hs, h, updN]

theorem st_natAdd {dst a b : ℕ} (hs : M.stopped = false)
    (h : P[M.pc]? = some (.natAdd dst a b)) :
    machineStep P O ω M = updN M dst (M.natReg a + M.natReg b) := by
  simp [machineStep, hs, h, updN]

theorem st_natSub {dst a b : ℕ} (hs : M.stopped = false)
    (h : P[M.pc]? = some (.natSub dst a b)) :
    machineStep P O ω M = updN M dst (M.natReg a - M.natReg b) := by
  simp [machineStep, hs, h, updN]

theorem st_ofNat {dst a : ℕ} (hs : M.stopped = false)
    (h : P[M.pc]? = some (.ofNat dst a)) :
    machineStep P O ω M = updR M dst (M.natReg a : ℝ) := by
  simp [machineStep, hs, h, updR]

theorem st_add {dst a b : ℕ} (hs : M.stopped = false)
    (h : P[M.pc]? = some (.add dst a b)) :
    machineStep P O ω M = updR M dst (M.realReg a + M.realReg b) := by
  simp [machineStep, hs, h, updR]

theorem st_sub {dst a b : ℕ} (hs : M.stopped = false)
    (h : P[M.pc]? = some (.sub dst a b)) :
    machineStep P O ω M = updR M dst (M.realReg a - M.realReg b) := by
  simp [machineStep, hs, h, updR]

theorem st_mul {dst a b : ℕ} (hs : M.stopped = false)
    (h : P[M.pc]? = some (.mul dst a b)) :
    machineStep P O ω M = updR M dst (M.realReg a * M.realReg b) := by
  simp [machineStep, hs, h, updR]

theorem st_div {dst a b : ℕ} (hs : M.stopped = false)
    (h : P[M.pc]? = some (.div dst a b)) (hb : M.realReg b ≠ 0) :
    machineStep P O ω M = updR M dst (M.realReg a / M.realReg b) := by
  simp [machineStep, hs, h, updR, hb]

theorem st_power {dst a num den : ℕ} (hs : M.stopped = false)
    (h : P[M.pc]? = some (.power dst a num den)) (hd : M.natReg den ≠ 0) (ha : 0 ≤ M.realReg a) :
    machineStep P O ω M =
      updR M dst ((M.realReg a) ^ ((M.natReg num : ℝ) / (M.natReg den : ℝ))) := by
  simp [machineStep, hs, h, updR, hd, not_lt.2 ha]

theorem st_log {dst a : ℕ} (hs : M.stopped = false)
    (h : P[M.pc]? = some (.log dst a)) (ha : 0 < M.realReg a) :
    machineStep P O ω M = updR M dst (Real.log (M.realReg a)) := by
  simp [machineStep, hs, h, updR, not_le.2 ha]

theorem st_load {dst a : ℕ} (hs : M.stopped = false)
    (h : P[M.pc]? = some (.load dst a)) :
    machineStep P O ω M = updR M dst (M.realReg (M.natReg a)) := by
  simp [machineStep, hs, h, updR]

theorem st_store {a src : ℕ} (hs : M.stopped = false)
    (h : P[M.pc]? = some (.store a src)) :
    machineStep P O ω M = updR M (M.natReg a) (M.realReg src) := by
  simp [machineStep, hs, h, updR]

theorem st_jump {t : ℕ} (hs : M.stopped = false)
    (h : P[M.pc]? = some (.jump t)) : machineStep P O ω M = updJ M t := by
  simp [machineStep, hs, h, updJ]

theorem st_less {a b y n : ℕ} (hs : M.stopped = false)
    (h : P[M.pc]? = some (.less a b y n)) :
    machineStep P O ω M = updJ M (if M.realReg a < M.realReg b then y else n) := by
  simp [machineStep, hs, h, updJ]

theorem st_natLess {a b y n : ℕ} (hs : M.stopped = false)
    (h : P[M.pc]? = some (.natLess a b y n)) :
    machineStep P O ω M = updJ M (if M.natReg a < M.natReg b then y else n) := by
  simp [machineStep, hs, h, updJ]

theorem st_gaussian {dst : ℕ} (hs : M.stopped = false)
    (h : P[M.pc]? = some (.gaussian dst)) :
    machineStep P O ω M = {M with
      pc := M.pc + 1, operations := M.operations + 1,
      cursor := M.cursor + 1, realReg := Function.update M.realReg dst (ω M.cursor)} := by
  simp [machineStep, hs, h]

theorem st_query {addr dst g : ℕ} (hs : M.stopped = false)
    (h : P[M.pc]? = some (.query addr dst g)) :
    machineStep P O ω M = {M with
      pc := M.pc + 1, operations := M.operations + 2 * d + 1,
      history := M.history ++ [⟨readVector M addr, O M.history (readVector M addr)⟩],
      realReg := fun j => if h : M.natReg g ≤ j ∧ j < M.natReg g + d
              then (O M.history (readVector M addr)).grad ⟨j - M.natReg g, by omega⟩
              else Function.update M.realReg dst (O M.history (readVector M addr)).val j} := by
  simp [machineStep, hs, h]

theorem st_halt {ell addr : ℕ} (hs : M.stopped = false)
    (h : P[M.pc]? = some (.halt ell addr)) :
    machineStep P O ω M = {M with
      pc := M.pc + 1, operations := M.operations + d + 2,
      stopped := true, output := some (M.realReg ell, readVector M addr)} := by
  simp [machineStep, hs, h]

theorem st_stopped (hs : M.stopped = true) : machineStep P O ω M = M := by
  simp [machineStep, hs]

end steps

def Ex (P : Program) (O : Oracle d) (ω : Tape) (M : MachineState d) (j : ℕ)
    (M' : MachineState d) : Prop :=
  (machineStep P O ω)^[j] M = M'

section ex
variable {P : Program} {O : Oracle d} {ω : Tape} {M M₁ M₂ : MachineState d}

theorem Ex.zero : Ex P O ω M 0 M := rfl

theorem Ex.cons {j : ℕ} (h₁ : machineStep P O ω M = M₁) (h₂ : Ex P O ω M₁ j M₂) :
    Ex P O ω M (j + 1) M₂ := by
  unfold Ex at *; rw [Function.iterate_succ_apply, h₁, h₂]

theorem Ex.one (h₁ : machineStep P O ω M = M₁) : Ex P O ω M 1 M₁ := Ex.cons h₁ Ex.zero

theorem Ex.trans {a b : ℕ} (h₁ : Ex P O ω M a M₁) (h₂ : Ex P O ω M₁ b M₂) :
    Ex P O ω M (a + b) M₂ := by
  unfold Ex at *; rw [Nat.add_comm, Function.iterate_add_apply, h₁, h₂]

end ex

structure Fr (lr ln : ℕ) (M M' : MachineState d) : Prop where
  r : ∀ x, x < lr ∨ QPB ≤ x → M'.realReg x = M.realReg x
  n : ∀ i, i < ln ∨ rB ≤ i → M'.natReg i = M.natReg i
  cursor : M'.cursor = M.cursor
  history : M'.history = M.history
  stopped : M'.stopped = false
  fault : M'.fault = false

section fr
variable {lr ln : ℕ} {M M₁ M₂ : MachineState d}

theorem Fr.refl (hs : M.stopped = false) (hf : M.fault = false) : Fr lr ln M M :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, rfl, rfl, hs, hf⟩

theorem Fr.trans (h₁ : Fr lr ln M M₁) (h₂ : Fr lr ln M₁ M₂) : Fr lr ln M M₂ :=
  ⟨fun x hx => (h₂.r x hx).trans (h₁.r x hx), fun i hi => (h₂.n i hi).trans (h₁.n i hi),
    h₂.cursor.trans h₁.cursor, h₂.history.trans h₁.history, h₂.stopped, h₂.fault⟩

theorem Fr.mono {lr' ln' : ℕ} (h : Fr lr ln M M₁) (h1 : lr' ≤ lr) (h2 : ln' ≤ ln) :
    Fr lr' ln' M M₁ :=
  ⟨fun x hx => h.r x (by omega), fun i hi => h.n i (by omega), h.cursor, h.history,
    h.stopped, h.fault⟩

theorem Fr.updR (h : Fr lr ln M M₁) {dst : ℕ} (h1 : lr ≤ dst) (h2 : dst < QPB) (v : ℝ) :
    Fr lr ln M (updR M₁ dst v) :=
  ⟨fun x hx => by
      simp only [updR_realReg]
      rw [Function.update_of_ne (by omega)]; exact h.r x hx,
    h.n, h.cursor, h.history, h.stopped, h.fault⟩

theorem Fr.updN (h : Fr lr ln M M₁) {dst : ℕ} (h1 : ln ≤ dst) (h2 : dst < rB) (v : ℕ) :
    Fr lr ln M (updN M₁ dst v) :=
  ⟨h.r, fun i hi => by
      simp only [updN_natReg]
      rw [Function.update_of_ne (by omega)]; exact h.n i hi,
    h.cursor, h.history, h.stopped, h.fault⟩

theorem Fr.updJ (h : Fr lr ln M M₁) (p : ℕ) : Fr lr ln M (updJ M₁ p) :=
  ⟨h.r, h.n, h.cursor, h.history, h.stopped, h.fault⟩

theorem _root_.NSI.Rel.fr {σ : HState d} (hR : Rel σ M) (h : Fr lr ln M M₁) (h1 : NR ≤ lr) (h2 : NN ≤ ln) :
    Rel σ M₁ where
  r x := (h.r x (Or.inl (by have := x.isLt; omega))).trans (hR.r x)
  n i := (h.n i (Or.inl (by have := i.isLt; omega))).trans (hR.n i)
  qp j hj := (h.r _ (Or.inr (by omega))).trans (hR.qp j hj)
  qg j hj := (h.r _ (Or.inr (by omega))).trans (hR.qg j hj)
  arr A i := (h.r _ (Or.inr (by omega))).trans (hR.arr A i)
  rB := (h.n _ (Or.inr le_rfl)).trans hR.rB
  rD := (h.n _ (Or.inr (by decide))).trans hR.rD
  rZ := (h.n _ (Or.inr (by decide))).trans hR.rZ
  rQP := (h.n _ (Or.inr (by decide))).trans hR.rQP
  rQG := (h.n _ (Or.inr (by decide))).trans hR.rQG
  rOne := (h.n _ (Or.inr (by decide))).trans hR.rOne
  cursor := h.cursor.trans hR.cursor
  history := h.history.trans hR.history
  fault := h.fault
  stopped := h.stopped

end fr

end NSI.Comp
end

section
open NondualStable.Optimization

namespace NSI.Comp

variable {d : ℕ}

theorem RE.compile_length (e : RE) : ∀ k b, (RE.compile e k b).length = e.len := by
  induction e with
  | ite e₁ e₂ e₃ e₄ ih₁ ih₂ ih₃ ih₄ =>
    intro k b; simp only [RE.compile, RE.len, List.length_append, ih₁, ih₂, ih₃, ih₄,
      List.length_cons, List.length_nil]; omega
  | add e₁ e₂ ih₁ ih₂ => intro k b; simp only [RE.compile, RE.len, List.length_append, ih₁, ih₂,
      List.length_cons, List.length_nil]
  | sub e₁ e₂ ih₁ ih₂ => intro k b; simp only [RE.compile, RE.len, List.length_append, ih₁, ih₂,
      List.length_cons, List.length_nil]
  | mul e₁ e₂ ih₁ ih₂ => intro k b; simp only [RE.compile, RE.len, List.length_append, ih₁, ih₂,
      List.length_cons, List.length_nil]
  | div e₁ e₂ ih₁ ih₂ => intro k b; simp only [RE.compile, RE.len, List.length_append, ih₁, ih₂,
      List.length_cons, List.length_nil]
  | pow e n m ih => intro k b; simp only [RE.compile, RE.len, List.length_append, ih,
      List.length_cons, List.length_nil]
  | log e ih => intro k b; simp only [RE.compile, RE.len, List.length_append, ih,
      List.length_cons, List.length_nil]
  | _ => intro k b; rfl

theorem NE.compile_length (e : NE) : ∀ k, (NE.compile e k).length = e.len := by
  induction e with
  | add e₁ e₂ ih₁ ih₂ => intro k; simp only [NE.compile, NE.len, List.length_append, ih₁, ih₂,
      List.length_cons, List.length_nil]
  | sub e₁ e₂ ih₁ ih₂ => intro k; simp only [NE.compile, NE.len, List.length_append, ih₁, ih₂,
      List.length_cons, List.length_nil]
  | _ => intro k; rfl

theorem addrArr_length (A : Fin NA) (i j : Fin NN) : (addrArr A i j).length = 10 := rfl

theorem tR_inj {a b : ℕ} : tR a = tR b ↔ a = b := by simp [tR]
theorem tN_inj {a b : ℕ} : tN a = tN b ↔ a = b := by simp [tN]
theorem tNE_inj {a b : ℕ} : tNE a = tNE b ↔ a = b := by simp [tNE]
theorem tR_lt_QPB {k : ℕ} (h : k ≤ 63) : tR k < QPB := by simp only [tR, NR, QPB]; omega
theorem NR_le_tR (k : ℕ) : NR ≤ tR k := by simp only [tR, NR]; omega
theorem tR_le_tR {a b : ℕ} (h : a ≤ b) : tR a ≤ tR b := by simp only [tR]; omega
theorem tR_le_QPB (k : ℕ) (h : k ≤ 64) : tR k ≤ QPB := by simp only [tR, NR, QPB]; omega
theorem tNE_lt_rB {k : ℕ} (h : k ≤ 29) : tNE k < rB := by simp only [tNE, NN, rB]; omega
theorem NN_le_tNE (k : ℕ) : NN ≤ tNE k := by simp only [tNE, NN]; omega
theorem tNE_le_tNE {a b : ℕ} (h : a ≤ b) : tNE a ≤ tNE b := by simp only [tNE]; omega
theorem fin_ne_tR (x : Fin NR) (k : ℕ) : (x : ℕ) ≠ tR k := by
  have := x.isLt; simp only [tR, NR] at *; omega
theorem fin_ne_tN (x : Fin NN) (k : ℕ) : (x : ℕ) ≠ tN k := by
  have := x.isLt; simp only [tN, NN] at *; omega
theorem fin_ne_tNE (x : Fin NN) (k : ℕ) : (x : ℕ) ≠ tNE k := by
  have := x.isLt; simp only [tNE, NN] at *; omega
theorem NN_le_tN (k : ℕ) : NN ≤ tN k := by simp only [tN]; omega
theorem tN_lt_rB {k : ℕ} (h : k ≤ 31) : tN k < rB := by simp only [tN, NN, rB]; omega
theorem tR_ne_succ (k : ℕ) : tR k ≠ tR (k + 1) := by simp only [tR]; omega
theorem tR_ne_succ2 (k : ℕ) : tR k ≠ tR (k + 2) := by simp only [tR]; omega
theorem tR_succ_ne_succ2 (k : ℕ) : tR (k + 1) ≠ tR (k + 2) := by simp only [tR]; omega

section run
variable {P : Program} {O : Oracle d} {ω : Tape}

theorem st_dbl {M : MachineState d} {t : ℕ} (hs : M.stopped = false)
    (h : P[M.pc]? = some (.natAdd t t t)) :
    machineStep P O ω M = updN M t (2 * M.natReg t) := by
  rw [st_natAdd hs h, two_mul]

theorem addr_run {A : Fin NA} {i j : Fin NN} {p : ℕ} {M : MachineState d}
    (hP : CodeAt' P p (addrArr A i j)) (hpc : M.pc = p) (hs : M.stopped = false)
    (hf : M.fault = false) :
    ∃ M', Ex P O ω M 10 M' ∧ Fr QPB NN M M' ∧ M'.pc = p + 10 ∧
      M'.operations = M.operations + 10 ∧
      M'.natReg (tN 0) = 64 * (M.natReg i + M.natReg j) + M.natReg rB + A := by
  unfold addrArr at hP
  refine ⟨_, Ex.cons (st_natAdd hs (fetch hP 0 rfl (by omega)))
    (Ex.cons (st_dbl (by simpa using hs) (fetch hP 1 rfl (by simp; omega)))
    (Ex.cons (st_dbl (by simpa using hs) (fetch hP 2 rfl (by simp; omega)))
    (Ex.cons (st_dbl (by simpa using hs) (fetch hP 3 rfl (by simp; omega)))
    (Ex.cons (st_dbl (by simpa using hs) (fetch hP 4 rfl (by simp; omega)))
    (Ex.cons (st_dbl (by simpa using hs) (fetch hP 5 rfl (by simp; omega)))
    (Ex.cons (st_dbl (by simpa using hs) (fetch hP 6 rfl (by simp; omega)))
    (Ex.cons (st_natAdd (by simpa using hs) (fetch hP 7 rfl (by simp; omega)))
    (Ex.cons (st_natConst (by simpa using hs) (fetch hP 8 rfl (by simp; omega)))
    (Ex.cons (st_natAdd (by simpa using hs) (fetch hP 9 rfl (by simp; omega)))
      Ex.zero))))))))), ?_, ?_, ?_, ?_⟩
  · have F : Fr QPB NN M M := Fr.refl hs hf
    have h0 : NN ≤ tN 0 := by simp [tN]
    have h1 : tN 0 < rB := by simp [tN, NN, rB]
    have h1' : NN ≤ tN 1 := by simp [tN]
    have h2 : tN 1 < rB := by simp [tN, NN, rB]
    exact ((((((((((F.updN h0 h1 _).updN h0 h1 _).updN h0 h1 _).updN h0 h1 _).updN h0 h1 _).updN
      h0 h1 _).updN h0 h1 _).updN h0 h1 _).updN h1' h2 _).updN h0 h1 _)
  · simp; omega
  · simp
  · have e1 : tN 0 ≠ tN 1 := by simp [tN]
    have e2 : (rB : ℕ) ≠ tN 0 := by simp [tN, NN, rB]
    simp [Function.update_apply, e1, e2]
    ring

theorem st_less_t {M : MachineState d} {a b y n : ℕ} (hs : M.stopped = false)
    (h : P[M.pc]? = some (.less a b y n)) (hc : M.realReg a < M.realReg b) :
    machineStep P O ω M = updJ M y := by rw [st_less hs h, if_pos hc]

theorem st_less_f {M : MachineState d} {a b y n : ℕ} (hs : M.stopped = false)
    (h : P[M.pc]? = some (.less a b y n)) (hc : ¬ M.realReg a < M.realReg b) :
    machineStep P O ω M = updJ M n := by rw [st_less hs h, if_neg hc]

theorem st_natLess_t {M : MachineState d} {a b y n : ℕ} (hs : M.stopped = false)
    (h : P[M.pc]? = some (.natLess a b y n)) (hc : M.natReg a < M.natReg b) :
    machineStep P O ω M = updJ M y := by rw [st_natLess hs h, if_pos hc]

theorem st_natLess_f {M : MachineState d} {a b y n : ℕ} (hs : M.stopped = false)
    (h : P[M.pc]? = some (.natLess a b y n)) (hc : ¬ M.natReg a < M.natReg b) :
    machineStep P O ω M = updJ M n := by rw [st_natLess hs h, if_neg hc]

def REok (P : Program) (O : Oracle d) (ω : Tape) (e : RE) : Prop :=
  ∀ (k b : ℕ) (σ : HState d) (M : MachineState d),
    CodeAt' P b (e.compile k b) → k + e.depth ≤ 63 → Rel σ M → M.pc = b →
    ∃ j M', Ex P O ω M j M' ∧ j ≤ e.len ∧ Fr (tR k) NN M M' ∧ M'.pc = b + e.len ∧
      M'.operations = M.operations + j ∧ M'.realReg (tR k) = e.eval σ

theorem two_run {e₁ e₂ : RE} (h₁ : REok P O ω e₁) (h₂ : REok P O ω e₂) {k b : ℕ}
    {σ : HState d} {M : MachineState d}
    (hP : CodeAt' P b (RE.compile e₁ k b ++ RE.compile e₂ (k + 1) (b + e₁.len)))
    (hk1 : k + e₁.depth ≤ 63) (hk2 : k + 1 + e₂.depth ≤ 63) (hR : Rel σ M) (hpc : M.pc = b) :
    ∃ j M', Ex P O ω M j M' ∧ j ≤ e₁.len + e₂.len ∧ Fr (tR k) NN M M' ∧
      M'.pc = b + e₁.len + e₂.len ∧ M'.operations = M.operations + j ∧
      M'.realReg (tR k) = e₁.eval σ ∧ M'.realReg (tR (k + 1)) = e₂.eval σ := by
  obtain ⟨j₁, M₁, x₁, hj₁, F₁, pc₁, op₁, v₁⟩ := h₁ k b σ M hP.left hk1 hR hpc
  have hR₁ : Rel σ M₁ := hR.fr F₁ (NR_le_tR k) le_rfl
  obtain ⟨j₂, M₂, x₂, hj₂, F₂, pc₂, op₂, v₂⟩ :=
    h₂ (k + 1) (b + e₁.len) σ M₁ (hP.right' (by rw [RE.compile_length])) hk2 hR₁ pc₁
  refine ⟨j₁ + j₂, M₂, x₁.trans x₂, by omega, F₁.trans (F₂.mono (tR_le_tR (by omega)) le_rfl),
    pc₂, by rw [op₂, op₁, Nat.add_assoc], ?_, v₂⟩
  rw [F₂.r _ (Or.inl (by simp [tR])), v₁]

theorem re_run (e : RE) : REok P O ω e := by
  induction e with
  | var x =>
    intro k b σ M hP hk hR hpc
    change k + 0 ≤ 63 at hk
    simp only [RE.compile] at hP
    refine ⟨_, _, Ex.cons (st_const hR.stopped (fetch hP 0 rfl (by omega)))
      (Ex.one (st_add hR.stopped (fetch hP 1 rfl (by simp [hpc])))), by simp [RE.len],
      ((Fr.refl hR.stopped hR.fault).updR le_rfl (tR_lt_QPB (by omega)) _).updR le_rfl
        (tR_lt_QPB (by omega)) _, by simp [RE.len, hpc], by simp, ?_⟩
    simp [RE.eval, Function.update_apply, fin_ne_tR, hR.r x]
  | arr A i j =>
    intro k b σ M hP hk hR hpc
    change k + 0 ≤ 63 at hk
    simp only [RE.compile] at hP
    obtain ⟨M₁, x₁, F₁, pc₁, op₁, v₁⟩ :=
      addr_run (O := O) (ω := ω) hP.left hpc hR.stopped hR.fault
    refine ⟨_, _, x₁.trans (Ex.one (st_load F₁.stopped
        (fetch hP.right 0 rfl (by simp [pc₁, addrArr_length])))),
      by simp [RE.len], (F₁.mono (tR_le_QPB k (by omega)) le_rfl).updR le_rfl
        (tR_lt_QPB (by omega)) _,
      by simp [pc₁, RE.len], by simp only [updR_ops, op₁], ?_⟩
    simp only [updR_realReg, Function.update_self, v₁, RE.eval]
    rw [F₁.r _ (Or.inr (by rw [hR.rB]; omega)), ← hR.arr A, hR.n i, hR.n j, hR.rB]
    congr 1; simp only [NA]; ring
  | qp i =>
    intro k b σ M hP hk hR hpc
    change k + 0 ≤ 63 at hk
    simp only [RE.compile] at hP
    have hs := hR.stopped
    have F := Fr.refl (lr := tR k) (ln := NN) hs hR.fault
    by_cases h : σ.n i < d
    · have c1 : M.natReg i < M.natReg rD := by rw [hR.n, hR.rD]; exact h
      refine ⟨_, _, Ex.cons (st_natLess_t hs (fetch hP 0 rfl (by omega)) c1)
        (Ex.cons (st_natAdd hs (fetch hP 1 rfl rfl))
        (Ex.cons (st_load hs (fetch hP 2 rfl rfl))
        (Ex.one (st_jump hs (fetch hP 3 rfl rfl))))), by simp [RE.len],
        ((F.updJ _).updN (NN_le_tN 0) (tN_lt_rB (by omega)) _).updR le_rfl
          (tR_lt_QPB (by omega)) _ |>.updJ _,
        by simp [RE.len], by simp only [updJ_ops, updR_ops, updN_ops], ?_⟩
      simp [RE.eval, h, hR.rQP, hR.n, hR.qp _ h]
    · have c1 : ¬ M.natReg i < M.natReg rD := by rw [hR.n, hR.rD]; exact h
      refine ⟨_, _, Ex.cons (st_natLess_f hs (fetch hP 0 rfl (by omega)) c1)
        (Ex.one (st_const hs (fetch hP 4 rfl rfl))), by simp [RE.len],
        (F.updJ _).updR le_rfl (tR_lt_QPB (by omega)) _,
        by simp [RE.len], by simp only [updR_ops, updJ_ops], ?_⟩
      simp [RE.eval, h]
  | qg i =>
    intro k b σ M hP hk hR hpc
    change k + 0 ≤ 63 at hk
    simp only [RE.compile] at hP
    have hs := hR.stopped
    have F := Fr.refl (lr := tR k) (ln := NN) hs hR.fault
    by_cases h : σ.n i < d
    · have c1 : M.natReg i < M.natReg rD := by rw [hR.n, hR.rD]; exact h
      refine ⟨_, _, Ex.cons (st_natLess_t hs (fetch hP 0 rfl (by omega)) c1)
        (Ex.cons (st_natAdd hs (fetch hP 1 rfl rfl))
        (Ex.cons (st_load hs (fetch hP 2 rfl rfl))
        (Ex.one (st_jump hs (fetch hP 3 rfl rfl))))), by simp [RE.len],
        ((F.updJ _).updN (NN_le_tN 0) (tN_lt_rB (by omega)) _).updR le_rfl
          (tR_lt_QPB (by omega)) _ |>.updJ _,
        by simp [RE.len], by simp only [updJ_ops, updR_ops, updN_ops], ?_⟩
      simp [RE.eval, h, hR.rQG, hR.n, hR.qg _ h]
    · have c1 : ¬ M.natReg i < M.natReg rD := by rw [hR.n, hR.rD]; exact h
      refine ⟨_, _, Ex.cons (st_natLess_f hs (fetch hP 0 rfl (by omega)) c1)
        (Ex.one (st_const hs (fetch hP 4 rfl rfl))), by simp [RE.len],
        (F.updJ _).updR le_rfl (tR_lt_QPB (by omega)) _,
        by simp [RE.len], by simp only [updR_ops, updJ_ops], ?_⟩
      simp [RE.eval, h]
  | const c =>
    intro k b σ M hP hk hR hpc
    change k + 0 ≤ 63 at hk
    simp only [RE.compile] at hP
    refine ⟨_, _, Ex.one (st_const hR.stopped (fetch hP 0 rfl (by omega))), by simp [RE.len],
      (Fr.refl hR.stopped hR.fault).updR le_rfl (tR_lt_QPB (by omega)) _,
      by simp [RE.len, hpc], by simp, ?_⟩
    simp [RE.eval]
  | ofNat i =>
    intro k b σ M hP hk hR hpc
    change k + 0 ≤ 63 at hk
    simp only [RE.compile] at hP
    refine ⟨_, _, Ex.one (st_ofNat hR.stopped (fetch hP 0 rfl (by omega))), by simp [RE.len],
      (Fr.refl hR.stopped hR.fault).updR le_rfl (tR_lt_QPB (by omega)) _,
      by simp [RE.len, hpc], by simp, ?_⟩
    simp [RE.eval, hR.n]
  | add e₁ e₂ ih₁ ih₂ =>
    intro k b σ M hP hk hR hpc
    simp only [RE.depth] at hk
    simp only [RE.compile, RE.compile_length] at hP
    obtain ⟨j, M₂, x, hj, F, pc₂, op₂, v₁, v₂⟩ :=
      two_run ih₁ ih₂ hP.left (by omega) (by omega) hR hpc
    refine ⟨_, _, x.trans (Ex.one (st_add F.stopped (fetch hP.right 0 rfl
        (by simp [pc₂, RE.compile_length]; omega)))), by simp only [RE.len]; omega,
      F.updR le_rfl (tR_lt_QPB (by omega)) _, by simp only [updR_pc, pc₂, RE.len]; omega,
      by simp only [updR_ops, op₂]; omega, ?_⟩
    simp [RE.eval, v₁, v₂]
  | sub e₁ e₂ ih₁ ih₂ =>
    intro k b σ M hP hk hR hpc
    simp only [RE.depth] at hk
    simp only [RE.compile, RE.compile_length] at hP
    obtain ⟨j, M₂, x, hj, F, pc₂, op₂, v₁, v₂⟩ :=
      two_run ih₁ ih₂ hP.left (by omega) (by omega) hR hpc
    refine ⟨_, _, x.trans (Ex.one (st_sub F.stopped (fetch hP.right 0 rfl
        (by simp [pc₂, RE.compile_length]; omega)))), by simp only [RE.len]; omega,
      F.updR le_rfl (tR_lt_QPB (by omega)) _, by simp only [updR_pc, pc₂, RE.len]; omega,
      by simp only [updR_ops, op₂]; omega, ?_⟩
    simp [RE.eval, v₁, v₂]
  | mul e₁ e₂ ih₁ ih₂ =>
    intro k b σ M hP hk hR hpc
    simp only [RE.depth] at hk
    simp only [RE.compile, RE.compile_length] at hP
    obtain ⟨j, M₂, x, hj, F, pc₂, op₂, v₁, v₂⟩ :=
      two_run ih₁ ih₂ hP.left (by omega) (by omega) hR hpc
    refine ⟨_, _, x.trans (Ex.one (st_mul F.stopped (fetch hP.right 0 rfl
        (by simp [pc₂, RE.compile_length]; omega)))), by simp only [RE.len]; omega,
      F.updR le_rfl (tR_lt_QPB (by omega)) _, by simp only [updR_pc, pc₂, RE.len]; omega,
      by simp only [updR_ops, op₂]; omega, ?_⟩
    simp [RE.eval, v₁, v₂]
  | div e₁ e₂ ih₁ ih₂ =>
    intro k b σ M hP hk hR hpc
    simp only [RE.depth] at hk
    simp only [RE.compile, RE.compile_length] at hP
    obtain ⟨j, M₂, x, hj, F, pc₂, op₂, v₁, v₂⟩ :=
      two_run ih₁ ih₂ hP.left (by omega) (by omega) hR hpc
    have hQ := hP.right
    simp only [List.length_append, RE.compile_length, ← Nat.add_assoc] at hQ
    have hs := F.stopped
    have F' := F.updR (tR_le_tR (show k ≤ k + 2 by omega)) (tR_lt_QPB (show k + 2 ≤ 63 by omega)) 0
    rcases lt_trichotomy (RE.eval σ e₂) 0 with hneg | hzero | hpos
    · refine ⟨_, _, x.trans (Ex.cons (st_const hs (fetch hQ 0 rfl (by simp [pc₂])))
        (Ex.cons (st_less_t hs (fetch hQ 1 rfl (by simp [pc₂]))
          (by simp [Function.update_apply, tR_inj, v₂, hneg]))
        (Ex.cons (st_div hs (fetch hQ 3 rfl rfl)
          (by simp [Function.update_apply, tR_inj, v₂, hneg.ne]))
        (Ex.one (st_jump hs (fetch hQ 4 rfl rfl)))))), by simp only [RE.len]; omega,
        (F'.updJ _).updR le_rfl (tR_lt_QPB (by omega)) _ |>.updJ _,
        by simp only [updJ_pc, RE.len]; omega,
        by simp only [updJ_ops, updR_ops, op₂]; omega, ?_⟩
      simp [RE.eval, Function.update_apply, tR_inj, v₁, v₂]
    · refine ⟨_, _, x.trans (Ex.cons (st_const hs (fetch hQ 0 rfl (by simp [pc₂])))
        (Ex.cons (st_less_f hs (fetch hQ 1 rfl (by simp [pc₂]))
          (by simp [Function.update_apply, tR_inj, v₂, hzero]))
        (Ex.cons (st_less_f hs (fetch hQ 2 rfl rfl)
          (by simp [Function.update_apply, tR_inj, v₂, hzero]))
        (Ex.one (st_const hs (fetch hQ 5 rfl rfl)))))), by simp only [RE.len]; omega,
        ((F'.updJ _).updJ _).updR le_rfl (tR_lt_QPB (by omega)) _,
        by simp only [updR_pc, updJ_pc, RE.len]; omega,
        by simp only [updJ_ops, updR_ops, op₂]; omega, ?_⟩
      simp [RE.eval, hzero]
    · refine ⟨_, _, x.trans (Ex.cons (st_const hs (fetch hQ 0 rfl (by simp [pc₂])))
        (Ex.cons (st_less_f hs (fetch hQ 1 rfl (by simp [pc₂]))
          (by simp [Function.update_apply, tR_inj, v₂, hpos.le]))
        (Ex.cons (st_less_t hs (fetch hQ 2 rfl rfl)
          (by simp [Function.update_apply, tR_inj, v₂, hpos]))
        (Ex.cons (st_div hs (fetch hQ 3 rfl rfl)
          (by simp [Function.update_apply, tR_inj, v₂, hpos.ne']))
        (Ex.one (st_jump hs (fetch hQ 4 rfl rfl))))))), by simp only [RE.len]; omega,
        ((F'.updJ _).updJ _).updR le_rfl (tR_lt_QPB (by omega)) _ |>.updJ _,
        by simp only [updJ_pc, RE.len]; omega,
        by simp only [updJ_ops, updR_ops, op₂]; omega, ?_⟩
      simp [RE.eval, Function.update_apply, tR_inj, v₁, v₂]
  | pow e num den ih =>
    intro k b σ M hP hk hR hpc
    simp only [RE.depth] at hk
    simp only [RE.compile, RE.compile_length] at hP
    obtain ⟨j, M₁, x, hj, F, pc₁, op₁, v₁⟩ := ih k b σ M hP.left (by omega) hR hpc
    have hQ := hP.right
    simp only [RE.compile_length] at hQ
    have hs := F.stopped
    have hZ : M₁.natReg rZ = 0 := (F.n _ (Or.inr (by decide))).trans hR.rZ
    have hden : M₁.natReg den = σ.n den := (F.n _ (Or.inl den.isLt)).trans (hR.n den)
    have hnum : M₁.natReg num = σ.n num := (F.n _ (Or.inl num.isLt)).trans (hR.n num)
    by_cases h0 : σ.n den = 0
    · refine ⟨_, _, x.trans (Ex.cons (st_natLess_f hs (fetch hQ 0 rfl (by simp [pc₁]))
          (by simp [hZ, hden, h0]))
        (Ex.one (st_const hs (fetch hQ 6 rfl rfl)))), by simp only [RE.len]; omega,
        (F.updJ _).updR le_rfl (tR_lt_QPB (by omega)) _,
        by simp only [updR_pc, updJ_pc, RE.len]; omega,
        by simp only [updJ_ops, updR_ops, op₁]; omega, ?_⟩
      simp [RE.eval, powG, h0]
    · have F' := (F.updJ (b + e.len + 1)).updR (tR_le_tR (show k ≤ k + 1 by omega))
        (tR_lt_QPB (show k + 1 ≤ 63 by omega)) 0
      by_cases hneg : RE.eval σ e < 0
      · refine ⟨_, _, x.trans (Ex.cons (st_natLess_t hs (fetch hQ 0 rfl (by simp [pc₁]))
            (by simp [hZ, hden]; omega))
          (Ex.cons (st_const hs (fetch hQ 1 rfl rfl))
          (Ex.cons (st_less_t hs (fetch hQ 2 rfl rfl)
            (by simp [Function.update_apply, tR_inj, v₁, hneg]))
          (Ex.cons (st_const hs (fetch hQ 3 rfl rfl))
          (Ex.cons (st_power hs (fetch hQ 4 rfl rfl) (by simp [hden, h0]) (by simp))
          (Ex.one (st_jump hs (fetch hQ 5 rfl rfl)))))))), by simp only [RE.len]; omega,
          ((F'.updJ _).updR le_rfl (tR_lt_QPB (by omega)) _).updR le_rfl
            (tR_lt_QPB (by omega)) _ |>.updJ _,
          by simp only [updR_pc, updJ_pc, RE.len]; omega,
          by simp only [updJ_ops, updR_ops, op₁]; omega, ?_⟩
        simp [RE.eval, powG, h0, hden, hnum, max_eq_right hneg.le]
      · refine ⟨_, _, x.trans (Ex.cons (st_natLess_t hs (fetch hQ 0 rfl (by simp [pc₁]))
            (by simp [hZ, hden]; omega))
          (Ex.cons (st_const hs (fetch hQ 1 rfl rfl))
          (Ex.cons (st_less_f hs (fetch hQ 2 rfl rfl)
            (by simp [Function.update_apply, tR_inj, v₁, hneg]))
          (Ex.cons (st_power hs (fetch hQ 4 rfl rfl) (by simp [hden, h0])
            (by simp [Function.update_apply, tR_inj, v₁]; linarith))
          (Ex.one (st_jump hs (fetch hQ 5 rfl rfl))))))), by simp only [RE.len]; omega,
          ((F'.updJ _).updR le_rfl (tR_lt_QPB (by omega)) _ |>.updJ _),
          by simp only [updR_pc, updJ_pc, RE.len]; omega,
          by simp only [updJ_ops, updR_ops, op₁]; omega, ?_⟩
        simp [RE.eval, powG, h0, hden, hnum, Function.update_apply, tR_inj, v₁,
          max_eq_left (not_lt.1 hneg)]
  | log e ih =>
    intro k b σ M hP hk hR hpc
    simp only [RE.depth] at hk
    simp only [RE.compile, RE.compile_length] at hP
    obtain ⟨j, M₁, x, hj, F, pc₁, op₁, v₁⟩ := ih k b σ M hP.left (by omega) hR hpc
    have hQ := hP.right
    simp only [RE.compile_length] at hQ
    have hs := F.stopped
    have F' := F.updR (tR_le_tR (show k ≤ k + 1 by omega))
        (tR_lt_QPB (show k + 1 ≤ 63 by omega)) 0
    by_cases hpos : 0 < RE.eval σ e
    · refine ⟨_, _, x.trans (Ex.cons (st_const hs (fetch hQ 0 rfl (by simp [pc₁])))
          (Ex.cons (st_less_t hs (fetch hQ 1 rfl (by simp [pc₁]))
            (by simp [Function.update_apply, tR_inj, v₁, hpos]))
          (Ex.cons (st_log hs (fetch hQ 2 rfl rfl)
            (by simp [Function.update_apply, tR_inj, v₁, hpos]))
          (Ex.one (st_jump hs (fetch hQ 3 rfl rfl)))))), by simp only [RE.len]; omega,
          (F'.updJ _).updR le_rfl (tR_lt_QPB (by omega)) _ |>.updJ _,
          by simp only [updJ_pc, RE.len]; omega,
          by simp only [updJ_ops, updR_ops, op₁]; omega, ?_⟩
      simp [RE.eval, logG, hpos, Function.update_apply, tR_inj, v₁]
    · refine ⟨_, _, x.trans (Ex.cons (st_const hs (fetch hQ 0 rfl (by simp [pc₁])))
          (Ex.cons (st_less_f hs (fetch hQ 1 rfl (by simp [pc₁]))
            (by simp [Function.update_apply, tR_inj, v₁, hpos]))
          (Ex.one (st_const hs (fetch hQ 4 rfl rfl))))), by simp only [RE.len]; omega,
          (F'.updJ _).updR le_rfl (tR_lt_QPB (by omega)) _,
          by simp only [updR_pc, updJ_pc, RE.len]; omega,
          by simp only [updJ_ops, updR_ops, op₁]; omega, ?_⟩
      simp [RE.eval, logG, hpos]
  | ite e₁ e₂ e₃ e₄ ih₁ ih₂ ih₃ ih₄ =>
    intro k b σ M hP hk hR hpc
    simp only [RE.depth] at hk
    simp only [RE.compile, RE.compile_length] at hP
    obtain ⟨j, M₂, x, hj, F, pc₂, op₂, v₁, v₂⟩ :=
      two_run ih₁ ih₂ hP.left.left.left.left (by omega) (by omega) hR hpc
    have hL := hP.left.left.left.right
    simp only [List.length_append, RE.compile_length, ← Nat.add_assoc] at hL
    have hs := F.stopped
    by_cases hc : RE.eval σ e₁ < RE.eval σ e₂
    · have F₃ := F.updJ (b + e₁.len + e₂.len + 1)
      obtain ⟨j₃, M₄, x₃, hj₃, F₄, pc₄, op₄, v₄⟩ := ih₃ k (b + e₁.len + e₂.len + 1) σ _
        (hP.left.left.right' (by simp only [List.length_append, RE.compile_length,
          List.length_cons, List.length_nil]; omega)) (by omega)
        (hR.fr F₃ (NR_le_tR k) le_rfl) rfl
      have hJ := hP.left.right
      simp only [List.length_append, RE.compile_length, List.length_cons, List.length_nil,
        ← Nat.add_assoc] at hJ
      refine ⟨_, _, (x.trans (Ex.cons (st_less_t hs (fetch hL 0 rfl (by simp [pc₂]))
          (by rw [v₁, v₂]; exact hc)) x₃)).trans
          (Ex.one (st_jump F₄.stopped (fetch hJ 0 rfl (by rw [pc₄]; omega)))),
        by simp only [RE.len]; omega, (F₃.trans F₄).updJ _,
        by simp only [updJ_pc, RE.len]; omega,
        by simp only [updJ_ops, op₄]; omega, ?_⟩
      simp only [updJ_realReg, v₄, RE.eval, if_pos hc]
    · have F₃ := F.updJ (b + e₁.len + e₂.len + 1 + e₃.len + 1)
      obtain ⟨j₄, M₄, x₄, hj₄, F₄, pc₄, op₄, v₄⟩ :=
        ih₄ k (b + e₁.len + e₂.len + 1 + e₃.len + 1) σ _
        (hP.right' (by simp only [List.length_append, RE.compile_length,
          List.length_cons, List.length_nil]; omega)) (by omega)
        (hR.fr F₃ (NR_le_tR k) le_rfl) rfl
      refine ⟨_, _, x.trans (Ex.cons (st_less_f hs (fetch hL 0 rfl (by simp [pc₂]))
          (by rw [v₁, v₂]; exact hc)) x₄),
        by simp only [RE.len]; omega, F₃.trans F₄,
        by rw [pc₄]; simp only [RE.len]; omega,
        by simp only [op₄, updJ_ops]; omega, ?_⟩
      simp only [v₄, RE.eval, if_neg hc]

def NEok (P : Program) (O : Oracle d) (ω : Tape) (e : NE) : Prop :=
  ∀ (k b : ℕ) (σ : HState d) (M : MachineState d),
    CodeAt' P b (e.compile k) → k + e.depth ≤ 29 → Rel σ M → M.pc = b →
    ∃ M', Ex P O ω M e.len M' ∧ Fr QPB (tNE k) M M' ∧ M'.pc = b + e.len ∧
      M'.operations = M.operations + e.len ∧ M'.natReg (tNE k) = e.eval σ

theorem ne_two {e₁ e₂ : NE} (h₁ : NEok P O ω e₁) (h₂ : NEok P O ω e₂) {k b : ℕ}
    {σ : HState d} {M : MachineState d}
    (hP : CodeAt' P b (NE.compile e₁ k ++ NE.compile e₂ (k + 1)))
    (hk1 : k + e₁.depth ≤ 29) (hk2 : k + 1 + e₂.depth ≤ 29) (hR : Rel σ M) (hpc : M.pc = b) :
    ∃ M', Ex P O ω M (e₁.len + e₂.len) M' ∧ Fr QPB (tNE k) M M' ∧
      M'.pc = b + e₁.len + e₂.len ∧ M'.operations = M.operations + (e₁.len + e₂.len) ∧
      M'.natReg (tNE k) = e₁.eval σ ∧ M'.natReg (tNE (k + 1)) = e₂.eval σ := by
  obtain ⟨M₁, x₁, F₁, pc₁, op₁, v₁⟩ := h₁ k b σ M hP.left hk1 hR hpc
  have hR₁ : Rel σ M₁ := hR.fr F₁ (by decide) (NN_le_tNE k)
  obtain ⟨M₂, x₂, F₂, pc₂, op₂, v₂⟩ :=
    h₂ (k + 1) (b + e₁.len) σ M₁ (hP.right' (by rw [NE.compile_length])) hk2 hR₁ pc₁
  refine ⟨M₂, x₁.trans x₂, F₁.trans (F₂.mono le_rfl (tNE_le_tNE (by omega))),
    pc₂, by rw [op₂, op₁, Nat.add_assoc], ?_, v₂⟩
  rw [F₂.n _ (Or.inl (by simp [tNE])), v₁]

theorem ne_run (e : NE) : NEok P O ω e := by
  induction e with
  | var i =>
    intro k b σ M hP hk hR hpc
    change k + 0 ≤ 29 at hk
    simp only [NE.compile] at hP
    refine ⟨_, Ex.one (st_natAdd hR.stopped (fetch hP 0 rfl (by omega))),
      (Fr.refl hR.stopped hR.fault).updN le_rfl (tNE_lt_rB (by omega)) _,
      by simp [NE.len, hpc], by simp [NE.len], ?_⟩
    simp [NE.eval, hR.n, hR.rZ]
  | const c =>
    intro k b σ M hP hk hR hpc
    change k + 0 ≤ 29 at hk
    simp only [NE.compile] at hP
    refine ⟨_, Ex.one (st_natConst hR.stopped (fetch hP 0 rfl (by omega))),
      (Fr.refl hR.stopped hR.fault).updN le_rfl (tNE_lt_rB (by omega)) _,
      by simp [NE.len, hpc], by simp [NE.len], ?_⟩
    simp [NE.eval]
  | add e₁ e₂ ih₁ ih₂ =>
    intro k b σ M hP hk hR hpc
    simp only [NE.depth] at hk
    simp only [NE.compile] at hP
    obtain ⟨M₂, x, F, pc₂, op₂, v₁, v₂⟩ := ne_two ih₁ ih₂ hP.left (by omega) (by omega) hR hpc
    refine ⟨_, x.trans (Ex.one (st_natAdd F.stopped (fetch hP.right 0 rfl
        (by simp [pc₂, NE.compile_length]; omega)))),
      F.updN le_rfl (tNE_lt_rB (by omega)) _, by simp only [updN_pc, pc₂, NE.len]; omega,
      by simp only [updN_ops, op₂, NE.len]; omega, ?_⟩
    simp [NE.eval, v₁, v₂]
  | sub e₁ e₂ ih₁ ih₂ =>
    intro k b σ M hP hk hR hpc
    simp only [NE.depth] at hk
    simp only [NE.compile] at hP
    obtain ⟨M₂, x, F, pc₂, op₂, v₁, v₂⟩ := ne_two ih₁ ih₂ hP.left (by omega) (by omega) hR hpc
    refine ⟨_, x.trans (Ex.one (st_natSub F.stopped (fetch hP.right 0 rfl
        (by simp [pc₂, NE.compile_length]; omega)))),
      F.updN le_rfl (tNE_lt_rB (by omega)) _, by simp only [updN_pc, pc₂, NE.len]; omega,
      by simp only [updN_ops, op₂, NE.len]; omega, ?_⟩
    simp [NE.eval, v₁, v₂]

end run

end NSI.Comp
end

section
open NondualStable.Optimization

namespace NSI.Comp

variable {d : ℕ} {σ : HState d} {M M' : MachineState d}

theorem rel_clock (hR : Rel σ M) (c : ℕ) : Rel {σ with clock := c} M :=
  ⟨hR.r, hR.n, hR.qp, hR.qg, hR.arr, hR.rB, hR.rD, hR.rZ, hR.rQP, hR.rQG, hR.rOne, hR.cursor,
    hR.history, hR.fault, hR.stopped⟩

theorem rel_updJ (hR : Rel σ M) (p : ℕ) : Rel σ (updJ M p) :=
  ⟨hR.r, hR.n, hR.qp, hR.qg, hR.arr, hR.rB, hR.rD, hR.rZ, hR.rQP, hR.rQG, hR.rOne, hR.cursor,
    hR.history, hR.fault, hR.stopped⟩

theorem rel_temp (hR : Rel σ M) {dst : ℕ} (h1 : NR ≤ dst) (h2 : dst < QPB) (v : ℝ) :
    Rel σ (updR M dst v) :=
  hR.fr ((Fr.refl (lr := NR) (ln := NN) hR.stopped hR.fault).updR h1 h2 v) le_rfl le_rfl

theorem rel_setR (hR : Rel σ M) (x : Fin NR) (v : ℝ) (cur c : ℕ)
    (hr : ∀ y, M'.realReg y = Function.update M.realReg x v y) (hn : M'.natReg = M.natReg)
    (hc : M'.cursor = cur) (hh : M'.history = M.history) (hs : M'.stopped = false)
    (hf : M'.fault = false) :
    Rel {σ with r := Function.update σ.r x v, cursor := cur, clock := c} M' where
  r y := by
    rw [hr]
    by_cases h : y = x
    · subst h; simp
    · rw [Function.update_of_ne (Fin.val_injective.ne h)]; dsimp only
      rw [Function.update_of_ne h]; exact hR.r y
  n i := by rw [hn]; exact hR.n i
  qp j hj := by
    rw [hr, Function.update_of_ne (by have := x.isLt; simp only [QPB, NR] at *; omega)]
    exact hR.qp j hj
  qg j hj := by
    rw [hr, Function.update_of_ne (by have := x.isLt; simp only [QPB, NR] at *; omega)]
    exact hR.qg j hj
  arr A i := by
    rw [hr, Function.update_of_ne (by have := x.isLt; simp only [QPB, NR] at *; omega)]
    exact hR.arr A i
  rB := by rw [hn]; exact hR.rB
  rD := by rw [hn]; exact hR.rD
  rZ := by rw [hn]; exact hR.rZ
  rQP := by rw [hn]; exact hR.rQP
  rQG := by rw [hn]; exact hR.rQG
  rOne := by rw [hn]; exact hR.rOne
  cursor := hc
  history := hh.trans hR.history
  fault := hf
  stopped := hs

theorem rel_setN (hR : Rel σ M) (f : Fin NN → ℕ) (c : ℕ)
    (hn : ∀ j : Fin NN, M'.natReg j = f j) (hres : ∀ r, rB ≤ r → M'.natReg r = M.natReg r)
    (hr : M'.realReg = M.realReg) (hc : M'.cursor = M.cursor) (hh : M'.history = M.history)
    (hs : M'.stopped = false) (hf : M'.fault = false) :
    Rel {σ with n := f, clock := c} M' where
  r y := by rw [hr]; exact hR.r y
  n i := hn i
  qp j hj := by rw [hr]; exact hR.qp j hj
  qg j hj := by rw [hr]; exact hR.qg j hj
  arr A i := by rw [hr]; exact hR.arr A i
  rB := by rw [hres _ le_rfl]; exact hR.rB
  rD := by rw [hres _ (by decide)]; exact hR.rD
  rZ := by rw [hres _ (by decide)]; exact hR.rZ
  rQP := by rw [hres _ (by decide)]; exact hR.rQP
  rQG := by rw [hres _ (by decide)]; exact hR.rQG
  rOne := by rw [hres _ (by decide)]; exact hR.rOne
  cursor := hc.trans hR.cursor
  history := hh.trans hR.history
  fault := hf
  stopped := hs

theorem rel_setA (hR : Rel σ M) (A : Fin NA) (t : ℕ) (v : ℝ) (c : ℕ)
    (hr : M'.realReg = Function.update M.realReg (QPB + 2 * d + NA * t + A) v)
    (hn : M'.natReg = M.natReg) (hc : M'.cursor = M.cursor) (hh : M'.history = M.history)
    (hs : M'.stopped = false) (hf : M'.fault = false) :
    Rel {σ with arr := Function.update σ.arr A (Function.update (σ.arr A) t v), clock := c} M' where
  r y := by
    rw [hr, Function.update_of_ne (by have := y.isLt; simp only [QPB, NR, NA] at *; omega)]
    exact hR.r y
  n i := by rw [hn]; exact hR.n i
  qp j hj := by
    rw [hr, Function.update_of_ne (by simp only [QPB, NA] at *; omega)]
    exact hR.qp j hj
  qg j hj := by
    rw [hr, Function.update_of_ne (by simp only [QPB, NA] at *; omega)]
    exact hR.qg j hj
  arr A' i' := by
    rw [hr]
    have hA := A'.isLt
    have hA2 := A.isLt
    by_cases h1 : A' = A
    · subst h1
      by_cases h2 : i' = t
      · subst h2; simp
      · rw [Function.update_of_ne (by simp only [NA] at *; omega)]
        simp [h2, hR.arr]
    · have := Fin.val_injective.ne h1
      rw [Function.update_of_ne (by simp only [NA] at *; omega)]
      simp [h1, hR.arr]
  rB := by rw [hn]; exact hR.rB
  rD := by rw [hn]; exact hR.rD
  rZ := by rw [hn]; exact hR.rZ
  rQP := by rw [hn]; exact hR.rQP
  rQG := by rw [hn]; exact hR.rQG
  rOne := by rw [hn]; exact hR.rOne
  cursor := hc.trans hR.cursor
  history := hh.trans hR.history
  fault := hf
  stopped := hs

theorem rel_setQP (hR : Rel σ M) (t : ℕ) (ht : t < d) (v : ℝ) (c : ℕ)
    (hr : M'.realReg = Function.update M.realReg (QPB + t) v)
    (hn : M'.natReg = M.natReg) (hc : M'.cursor = M.cursor) (hh : M'.history = M.history)
    (hs : M'.stopped = false) (hf : M'.fault = false) :
    Rel {σ with qp := Function.update σ.qp t v, clock := c} M' where
  r y := by
    rw [hr, Function.update_of_ne (by have := y.isLt; simp only [QPB, NR] at *; omega)]
    exact hR.r y
  n i := by rw [hn]; exact hR.n i
  qp j hj := by
    rw [hr]
    by_cases h : j = t
    · subst h; simp
    · rw [Function.update_of_ne (by omega)]; dsimp only
      rw [Function.update_of_ne h]; exact hR.qp j hj
  qg j hj := by
    rw [hr, Function.update_of_ne (by omega)]
    exact hR.qg j hj
  arr A i := by
    rw [hr, Function.update_of_ne (by omega)]
    exact hR.arr A i
  rB := by rw [hn]; exact hR.rB
  rD := by rw [hn]; exact hR.rD
  rZ := by rw [hn]; exact hR.rZ
  rQP := by rw [hn]; exact hR.rQP
  rQG := by rw [hn]; exact hR.rQG
  rOne := by rw [hn]; exact hR.rOne
  cursor := hc.trans hR.cursor
  history := hh.trans hR.history
  fault := hf
  stopped := hs

theorem readVector_rQP (hR : Rel σ M) : readVector M rQP = fun j : Fin d => σ.qp j := by
  funext j; simp only [readVector, hR.rQP]; exact hR.qp j j.isLt

theorem rel_query (hR : Rel σ M) (O : Oracle d) (x : Fin NR) (p o c : ℕ) :
    Rel {σ with
          r := Function.update σ.r x (O σ.history (fun j : Fin d => σ.qp j)).val,
          qg := fun j => if h : j < d then (O σ.history (fun j : Fin d => σ.qp j)).grad ⟨j, h⟩
            else σ.qg j,
          history := σ.history ++ [⟨fun j : Fin d => σ.qp j, O σ.history (fun j : Fin d => σ.qp j)⟩],
          clock := c}
      {M with
        pc := p, operations := o,
        history := M.history ++ [⟨readVector M rQP, O M.history (readVector M rQP)⟩],
        realReg := fun j => if h : M.natReg rQG ≤ j ∧ j < M.natReg rQG + d
              then (O M.history (readVector M rQP)).grad ⟨j - M.natReg rQG, by omega⟩
              else Function.update M.realReg x (O M.history (readVector M rQP)).val j} := by
  have hv := readVector_rQP hR
  have hq := hR.rQG
  have hh := hR.history
  refine ⟨fun y => ?_, hR.n, fun j hj => ?_, fun j hj => ?_, fun A i => ?_, hR.rB, hR.rD, hR.rZ,
    hR.rQP, hR.rQG, hR.rOne, hR.cursor, ?_, hR.fault, hR.stopped⟩
  · have := y.isLt
    simp only
    rw [dif_neg (by rw [hq]; simp only [QPB, NR] at *; omega)]
    rw [hv, hh]
    by_cases h : y = x
    · subst h; simp
    · rw [Function.update_of_ne (Fin.val_injective.ne h), Function.update_of_ne h]; exact hR.r y
  · simp only
    rw [dif_neg (by rw [hq]; omega),
      Function.update_of_ne (by have := x.isLt; simp only [QPB, NR] at *; omega)]
    exact hR.qp j hj
  · simp only
    rw [dif_pos (by rw [hq]; omega), dif_pos hj]
    rw [hv, hh]
    congr 1
    ext
    simp only [hq]; omega
  · simp only
    rw [dif_neg (by rw [hq]; omega),
      Function.update_of_ne (by have := x.isLt; simp only [QPB, NR] at *; omega)]
    exact hR.arr A i
  · simp only
    rw [hv, hh]

noncomputable def lstep (O : Oracle d) (ω : Tape) (i : Fin NN) (body : Cmd) (τ : HState d) :
    HState d :=
  let τ' := den O ω body {τ with clock := τ.clock + 1}
  {τ' with n := Function.update τ'.n i (τ'.n i + 1), clock := τ'.clock + 2}

theorem den_loop (O : Oracle d) (ω : Tape) (i n : Fin NN) (body : Cmd) (σ : HState d) :
    den O ω (.loop i n body) σ =
      {((lstep O ω i body)^[σ.n n] {σ with n := Function.update σ.n i 0, clock := σ.clock + 1})
        with clock := ((lstep O ω i body)^[σ.n n]
          {σ with n := Function.update σ.n i 0, clock := σ.clock + 1}).clock + 1} := by
  rw [den]; rfl

theorem den_wN (O : Oracle d) (ω : Tape) (j : Fin NN) (c : Cmd) :
    ∀ σ : HState d, Cmd.wN j c = false → (den O ω c σ).n j = σ.n j := by
  induction c with
  | setN i e =>
    intro σ h
    simp only [Cmd.wN, beq_eq_false_iff_ne] at h
    simp only [den]; rw [Function.update_of_ne (Ne.symm h)]
  | ceilN i e =>
    intro σ h
    simp only [Cmd.wN, beq_eq_false_iff_ne] at h
    simp only [den]; rw [Function.update_of_ne (Ne.symm h)]
  | seq c₁ c₂ ih₁ ih₂ =>
    intro σ h
    simp only [Cmd.wN, Bool.or_eq_false_iff] at h
    simp only [den]; rw [ih₂ _ h.2, ih₁ _ h.1]
  | ifR e₁ e₂ c₁ c₂ ih₁ ih₂ =>
    intro σ h
    simp only [Cmd.wN, Bool.or_eq_false_iff] at h
    simp only [den]; split_ifs
    · rw [ih₁ _ h.1]
    · rw [ih₂ _ h.2]
  | ifN e₁ e₂ c₁ c₂ ih₁ ih₂ =>
    intro σ h
    simp only [Cmd.wN, Bool.or_eq_false_iff] at h
    simp only [den]; split_ifs
    · rw [ih₁ _ h.1]
    · rw [ih₂ _ h.2]
  | loop i n body ih =>
    intro σ h
    simp only [Cmd.wN, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
    rw [den_loop]
    have key : ∀ (t : ℕ) (τ : HState d), ((lstep O ω i body)^[t] τ).n j = τ.n j := by
      intro t
      induction t with
      | zero => intro τ; rfl
      | succ t iht =>
        intro τ
        rw [Function.iterate_succ_apply, iht]
        simp only [lstep]
        rw [Function.update_of_ne (Ne.symm h.1), ih _ h.2]
    simp only
    rw [key]
    simp only
    rw [Function.update_of_ne (Ne.symm h.1)]
  | setR x e => intro σ _; rfl
  | setA A i i' e => intro σ _; rfl
  | setQP i e =>
    intro σ _
    simp only [den]; split_ifs <;> rfl
  | skip => intro σ _; rfl
  | gauss x => intro σ _; rfl
  | query x => intro σ _; rfl

end NSI.Comp
end

section
open NondualStable.Optimization

namespace NSI.Comp

variable {d : ℕ}

def Cok (P : Program) (O : Oracle d) (ω : Tape) (c : Cmd) : Prop :=
  ∀ (b : ℕ) (σ : HState d) (M : MachineState d),
    CodeAt' P b (c.compile b) → Rel σ M → M.pc = b →
    ∃ k M', Ex P O ω M k M' ∧ σ.clock + k ≤ (den O ω c σ).clock ∧ Rel (den O ω c σ) M' ∧
      M'.pc = b + (c.compile b).length ∧ M'.operations ≤ M.operations + (2 * d + 2) * k

theorem ops_ok (d : ℕ) {o o' k : ℕ} (h : o' ≤ o + k) : o' ≤ o + (2 * d + 2) * k := by
  have : k ≤ (2 * d + 2) * k := Nat.le_mul_of_pos_left k (by omega)
  omega

theorem tR_ne_fin (x : Fin NR) (k : ℕ) : tR k ≠ (x : ℕ) := (fin_ne_tR x k).symm

section cmds
variable {P : Program} {O : Oracle d} {ω : Tape}

theorem cok_skip : Cok P O ω .skip := by
  intro b σ M _ hR hpc
  exact ⟨0, M, Ex.zero, by simp [den], hR, by simp [Cmd.compile, hpc], by simp⟩

theorem cok_setR (x : Fin NR) (e : RE) (hwf : e.depth ≤ 60) : Cok P O ω (.setR x e) := by
  intro b σ M hP hR hpc
  simp only [Cmd.compile] at hP
  obtain ⟨j, M₁, x₁, hj, F, pc₁, op₁, v⟩ := re_run e 0 b σ M hP.left (by omega) hR hpc
  have hQ := hP.right
  simp only [RE.compile_length] at hQ
  have hR₁ := hR.fr F (NR_le_tR 0) le_rfl
  refine ⟨_, _, x₁.trans (Ex.cons (st_const F.stopped (fetch hQ 0 rfl (by simp [pc₁])))
    (Ex.one (st_add F.stopped (fetch hQ 1 rfl (by simp [pc₁]))))), ?_, ?_, ?_, ?_⟩
  · simp only [den]; omega
  · simp only [den]
    exact rel_setR hR₁ x _ _ _ (fun y => by
      by_cases h : y = x <;> simp [v, tR_ne_fin, h]) rfl hR₁.cursor rfl F.stopped F.fault
  · simp only [updR_pc, pc₁, Cmd.compile, List.length_append, RE.compile_length,
      List.length_cons, List.length_nil] <;> omega
  · apply ops_ok; simp only [updR_ops, op₁]; omega

theorem cok_setN (i : Fin NN) (e : NE) (hwf : e.depth ≤ 28) : Cok P O ω (.setN i e) := by
  intro b σ M hP hR hpc
  simp only [Cmd.compile] at hP
  obtain ⟨M₁, x₁, F, pc₁, op₁, v⟩ := ne_run e 0 b σ M hP.left (by omega) hR hpc
  have hQ := hP.right
  simp only [NE.compile_length] at hQ
  have hR₁ := hR.fr F (by decide) (NN_le_tNE 0)
  refine ⟨_, _, x₁.trans (Ex.one (st_natAdd F.stopped (fetch hQ 0 rfl (by simp [pc₁])))),
    ?_, ?_, ?_, ?_⟩
  · simp only [den]; omega
  · simp only [den]
    refine rel_setN hR₁ _ _ (fun j => ?_) (fun r hr => ?_) rfl rfl rfl F.stopped F.fault
    · by_cases h : j = i
      · subst h; simp [v, hR₁.rZ]
      · simp only [updN_natReg]
        rw [Function.update_of_ne (Fin.val_injective.ne h), Function.update_of_ne h]
        exact hR₁.n j
    · simp only [updN_natReg]
      rw [Function.update_of_ne (by have := i.isLt; simp only [rB, NN] at *; omega)]
  · simp only [updN_pc, pc₁, Cmd.compile, List.length_append, NE.compile_length,
      List.length_cons, List.length_nil] <;> omega
  · apply ops_ok; simp only [updN_ops, op₁]; omega

theorem cok_setA (A : Fin NA) (i j : Fin NN) (e : RE) (hwf : e.depth ≤ 60) :
    Cok P O ω (.setA A i j e) := by
  intro b σ M hP hR hpc
  simp only [Cmd.compile] at hP
  obtain ⟨j₁, M₁, x₁, hj, F, pc₁, op₁, v⟩ := re_run e 0 b σ M hP.left.left (by omega) hR hpc
  have hR₁ := hR.fr F (NR_le_tR 0) le_rfl
  obtain ⟨M₂, x₂, F₂, pc₂, op₂, v₂⟩ := addr_run (O := O) (ω := ω) hP.left.right
    (by rw [pc₁, RE.compile_length]) F.stopped F.fault
  have hR₂ := hR₁.fr F₂ (by decide) le_rfl
  have hQ := hP.right
  refine ⟨_, _, (x₁.trans x₂).trans (Ex.one (st_store F₂.stopped (fetch hQ 0 rfl
    (by simp [pc₂, RE.compile_length, addrArr_length] <;> omega)))), ?_, ?_, ?_, ?_⟩
  · simp only [den]; omega
  · simp only [den]
    refine rel_setA hR₂ A (σ.n i + σ.n j) _ _ ?_ rfl rfl rfl F₂.stopped F₂.fault
    have : M₂.realReg (tR 0) = RE.eval σ e := by
      rw [F₂.r _ (Or.inl (tR_lt_QPB (by norm_num))), v]
    simp only [updR_realReg, v₂, this]
    rw [hR₁.n i, hR₁.n j, hR₁.rB]
    congr 2
    simp only [NA]; ring
  · simp only [updR_pc, pc₂, Cmd.compile, List.length_append, RE.compile_length, addrArr_length,
      List.length_cons, List.length_nil] <;> omega
  · apply ops_ok; simp only [updR_ops, op₂, op₁]; omega

theorem cok_setQP (i : Fin NN) (e : RE) (hwf : e.depth ≤ 60) : Cok P O ω (.setQP i e) := by
  intro b σ M hP hR hpc
  simp only [Cmd.compile] at hP
  obtain ⟨j, M₁, x₁, hj, F, pc₁, op₁, v⟩ := re_run e 0 b σ M hP.left (by omega) hR hpc
  have hQ := hP.right
  simp only [RE.compile_length] at hQ
  have hR₁ := hR.fr F (NR_le_tR 0) le_rfl
  by_cases h : σ.n i < d
  · have c1 : M₁.natReg i < M₁.natReg rD := by rw [hR₁.n, hR₁.rD]; exact h
    refine ⟨_, _, x₁.trans (Ex.cons (st_natLess_t F.stopped (fetch hQ 0 rfl (by simp [pc₁])) c1)
      (Ex.cons (st_natAdd F.stopped (fetch hQ 1 rfl rfl))
      (Ex.one (st_store F.stopped (fetch hQ 2 rfl rfl))))), ?_, ?_, ?_, ?_⟩
    · simp only [den, if_pos h]; omega
    · simp only [den, if_pos h]
      have hR₂ := hR₁.fr (((Fr.refl (lr := QPB) (ln := NN) F.stopped F.fault).updJ
        (b + e.len + 1)).updN (NN_le_tN 0) (tN_lt_rB (by norm_num)) (M₁.natReg rQP + M₁.natReg i))
        (by decide) le_rfl
      refine rel_setQP hR₂ (σ.n i) h _ _ ?_ rfl rfl rfl F.stopped F.fault
      have : M₁.realReg (tR 0) = RE.eval σ e := v
      simp [this, hR₁.rQP, hR₁.n]
    · simp only [updR_pc, updN_pc, updJ_pc, Cmd.compile, List.length_append, RE.compile_length,
        List.length_cons, List.length_nil] <;> omega
    · apply ops_ok; simp only [updR_ops, updN_ops, updJ_ops, op₁]; omega
  · have c1 : ¬ M₁.natReg i < M₁.natReg rD := by rw [hR₁.n, hR₁.rD]; exact h
    refine ⟨_, _, x₁.trans (Ex.one (st_natLess_f F.stopped (fetch hQ 0 rfl (by simp [pc₁])) c1)),
      ?_, ?_, ?_, ?_⟩
    · simp only [den, if_neg h]; omega
    · simp only [den, if_neg h]
      exact rel_clock (rel_updJ hR₁ _) _
    · simp only [updJ_pc, Cmd.compile, List.length_append, RE.compile_length,
        List.length_cons, List.length_nil] <;> omega
    · apply ops_ok; simp only [updJ_ops, op₁]; omega

theorem cok_seq {c₁ c₂ : Cmd} (h₁ : Cok P O ω c₁) (h₂ : Cok P O ω c₂) :
    Cok P O ω (.seq c₁ c₂) := by
  intro b σ M hP hR hpc
  simp only [Cmd.compile] at hP
  obtain ⟨k₁, M₁, x₁, hc₁, hR₁, pc₁, op₁⟩ := h₁ b σ M hP.left hR hpc
  obtain ⟨k₂, M₂, x₂, hc₂, hR₂, pc₂, op₂⟩ := h₂ _ _ M₁ hP.right hR₁ pc₁
  refine ⟨k₁ + k₂, M₂, x₁.trans x₂, ?_, ?_, ?_, ?_⟩
  · simp only [den]; omega
  · simp only [den]; exact hR₂
  · simp only [Cmd.compile, List.length_append, pc₂]; omega
  · rw [mul_add]; omega

theorem cok_gauss (x : Fin NR) : Cok P O ω (.gauss x) := by
  intro b σ M hP hR hpc
  simp only [Cmd.compile] at hP
  refine ⟨1, _, Ex.one (st_gaussian hR.stopped (fetch hP 0 rfl (by omega))),
    by simp only [den]; omega, ?_, by simp [Cmd.compile, hpc], ?_⟩
  · simp only [den]
    exact rel_setR hR x _ _ _ (fun y => by simp only [hR.cursor]) rfl (by simp only [hR.cursor])
      rfl hR.stopped hR.fault
  · show M.operations + 1 ≤ M.operations + (2 * d + 2) * 1; omega

theorem cok_query (x : Fin NR) : Cok P O ω (.query x) := by
  intro b σ M hP hR hpc
  simp only [Cmd.compile] at hP
  refine ⟨1, _, Ex.one (st_query hR.stopped (fetch hP 0 rfl (by omega))),
    by simp only [den]; omega, ?_, by simp [Cmd.compile, hpc], ?_⟩
  · simp only [den]; exact rel_query hR O x _ _ _
  · show M.operations + 2 * d + 1 ≤ M.operations + (2 * d + 2) * 1; omega

end cmds

end NSI.Comp
end

section
open NondualStable.Optimization

namespace NSI.Comp

variable {d : ℕ}

theorem Ex.cast {P : Program} {O : Oracle d} {ω : Tape} {M M' : MachineState d} {a b : ℕ}
    (h : Ex P O ω M a M') (e : a = b) : Ex P O ω M b M' := e ▸ h

theorem rel_updN_var {σ : HState d} {M : MachineState d} (hR : Rel σ M) (i : Fin NN) {v w : ℕ}
    (h : v = w) (c : ℕ) : Rel {σ with n := Function.update σ.n i w, clock := c} (updN M i v) := by
  subst h
  refine rel_setN hR _ c (fun j => ?_) (fun r hr => ?_) rfl rfl rfl hR.stopped hR.fault
  · by_cases hj : j = i
    · subst hj; simp
    · simp only [updN_natReg]
      rw [Function.update_of_ne (Fin.val_injective.ne hj), Function.update_of_ne hj]
      exact hR.n j
  · simp only [updN_natReg]
    rw [Function.update_of_ne (by have := i.isLt; simp only [rB, NN] at *; omega)]

theorem le_C (d n : ℕ) : n ≤ (2 * d + 2) * n := Nat.le_mul_of_pos_left n (by omega)

theorem rel_updN_var' {σ : HState d} {M : MachineState d} (hR : Rel σ M) (i : Fin NN) {v w : ℕ}
    (h : v = w) {f : Fin NN → ℕ} (hf : f = Function.update σ.n i w) (c : ℕ) :
    Rel {σ with n := f, clock := c} (updN M i v) := by
  subst hf; exact rel_updN_var hR i h c

section cmds
variable {P : Program} {O : Oracle d} {ω : Tape}

theorem cok_ifR {e₁ e₂ : RE} {c₁ c₂ : Cmd} (hd₁ : e₁.depth ≤ 60) (hd₂ : e₂.depth ≤ 60)
    (h₁ : Cok P O ω c₁) (h₂ : Cok P O ω c₂) : Cok P O ω (.ifR e₁ e₂ c₁ c₂) := by
  intro b σ M hP hR hpc
  simp only [Cmd.compile, RE.compile_length] at hP
  obtain ⟨j, M₂, x, hj, F, pc₂, op₂, v₁, v₂⟩ :=
    two_run (re_run (P := P) (O := O) (ω := ω) e₁) (re_run e₂) (k := 0) hP.left.left.left.left
      (by omega) (by omega) hR hpc
  simp only [zero_add] at v₂
  have hL := hP.left.left.left.right
  simp only [List.length_append, RE.compile_length, ← Nat.add_assoc] at hL
  have hR₂ := hR.fr F (NR_le_tR 0) le_rfl
  have hs := F.stopped
  by_cases hc : RE.eval σ e₁ < RE.eval σ e₂
  · have hR₃ := rel_clock (rel_updJ hR₂ (b + e₁.len + e₂.len + 1)) (σ.clock + e₁.len + e₂.len + 2)
    obtain ⟨k, M₄, x₄, hc₄, hR₄, pc₄, op₄⟩ := h₁ _ _ _ (hP.left.left.right' (by
      simp only [List.length_append, RE.compile_length, List.length_cons, List.length_nil]
        <;> omega)) hR₃ rfl
    have hJ := hP.left.right
    simp only [List.length_append, RE.compile_length, List.length_cons, List.length_nil,
      ← Nat.add_assoc] at hJ
    refine ⟨_, _, (x.trans (Ex.cons (st_less_t hs (fetch hL 0 rfl (by simp [pc₂]))
        (by rw [v₁, v₂]; exact hc)) x₄)).trans
        (Ex.one (st_jump hR₄.stopped (fetch hJ 0 rfl (by simp [pc₄])))), ?_, ?_, ?_, ?_⟩
    · simp only [den, if_pos hc]; dsimp only at hc₄; omega
    · simp only [den, if_pos hc]; exact rel_updJ hR₄ _
    · simp only [updJ_pc, Cmd.compile, List.length_append, RE.compile_length, List.length_cons,
        List.length_nil] <;> omega
    · simp only [updJ_ops] at op₄ ⊢
      have := le_C d j
      simp only [Nat.mul_add]; omega
  · have hR₃ := rel_clock (rel_updJ hR₂
      (b + e₁.len + e₂.len + 1 + (Cmd.compile c₁ (b + e₁.len + e₂.len + 1)).length + 1)) (σ.clock + e₁.len + e₂.len + 2)
    obtain ⟨k, M₄, x₄, hc₄, hR₄, pc₄, op₄⟩ := h₂ _ _ _ (hP.right' (by
      simp only [List.length_append, RE.compile_length, List.length_cons, List.length_nil]
        <;> omega)) hR₃ rfl
    refine ⟨_, _, x.trans (Ex.cons (st_less_f hs (fetch hL 0 rfl (by simp [pc₂]))
        (by rw [v₁, v₂]; exact hc)) x₄), ?_, ?_, ?_, ?_⟩
    · simp only [den, if_neg hc]; dsimp only at hc₄; omega
    · simp only [den, if_neg hc]; exact hR₄
    · rw [pc₄]; simp only [Cmd.compile, List.length_append, RE.compile_length, List.length_cons,
        List.length_nil] <;> omega
    · simp only [updJ_ops] at op₄
      have := le_C d j
      simp only [Nat.mul_add]; omega

theorem cok_ifN {e₁ e₂ : NE} {c₁ c₂ : Cmd} (hd₁ : e₁.depth ≤ 28) (hd₂ : e₂.depth ≤ 28)
    (h₁ : Cok P O ω c₁) (h₂ : Cok P O ω c₂) : Cok P O ω (.ifN e₁ e₂ c₁ c₂) := by
  intro b σ M hP hR hpc
  simp only [Cmd.compile, NE.compile_length] at hP
  obtain ⟨M₂, x, F, pc₂, op₂, v₁, v₂⟩ :=
    ne_two (ne_run (P := P) (O := O) (ω := ω) e₁) (ne_run e₂) (k := 0) hP.left.left.left.left
      (by omega) (by omega) hR hpc
  simp only [zero_add] at v₂
  have hL := hP.left.left.left.right
  simp only [List.length_append, NE.compile_length, ← Nat.add_assoc] at hL
  have hR₂ := hR.fr F (by decide) (NN_le_tNE 0)
  have hs := F.stopped
  by_cases hc : NE.eval σ e₁ < NE.eval σ e₂
  · have hR₃ := rel_clock (rel_updJ hR₂ (b + e₁.len + e₂.len + 1)) (σ.clock + e₁.len + e₂.len + 2)
    obtain ⟨k, M₄, x₄, hc₄, hR₄, pc₄, op₄⟩ := h₁ _ _ _ (hP.left.left.right' (by
      simp only [List.length_append, NE.compile_length, List.length_cons, List.length_nil]
        <;> omega)) hR₃ rfl
    have hJ := hP.left.right
    simp only [List.length_append, NE.compile_length, List.length_cons, List.length_nil,
      ← Nat.add_assoc] at hJ
    refine ⟨_, _, (x.trans (Ex.cons (st_natLess_t hs (fetch hL 0 rfl (by simp [pc₂]))
        (by rw [v₁, v₂]; exact hc)) x₄)).trans
        (Ex.one (st_jump hR₄.stopped (fetch hJ 0 rfl (by simp [pc₄])))), ?_, ?_, ?_, ?_⟩
    · simp only [den, if_pos hc]; dsimp only at hc₄; omega
    · simp only [den, if_pos hc]; exact rel_updJ hR₄ _
    · simp only [updJ_pc, Cmd.compile, List.length_append, NE.compile_length, List.length_cons,
        List.length_nil] <;> omega
    · simp only [updJ_ops] at op₄ ⊢
      have := le_C d e₁.len
      have := le_C d e₂.len
      simp only [Nat.mul_add]; omega
  · have hR₃ := rel_clock (rel_updJ hR₂
      (b + e₁.len + e₂.len + 1 + (Cmd.compile c₁ (b + e₁.len + e₂.len + 1)).length + 1)) (σ.clock + e₁.len + e₂.len + 2)
    obtain ⟨k, M₄, x₄, hc₄, hR₄, pc₄, op₄⟩ := h₂ _ _ _ (hP.right' (by
      simp only [List.length_append, NE.compile_length, List.length_cons, List.length_nil]
        <;> omega)) hR₃ rfl
    refine ⟨_, _, x.trans (Ex.cons (st_natLess_f hs (fetch hL 0 rfl (by simp [pc₂]))
        (by rw [v₁, v₂]; exact hc)) x₄), ?_, ?_, ?_, ?_⟩
    · simp only [den, if_neg hc]; dsimp only at hc₄; omega
    · simp only [den, if_neg hc]; exact hR₄
    · rw [pc₄]; simp only [Cmd.compile, List.length_append, NE.compile_length, List.length_cons,
        List.length_nil] <;> omega
    · simp only [updJ_ops] at op₄
      have := le_C d e₁.len
      have := le_C d e₂.len
      simp only [Nat.mul_add]; omega

theorem ceil_inv {i : Fin NN} {b' : ℕ} {σ : HState d} {v : ℝ}
    (hQ : CodeAt' P b' [.natConst i 0, .ofNat (tR 1) i, .less (tR 1) (tR 0) (b' + 3) (b' + 5),
      .natAdd i i rOne, .jump (b' + 1)])
    {M₂ : MachineState d} (hR₂ : Rel {σ with n := Function.update σ.n i 0} M₂)
    (hpc : M₂.pc = b' + 1) (hv : M₂.realReg (tR 0) = v) :
    ∀ m ≤ ⌈v⌉₊, ∃ M', Ex P O ω M₂ (4 * m) M' ∧ M'.pc = b' + 1 ∧
      Rel {σ with n := Function.update σ.n i m} M' ∧ M'.realReg (tR 0) = v ∧
      M'.operations = M₂.operations + 4 * m := by
  intro m
  induction m with
  | zero => intro _; exact ⟨M₂, Ex.zero, hpc, hR₂, hv, by simp⟩
  | succ m ih =>
    intro hm
    obtain ⟨M', x', pc', hR', v', op'⟩ := ih (by omega)
    have hlt : (m : ℝ) < v := Nat.lt_ceil.1 (by omega)
    have hi : M'.natReg i = m := by rw [hR'.n]; simp
    have hs := hR'.stopped
    have hRa := rel_updJ (rel_temp hR' (NR_le_tR 1) (tR_lt_QPB (by norm_num))
      (M'.natReg i : ℝ)) (b' + 3)
    refine ⟨_, Ex.cast (x'.trans (Ex.cons (st_ofNat hs (fetch hQ 1 rfl (by rw [pc'])))
      (Ex.cons (st_less_t hs (fetch hQ 2 rfl (by simp [pc'])) ?_)
      (Ex.cons (st_natAdd hs (fetch hQ 3 rfl rfl))
      (Ex.one (st_jump hs (fetch hQ 4 rfl rfl))))))) (by ring), rfl, ?_, ?_, ?_⟩
    · simp [Function.update_apply, tR_inj, hi, v', hlt]
    · have e : (updJ (updR M' (tR 1) (M'.natReg i : ℝ)) (b' + 3)).natReg i +
          (updJ (updR M' (tR 1) (M'.natReg i : ℝ)) (b' + 3)).natReg rOne = m + 1 := by
        simp only [updJ_natReg, updR_natReg]; rw [hi, hR'.rOne]
      exact rel_updJ (rel_updN_var' hRa i e (f := Function.update σ.n i (m + 1))
        (by simp) σ.clock) _
    · simp [Function.update_apply, tR_inj, v']
    · simp only [updJ_ops, updN_ops, updR_ops, op']; ring

theorem cok_ceilN (i : Fin NN) (e : RE) (hwf : e.depth ≤ 60) : Cok P O ω (.ceilN i e) := by
  intro b σ M hP hR hpc
  simp only [Cmd.compile] at hP
  obtain ⟨j, M₁, x₁, hj, F, pc₁, op₁, v⟩ := re_run e 0 b σ M hP.left (by omega) hR hpc
  have hQ := hP.right
  simp only [RE.compile_length] at hQ
  have hR₁ := hR.fr F (NR_le_tR 0) le_rfl
  have hR₂ := rel_updN_var hR₁ i (w := 0) rfl σ.clock
  obtain ⟨M', x', pc', hR', v', op'⟩ :=
    ceil_inv hQ hR₂ (by simp [pc₁]) (by simp [v]) ⌈RE.eval σ e⌉₊ le_rfl
  have hge : ¬ ((⌈RE.eval σ e⌉₊ : ℝ) < RE.eval σ e) := not_lt.2 (Nat.le_ceil _)
  have hi : M'.natReg i = ⌈RE.eval σ e⌉₊ := by rw [hR'.n]; simp
  refine ⟨_, _, x₁.trans (Ex.cons (st_natConst F.stopped (fetch hQ 0 rfl (by simp [pc₁])))
    (x'.trans (Ex.cons (st_ofNat hR'.stopped (fetch hQ 1 rfl (by rw [pc'])))
    (Ex.one (st_less_f hR'.stopped (fetch hQ 2 rfl (by simp [pc']))
      (by simp [Function.update_apply, tR_inj, hi, v', hge])))))), ?_, ?_, ?_, ?_⟩
  · simp only [den]; omega
  · simp only [den]
    exact rel_clock (rel_updJ (rel_temp hR' (NR_le_tR 1) (tR_lt_QPB (by norm_num)) _) _) _
  · simp only [updJ_pc, Cmd.compile, List.length_append, RE.compile_length, List.length_cons,
      List.length_nil] <;> omega
  · apply ops_ok; simp only [updJ_ops, updR_ops, op']; simp only [updN_ops]; omega

theorem loop_inv {i n : Fin NN} {body : Cmd} (hin : i ≠ n) (hwi : Cmd.wN i body = false)
    (hwn : Cmd.wN n body = false) (hb : Cok P O ω body) {b E : ℕ}
    (hH : CodeAt' P b [.natConst i 0, .natLess i n (b + 2) E])
    (hK : CodeAt' P (b + 2) (Cmd.compile body (b + 2)))
    (hT : CodeAt' P (b + 2 + (Cmd.compile body (b + 2)).length) [.natAdd i i rOne, .jump (b + 1)])
    {σ₀ : HState d} {M₀ : MachineState d} (hR₀ : Rel σ₀ M₀) (hpc₀ : M₀.pc = b + 1)
    (hi₀ : σ₀.n i = 0) :
    ∀ t ≤ σ₀.n n, ∃ k M', Ex P O ω M₀ k M' ∧ σ₀.clock + k ≤ ((lstep O ω i body)^[t] σ₀).clock ∧
      Rel ((lstep O ω i body)^[t] σ₀) M' ∧ M'.pc = b + 1 ∧
      M'.operations ≤ M₀.operations + (2 * d + 2) * k ∧
      ((lstep O ω i body)^[t] σ₀).n i = t ∧ ((lstep O ω i body)^[t] σ₀).n n = σ₀.n n := by
  intro t
  induction t with
  | zero => intro _; exact ⟨0, M₀, Ex.zero, le_rfl, hR₀, hpc₀, by simp, hi₀, rfl⟩
  | succ t ih =>
    intro ht
    obtain ⟨k, M', x', hc', hR', pc', op', hi', hn'⟩ := ih (by omega)
    rw [Function.iterate_succ_apply']
    generalize (lstep O ω i body)^[t] σ₀ = τ at hc' hR' hi' hn' ⊢
    have c1 : M'.natReg i < M'.natReg n := by rw [hR'.n, hR'.n, hi', hn']; omega
    have hR'' := rel_clock (rel_updJ hR' (b + 2)) (τ.clock + 1)
    obtain ⟨kb, Mb, xb, hcb, hRb, pcb, opb⟩ := hb (b + 2) _ _ hK hR'' rfl
    have hwi' := den_wN O ω i body {τ with clock := τ.clock + 1} hwi
    have hwn' := den_wN O ω n body {τ with clock := τ.clock + 1} hwn
    refine ⟨_, _, x'.trans ((Ex.cons (st_natLess_t hR'.stopped (fetch hH 1 rfl (by rw [pc'])) c1)
        xb).trans (Ex.cons (st_natAdd hRb.stopped (fetch hT 0 rfl (by simp [pcb])))
        (Ex.one (st_jump hRb.stopped (fetch hT 1 rfl (by simp [pcb])))))), ?_, ?_, rfl, ?_, ?_, ?_⟩
    · simp only [lstep]; dsimp only at hcb; omega
    · simp only [lstep]
      exact rel_updJ (rel_updN_var hRb i (by rw [hRb.n, hRb.rOne]) _) _
    · simp only [updJ_ops, updN_ops] at opb ⊢
      simp only [Nat.mul_add]; omega
    · simp only [lstep, Function.update_self]; rw [hwi']; dsimp only; rw [hi']
    · simp only [lstep]; rw [Function.update_of_ne hin.symm, hwn']; exact hn'

theorem cok_loop {i n : Fin NN} {body : Cmd} (hin : i ≠ n) (hwi : Cmd.wN i body = false)
    (hwn : Cmd.wN n body = false) (hb : Cok P O ω body) : Cok P O ω (.loop i n body) := by
  intro b σ M hP hR hpc
  simp only [Cmd.compile] at hP
  have hH := hP.left.left
  have hK := hP.left.right' (b' := b + 2) (by simp)
  have hT := hP.right' (b' := b + 2 + (Cmd.compile body (b + 2)).length) (by simp <;> omega)
  have hR₀ := rel_updN_var hR i (w := 0) rfl (σ.clock + 1)
  obtain ⟨k, M', x', hc', hR', pc', op', hi', hn'⟩ := loop_inv hin hwi hwn hb hH hK hT hR₀
    (by simp [hpc]) (by simp) (σ.n n) (by simp [Function.update_of_ne hin.symm])
  have c1 : ¬ M'.natReg i < M'.natReg n := by
    rw [hR'.n, hR'.n, hi', hn']; simp [Function.update_of_ne hin.symm]
  refine ⟨_, _, Ex.cons (st_natConst hR.stopped (fetch hH 0 rfl (by omega)))
    (x'.trans (Ex.one (st_natLess_f hR'.stopped (fetch hH 1 rfl (by rw [pc'])) c1))),
    ?_, ?_, ?_, ?_⟩
  · rw [den_loop]; dsimp only at hc' ⊢; omega
  · rw [den_loop]; exact rel_clock (rel_updJ hR' _) _
  · simp only [updJ_pc, Cmd.compile, List.length_append, List.length_cons, List.length_nil]
      <;> omega
  · simp only [updN_ops] at op'
    simp only [updJ_ops, Nat.mul_add]; omega

theorem cmd_run (c : Cmd) : c.WF → Cok P O ω c := by
  induction c with
  | skip => intro _; exact cok_skip
  | setR x e => intro h; exact cok_setR x e h
  | setN i e => intro h; exact cok_setN i e h
  | setA A i j e => intro h; exact cok_setA A i j e h
  | setQP i e => intro h; exact cok_setQP i e h
  | seq c₁ c₂ ih₁ ih₂ => intro h; exact cok_seq (ih₁ h.1) (ih₂ h.2)
  | ifR e₁ e₂ c₁ c₂ ih₁ ih₂ => intro h; exact cok_ifR h.1 h.2.1 (ih₁ h.2.2.1) (ih₂ h.2.2.2)
  | ifN e₁ e₂ c₁ c₂ ih₁ ih₂ => intro h; exact cok_ifN h.1 h.2.1 (ih₁ h.2.2.1) (ih₂ h.2.2.2)
  | loop i n body ih => intro h; exact cok_loop h.1 h.2.1 h.2.2.1 (ih h.2.2.2)
  | gauss x => intro _; exact cok_gauss x
  | query x => intro _; exact cok_query x
  | ceilN i e => intro h; exact cok_ceilN i e h

end cmds

end NSI.Comp
end

section
open NondualStable.Optimization

namespace NSI

def CodeAt (P : Program) (b : ℕ) (l : List Instruction) : Prop :=
  ∀ j (h : j < l.length), P[b + j]? = some l[j]

namespace Comp

variable {d : ℕ}

theorem Ex.stop {P : Program} {O : Oracle d} {ω : Tape} {M : MachineState d}
    (h : M.stopped = true) (n : ℕ) : Ex P O ω M n M :=
  Function.iterate_fixed (st_stopped h) n

theorem codeAt_self (P : Program) : CodeAt' P 0 P := by
  intro j hj; simp [hj]

theorem fin_ne_rB (i : Fin NN) : (i : ℕ) ≠ rB := by
  have := i.isLt; simp only [rB, NN] at *; omega
theorem fin_ne_rD (i : Fin NN) : (i : ℕ) ≠ rD := by
  have := i.isLt; simp only [rD, NN] at *; omega
theorem fin_ne_rZ (i : Fin NN) : (i : ℕ) ≠ rZ := by
  have := i.isLt; simp only [rZ, NN] at *; omega
theorem fin_ne_rQP (i : Fin NN) : (i : ℕ) ≠ rQP := by
  have := i.isLt; simp only [rQP, NN] at *; omega
theorem fin_ne_rQG (i : Fin NN) : (i : ℕ) ≠ rQG := by
  have := i.isLt; simp only [rQG, NN] at *; omega
theorem fin_ne_rOne (i : Fin NN) : (i : ℕ) ≠ rOne := by
  have := i.isLt; simp only [rOne, NN] at *; omega

theorem init_real_hi (T : ℕ) (G R ε δ : ℝ) {r : ℕ} (h : 4 ≤ r) :
    (machineInit d T G R ε δ).realReg r = 0 := by
  simp only [machineInit]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem prologue_run {P : Program} {O : Oracle d} {ω : Tape} (hP : CodeAt' P 0 prologue)
    (T : ℕ) (G R ε δ : ℝ) :
    ∃ M₆, Ex P O ω (machineInit d T G R ε δ) 6 M₆ ∧ Rel (hInit d T G R ε δ) M₆ ∧
      M₆.pc = 6 ∧ M₆.operations = 6 := by
  unfold prologue at hP
  refine ⟨_, Ex.cons (st_natConst rfl (fetch hP 0 rfl rfl))
    (Ex.cons (st_natConst rfl (fetch hP 1 rfl rfl))
    (Ex.cons (st_natAdd rfl (fetch hP 2 rfl rfl))
    (Ex.cons (st_natConst rfl (fetch hP 3 rfl rfl))
    (Ex.cons (st_natAdd rfl (fetch hP 4 rfl rfl))
    (Ex.cons (st_natAdd rfl (fetch hP 5 rfl rfl)) Ex.zero))))), ?_, rfl, rfl⟩
  refine ⟨fun y => rfl, fun i => ?_, fun j hj => ?_, fun j hj => ?_, fun A i => ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, rfl, rfl, rfl, rfl⟩
  · simp only [updN_natReg, Function.update_apply, fin_ne_rB, fin_ne_rD, fin_ne_rZ, fin_ne_rQP,
      fin_ne_rQG, fin_ne_rOne, if_false]
    rfl
  · exact init_real_hi (d := d) T G R ε δ (by simp only [QPB]; omega)
  · exact init_real_hi (d := d) T G R ε δ (by simp only [QPB]; omega)
  · exact init_real_hi (d := d) T G R ε δ (by simp only [QPB]; omega)
  all_goals simp [Function.update_apply, rB, rD, rZ, rQP, rQG, rOne, machineInit]
  all_goals omega

end Comp

theorem den_clock_mono {d : ℕ} (O : Oracle d) (ω : Tape) (c : Cmd) (σ : HState d) :
    σ.clock ≤ (den O ω c σ).clock := by
  induction c generalizing σ with
  | skip => exact le_rfl
  | setR x e => simp only [den]; omega
  | setN i e => simp only [den]; omega
  | setA A i j e => simp only [den]; omega
  | setQP i e => simp only [den]; split_ifs <;> (simp only; omega)
  | seq c₁ c₂ ih₁ ih₂ => simp only [den]; exact (ih₁ σ).trans (ih₂ _)
  | ifR e₁ e₂ c₁ c₂ ih₁ ih₂ =>
    simp only [den]
    split_ifs
    · exact le_trans (by simp only; omega) (ih₁ _)
    · exact le_trans (by simp only; omega) (ih₂ _)
  | ifN e₁ e₂ c₁ c₂ ih₁ ih₂ =>
    simp only [den]
    split_ifs
    · exact le_trans (by simp only; omega) (ih₁ _)
    · exact le_trans (by simp only; omega) (ih₂ _)
  | loop i n body ih =>
    rw [Comp.den_loop]
    have key : ∀ (t : ℕ) (τ : HState d), τ.clock ≤ ((Comp.lstep O ω i body)^[t] τ).clock := by
      intro t
      induction t with
      | zero => intro τ; exact le_rfl
      | succ t iht =>
        intro τ
        rw [Function.iterate_succ_apply']
        refine (iht τ).trans ?_
        simp only [Comp.lstep]
        have := ih {((Comp.lstep O ω i body)^[t] τ) with
          clock := ((Comp.lstep O ω i body)^[t] τ).clock + 1}
        simp only at this
        omega
    have := key (σ.n n) {σ with n := Function.update σ.n i 0, clock := σ.clock + 1}
    simp only at this ⊢
    omega
  | gauss x => simp only [den]; omega
  | query x => simp only [den]; omega
  | ceilN i e => simp only [den]; omega

theorem compile_correct {d : ℕ} (O : Oracle d) (ω : Tape) (c : Cmd) (hwf : c.WF)
    (P : Program) (b : ℕ) (hP : CodeAt P b (c.compile b))
    (σ : HState d) (M : MachineState d) (hR : Rel σ M) (hpc : M.pc = b) :
    ∃ k, k ≤ (den O ω c σ).clock - σ.clock ∧
      Rel (den O ω c σ) ((machineStep P O ω)^[k] M) ∧
      ((machineStep P O ω)^[k] M).pc = b + (c.compile b).length ∧
      ((machineStep P O ω)^[k] M).operations ≤ M.operations + (2 * d + 2) * k := by
  obtain ⟨k, M', x, hc, hR', pc', op'⟩ :=
    Comp.cmd_run (P := P) (O := O) (ω := ω) c hwf b σ M hP hR hpc
  have hx : (machineStep P O ω)^[k] M = M' := x
  refine ⟨k, by omega, ?_, ?_, ?_⟩ <;> rw [hx] <;> assumption

theorem run_main {d : ℕ} (O : Oracle d) (ω : Tape) (main : Cmd) (hwf : main.WF) (x : Fin NR)
    (T : ℕ) (G R ε δ : ℝ) (fuel : ℕ)
    (hfuel : (den O ω main (hInit d T G R ε δ)).clock + 8 ≤ fuel) :
    (execute (mkProgram main x) T G R ε δ O ω fuel).stopped = true ∧
    (execute (mkProgram main x) T G R ε δ O ω fuel).fault = false ∧
    (execute (mkProgram main x) T G R ε δ O ω fuel).history =
      (den O ω main (hInit d T G R ε δ)).history ∧
    (execute (mkProgram main x) T G R ε δ O ω fuel).output =
      some ((den O ω main (hInit d T G R ε δ)).r x,
        fun j : Fin d => (den O ω main (hInit d T G R ε δ)).qp j) ∧
    (execute (mkProgram main x) T G R ε δ O ω fuel).operations ≤
      (2 * d + 8) * ((den O ω main (hInit d T G R ε δ)).clock + 8) := by
  set P := mkProgram main x with hPdef
  have hP : Comp.CodeAt' P 0 (prologue ++ Cmd.compile main prologue.length ++ [.halt x rQP]) :=
    Comp.codeAt_self P
  obtain ⟨M₆, x₆, hR₆, pc₆, op₆⟩ := Comp.prologue_run (O := O) (ω := ω) hP.left.left T G R ε δ
  have hC : Comp.CodeAt' P 6 (Cmd.compile main 6) := hP.left.right
  obtain ⟨k, M', xk, hc, hR', pc', op'⟩ :=
    Comp.cmd_run (P := P) (O := O) (ω := ω) main hwf 6 _ M₆ hC hR₆ pc₆
  have hH : Comp.CodeAt' P (6 + (Cmd.compile main 6).length) [.halt x rQP] :=
    hP.right' (by simp [prologue]; omega)
  have hst := Comp.st_halt (P := P) (O := O) (ω := ω) hR'.stopped (Comp.fetch hH 0 rfl (by
    simp [pc']))
  set σ' := den O ω main (hInit d T G R ε δ) with hσ'
  have hclk : (hInit d T G R ε δ).clock = 0 := rfl
  have hex : Comp.Ex P O ω (machineInit d T G R ε δ) fuel
      {M' with
        pc := M'.pc + 1, operations := M'.operations + d + 2, stopped := true,
        output := some (M'.realReg x, readVector M' rQP)} :=
    Comp.Ex.cast (((x₆.trans xk).trans (Comp.Ex.one hst)).trans (Comp.Ex.stop rfl
      (fuel - (6 + k + 1)))) (by omega)
  have hE : execute P T G R ε δ O ω fuel =
      {M' with
        pc := M'.pc + 1, operations := M'.operations + d + 2, stopped := true,
        output := some (M'.realReg x, readVector M' rQP)} := hex
  rw [hE]
  refine ⟨rfl, hR'.fault, hR'.history, ?_, ?_⟩
  · simp only [Comp.readVector_rQP hR', hR'.r x]
  · simp only
    have h1 : (2 * d + 2) * k ≤ (2 * d + 8) * σ'.clock :=
      Nat.mul_le_mul (by omega) (by omega)
    have h2 : (2 * d + 8) * (σ'.clock + 8) = (2 * d + 8) * σ'.clock + (2 * d + 8) * 8 :=
      Nat.mul_add _ _ _
    omega

end NSI
end


