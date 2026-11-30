-- Prove2me | Definitions.hex_69.hex_7c.Def_WSTreewidthMWIS_1_RAMCore
-- name    : WSTreewidthMWIS_1_RAMCore
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T17:16:29.408169+00:00
-- url     : https://prove2.me/theorems/697cc9f9-3def-404b-b394-b7ec776c44ab
-- title:
--   Structured programs compiled to the planar-independent-set RAM, with Hoare-style cost rules
-- statement:
--   Library module (part 1 of 5) supporting the proof of `WilliamsonShmoys.treewidth_mwis_ram_solver`.
--
--   It defines a small structured language `Stmt` (assignments, array reads and writes, sequencing, conditionals, bounded loops) and a compiler `mkProgram : Stmt → List PlanarRAMInstruction` into the RAM model of `Definitions.Def_WilliamsonShmoys_PlanarIndependentSetRAM`. It also proves a Hoare-style judgement `Runs s m Q`: running the compiled code of $s$ from memory $m$ reaches a state $m'$ after exactly $k$ steps with $Q(m',k)$. Further pieces are a typed memory layout $\mathrm{Rel}$ that relates abstract states (variables, arrays, a heap) to RAM memory, and loop rules with explicit step counts. The first phase of the solver is also here: reading the adjacency matrix and computing per-vertex neighbour lists.
--
--   **Formalization Note.** This is a library of definitions and supporting lemmas with no `sorry`. Its declarations live in namespace `WSL`.
-- source:
--   Williamson & Shmoys, The Design of Approximation Algorithms (Cambridge Univ. Press, 2011), Section 10.2 (Baker's technique; dynamic programming over tree decompositions of bounded treewidth), and Robertson & Seymour, Graph Minors II (J. Algorithms 7, 1986) for balanced separators of graphs of bounded tree-width.

import Definitions.hex_d1.hex_78.Def_WilliamsonShmoys_PlanarIndependentSetRAM
import Mathlib.Tactic

-- ===== from Solutions/WS/Lang.lean =====
section
/-!
A small structured language compiled to `PlanarRAMInstruction`s, with a
big-step cost semantics and a compiler-correctness theorem.
-/

set_option autoImplicit false

namespace WSL
open WilliamsonShmoys

abbrev Instr := PlanarRAMInstruction

structure Mem where
  nat : ℕ → ℕ
  real : ℕ → ℝ

inductive Op where
  | natConst (d v : ℕ)
  | natAdd (d l r : ℕ)
  | natSub (d l r : ℕ)
  | natLoad (d a : ℕ)
  | natStore (a s : ℕ)
  | realZero (d : ℕ)
  | realAdd (d l r : ℕ)
  | realSub (d l r : ℕ)
  | realLoad (d a : ℕ)
  | realStore (a s : ℕ)

namespace Op

def toInstr : Op → Instr
  | natConst d v => .natConst d v
  | natAdd d l r => .natAdd d l r
  | natSub d l r => .natSub d l r
  | natLoad d a => .natLoad d a
  | natStore a s => .natStore a s
  | realZero d => .realZero d
  | realAdd d l r => .realAdd d l r
  | realSub d l r => .realSub d l r
  | realLoad d a => .realLoad d a
  | realStore a s => .realStore a s

noncomputable def apply : Op → Mem → Mem
  | natConst d v, m => { m with nat := Function.update m.nat d v }
  | natAdd d l r, m => { m with nat := Function.update m.nat d (m.nat l + m.nat r) }
  | natSub d l r, m => { m with nat := Function.update m.nat d (m.nat l - m.nat r) }
  | natLoad d a, m => { m with nat := Function.update m.nat d (m.nat (m.nat a)) }
  | natStore a s, m => { m with nat := Function.update m.nat (m.nat a) (m.nat s) }
  | realZero d, m => { m with real := Function.update m.real d 0 }
  | realAdd d l r, m => { m with real := Function.update m.real d (m.real l + m.real r) }
  | realSub d l r, m => { m with real := Function.update m.real d (m.real l - m.real r) }
  | realLoad d a, m => { m with real := Function.update m.real d (m.real (m.nat a)) }
  | realStore a s, m => { m with real := Function.update m.real (m.nat a) (m.real s) }

end Op

inductive Cond where
  | natLe (l r : ℕ)
  | realLe (l r : ℕ)
  | natGt (l r : ℕ)
  | realGt (l r : ℕ)

namespace Cond

def eval : Cond → Mem → Prop
  | natLe l r, m => m.nat l ≤ m.nat r
  | realLe l r, m => m.real l ≤ m.real r
  | natGt l r, m => ¬ m.nat l ≤ m.nat r
  | realGt l r, m => ¬ m.real l ≤ m.real r

noncomputable instance (c : Cond) (m : Mem) : Decidable (c.eval m) := by
  classical exact inferInstance

def toInstr : Cond → ℕ → ℕ → Instr
  | natLe l r, y, n => .natBranch l r y n
  | realLe l r, y, n => .realBranch l r y n
  | natGt l r, y, n => .natBranch l r n y
  | realGt l r, y, n => .realBranch l r n y

end Cond

inductive Stmt where
  | skip
  | op (o : Op)
  | seq (s t : Stmt)
  | ite (c : Cond) (s t : Stmt)
  | loop (c : Cond) (b : Stmt)

namespace Stmt

def size : Stmt → ℕ
  | skip => 0
  | op _ => 1
  | seq s t => s.size + t.size
  | ite _ s t => s.size + t.size + 2
  | loop _ b => b.size + 2

def compile : Stmt → ℕ → List Instr
  | skip, _ => []
  | op o, _ => [o.toInstr]
  | seq s t, o => s.compile o ++ t.compile (o + s.size)
  | ite c s t, o =>
      [c.toInstr (o + 1) (o + s.size + 2)] ++ s.compile (o + 1) ++
        [PlanarRAMInstruction.jump (o + s.size + t.size + 2)] ++ t.compile (o + s.size + 2)
  | loop c b, o => [c.toInstr (o + 1) (o + b.size + 2)] ++ b.compile (o + 1) ++ [PlanarRAMInstruction.jump o]

theorem length_compile : ∀ (s : Stmt) (o : ℕ), (s.compile o).length = s.size
  | skip, _ => rfl
  | op _, _ => rfl
  | seq s t, o => by simp [compile, size, length_compile s, length_compile t]
  | ite c s t, o => by simp [compile, size, length_compile s, length_compile t]; try omega
  | loop c b, o => by simp [compile, size, length_compile b]; try omega

end Stmt

/-- Big-step semantics with operation count. -/
inductive Exec : Stmt → Mem → Mem → ℕ → Prop where
  | skip (m) : Exec .skip m m 0
  | op (o m) : Exec (.op o) m (o.apply m) 1
  | seq {s t m₁ m₂ m₃ c₁ c₂} : Exec s m₁ m₂ c₁ → Exec t m₂ m₃ c₂ → Exec (.seq s t) m₁ m₃ (c₁ + c₂)
  | iteT {c s t m m' k} : c.eval m → Exec s m m' k → Exec (.ite c s t) m m' (k + 2)
  | iteF {c s t m m' k} : ¬ c.eval m → Exec t m m' k → Exec (.ite c s t) m m' (k + 1)
  | loopT {c b m m' m'' k₁ k₂} : c.eval m → Exec b m m' k₁ → Exec (.loop c b) m' m'' k₂ →
      Exec (.loop c b) m m'' (k₁ + k₂ + 2)
  | loopF {c b m} : ¬ c.eval m → Exec (.loop c b) m m 1

/-- The code fragment `code` occupies positions `base, base+1, …` of `p`. -/
def CodeAt (p : List Instr) (base : ℕ) (code : List Instr) : Prop :=
  ∀ i, i < code.length → p[base + i]? = code[i]?

theorem CodeAt.append_left {p : List Instr} {o : ℕ} {a b : List Instr}
    (h : CodeAt p o (a ++ b)) : CodeAt p o a := by
  intro i hi
  have := h i (by simp; omega)
  rw [this, List.getElem?_append_left hi]

theorem CodeAt.append_right {p : List Instr} {o : ℕ} {a b : List Instr}
    (h : CodeAt p o (a ++ b)) : CodeAt p (o + a.length) b := by
  intro i hi
  have := h (a.length + i) (by simp; omega)
  rw [show o + a.length + i = o + (a.length + i) by omega, this,
    List.getElem?_append_right (by omega)]
  simp

theorem CodeAt.get {p : List Instr} {o : ℕ} {code : List Instr} (h : CodeAt p o code)
    (i : ℕ) (hi : i < code.length) : p[o + i]? = some code[i] := by
  rw [h i hi, List.getElem?_eq_getElem hi]

def toState (pc : ℕ) (m : Mem) : PlanarRAMState := ⟨pc, m.nat, m.real⟩

theorem run_add (p : List Instr) (s : PlanarRAMState) (a b : ℕ) :
    planarRAMRun p s (a + b) = planarRAMRun p (planarRAMRun p s a) b := by
  unfold planarRAMRun
  rw [Nat.add_comm, Function.iterate_add_apply]

theorem run_zero (p : List Instr) (s : PlanarRAMState) : planarRAMRun p s 0 = s := rfl

theorem run_one (p : List Instr) (s : PlanarRAMState) :
    planarRAMRun p s 1 = planarRAMStep p s := rfl

theorem step_op (p : List Instr) (pc : ℕ) (m : Mem) (o : Op) (h : p[pc]? = some o.toInstr) :
    planarRAMStep p (toState pc m) = toState (pc + 1) (o.apply m) := by
  unfold planarRAMStep
  simp only [toState] at h ⊢
  cases o <;> simp [h, Op.toInstr, Op.apply]

theorem step_cond (p : List Instr) (pc : ℕ) (m : Mem) (c : Cond) (y n : ℕ)
    (h : p[pc]? = some (c.toInstr y n)) :
    planarRAMStep p (toState pc m) = toState (if c.eval m then y else n) m := by
  classical
  unfold planarRAMStep
  simp only [toState] at h ⊢
  cases c with
  | natLe l r => by_cases hc : m.nat l ≤ m.nat r <;> simp [h, Cond.toInstr, Cond.eval, hc]
  | realLe l r => by_cases hc : m.real l ≤ m.real r <;> simp [h, Cond.toInstr, Cond.eval, hc]
  | natGt l r => by_cases hc : m.nat l ≤ m.nat r <;> simp [h, Cond.toInstr, Cond.eval, hc]
  | realGt l r => by_cases hc : m.real l ≤ m.real r <;> simp [h, Cond.toInstr, Cond.eval, hc]

theorem step_jump (p : List Instr) (pc : ℕ) (m : Mem) (j : ℕ)
    (h : p[pc]? = some (PlanarRAMInstruction.jump j)) :
    planarRAMStep p (toState pc m) = toState j m := by
  unfold planarRAMStep
  simp only [toState] at h ⊢
  simp [h]

theorem CodeAt.congr_base {p : List Instr} {o o' : ℕ} {c : List Instr}
    (h : CodeAt p o c) (e : o = o') : CodeAt p o' c := e ▸ h

theorem toState_congr {a b : ℕ} (m : Mem) (e : a = b) : toState a m = toState b m := e ▸ rfl

/-- Compiler correctness. -/
theorem exec_run {s : Stmt} {m m' : Mem} {k : ℕ} (hE : Exec s m m' k) :
    ∀ (p : List Instr) (o : ℕ), CodeAt p o (s.compile o) →
      planarRAMRun p (toState o m) k = toState (o + s.size) m' := by
  induction hE with
  | skip m => intro p o _; simp [run_zero, Stmt.size]
  | op o' m =>
      intro p o h
      have h0 := h.get 0 (by simp [Stmt.compile])
      simp only [Stmt.compile, Nat.add_zero] at h0
      rw [run_one, step_op p o m o' (by simpa using h0)]
      simp [Stmt.size]
  | @seq s t m₁ m₂ m₃ c₁ c₂ _ _ ih₁ ih₂ =>
      intro p o h
      simp only [Stmt.compile] at h
      rw [run_add, ih₁ p o h.append_left]
      have h2 := h.append_right
      rw [Stmt.length_compile] at h2
      rw [ih₂ p (o + s.size) h2]
      simp [Stmt.size, Nat.add_assoc]
  | @iteT c s t m m' k hc _ ih =>
      intro p o h
      simp only [Stmt.compile] at h
      have h0 : p[o]? = some (c.toInstr (o + 1) (o + s.size + 2)) := by
        simpa using h.get 0 (by simp)
      have hs : CodeAt p (o + 1) (s.compile (o + 1)) :=
        h.append_left.append_left.append_right.congr_base (by simp)
      have hj : p[o + 1 + s.size]? = some (PlanarRAMInstruction.jump (o + s.size + t.size + 2)) := by
        have := (h.append_left.append_right).get 0 (by simp)
        simp only [List.length_append, List.length_cons, List.length_nil, Stmt.length_compile,
          Nat.add_zero] at this
        rw [show o + 1 + s.size = o + (0 + 1 + s.size) by omega, this]
        simp
      rw [show k + 2 = 1 + (k + 1) by omega, run_add, run_one, step_cond p o m c _ _ h0,
        if_pos hc, run_add, ih p (o + 1) hs, run_one, step_jump p _ m' _ hj]
      exact toState_congr _ (by simp [Stmt.size]; omega)
  | @iteF c s t m m' k hc _ ih =>
      intro p o h
      simp only [Stmt.compile] at h
      have h0 : p[o]? = some (c.toInstr (o + 1) (o + s.size + 2)) := by
        simpa using h.get 0 (by simp)
      have ht : CodeAt p (o + s.size + 2) (t.compile (o + s.size + 2)) :=
        h.append_right.congr_base (by simp [Stmt.length_compile]; omega)
      rw [show k + 1 = 1 + k by omega, run_add, run_one, step_cond p o m c _ _ h0,
        if_neg hc, ih p (o + s.size + 2) ht]
      exact toState_congr _ (by simp [Stmt.size]; omega)
  | @loopT c b m m' m'' k₁ k₂ hc _ _ ih₁ ih₂ =>
      intro p o h
      have h' := h
      simp only [Stmt.compile] at h
      have h0 : p[o]? = some (c.toInstr (o + 1) (o + b.size + 2)) := by
        simpa using h.get 0 (by simp)
      have hb : CodeAt p (o + 1) (b.compile (o + 1)) :=
        h.append_left.append_right.congr_base (by simp)
      have hj : p[o + 1 + b.size]? = some (PlanarRAMInstruction.jump o) := by
        have := h.append_right.get 0 (by simp)
        simp only [List.length_append, List.length_cons, List.length_nil, Stmt.length_compile,
          Nat.add_zero] at this
        rw [show o + 1 + b.size = o + (0 + 1 + b.size) by omega, this]
        simp
      rw [show k₁ + k₂ + 2 = 1 + (k₁ + (1 + k₂)) by omega, run_add, run_one,
        step_cond p o m c _ _ h0, if_pos hc, run_add, ih₁ p (o + 1) hb, run_add, run_one,
        step_jump p _ m' _ hj]
      exact ih₂ p o h'
  | @loopF c b m hc =>
      intro p o h
      simp only [Stmt.compile] at h
      have h0 : p[o]? = some (c.toInstr (o + 1) (o + b.size + 2)) := by
        simpa using h.get 0 (by simp)
      rw [run_one, step_cond p o m c _ _ h0, if_neg hc]
      exact toState_congr _ (by simp [Stmt.size]; omega)

end WSL
end

-- ===== from Solutions/WS/Hoare.lean =====
section
set_option autoImplicit false

namespace WSL
open WilliamsonShmoys

/-- `Runs s m Q`: running `s` from `m` terminates in some `m'` after `c` operations with `Q m' c`. -/
def Runs (s : Stmt) (m : Mem) (Q : Mem → ℕ → Prop) : Prop :=
  ∃ m' c, Exec s m m' c ∧ Q m' c

namespace Runs

theorem mono {s : Stmt} {m : Mem} {Q Q' : Mem → ℕ → Prop} (h : Runs s m Q)
    (hQ : ∀ m' c, Q m' c → Q' m' c) : Runs s m Q' := by
  obtain ⟨m', c, hE, hq⟩ := h
  exact ⟨m', c, hE, hQ _ _ hq⟩

theorem skip {m : Mem} {Q : Mem → ℕ → Prop} (h : Q m 0) : Runs .skip m Q :=
  ⟨m, 0, .skip m, h⟩

theorem op {o : Op} {m : Mem} {Q : Mem → ℕ → Prop} (h : Q (o.apply m) 1) : Runs (.op o) m Q :=
  ⟨_, 1, .op o m, h⟩

theorem seq {s t : Stmt} {m : Mem} {Q : Mem → ℕ → Prop}
    (h : Runs s m (fun m₁ c₁ => Runs t m₁ (fun m₂ c₂ => Q m₂ (c₁ + c₂)))) :
    Runs (.seq s t) m Q := by
  obtain ⟨m₁, c₁, h₁, m₂, c₂, h₂, hq⟩ := h
  exact ⟨m₂, c₁ + c₂, .seq h₁ h₂, hq⟩

theorem ite {c : Cond} {s t : Stmt} {m : Mem} {Q : Mem → ℕ → Prop}
    (hT : c.eval m → Runs s m (fun m' k => Q m' (k + 2)))
    (hF : ¬ c.eval m → Runs t m (fun m' k => Q m' (k + 1))) :
    Runs (.ite c s t) m Q := by
  by_cases hc : c.eval m
  · obtain ⟨m', k, hE, hq⟩ := hT hc
    exact ⟨m', k + 2, .iteT hc hE, hq⟩
  · obtain ⟨m', k, hE, hq⟩ := hF hc
    exact ⟨m', k + 1, .iteF hc hE, hq⟩

/-- Loop rule with an invariant `I m acc` (acc = operations spent so far) and a variant `μ`. -/
theorem loop {c : Cond} {b : Stmt} (I : Mem → ℕ → Prop) (μ : Mem → ℕ) {Q : Mem → ℕ → Prop}
    (hstep : ∀ m acc, I m acc → c.eval m →
      Runs b m (fun m' k => I m' (acc + k + 2) ∧ μ m' < μ m))
    (hexit : ∀ m acc, I m acc → ¬ c.eval m → Q m (acc + 1)) :
    ∀ m acc, I m acc → Runs (.loop c b) m (fun m' k => Q m' (acc + k)) := by
  intro m
  induction h : μ m using Nat.strong_induction_on generalizing m with
  | _ v ih =>
    intro acc hI
    by_cases hc : c.eval m
    · obtain ⟨m', k, hE, hI', hμ⟩ := hstep m acc hI hc
      obtain ⟨m'', k', hE', hq⟩ := ih (μ m') (h ▸ hμ) m' rfl (acc + k + 2) hI'
      refine ⟨m'', k + k' + 2, .loopT hc hE hE', ?_⟩
      have : acc + k + 2 + k' = acc + (k + k' + 2) := by omega
      show Q m'' (acc + (k + k' + 2)); rw [← this]; exact hq
    · exact ⟨m, 1, .loopF hc, hexit m acc hI hc⟩

end Runs

/-- A whole program: `s` followed by `halt`. -/
def mkProgram (s : Stmt) : List Instr := s.compile 0 ++ [PlanarRAMInstruction.halt]

theorem mkProgram_codeAt (s : Stmt) : CodeAt (mkProgram s) 0 (s.compile 0) := by
  intro i hi
  simp only [mkProgram, Nat.zero_add]
  rw [List.getElem?_append_left hi]

theorem mkProgram_halt (s : Stmt) : (mkProgram s)[s.size]? = some PlanarRAMInstruction.halt := by
  simp only [mkProgram]
  rw [List.getElem?_append_right (by rw [Stmt.length_compile]), Stmt.length_compile]
  simp

theorem mkProgram_run {s : Stmt} {m m' : Mem} {k : ℕ} (h : Exec s m m' k) :
    planarRAMRun (mkProgram s) (toState 0 m) k = toState s.size m' := by
  have := exec_run h (mkProgram s) 0 (mkProgram_codeAt s)
  simpa using this

end WSL
end

-- ===== from Solutions/WS/Pack.lean =====
section
set_option autoImplicit false

namespace WSL
open WilliamsonShmoys

/-- Sequential composition of a list of statements. -/
def seqList : List Stmt → Stmt
  | [] => .skip
  | s :: l => .seq s (seqList l)

/-- Exec of a constant-cost straight-line block given by a function on memories. -/
theorem runs_seqList_ops (l : List Op) (m : Mem) :
    Exec (seqList (l.map Stmt.op)) m (l.foldl (fun m o => o.apply m) m) l.length := by
  induction l generalizing m with
  | nil => exact .skip m
  | cons o l ih =>
      simp only [List.map_cons, seqList, List.foldl_cons, List.length_cons]
      have := Exec.seq (Exec.op o m) (ih (o.apply m))
      rwa [Nat.add_comm] at this

/-- Variable region: `m₀ = 100`, cells `[K0, K)` never meet the output bitmap. -/
def K0 : ℕ := 10102
def Kend : ℕ := 10203

theorem output_cells_avoid (n i : ℕ) (hi : i < n) (a : ℕ) (ha : K0 ≤ a) (ha' : a < Kend) :
    2 + n * n + i ≠ a := by
  unfold K0 Kend at *
  intro h
  rcases Nat.lt_or_ge n 101 with hn | hn
  · have : n * n ≤ 100 * 100 := Nat.mul_le_mul (by omega) (by omega)
    omega
  · have : 101 * 101 ≤ n * n := Nat.mul_le_mul hn hn
    omega

/-- The packing block: cell 2 := Σ bits of the cells `addrs`, most significant first. -/
def packOps (addrs : List ℕ) : List Op :=
  Op.natConst 2 0 :: addrs.flatMap (fun a => [Op.natAdd 2 2 2, Op.natAdd 2 2 a])

def packVal (M : ℕ → ℕ) (addrs : List ℕ) (x : ℕ) : ℕ :=
  addrs.foldl (fun acc a => 2 * acc + M a) x

theorem packVal_congr (M M' : ℕ → ℕ) (addrs : List ℕ) (h : ∀ a ∈ addrs, M a = M' a) (x : ℕ) :
    packVal M addrs x = packVal M' addrs x := by
  induction addrs generalizing x with
  | nil => rfl
  | cons a l ih =>
      simp only [packVal, List.foldl_cons] at ih ⊢
      rw [h a (by simp), ih (fun b hb => h b (by simp [hb]))]

theorem pack_fold (addrs : List ℕ) (h2 : ∀ a ∈ addrs, a ≠ 2) (m : Mem) :
    (addrs.flatMap (fun a => [Op.natAdd 2 2 2, Op.natAdd 2 2 a])).foldl (fun m o => o.apply m) m =
      { m with nat := Function.update m.nat 2 (packVal m.nat addrs (m.nat 2)) } := by
  induction addrs generalizing m with
  | nil =>
      cases m; simp [packVal]
  | cons a l ih =>
      simp only [List.flatMap_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have ha : a ≠ 2 := h2 a (by simp)
      rw [ih (fun b hb => h2 b (by simp [hb]))]
      simp only [Op.apply, Function.update_self, Function.update_idem, Function.update_of_ne ha]
      rw [show packVal m.nat (a :: l) (m.nat 2) = packVal m.nat l (2 * m.nat 2 + m.nat a) from rfl,
        show m.nat 2 + m.nat 2 + m.nat a = 2 * m.nat 2 + m.nat a by ring]
      congr 2
      apply packVal_congr
      intro b hb
      rw [Function.update_of_ne (h2 b (by simp [hb]))]
      try rw [Function.update_of_ne (h2 b (by simp [hb]))]

end WSL
end

-- ===== from Solutions/WS/Macros.lean =====
section
set_option autoImplicit false

namespace WSL
open WilliamsonShmoys

/-! Reserved cells. `TMP` is clobbered by array macros, `ONE` always holds `1`. -/
def TMP : ℕ := K0
def ONE : ℕ := K0 + 1
def TMP2 : ℕ := K0 + 2

/-- Variable cell `j` (`j < 98`). -/
def var (j : ℕ) : ℕ := K0 + 3 + j

def cst (d v : ℕ) : Stmt := .op (.natConst d v)
def add (d l r : ℕ) : Stmt := .op (.natAdd d l r)
def sub (d l r : ℕ) : Stmt := .op (.natSub d l r)
def mov (d s : ℕ) : Stmt := .seq (cst TMP2 0) (add d s TMP2)
def inc (d : ℕ) : Stmt := add d d ONE
/-- `d := mem[mem[b] + mem[i]]` -/
def aget (d b i : ℕ) : Stmt := .seq (add TMP b i) (.op (.natLoad d TMP))
/-- `mem[mem[b] + mem[i]] := mem[s]` -/
def aset (b i s : ℕ) : Stmt := .seq (add TMP b i) (.op (.natStore TMP s))
/-- real `d := real[mem[b] + mem[i]]` -/
def rget (d b i : ℕ) : Stmt := .seq (add TMP b i) (.op (.realLoad d TMP))
/-- real `real[mem[b] + mem[i]] := real[s]` -/
def rset (b i s : ℕ) : Stmt := .seq (add TMP b i) (.op (.realStore TMP s))

/-- `while mem[i] < mem[N] do body` -/
def whileLt (i N : ℕ) (body : Stmt) : Stmt := .loop (.natGt N i) body
/-- `i := 0; while i < N do (body; i := i+1)` -/
def forUp (i N : ℕ) (body : Stmt) : Stmt :=
  .seq (cst i 0) (whileLt i N (.seq body (inc i)))

infixr:60 " ;; " => Stmt.seq

/-! Effect lemmas -/

section effects
variable (m : Mem)

@[simp] theorem nat_update_self (a v : ℕ) : Function.update m.nat a v a = v := by simp

theorem exec_cst (d v : ℕ) : Exec (cst d v) m { m with nat := Function.update m.nat d v } 1 :=
  .op _ m

theorem exec_add (d l r : ℕ) :
    Exec (add d l r) m { m with nat := Function.update m.nat d (m.nat l + m.nat r) } 1 :=
  .op _ m

theorem exec_sub (d l r : ℕ) :
    Exec (sub d l r) m { m with nat := Function.update m.nat d (m.nat l - m.nat r) } 1 :=
  .op _ m

end effects

/-- Memories agreeing outside a set of nat cells, with equal real memory. -/
def NatFrame (A : ℕ → Prop) (m m' : Mem) : Prop :=
  (∀ a, ¬ A a → m'.nat a = m.nat a) ∧ m'.real = m.real

theorem NatFrame.refl (A : ℕ → Prop) (m : Mem) : NatFrame A m m := ⟨fun _ _ => rfl, rfl⟩

theorem NatFrame.trans {A B : ℕ → Prop} {m₁ m₂ m₃ : Mem} (h₁ : NatFrame A m₁ m₂)
    (h₂ : NatFrame B m₂ m₃) : NatFrame (fun a => A a ∨ B a) m₁ m₃ :=
  ⟨fun a ha => by rw [h₂.1 a (fun h => ha (Or.inr h)), h₁.1 a (fun h => ha (Or.inl h))],
    by rw [h₂.2, h₁.2]⟩

theorem NatFrame.mono {A B : ℕ → Prop} {m m' : Mem} (h : NatFrame A m m')
    (hAB : ∀ a, A a → B a) : NatFrame B m m' :=
  ⟨fun a ha => h.1 a (fun h' => ha (hAB a h')), h.2⟩

/-- Runs with a cost bound. -/
theorem Runs.of_exec {s : Stmt} {m m' : Mem} {k : ℕ} {Q : Mem → ℕ → Prop} (h : Exec s m m' k)
    (hq : Q m' k) : Runs s m Q := ⟨m', k, h, hq⟩

theorem runs_aget (d b i : ℕ) (m : Mem) (ha : m.nat b + m.nat i ≠ TMP) :
    Runs (aget d b i) m (fun m' k => k = 2 ∧
      m'.nat = Function.update (Function.update m.nat TMP (m.nat b + m.nat i)) d
        (m.nat (m.nat b + m.nat i)) ∧ m'.real = m.real) := by
  refine ⟨_, 2, .seq (.op _ m) (.op _ _), rfl, ?_, rfl⟩
  simp [Op.apply, Function.update_of_ne ha]

theorem runs_aset (b i s : ℕ) (m : Mem) (hs : s ≠ TMP) :
    Runs (aset b i s) m (fun m' k => k = 2 ∧
      m'.nat = Function.update (Function.update m.nat TMP (m.nat b + m.nat i))
        (m.nat b + m.nat i) (m.nat s) ∧ m'.real = m.real) := by
  refine ⟨_, 2, .seq (.op _ m) (.op _ _), rfl, ?_, rfl⟩
  simp [Op.apply, Function.update_of_ne hs]

theorem runs_rget (d b i : ℕ) (m : Mem) :
    Runs (rget d b i) m (fun m' k => k = 2 ∧
      m'.nat = Function.update m.nat TMP (m.nat b + m.nat i) ∧
      m'.real = Function.update m.real d (m.real (m.nat b + m.nat i))) := by
  refine ⟨_, 2, .seq (.op _ m) (.op _ _), rfl, ?_, ?_⟩ <;> simp [Op.apply]

theorem runs_rset (b i s : ℕ) (m : Mem) :
    Runs (rset b i s) m (fun m' k => k = 2 ∧
      m'.nat = Function.update m.nat TMP (m.nat b + m.nat i) ∧
      m'.real = Function.update m.real (m.nat b + m.nat i) (m.real s)) := by
  refine ⟨_, 2, .seq (.op _ m) (.op _ _), rfl, ?_, ?_⟩ <;> simp [Op.apply]

/-- Generic counted loop: invariant `I j m acc` at the top of iteration `j` (before the loop
test). The body may not change `i`, `N` or `ONE`; `I` must not depend on cell `i`. One
iteration costs the body plus 3 (test, increment, jump back). -/
theorem runs_forUp (i N : ℕ) (body : Stmt) (I : ℕ → Mem → ℕ → Prop) (Q : Mem → ℕ → Prop)
    (n₀ : ℕ) (hiN : i ≠ N) (hiO : i ≠ ONE) (hNO : N ≠ ONE)
    (hIi : ∀ j m acc v, I j m acc → I j { m with nat := Function.update m.nat i v } acc)
    (hbody : ∀ j m acc, j < n₀ → I j m acc → m.nat i = j → m.nat N = n₀ → m.nat ONE = 1 →
      Runs body m (fun m' k => I (j + 1) m' (acc + k + 3) ∧ m'.nat i = j ∧ m'.nat N = n₀ ∧
        m'.nat ONE = 1))
    (hexit : ∀ m acc, I n₀ m acc → m.nat i = n₀ → Q m (acc + 1))
    (m : Mem) (acc : ℕ) (hN : m.nat N = n₀) (hO : m.nat ONE = 1)
    (hI : I 0 m (acc + 1)) :
    Runs (forUp i N body) m (fun m' k => Q m' (acc + k)) := by
  unfold forUp
  apply Runs.seq
  refine ⟨_, 1, exec_cst m i 0, ?_⟩
  let J : Mem → ℕ → Prop := fun m' a =>
    ∃ j, j ≤ n₀ ∧ m'.nat i = j ∧ m'.nat N = n₀ ∧ m'.nat ONE = 1 ∧ I j m' a
  have hJ0 : J { m with nat := Function.update m.nat i 0 } (acc + 1) :=
    ⟨0, Nat.zero_le _, by simp, by simp [Function.update_of_ne hiN.symm, hN],
      by simp [Function.update_of_ne hiO.symm, hO], hIi 0 m (acc + 1) 0 hI⟩
  have := Runs.loop (c := .natGt N i) (b := body ;; inc i) J
    (fun m' => n₀ - m'.nat i) (Q := fun m' a => Q m' a)
    (by
      intro m' a ⟨j, hj, hi, hN', hO', hIj⟩ hc
      simp only [Cond.eval] at hc
      have hjlt : j < n₀ := by omega
      apply Runs.seq
      apply (hbody j m' a hjlt hIj hi hN' hO').mono
      intro m'' k ⟨hI', hi', hN'', hO''⟩
      refine ⟨_, 1, exec_add m'' i i ONE, ?_⟩
      refine ⟨⟨j + 1, by omega, by simp [hi', hO''], ?_, ?_, ?_⟩, ?_⟩
      · simp [Function.update_of_ne hiN.symm, hN'']
      · simp [Function.update_of_ne hiO.symm, hO'']
      · have : a + (k + 1) + 2 = a + k + 3 := by omega
        rw [this]
        exact hIi _ _ _ _ hI'
      · simp [hi', hO'', hi]; omega)
    (by
      intro m' a ⟨j, hj, hi, hN', hO', hIj⟩ hc
      simp only [Cond.eval, not_not] at hc
      have : j = n₀ := by omega
      subst this
      exact hexit m' a hIj hi)
    _ (acc + 1) hJ0
  refine this.mono ?_
  intro m' k hq
  rw [show acc + 1 + k = acc + (1 + k) by omega] at hq
  exact hq

end WSL
end

-- ===== from Solutions/WS/AL.lean =====
section
/-!
# Abstract array layer

An abstract state has variables, bounded nat arrays, an unbounded nat heap, real variables,
bounded real arrays and an unbounded real heap. A static `Layout` places them in disjoint parts
of the RAM memory; `Rel L σ m` says that memory `m` represents `σ`.
-/

set_option autoImplicit false

namespace WSL
open WilliamsonShmoys

structure AState where
  v : ℕ → ℕ
  a : ℕ → ℕ → ℕ
  h : ℕ → ℕ
  r : ℕ → ℝ
  ra : ℕ → ℕ → ℝ
  rh : ℕ → ℝ

structure Layout where
  tag : ℕ
  nv : ℕ
  cell : ℕ → ℕ
  na : ℕ
  abv : ℕ → ℕ
  abase : ℕ → ℕ
  asize : ℕ → ℕ
  hbv : ℕ
  hbase : ℕ
  nr : ℕ
  rcell : ℕ → ℕ
  nra : ℕ
  rabv : ℕ → ℕ
  rabase : ℕ → ℕ
  rasize : ℕ → ℕ
  rhbv : ℕ
  rhbase : ℕ
  one : ℕ

namespace Layout

variable (L : Layout)

/-- A variable that is not used to hold a base address. -/
def Writable (x : ℕ) : Prop :=
  x < L.nv ∧ (∀ A < L.na, L.abv A ≠ x) ∧ L.hbv ≠ x ∧ (∀ A < L.nra, L.rabv A ≠ x) ∧ L.rhbv ≠ x ∧
    L.one ≠ x

/-- Static well-formedness of a layout. -/
structure WF : Prop where
  cell_inj : ∀ x < L.nv, ∀ y < L.nv, L.cell x = L.cell y → x = y
  cell_tmp : ∀ x < L.nv, L.cell x ≠ TMP ∧ L.cell x ≠ TMP2
  tmp_ne : TMP ≠ TMP2
  abv_lt : ∀ A < L.na, L.abv A < L.nv
  hbv_lt : L.hbv < L.nv
  rabv_lt : ∀ A < L.nra, L.rabv A < L.nv
  rhbv_lt : L.rhbv < L.nv
  one_lt : L.one < L.nv
  arr_cell : ∀ A < L.na, ∀ j < L.asize A, ∀ x < L.nv, L.abase A + j ≠ L.cell x
  arr_tmp : ∀ A < L.na, ∀ j < L.asize A, L.abase A + j ≠ TMP ∧ L.abase A + j ≠ TMP2
  arr_disj : ∀ A < L.na, ∀ B < L.na, ∀ i < L.asize A, ∀ j < L.asize B,
    L.abase A + i = L.abase B + j → A = B ∧ i = j
  heap_arr : ∀ A < L.na, L.abase A + L.asize A ≤ L.hbase
  heap_cell : ∀ x < L.nv, L.cell x < L.hbase
  heap_tmp : TMP < L.hbase ∧ TMP2 < L.hbase
  rcell_inj : ∀ x < L.nr, ∀ y < L.nr, L.rcell x = L.rcell y → x = y
  rarr_cell : ∀ A < L.nra, ∀ j < L.rasize A, ∀ x < L.nr, L.rabase A + j ≠ L.rcell x
  rarr_disj : ∀ A < L.nra, ∀ B < L.nra, ∀ i < L.rasize A, ∀ j < L.rasize B,
    L.rabase A + i = L.rabase B + j → A = B ∧ i = j
  rheap_arr : ∀ A < L.nra, L.rabase A + L.rasize A ≤ L.rhbase
  rheap_cell : ∀ x < L.nr, L.rcell x < L.rhbase

end Layout

/-- Memory `m` represents the abstract state `σ` under layout `L`. -/
structure Rel (L : Layout) (σ : AState) (m : Mem) : Prop where
  vars : ∀ x < L.nv, m.nat (L.cell x) = σ.v x
  bases : ∀ A < L.na, σ.v (L.abv A) = L.abase A
  hb : σ.v L.hbv = L.hbase
  rbases : ∀ A < L.nra, σ.v (L.rabv A) = L.rabase A
  rhb : σ.v L.rhbv = L.rhbase
  one : σ.v L.one = 1
  arrs : ∀ A < L.na, ∀ j < L.asize A, m.nat (L.abase A + j) = σ.a A j
  heap : ∀ j, m.nat (L.hbase + j) = σ.h j
  rvars : ∀ x < L.nr, m.real (L.rcell x) = σ.r x
  rarrs : ∀ A < L.nra, ∀ j < L.rasize A, m.real (L.rabase A + j) = σ.ra A j
  rheap : ∀ j, m.real (L.rhbase + j) = σ.rh j

namespace Rel

variable {L : Layout} {σ : AState} {m : Mem}

/-- Changing the temporaries does not affect the representation. -/
theorem update_tmp (hL : L.WF) (h : Rel L σ m) (t v : ℕ) (ht : t = TMP ∨ t = TMP2) :
    Rel L σ { m with nat := Function.update m.nat t v } := by
  have hne : ∀ x < L.nv, L.cell x ≠ t := by
    intro x hx; rcases ht with rfl | rfl
    · exact (hL.cell_tmp x hx).1
    · exact (hL.cell_tmp x hx).2
  refine ⟨?_, h.bases, h.hb, h.rbases, h.rhb, h.one, ?_, ?_, h.rvars, h.rarrs, h.rheap⟩
  · intro x hx; simp [Function.update_of_ne (hne x hx), h.vars x hx]
  · intro A hA j hj
    have : L.abase A + j ≠ t := by
      rcases ht with rfl | rfl
      · exact (hL.arr_tmp A hA j hj).1
      · exact (hL.arr_tmp A hA j hj).2
    simp [Function.update_of_ne this, h.arrs A hA j hj]
  · intro j
    have : L.hbase + j ≠ t := by
      rcases ht with rfl | rfl
      · have := hL.heap_tmp.1; omega
      · have := hL.heap_tmp.2; omega
    simp [Function.update_of_ne this, h.heap j]

/-- Writing a (writable) variable. -/
theorem update_var (hL : L.WF) (h : Rel L σ m) (x : ℕ) (hx : L.Writable x) (v : ℕ) :
    Rel L { σ with v := Function.update σ.v x v } { m with nat := Function.update m.nat (L.cell x) v } := by
  obtain ⟨hxv, hA, hH, hRA, hRH, hO⟩ := hx
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h.rvars, h.rarrs, h.rheap⟩
  · intro y hy
    by_cases hxy : y = x
    · subst hxy; simp
    · have : L.cell y ≠ L.cell x := fun e => hxy (hL.cell_inj y hy x hxv e)
      simp [Function.update_of_ne this, Function.update_of_ne hxy, h.vars y hy]
  · intro A hA'; simp [Function.update_of_ne (hA A hA'), h.bases A hA']
  · simp [Function.update_of_ne hH, h.hb]
  · intro A hA'; simp [Function.update_of_ne (hRA A hA'), h.rbases A hA']
  · simp [Function.update_of_ne hRH, h.rhb]
  · simp [Function.update_of_ne hO, h.one]
  · intro A hA' j hj
    simp [Function.update_of_ne (hL.arr_cell A hA' j hj x hxv), h.arrs A hA' j hj]
  · intro j
    have := hL.heap_cell x hxv
    simp [Function.update_of_ne (show L.hbase + j ≠ L.cell x by omega), h.heap j]

/-- Writing an array entry. -/
theorem update_arr (hL : L.WF) (h : Rel L σ m) (A : ℕ) (hA : A < L.na) (j : ℕ)
    (hj : j < L.asize A) (v : ℕ) :
    Rel L { σ with a := Function.update σ.a A (Function.update (σ.a A) j v) }
      { m with nat := Function.update m.nat (L.abase A + j) v } := by
  refine ⟨?_, h.bases, h.hb, h.rbases, h.rhb, h.one, ?_, ?_, h.rvars, h.rarrs, h.rheap⟩
  · intro y hy
    simp [Function.update_of_ne (hL.arr_cell A hA j hj y hy).symm, h.vars y hy]
  · intro B hB i hi
    by_cases hAB : B = A
    · subst hAB
      by_cases hij : i = j
      · subst hij; simp
      · have : L.abase B + i ≠ L.abase B + j := by omega
        simp [Function.update_of_ne this, Function.update_of_ne hij, h.arrs B hB i hi]
    · have : L.abase B + i ≠ L.abase A + j := fun e => hAB (hL.arr_disj B hB A hA i hi j hj e).1
      simp [Function.update_of_ne this, Function.update_of_ne hAB, h.arrs B hB i hi]
  · intro i
    have := hL.heap_arr A hA
    simp [Function.update_of_ne (show L.hbase + i ≠ L.abase A + j by omega), h.heap i]

/-- Writing a heap entry. -/
theorem update_heap (hL : L.WF) (h : Rel L σ m) (j v : ℕ) :
    Rel L { σ with h := Function.update σ.h j v } { m with nat := Function.update m.nat (L.hbase + j) v } := by
  refine ⟨?_, h.bases, h.hb, h.rbases, h.rhb, h.one, ?_, ?_, h.rvars, h.rarrs, h.rheap⟩
  · intro y hy
    have := hL.heap_cell y hy
    simp [Function.update_of_ne (show L.cell y ≠ L.hbase + j by omega), h.vars y hy]
  · intro B hB i hi
    have := hL.heap_arr B hB
    simp [Function.update_of_ne (show L.abase B + i ≠ L.hbase + j by omega), h.arrs B hB i hi]
  · intro i
    by_cases hij : i = j
    · subst hij; simp
    · simp [Function.update_of_ne (show L.hbase + i ≠ L.hbase + j by omega),
        Function.update_of_ne hij, h.heap i]

theorem update_rvar (hL : L.WF) (h : Rel L σ m) (x : ℕ) (hx : x < L.nr) (v : ℝ) :
    Rel L { σ with r := Function.update σ.r x v } { m with real := Function.update m.real (L.rcell x) v } := by
  refine ⟨h.vars, h.bases, h.hb, h.rbases, h.rhb, h.one, h.arrs, h.heap, ?_, ?_, ?_⟩
  · intro y hy
    by_cases hxy : y = x
    · subst hxy; simp
    · have : L.rcell y ≠ L.rcell x := fun e => hxy (hL.rcell_inj y hy x hx e)
      simp [Function.update_of_ne this, Function.update_of_ne hxy, h.rvars y hy]
  · intro A hA j hj
    simp [Function.update_of_ne (hL.rarr_cell A hA j hj x hx), h.rarrs A hA j hj]
  · intro j
    have := hL.rheap_cell x hx
    simp [Function.update_of_ne (show L.rhbase + j ≠ L.rcell x by omega), h.rheap j]

theorem update_rarr (hL : L.WF) (h : Rel L σ m) (A : ℕ) (hA : A < L.nra) (j : ℕ)
    (hj : j < L.rasize A) (v : ℝ) :
    Rel L { σ with ra := Function.update σ.ra A (Function.update (σ.ra A) j v) }
      { m with real := Function.update m.real (L.rabase A + j) v } := by
  refine ⟨h.vars, h.bases, h.hb, h.rbases, h.rhb, h.one, h.arrs, h.heap, ?_, ?_, ?_⟩
  · intro y hy
    simp [Function.update_of_ne (hL.rarr_cell A hA j hj y hy).symm, h.rvars y hy]
  · intro B hB i hi
    by_cases hAB : B = A
    · subst hAB
      by_cases hij : i = j
      · subst hij; simp
      · have : L.rabase B + i ≠ L.rabase B + j := by omega
        simp [Function.update_of_ne this, Function.update_of_ne hij, h.rarrs B hB i hi]
    · have : L.rabase B + i ≠ L.rabase A + j := fun e => hAB (hL.rarr_disj B hB A hA i hi j hj e).1
      simp [Function.update_of_ne this, Function.update_of_ne hAB, h.rarrs B hB i hi]
  · intro i
    have := hL.rheap_arr A hA
    simp [Function.update_of_ne (show L.rhbase + i ≠ L.rabase A + j by omega), h.rheap i]

theorem update_rheap (hL : L.WF) (h : Rel L σ m) (j : ℕ) (v : ℝ) :
    Rel L { σ with rh := Function.update σ.rh j v } { m with real := Function.update m.real (L.rhbase + j) v } := by
  refine ⟨h.vars, h.bases, h.hb, h.rbases, h.rhb, h.one, h.arrs, h.heap, ?_, ?_, ?_⟩
  · intro y hy
    have := hL.rheap_cell y hy
    simp [Function.update_of_ne (show L.rcell y ≠ L.rhbase + j by omega), h.rvars y hy]
  · intro B hB i hi
    have := hL.rheap_arr B hB
    simp [Function.update_of_ne (show L.rabase B + i ≠ L.rhbase + j by omega), h.rarrs B hB i hi]
  · intro i
    by_cases hij : i = j
    · subst hij; simp
    · simp [Function.update_of_ne (show L.rhbase + i ≠ L.rhbase + j by omega),
        Function.update_of_ne hij, h.rheap i]

end Rel

end WSL
end

-- ===== from Solutions/WS/ALMacros.lean =====
section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace WSL
open WilliamsonShmoys

namespace AState
variable (σ : AState)
def setV (x c : ℕ) : AState := { σ with v := Function.update σ.v x c }
def setA (A j c : ℕ) : AState := { σ with a := Function.update σ.a A (Function.update (σ.a A) j c) }
def setH (j c : ℕ) : AState := { σ with h := Function.update σ.h j c }
def setR (x : ℕ) (c : ℝ) : AState := { σ with r := Function.update σ.r x c }
def setRA (A j : ℕ) (c : ℝ) : AState :=
  { σ with ra := Function.update σ.ra A (Function.update (σ.ra A) j c) }
def setRH (j : ℕ) (c : ℝ) : AState := { σ with rh := Function.update σ.rh j c }

@[simp] theorem setV_v (x c : ℕ) : (σ.setV x c).v = Function.update σ.v x c := rfl
@[simp] theorem setV_a (x c : ℕ) : (σ.setV x c).a = σ.a := rfl
@[simp] theorem setV_h (x c : ℕ) : (σ.setV x c).h = σ.h := rfl
@[simp] theorem setV_r (x c : ℕ) : (σ.setV x c).r = σ.r := rfl
@[simp] theorem setV_ra (x c : ℕ) : (σ.setV x c).ra = σ.ra := rfl
@[simp] theorem setV_rh (x c : ℕ) : (σ.setV x c).rh = σ.rh := rfl
@[simp] theorem setA_v (A j c : ℕ) : (σ.setA A j c).v = σ.v := rfl
@[simp] theorem setA_a (A j c : ℕ) :
    (σ.setA A j c).a = Function.update σ.a A (Function.update (σ.a A) j c) := rfl
@[simp] theorem setA_h (A j c : ℕ) : (σ.setA A j c).h = σ.h := rfl
@[simp] theorem setA_r (A j c : ℕ) : (σ.setA A j c).r = σ.r := rfl
@[simp] theorem setA_ra (A j c : ℕ) : (σ.setA A j c).ra = σ.ra := rfl
@[simp] theorem setA_rh (A j c : ℕ) : (σ.setA A j c).rh = σ.rh := rfl
@[simp] theorem setH_v (j c : ℕ) : (σ.setH j c).v = σ.v := rfl
@[simp] theorem setH_a (j c : ℕ) : (σ.setH j c).a = σ.a := rfl
@[simp] theorem setH_h (j c : ℕ) : (σ.setH j c).h = Function.update σ.h j c := rfl
@[simp] theorem setH_r (j c : ℕ) : (σ.setH j c).r = σ.r := rfl
@[simp] theorem setH_ra (j c : ℕ) : (σ.setH j c).ra = σ.ra := rfl
@[simp] theorem setH_rh (j c : ℕ) : (σ.setH j c).rh = σ.rh := rfl
@[simp] theorem setR_v (x : ℕ) (c : ℝ) : (σ.setR x c).v = σ.v := rfl
@[simp] theorem setR_a (x : ℕ) (c : ℝ) : (σ.setR x c).a = σ.a := rfl
@[simp] theorem setR_h (x : ℕ) (c : ℝ) : (σ.setR x c).h = σ.h := rfl
@[simp] theorem setR_r (x : ℕ) (c : ℝ) : (σ.setR x c).r = Function.update σ.r x c := rfl
@[simp] theorem setR_ra (x : ℕ) (c : ℝ) : (σ.setR x c).ra = σ.ra := rfl
@[simp] theorem setR_rh (x : ℕ) (c : ℝ) : (σ.setR x c).rh = σ.rh := rfl
@[simp] theorem setRA_v (A j : ℕ) (c : ℝ) : (σ.setRA A j c).v = σ.v := rfl
@[simp] theorem setRA_a (A j : ℕ) (c : ℝ) : (σ.setRA A j c).a = σ.a := rfl
@[simp] theorem setRA_h (A j : ℕ) (c : ℝ) : (σ.setRA A j c).h = σ.h := rfl
@[simp] theorem setRA_r (A j : ℕ) (c : ℝ) : (σ.setRA A j c).r = σ.r := rfl
@[simp] theorem setRA_ra (A j : ℕ) (c : ℝ) :
    (σ.setRA A j c).ra = Function.update σ.ra A (Function.update (σ.ra A) j c) := rfl
@[simp] theorem setRA_rh (A j : ℕ) (c : ℝ) : (σ.setRA A j c).rh = σ.rh := rfl
@[simp] theorem setRH_v (j : ℕ) (c : ℝ) : (σ.setRH j c).v = σ.v := rfl
@[simp] theorem setRH_a (j : ℕ) (c : ℝ) : (σ.setRH j c).a = σ.a := rfl
@[simp] theorem setRH_h (j : ℕ) (c : ℝ) : (σ.setRH j c).h = σ.h := rfl
@[simp] theorem setRH_r (j : ℕ) (c : ℝ) : (σ.setRH j c).r = σ.r := rfl
@[simp] theorem setRH_ra (j : ℕ) (c : ℝ) : (σ.setRH j c).ra = σ.ra := rfl
@[simp] theorem setRH_rh (j : ℕ) (c : ℝ) : (σ.setRH j c).rh = Function.update σ.rh j c := rfl
end AState

namespace Layout
variable (L : Layout)

def setv (x c : ℕ) : Stmt := cst (L.cell x) c
def addv (x y z : ℕ) : Stmt := add (L.cell x) (L.cell y) (L.cell z)
def subv (x y z : ℕ) : Stmt := sub (L.cell x) (L.cell y) (L.cell z)
def incv (x : ℕ) : Stmt := add (L.cell x) (L.cell x) (L.cell L.one)
def decv (x : ℕ) : Stmt := sub (L.cell x) (L.cell x) (L.cell L.one)
def geta (x A i : ℕ) : Stmt := add TMP (L.cell (L.abv A)) (L.cell i) ;; .op (.natLoad (L.cell x) TMP)
def seta (A i y : ℕ) : Stmt := add TMP (L.cell (L.abv A)) (L.cell i) ;; .op (.natStore TMP (L.cell y))
def geth (x i : ℕ) : Stmt := add TMP (L.cell L.hbv) (L.cell i) ;; .op (.natLoad (L.cell x) TMP)
def seth (i y : ℕ) : Stmt := add TMP (L.cell L.hbv) (L.cell i) ;; .op (.natStore TMP (L.cell y))
def rzero (x : ℕ) : Stmt := .op (.realZero (L.rcell x))
def radd (x y z : ℕ) : Stmt := .op (.realAdd (L.rcell x) (L.rcell y) (L.rcell z))
def rsub (x y z : ℕ) : Stmt := .op (.realSub (L.rcell x) (L.rcell y) (L.rcell z))
def rgeta (x A i : ℕ) : Stmt :=
  add TMP (L.cell (L.rabv A)) (L.cell i) ;; .op (.realLoad (L.rcell x) TMP)
def rseta (A i y : ℕ) : Stmt :=
  add TMP (L.cell (L.rabv A)) (L.cell i) ;; .op (.realStore TMP (L.rcell y))
def rgeth (x i : ℕ) : Stmt := add TMP (L.cell L.rhbv) (L.cell i) ;; .op (.realLoad (L.rcell x) TMP)
def rseth (i y : ℕ) : Stmt := add TMP (L.cell L.rhbv) (L.cell i) ;; .op (.realStore TMP (L.rcell y))

def cLe (x y : ℕ) : Cond := .natLe (L.cell x) (L.cell y)
def cGt (x y : ℕ) : Cond := .natGt (L.cell x) (L.cell y)
def cRLe (x y : ℕ) : Cond := .realLe (L.rcell x) (L.rcell y)
def cRGt (x y : ℕ) : Cond := .realGt (L.rcell x) (L.rcell y)

/-- `i := 0; while i < N do (body; i++)` -/
def forUpA (i N : ℕ) (body : Stmt) : Stmt := L.setv i 0 ;; .loop (L.cGt N i) (body ;; L.incv i)

end Layout

/-- Loop rule with the variant carried inside the invariant. -/
theorem Runs.loop' {c : Cond} {b : Stmt} (I : Mem → ℕ → ℕ → Prop) {Q : Mem → ℕ → Prop}
    (hstep : ∀ m acc v, I m acc v → c.eval m →
      Runs b m (fun m' k => ∃ v', v' < v ∧ I m' (acc + k + 2) v'))
    (hexit : ∀ m acc v, I m acc v → ¬ c.eval m → Q m (acc + 1)) :
    ∀ v m acc, I m acc v → Runs (.loop c b) m (fun m' k => Q m' (acc + k)) := by
  intro v
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    intro m acc hI
    by_cases hc : c.eval m
    · obtain ⟨m', k, hE, v', hv', hI'⟩ := hstep m acc v hI hc
      obtain ⟨m'', k', hE', hq⟩ := ih v' hv' m' (acc + k + 2) hI'
      refine ⟨m'', k + k' + 2, .loopT hc hE hE', ?_⟩
      have : acc + k + 2 + k' = acc + (k + k' + 2) := by omega
      show Q m'' (acc + (k + k' + 2)); rw [← this]; exact hq
    · exact ⟨m, 1, .loopF hc, hexit m acc v hI hc⟩

section lemmas
variable {L : Layout} (hL : L.WF) {σ : AState} {m : Mem}
include hL

theorem Layout.Writable.lt {x : ℕ} (hx : L.Writable x) : x < L.nv := hx.1

theorem cLe_eval (h : Rel L σ m) {x y : ℕ} (hx : x < L.nv) (hy : y < L.nv) :
    (L.cLe x y).eval m ↔ σ.v x ≤ σ.v y := by
  simp [Layout.cLe, Cond.eval, h.vars x hx, h.vars y hy]

theorem cGt_eval (h : Rel L σ m) {x y : ℕ} (hx : x < L.nv) (hy : y < L.nv) :
    (L.cGt x y).eval m ↔ σ.v y < σ.v x := by
  simp [Layout.cGt, Cond.eval, h.vars x hx, h.vars y hy]

theorem cRLe_eval (h : Rel L σ m) {x y : ℕ} (hx : x < L.nr) (hy : y < L.nr) :
    (L.cRLe x y).eval m ↔ σ.r x ≤ σ.r y := by
  simp [Layout.cRLe, Cond.eval, h.rvars x hx, h.rvars y hy]

theorem cRGt_eval (h : Rel L σ m) {x y : ℕ} (hx : x < L.nr) (hy : y < L.nr) :
    (L.cRGt x y).eval m ↔ σ.r y < σ.r x := by
  simp [Layout.cRGt, Cond.eval, h.rvars x hx, h.rvars y hy]

variable {Q : Mem → ℕ → Prop}

theorem runs_setv (h : Rel L σ m) {x : ℕ} (hx : L.Writable x) (c : ℕ) :
    Runs (L.setv x c) m (fun m' k => k = 1 ∧ Rel L (σ.setV x c) m') :=
  ⟨_, 1, .op _ m, rfl, by simpa [AState.setV, Op.apply] using h.update_var hL x hx c⟩

theorem runs_addv (h : Rel L σ m) {x y z : ℕ} (hx : L.Writable x) (hy : y < L.nv) (hz : z < L.nv) :
    Runs (L.addv x y z) m (fun m' k => k = 1 ∧ Rel L (σ.setV x (σ.v y + σ.v z)) m') := by
  refine ⟨_, 1, .op _ m, rfl, ?_⟩
  have := h.update_var hL x hx (σ.v y + σ.v z)
  simpa [Op.apply, h.vars y hy, h.vars z hz, AState.setV] using this

theorem runs_subv (h : Rel L σ m) {x y z : ℕ} (hx : L.Writable x) (hy : y < L.nv) (hz : z < L.nv) :
    Runs (L.subv x y z) m (fun m' k => k = 1 ∧ Rel L (σ.setV x (σ.v y - σ.v z)) m') := by
  refine ⟨_, 1, .op _ m, rfl, ?_⟩
  have := h.update_var hL x hx (σ.v y - σ.v z)
  simpa [Op.apply, h.vars y hy, h.vars z hz, AState.setV] using this

theorem runs_incv (h : Rel L σ m) {x : ℕ} (hx : L.Writable x) :
    Runs (L.incv x) m (fun m' k => k = 1 ∧ Rel L (σ.setV x (σ.v x + 1)) m') := by
  have := runs_addv hL h hx hx.1 hL.one_lt (y := x) (z := L.one)
  rw [h.one] at this; exact this

theorem runs_decv (h : Rel L σ m) {x : ℕ} (hx : L.Writable x) :
    Runs (L.decv x) m (fun m' k => k = 1 ∧ Rel L (σ.setV x (σ.v x - 1)) m') := by
  have := runs_subv hL h hx hx.1 hL.one_lt (y := x) (z := L.one)
  rw [h.one] at this; exact this

theorem runs_geta (h : Rel L σ m) {x A i : ℕ} (hx : L.Writable x) (hA : A < L.na) (hi : i < L.nv)
    (hb : σ.v i < L.asize A) :
    Runs (L.geta x A i) m (fun m' k => k = 2 ∧ Rel L (σ.setV x (σ.a A (σ.v i))) m') := by
  refine ⟨_, 2, .seq (.op _ m) (.op _ _), rfl, ?_⟩
  have hR := h.update_tmp hL TMP (L.abase A + σ.v i) (Or.inl rfl)
  have hR2 := hR.update_var hL x hx (σ.a A (σ.v i))
  have hbase : m.nat (L.cell (L.abv A)) = L.abase A := by
    rw [h.vars _ (hL.abv_lt A hA), h.bases A hA]
  have hne := (hL.arr_tmp A hA _ hb).1
  simpa [Op.apply, hbase, h.vars i hi, Function.update_of_ne hne, h.arrs A hA _ hb, AState.setV] using hR2

theorem runs_seta (h : Rel L σ m) {A i y : ℕ} (hA : A < L.na) (hi : i < L.nv) (hy : y < L.nv)
    (hb : σ.v i < L.asize A) :
    Runs (L.seta A i y) m (fun m' k => k = 2 ∧ Rel L (σ.setA A (σ.v i) (σ.v y)) m') := by
  refine ⟨_, 2, .seq (.op _ m) (.op _ _), rfl, ?_⟩
  have hR := h.update_tmp hL TMP (L.abase A + σ.v i) (Or.inl rfl)
  have hR2 := hR.update_arr hL A hA (σ.v i) hb (σ.v y)
  have hbase : m.nat (L.cell (L.abv A)) = L.abase A := by
    rw [h.vars _ (hL.abv_lt A hA), h.bases A hA]
  have hyT : L.cell y ≠ TMP := (hL.cell_tmp y hy).1
  simpa [Op.apply, hbase, h.vars i hi, Function.update_of_ne hyT, h.vars y hy, AState.setA]
    using hR2

theorem runs_geth (h : Rel L σ m) {x i : ℕ} (hx : L.Writable x) (hi : i < L.nv) :
    Runs (L.geth x i) m (fun m' k => k = 2 ∧ Rel L (σ.setV x (σ.h (σ.v i))) m') := by
  refine ⟨_, 2, .seq (.op _ m) (.op _ _), rfl, ?_⟩
  have hR := h.update_tmp hL TMP (L.hbase + σ.v i) (Or.inl rfl)
  have hR2 := hR.update_var hL x hx (σ.h (σ.v i))
  have hbase : m.nat (L.cell L.hbv) = L.hbase := by rw [h.vars _ hL.hbv_lt, h.hb]
  have hne : L.hbase + σ.v i ≠ TMP := by have := hL.heap_tmp.1; omega
  simpa [Op.apply, hbase, h.vars i hi, Function.update_of_ne hne, h.heap, AState.setV] using hR2

theorem runs_seth (h : Rel L σ m) {i y : ℕ} (hi : i < L.nv) (hy : y < L.nv) :
    Runs (L.seth i y) m (fun m' k => k = 2 ∧ Rel L (σ.setH (σ.v i) (σ.v y)) m') := by
  refine ⟨_, 2, .seq (.op _ m) (.op _ _), rfl, ?_⟩
  have hR := h.update_tmp hL TMP (L.hbase + σ.v i) (Or.inl rfl)
  have hR2 := hR.update_heap hL (σ.v i) (σ.v y)
  have hbase : m.nat (L.cell L.hbv) = L.hbase := by rw [h.vars _ hL.hbv_lt, h.hb]
  have hyT : L.cell y ≠ TMP := (hL.cell_tmp y hy).1
  simpa [Op.apply, hbase, h.vars i hi, Function.update_of_ne hyT, h.vars y hy, AState.setH]
    using hR2

theorem runs_rzero (h : Rel L σ m) {x : ℕ} (hx : x < L.nr) :
    Runs (L.rzero x) m (fun m' k => k = 1 ∧ Rel L (σ.setR x 0) m') :=
  ⟨_, 1, .op _ m, rfl, by simpa [AState.setR, Op.apply] using h.update_rvar hL x hx 0⟩

theorem runs_radd (h : Rel L σ m) {x y z : ℕ} (hx : x < L.nr) (hy : y < L.nr) (hz : z < L.nr) :
    Runs (L.radd x y z) m (fun m' k => k = 1 ∧ Rel L (σ.setR x (σ.r y + σ.r z)) m') := by
  refine ⟨_, 1, .op _ m, rfl, ?_⟩
  have := h.update_rvar hL x hx (σ.r y + σ.r z)
  simpa [Op.apply, h.rvars y hy, h.rvars z hz, AState.setR] using this

theorem runs_rsub (h : Rel L σ m) {x y z : ℕ} (hx : x < L.nr) (hy : y < L.nr) (hz : z < L.nr) :
    Runs (L.rsub x y z) m (fun m' k => k = 1 ∧ Rel L (σ.setR x (σ.r y - σ.r z)) m') := by
  refine ⟨_, 1, .op _ m, rfl, ?_⟩
  have := h.update_rvar hL x hx (σ.r y - σ.r z)
  simpa [Op.apply, h.rvars y hy, h.rvars z hz, AState.setR] using this

theorem runs_rgeta (h : Rel L σ m) {x A i : ℕ} (hx : x < L.nr) (hA : A < L.nra) (hi : i < L.nv)
    (hb : σ.v i < L.rasize A) :
    Runs (L.rgeta x A i) m (fun m' k => k = 2 ∧ Rel L (σ.setR x (σ.ra A (σ.v i))) m') := by
  refine ⟨_, 2, .seq (.op _ m) (.op _ _), rfl, ?_⟩
  have hR := h.update_tmp hL TMP (L.rabase A + σ.v i) (Or.inl rfl)
  have hR2 := hR.update_rvar hL x hx (σ.ra A (σ.v i))
  have hbase : m.nat (L.cell (L.rabv A)) = L.rabase A := by
    rw [h.vars _ (hL.rabv_lt A hA), h.rbases A hA]
  simpa [Op.apply, hbase, h.vars i hi, h.rarrs A hA _ hb, AState.setR] using hR2

theorem runs_rseta (h : Rel L σ m) {A i y : ℕ} (hA : A < L.nra) (hi : i < L.nv) (hy : y < L.nr)
    (hb : σ.v i < L.rasize A) :
    Runs (L.rseta A i y) m (fun m' k => k = 2 ∧ Rel L (σ.setRA A (σ.v i) (σ.r y)) m') := by
  refine ⟨_, 2, .seq (.op _ m) (.op _ _), rfl, ?_⟩
  have hR := h.update_tmp hL TMP (L.rabase A + σ.v i) (Or.inl rfl)
  have hR2 := hR.update_rarr hL A hA (σ.v i) hb (σ.r y)
  have hbase : m.nat (L.cell (L.rabv A)) = L.rabase A := by
    rw [h.vars _ (hL.rabv_lt A hA), h.rbases A hA]
  simpa [Op.apply, hbase, h.vars i hi, h.rvars y hy, AState.setRA] using hR2

theorem runs_rgeth (h : Rel L σ m) {x i : ℕ} (hx : x < L.nr) (hi : i < L.nv) :
    Runs (L.rgeth x i) m (fun m' k => k = 2 ∧ Rel L (σ.setR x (σ.rh (σ.v i))) m') := by
  refine ⟨_, 2, .seq (.op _ m) (.op _ _), rfl, ?_⟩
  have hR := h.update_tmp hL TMP (L.rhbase + σ.v i) (Or.inl rfl)
  have hR2 := hR.update_rvar hL x hx (σ.rh (σ.v i))
  have hbase : m.nat (L.cell L.rhbv) = L.rhbase := by rw [h.vars _ hL.rhbv_lt, h.rhb]
  simpa [Op.apply, hbase, h.vars i hi, h.rheap, AState.setR] using hR2

theorem runs_rseth (h : Rel L σ m) {i y : ℕ} (hi : i < L.nv) (hy : y < L.nr) :
    Runs (L.rseth i y) m (fun m' k => k = 2 ∧ Rel L (σ.setRH (σ.v i) (σ.r y)) m') := by
  refine ⟨_, 2, .seq (.op _ m) (.op _ _), rfl, ?_⟩
  have hR := h.update_tmp hL TMP (L.rhbase + σ.v i) (Or.inl rfl)
  have hR2 := hR.update_rheap hL (σ.v i) (σ.r y)
  have hbase : m.nat (L.cell L.rhbv) = L.rhbase := by rw [h.vars _ hL.rhbv_lt, h.rhb]
  simpa [Op.apply, hbase, h.vars i hi, h.rvars y hy, AState.setRH] using hR2

end lemmas

/-- Name the abstract state of a relation opaquely. -/
theorem Rel.gen {L : Layout} {σ : AState} {m : Mem} (h : Rel L σ m) :
    ∃ σ', σ' = σ ∧ Rel L σ' m := ⟨σ, rfl, h⟩

/-- Chaining helper: a single-step spec followed by the rest. -/
theorem Runs.then {s t : Stmt} {m : Mem} {P : Mem → ℕ → Prop} {Q : Mem → ℕ → Prop}
    (h : Runs s m P) (k : ∀ m' c, P m' c → Runs t m' (fun m'' c' => Q m'' (c + c'))) :
    Runs (s ;; t) m Q :=
  Runs.seq (h.mono k)

theorem Runs.exec_then {s t : Stmt} {m m' : Mem} {k : ℕ} {Q : Mem → ℕ → Prop}
    (h : Exec s m m' k) (r : Runs t m' (fun m'' c => Q m'' (k + c))) : Runs (s ;; t) m Q := by
  obtain ⟨m'', c, hE, hq⟩ := r
  exact ⟨m'', k + c, .seq h hE, hq⟩

theorem runs_seqList_range' (f : ℕ → Stmt) (I : ℕ → Mem → ℕ → Prop) :
    ∀ (k s : ℕ), (∀ j, s ≤ j → j < s + k → ∀ m acc, I j m acc →
      Runs (f j) m (fun m' c => I (j + 1) m' (acc + c))) →
      ∀ m acc, I s m acc → Runs (seqList ((List.range' s k).map f)) m
        (fun m' c => I (s + k) m' (acc + c)) := by
  intro k
  induction k with
  | zero => intro s _ m acc hI; exact ⟨m, 0, .skip m, by simpa using hI⟩
  | succ k ih =>
      intro s hstep m acc hI
      simp only [List.range'_succ, List.map_cons, seqList]
      apply Runs.seq
      refine (hstep s le_rfl (by omega) m acc hI).mono ?_
      intro m' c hI'
      refine (ih (s + 1) (fun j h1 h2 => hstep j (by omega) (by omega)) m' (acc + c) hI').mono ?_
      intro m'' c' h
      rw [show s + 1 + k = s + (k + 1) by omega, Nat.add_assoc] at h
      exact h

/-- Abstract counted loop. `I j σ acc` is the invariant at the top of iteration `j`; it may not
depend on the counter variable. -/
theorem runs_forUpA {L : Layout} (hL : L.WF) (i N : ℕ) (body : Stmt)
    (I : ℕ → AState → ℕ → Prop) (Q : Mem → ℕ → Prop) (n₀ : ℕ)
    (hi : L.Writable i) (hN : N < L.nv) (hiN : i ≠ N)
    (hIi : ∀ j σ acc c, I j σ acc → I j (σ.setV i c) acc)
    (hbody : ∀ j σ m acc, j < n₀ → Rel L σ m → σ.v i = j → σ.v N = n₀ → I j σ acc →
      Runs body m (fun m' k => ∃ σ', Rel L σ' m' ∧ σ'.v i = j ∧ σ'.v N = n₀ ∧
        I (j + 1) σ' (acc + k + 3)))
    (hexit : ∀ σ m acc, Rel L σ m → σ.v i = n₀ → σ.v N = n₀ → I n₀ σ acc → Q m (acc + 1))
    (σ : AState) (m : Mem) (acc : ℕ) (hR : Rel L σ m) (hNv : σ.v N = n₀) (hI : I 0 σ (acc + 1)) :
    Runs (L.forUpA i N body) m (fun m' k => Q m' (acc + k)) := by
  unfold Layout.forUpA
  refine (runs_setv hL hR hi 0).then ?_
  rintro m1 _ ⟨rfl, hR1⟩
  let J : Mem → ℕ → ℕ → Prop := fun m' a v =>
    ∃ σ' j, Rel L σ' m' ∧ σ'.v i = j ∧ j ≤ n₀ ∧ σ'.v N = n₀ ∧ I j σ' a ∧ v = n₀ - j
  have := Runs.loop' (c := L.cGt N i) (b := body ;; L.incv i) J (Q := fun m' a => Q m' a)
    (by
      rintro m' a v ⟨σ', j, hR', hij, hj, hNj, hIj, rfl⟩ hc
      rw [cGt_eval hL hR' hN hi.1, hij, hNj] at hc
      refine (hbody j σ' m' a hc hR' hij hNj hIj).then ?_
      rintro m'' k ⟨σ'', hR'', hi'', hN'', hI''⟩
      refine (runs_incv hL hR'' hi).mono ?_
      rintro m''' k' ⟨rfl, hR'''⟩
      refine ⟨n₀ - (j + 1), by omega, σ''.setV i (σ''.v i + 1), j + 1, hR''', by simp [hi''], hc,
        by simp [Function.update_of_ne hiN.symm, hN''], ?_, rfl⟩
      have := hIi (j + 1) σ'' (a + k + 3) (σ''.v i + 1) hI''
      rwa [show a + (k + 1) + 2 = a + k + 3 by omega])
    (by
      rintro m' a v ⟨σ', j, hR', hij, hj, hNj, hIj, rfl⟩ hc
      rw [cGt_eval hL hR' hN hi.1, hij, hNj] at hc
      have : j = n₀ := by omega
      subst this
      exact hexit σ' m' a hR' hij hNj hIj)
    (n₀ - 0) m1 (acc + 1)
    ⟨σ.setV i 0, 0, hR1, by simp, Nat.zero_le _, by simp [Function.update_of_ne hiN.symm, hNv],
      hIi 0 σ (acc + 1) 0 hI, rfl⟩
  refine this.mono ?_
  intro m' k hq
  rw [show acc + 1 + k = acc + (1 + k) by omega] at hq
  exact hq

end WSL
end

-- ===== from Solutions/WS/Layout.lean =====
section
/-!
# The concrete layout of the tree-width solver

Variables: ids `x < 98` live in cells `K0+3+x`; ids `98, 99, 100` are the input cells
`0, 1, 2` (`n`, `w`, packed bits). Arrays:
* 0 `TIN1` = cells `[3, min K0 (2+nn))`, 1 `TIN2` = cells `[Kend, 2+nn)` (input table, avoiding
  the variable region), 2 `OUT` = cells `[2+nn, 2+nn+n)` (the output bitmap),
* `A ≥ 3`: slot `A-3` of size `SLOT = nn + 2n + 102` above `HB = Kend + 2 + nn + n`.
Real variables `x < 16` are real cells `x`; real arrays 0 `WIN1` = `[16, n)`, 1 `WT` = `[16+n, 16+2n)`.
-/

set_option autoImplicit false

namespace WSL
open WilliamsonShmoys

namespace Solver

def NA : ℕ := 40
def NV : ℕ := 101
def NR : ℕ := 16

def cellOf (x : ℕ) : ℕ := if x < 98 then K0 + 3 + x else x - 98

/-- variable ids -/
abbrev vONE : ℕ := 0
abbrev vN : ℕ := 98
abbrev vW : ℕ := 99
abbrev vPK : ℕ := 100
def baseVar (A : ℕ) : ℕ := 1 + A
abbrev vHB : ℕ := 41
def rbaseVar (A : ℕ) : ℕ := 42 + A
abbrev vRHB : ℕ := 46

/-- array ids -/
abbrev aTIN1 : ℕ := 0
abbrev aTIN2 : ℕ := 1
abbrev aOUT : ℕ := 2
abbrev aPATCH : ℕ := 3
abbrev aADJ : ℕ := 4
abbrev aROW : ℕ := 5
abbrev aDEG : ℕ := 6
abbrev aNB : ℕ := 7
abbrev aOWN : ℕ := 8
abbrev aMRK : ℕ := 9
abbrev aMRK2 : ℕ := 10
abbrev aPOS : ℕ := 11
abbrev aNSB : ℕ := 12
abbrev aNSL : ℕ := 13
abbrev aNXB : ℕ := 14
abbrev aNXL : ℕ := 15
abbrev aNCA : ℕ := 16
abbrev aNCB : ℕ := 17
abbrev aNTV : ℕ := 18
abbrev aNTS : ℕ := 19
abbrev aPOW : ℕ := 20

abbrev raWIN1 : ℕ := 0
abbrev raWT : ℕ := 1

section
variable (n : ℕ)

def nn : ℕ := n * n
def HB : ℕ := Kend + 2 + nn n + n
def SLOT : ℕ := nn n + 2 * n + 102

/-- sizes of the high arrays (`A ≥ 3`) -/
def hsize (A : ℕ) : ℕ :=
  if A = aPATCH ∨ A = aPOW then 101
  else if A = aADJ ∨ A = aNB then nn n
  else if (12 ≤ A ∧ A ≤ 19) ∨ 22 ≤ A then 2 * n + 2
  else if A = 21 then n + 2
  else n

def abase (A : ℕ) : ℕ :=
  if A = 0 then 3 else if A = 1 then Kend else if A = 2 then 2 + nn n
  else HB n + (A - 3) * SLOT n

def asize (A : ℕ) : ℕ :=
  if A = 0 then min K0 (2 + nn n) - 3 else if A = 1 then 2 + nn n - Kend else if A = 2 then n
  else if A < NA then hsize n A else 0

def hbase : ℕ := HB n + NA * SLOT n

def rabase (A : ℕ) : ℕ := if A = 0 then 16 else 16 + n
def rasize (A : ℕ) : ℕ := if A = 0 then n - 16 else if A = 1 then n + 16 else 0
def rhbase : ℕ := 32 + 2 * n

def layout : Layout where
  tag := n
  nv := NV
  cell := cellOf
  na := NA
  abv := baseVar
  abase := abase n
  asize := asize n
  hbv := vHB
  hbase := hbase n
  nr := NR
  rcell := id
  nra := 2
  rabv := rbaseVar
  rabase := rabase n
  rasize := rasize n
  rhbv := vRHB
  rhbase := rhbase n
  one := vONE

end

theorem hsize_le (n A : ℕ) : hsize n A ≤ SLOT n := by
  unfold hsize SLOT nn
  split_ifs <;> omega

theorem cellOf_lt (x : ℕ) (hx : x < NV) : cellOf x < Kend := by
  unfold cellOf NV K0 Kend at *; split_ifs <;> omega

theorem cellOf_cases (x : ℕ) (hx : x < NV) :
    (K0 + 3 ≤ cellOf x ∧ cellOf x < Kend) ∨ cellOf x ≤ 2 := by
  unfold cellOf NV K0 Kend at *; split_ifs <;> omega

theorem layout_wf (n : ℕ) : (layout n).WF := by
  have hT : TMP = K0 := rfl
  have hT2 : TMP2 = K0 + 2 := rfl
  have hHB : Kend + 2 + nn n + n = HB n := rfl
  have hslot := hsize_le n
  -- region description of each array
  have reg : ∀ A < NA, ∀ j < asize n A,
      (A = 0 ∧ 3 ≤ abase n A + j ∧ abase n A + j < K0 ∧ abase n A + j < 2 + nn n) ∨
      (A = 1 ∧ Kend ≤ abase n A + j ∧ abase n A + j < 2 + nn n) ∨
      (A = 2 ∧ abase n A + j = 2 + nn n + j ∧ j < n) ∨
      (3 ≤ A ∧ HB n + (A - 3) * SLOT n ≤ abase n A + j ∧
        abase n A + j < HB n + (A - 3) * SLOT n + SLOT n) := by
    intro A hA j hj
    unfold abase asize at *
    by_cases h0 : A = 0
    · subst h0; simp at hj ⊢; omega
    by_cases h1 : A = 1
    · subst h1; simp at hj ⊢; omega
    by_cases h2 : A = 2
    · subst h2; simp at hj ⊢; omega
    · simp only [h0, h1, h2, if_false, hA, if_true] at hj ⊢
      right; right; right
      have := hslot A
      refine ⟨by omega, by omega, by omega⟩
  have hHBge : ∀ x < NV, cellOf x < HB n := by
    intro x hx; have := cellOf_lt x hx; unfold HB; omega
  refine
    { cell_inj := ?_, cell_tmp := ?_, tmp_ne := by decide, abv_lt := ?_, hbv_lt := by simp only [layout]; decide,
      rabv_lt := ?_, rhbv_lt := by simp only [layout]; decide, one_lt := by simp only [layout]; decide, arr_cell := ?_, arr_tmp := ?_,
      arr_disj := ?_, heap_arr := ?_, heap_cell := ?_, heap_tmp := ?_, rcell_inj := ?_,
      rarr_cell := ?_, rarr_disj := ?_, rheap_arr := ?_, rheap_cell := ?_ }
  · intro x hx y hy e
    simp only [layout, cellOf, NV] at hx hy e
    split_ifs at e <;> omega
  · intro x hx
    simp only [layout, cellOf, NV, TMP, TMP2, K0] at hx ⊢
    split_ifs <;> omega
  · intro A hA; simp only [layout, baseVar, NV, NA] at hA ⊢; omega
  · intro A hA; simp only [layout, rbaseVar, NV] at hA ⊢; omega
  · intro A hA j hj x hx
    simp only [layout] at hA hj hx ⊢
    have hc := cellOf_cases x hx
    have hcl := cellOf_lt x hx
    rcases reg A hA j hj with ⟨rfl, h1, h2, h3⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨_, h1, h2⟩
    · unfold K0 Kend at *; omega
    · unfold K0 Kend at *; omega
    · rw [h1]
      rcases hc with hc | hc
      · intro e
        exact output_cells_avoid n j h2 (cellOf x) (by omega) hc.2 e
      · have : 1 ≤ n := by omega
        have : 1 ≤ nn n := by unfold nn; exact Nat.one_le_iff_ne_zero.2 (by positivity)
        omega
    · have := hHBge x hx; unfold NV at hx; omega
  · intro A hA j hj
    simp only [layout] at hA hj ⊢
    rw [hT, hT2]
    rcases reg A hA j hj with ⟨rfl, h1, h2, h3⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨_, h1, h2⟩
    · omega
    · unfold K0 Kend at *; omega
    · rw [h1]
      constructor <;> intro e <;>
        exact output_cells_avoid n j h2 _ (by unfold K0; omega) (by unfold K0 Kend; omega) e
    · have : Kend ≤ HB n := by unfold HB; omega
      unfold K0 Kend at *; omega
  · intro A hA B hB i hi j hj e
    simp only [layout] at hA hB hi hj e
    by_cases hAB : A = B
    · subst hAB; exact ⟨rfl, by omega⟩
    · exfalso
      rcases reg A hA i hi with ⟨rfl, a1, a2, a3⟩ | ⟨rfl, a1, a2⟩ | ⟨rfl, a1, a2⟩ | ⟨hA3, a1, a2⟩ <;>
      rcases reg B hB j hj with ⟨rfl, b1, b2, b3⟩ | ⟨rfl, b1, b2⟩ | ⟨rfl, b1, b2⟩ | ⟨hB3, b1, b2⟩
      all_goals first
        | exact hAB rfl
        | (unfold K0 Kend HB at *; omega)
        | skip
      all_goals
        rcases Nat.lt_or_gt_of_ne hAB with h | h
        · have : (A - 3) * SLOT n + SLOT n ≤ (B - 3) * SLOT n := by
            rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
          omega
        · have : (B - 3) * SLOT n + SLOT n ≤ (A - 3) * SLOT n := by
            rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
          omega
  · intro A hA
    simp only [layout] at hA ⊢
    have hHBk : Kend + 2 + nn n + n ≤ HB n := le_of_eq hHB
    have hN0 : 0 ≤ NA * SLOT n := Nat.zero_le _
    unfold hbase
    by_cases h0 : A = 0
    · subst h0; unfold abase asize; simp; unfold K0 Kend at *; omega
    by_cases h1 : A = 1
    · subst h1; unfold abase asize; simp; unfold K0 Kend at *; omega
    by_cases h2 : A = 2
    · subst h2; unfold abase asize; simp; omega
    · unfold abase asize
      simp only [h0, h1, h2, if_false, hA, if_true]
      have := hslot A
      have : (A - 3) * SLOT n + SLOT n ≤ NA * SLOT n := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by unfold NA at *; omega)
      omega
  · intro x hx
    simp only [layout] at hx ⊢
    have := hHBge x hx; unfold hbase; omega
  · show TMP < hbase n ∧ TMP2 < hbase n
    unfold hbase HB TMP TMP2 K0 Kend; omega
  · intro x hx y hy e; exact e
  · intro A hA j hj x hx
    simp only [layout, NR, rabase, rasize, id] at hA hj hx ⊢
    split_ifs at hj ⊢ <;> omega
  · intro A hA B hB i hi j hj e
    simp only [layout, rabase, rasize] at hA hB hi hj e
    interval_cases A <;> interval_cases B <;> simp at hi hj e ⊢ <;> omega
  · intro A hA
    simp only [layout, rabase, rasize, rhbase] at hA ⊢
    interval_cases A <;> simp <;> omega
  · intro x hx
    simp only [layout, NR, rhbase, id] at hx ⊢; omega

end Solver
end WSL
end

-- ===== from Solutions/WS/Phase1a.lean =====
section
set_option autoImplicit false

namespace WSL
open WilliamsonShmoys

/-! ## Phase 1a: pack the variable region, set `ONE`, compute `n*n` and the high base. -/

def vNN : ℕ := var 0
def vHB : ℕ := var 1
def vI : ℕ := var 10

def packAddrs : List ℕ := (List.range 101).map (fun j => K0 + j)

theorem packAddrs_ne2 : ∀ a ∈ packAddrs, a ≠ 2 := by
  intro a ha
  simp only [packAddrs, List.mem_map, List.mem_range] at ha
  obtain ⟨j, _, rfl⟩ := ha
  unfold K0; omega

def packStmtOf (addrs : List ℕ) : Stmt := seqList ((packOps addrs).map Stmt.op)

theorem exec_packOf (addrs : List ℕ) (h2 : ∀ a ∈ addrs, a ≠ 2) (m : Mem) :
    Exec (packStmtOf addrs) m
      { m with nat := Function.update m.nat 2 (packVal m.nat addrs 0) }
      (packOps addrs).length := by
  have h := runs_seqList_ops (packOps addrs) m
  have e : (packOps addrs).foldl (fun m o => o.apply m) m =
      { m with nat := Function.update m.nat 2 (packVal m.nat addrs 0) } := by
    simp only [packOps, List.foldl_cons]
    rw [pack_fold addrs h2]
    simp only [Op.apply, Function.update_self, Function.update_idem]
    congr 2
    apply packVal_congr
    intro a ha
    rw [Function.update_of_ne (h2 a ha)]
  rw [e] at h
  exact h

theorem packFlat_length (addrs : List ℕ) :
    (addrs.flatMap (fun a => [Op.natAdd 2 2 2, Op.natAdd 2 2 a])).length = 2 * addrs.length := by
  induction addrs with
  | nil => rfl
  | cons a l ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]
      omega

theorem packOps_length (addrs : List ℕ) : (packOps addrs).length = 2 * addrs.length + 1 := by
  simp only [packOps, List.length_cons, packFlat_length]

def packStmt : Stmt := packStmtOf packAddrs

theorem exec_pack (m : Mem) :
    Exec packStmt m { m with nat := Function.update m.nat 2 (packVal m.nat packAddrs 0) } 203 := by
  have := exec_packOf packAddrs packAddrs_ne2 m
  rwa [packOps_length, show packAddrs.length = 101 by simp [packAddrs]] at this

/-- `nn := n * n` where `n = mem[0]`. -/
def squareStmt : Stmt := cst vNN 0 ;; forUp vI 0 (add vNN vNN 0)

theorem runs_square (m : Mem) (hO : m.nat ONE = 1) :
    Runs squareStmt m (fun m' k =>
      k = 4 * m.nat 0 + 3 ∧ m'.nat vNN = m.nat 0 * m.nat 0 ∧ m'.nat vI = m.nat 0 ∧
      (∀ a, a ≠ vNN → a ≠ vI → m'.nat a = m.nat a) ∧ m'.real = m.real) := by
  unfold squareStmt
  apply Runs.seq
  refine ⟨_, 1, exec_cst m vNN 0, ?_⟩
  set m1 : Mem := { m with nat := Function.update m.nat vNN 0 }
  have hne : vNN ≠ 0 := by unfold vNN var K0; omega
  have hm1_0 : m1.nat 0 = m.nat 0 := by simp [m1, Function.update_of_ne hne.symm]
  have hm1_O : m1.nat ONE = 1 := by
    simp [m1, Function.update_of_ne (show ONE ≠ vNN by unfold ONE vNN var; omega), hO]
  have := runs_forUp vI 0 (add vNN vNN 0)
    (fun j m' a => a = 1 + 1 + 4 * j ∧ m'.nat vNN = j * m.nat 0 ∧ m'.nat 0 = m.nat 0 ∧
      (∀ b, b ≠ vNN → b ≠ vI → m'.nat b = m.nat b) ∧ m'.real = m.real)
    (fun m' a => a = 4 * m.nat 0 + 3 ∧ m'.nat vNN = m.nat 0 * m.nat 0 ∧
      m'.nat vI = m.nat 0 ∧
      (∀ b, b ≠ vNN → b ≠ vI → m'.nat b = m.nat b) ∧ m'.real = m.real)
    (m.nat 0) (by unfold vI var K0; omega) (by unfold vI ONE var K0; omega) (by unfold ONE K0; omega)
    (by
      intro j m' a v ⟨h1, h2, h3, h4, h5⟩
      refine ⟨h1, ?_, ?_, ?_, h5⟩
      · simp [Function.update_of_ne (show vNN ≠ vI by unfold vNN vI var; omega), h2]
      · simp [Function.update_of_ne (show (0:ℕ) ≠ vI by unfold vI var K0; omega), h3]
      · intro b hb hb'
        simp [Function.update_of_ne hb', h4 b hb hb'])
    (by
      intro j m' a hj ⟨h1, h2, h3, h4, h5⟩ hi hN hO'
      refine ⟨_, 1, exec_add m' vNN vNN 0, ?_⟩
      refine ⟨⟨by omega, ?_, ?_, ?_, h5⟩, ?_, ?_, ?_⟩
      · simp [h2, h3]; ring
      · simp [Function.update_of_ne hne.symm, h3]
      · intro b hb hb'
        simp [Function.update_of_ne hb, h4 b hb hb']
      · simp [Function.update_of_ne (show vI ≠ vNN by unfold vNN vI var; omega), hi]
      · simp [Function.update_of_ne hne.symm, hN]
      · simp [Function.update_of_ne (show ONE ≠ vNN by unfold ONE vNN var; omega), hO'])
    (by
      intro m' a ⟨h1, h2, h3, h4, h5⟩ hi
      exact ⟨by omega, h2, hi, h4, h5⟩)
    m1 1 hm1_0 hm1_O
    ⟨rfl, by simp [m1], hm1_0, fun b hb _ => by simp [m1, Function.update_of_ne hb], rfl⟩
  refine this.mono ?_
  intro m' k ⟨h1, h2, h3, h4, h5⟩
  refine ⟨by omega, h2, h3, fun b hb hb' => ?_, h5⟩
  simp [h4 b hb hb', m1, Function.update_of_ne hb]

end WSL
end

-- ===== from Solutions/WS/Phase0.lean =====
section
/-!
# Phase 0: raw setup

Pack the variable region into cell 2, put `1` in `ONE`, compute `n*n`, and write every base
address of `Solver.layout n`. Afterwards the abstract relation holds.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace WSL
open WilliamsonShmoys

namespace Solver

abbrev vNNL : ℕ := 47
abbrev vCNT : ℕ := 48
abbrev vSLOT : ℕ := 49
abbrev vHBL : ℕ := 50

def c (x : ℕ) : ℕ := K0 + 3 + x

theorem cellOf_c (x : ℕ) (hx : x < 98) : cellOf x = c x := by
  simp [cellOf, c, hx]

/-- `d := n * n` (n in cell 0), using counter cell `i` and the raw `ONE` cell. -/
def squareG (d i : ℕ) : Stmt := cst d 0 ;; forUp i 0 (add d d 0)

theorem runs_squareG (d i : ℕ) (hdi : d ≠ i) (hd0 : d ≠ 0) (hi0 : i ≠ 0) (hdO : d ≠ ONE)
    (hiO : i ≠ ONE) (m : Mem) (hO : m.nat ONE = 1) :
    Runs (squareG d i) m (fun m' k =>
      k = 4 * m.nat 0 + 3 ∧ m'.nat d = m.nat 0 * m.nat 0 ∧ m'.nat i = m.nat 0 ∧
      (∀ a, a ≠ d → a ≠ i → m'.nat a = m.nat a) ∧ m'.real = m.real) := by
  unfold squareG
  apply Runs.seq
  refine ⟨_, 1, exec_cst m d 0, ?_⟩
  set m1 : Mem := { m with nat := Function.update m.nat d 0 }
  have hm1_0 : m1.nat 0 = m.nat 0 := by simp [m1, Function.update_of_ne hd0.symm]
  have hm1_O : m1.nat ONE = 1 := by simp [m1, Function.update_of_ne hdO.symm, hO]
  have := runs_forUp i 0 (add d d 0)
    (fun j m' a => a = 1 + 1 + 4 * j ∧ m'.nat d = j * m.nat 0 ∧ m'.nat 0 = m.nat 0 ∧
      (∀ b, b ≠ d → b ≠ i → m'.nat b = m.nat b) ∧ m'.real = m.real)
    (fun m' a => a = 4 * m.nat 0 + 3 ∧ m'.nat d = m.nat 0 * m.nat 0 ∧
      m'.nat i = m.nat 0 ∧
      (∀ b, b ≠ d → b ≠ i → m'.nat b = m.nat b) ∧ m'.real = m.real)
    (m.nat 0) hi0 hiO (by unfold ONE K0; omega)
    (by
      intro j m' a v ⟨h1, h2, h3, h4, h5⟩
      refine ⟨h1, ?_, ?_, ?_, h5⟩
      · simp [Function.update_of_ne hdi, h2]
      · simp [Function.update_of_ne hi0.symm, h3]
      · intro b hb hb'
        simp [Function.update_of_ne hb', h4 b hb hb'])
    (by
      intro j m' a hj ⟨h1, h2, h3, h4, h5⟩ hi hN hO'
      refine ⟨_, 1, exec_add m' d d 0, ?_⟩
      refine ⟨⟨by omega, ?_, ?_, ?_, h5⟩, ?_, ?_, ?_⟩
      · simp [h2, h3]; ring
      · simp [Function.update_of_ne hd0.symm, h3]
      · intro b hb hb'
        simp [Function.update_of_ne hb, h4 b hb hb']
      · simp [Function.update_of_ne hdi.symm, hi]
      · simp [Function.update_of_ne hd0.symm, hN]
      · simp [Function.update_of_ne hdO.symm, hO'])
    (by
      intro m' a ⟨h1, h2, h3, h4, h5⟩ hi
      exact ⟨by omega, h2, hi, h4, h5⟩)
    m1 1 hm1_0 hm1_O
    ⟨rfl, by simp [m1], hm1_0, fun b hb _ => by simp [m1, Function.update_of_ne hb], rfl⟩
  refine this.mono ?_
  intro m' k ⟨h1, h2, h3, h4, h5⟩
  refine ⟨by omega, h2, h3, fun b hb hb' => ?_, h5⟩
  simp [h4 b hb hb', m1, Function.update_of_ne hb]

/-! ## The chain of high-array bases -/

def chainOps (k : ℕ) : List Op :=
  (List.range k).map (fun t => Op.natAdd (c (baseVar (4 + t))) (c (baseVar (3 + t))) (c vSLOT))

theorem foldl_append_single (l : List Op) (o : Op) (m : Mem) :
    (l ++ [o]).foldl (fun m o => o.apply m) m = o.apply (l.foldl (fun m o => o.apply m) m) := by
  simp [List.foldl_append]

theorem chain_fold (m : Mem) (HBv SL : ℕ) (h3 : m.nat (c (baseVar 3)) = HBv)
    (hS : m.nat (c vSLOT) = SL) :
    ∀ k, k ≤ 36 →
      (∀ t, t ≤ k → ((chainOps k).foldl (fun m o => o.apply m) m).nat (c (baseVar (3 + t))) =
        HBv + t * SL) ∧
      (∀ a, (∀ t, t < k → a ≠ c (baseVar (4 + t))) →
        ((chainOps k).foldl (fun m o => o.apply m) m).nat a = m.nat a) ∧
      ((chainOps k).foldl (fun m o => o.apply m) m).real = m.real := by
  intro k
  induction k with
  | zero =>
      intro _
      refine ⟨?_, fun a _ => rfl, rfl⟩
      intro t ht
      have : t = 0 := by omega
      subst this; simpa [chainOps] using h3
  | succ k ih =>
      intro hk
      obtain ⟨ih1, ih2, ih3⟩ := ih (by omega)
      have hl : chainOps (k + 1) = chainOps k ++
          [Op.natAdd (c (baseVar (4 + k))) (c (baseVar (3 + k))) (c vSLOT)] := by
        simp [chainOps, List.range_succ]
      rw [hl, foldl_append_single]
      set M := (chainOps k).foldl (fun m o => o.apply m) m
      have hSM : M.nat (c vSLOT) = SL := by
        rw [ih2 _ (fun t _ => by unfold c baseVar vSLOT; omega), hS]
      refine ⟨?_, ?_, ?_⟩
      · intro t ht
        simp only [Op.apply]
        rcases Nat.lt_or_ge t (k + 1) with htk | htk
        · rw [Function.update_of_ne (by unfold c baseVar; omega), ih1 t (by omega)]
        · have : t = k + 1 := by omega
          subst this
          rw [show 3 + (k + 1) = 4 + k by omega, Function.update_self, ih1 k le_rfl, hSM]
          ring
      · intro a ha
        simp only [Op.apply]
        rw [Function.update_of_ne (ha k (by omega)), ih2 a (fun t ht => ha t (by omega))]
      · simp only [Op.apply]; exact ih3

end Solver
end WSL

namespace WSL
namespace Solver
open WilliamsonShmoys

def opsA : List Op :=
  [.natConst (c vSLOT) 102, .natAdd (c vSLOT) (c vSLOT) (c vNNL), .natAdd (c vSLOT) (c vSLOT) 0,
   .natAdd (c vSLOT) (c vSLOT) 0,
   .natConst (c vHBL) (Kend + 2), .natAdd (c vHBL) (c vHBL) (c vNNL), .natAdd (c vHBL) (c vHBL) 0,
   .natConst (c (baseVar 0)) 3, .natConst (c (baseVar 1)) Kend, .natConst (c (baseVar 2)) 2,
   .natAdd (c (baseVar 2)) (c (baseVar 2)) (c vNNL),
   .natConst (c (baseVar 3)) 0, .natAdd (c (baseVar 3)) (c (baseVar 3)) (c vHBL)]

def opsC : List Op :=
  [.natConst (c vHB) 0, .natAdd (c vHB) (c vHB) (c (baseVar 39)),
   .natAdd (c vHB) (c vHB) (c vSLOT), .natAdd (c vHB) (c vHB) (c vSLOT),
   .natAdd (c vHB) (c vHB) (c vSLOT), .natAdd (c vHB) (c vHB) (c vSLOT),
   .natConst (c (rbaseVar 0)) 16, .natConst (c (rbaseVar 1)) 16,
   .natAdd (c (rbaseVar 1)) (c (rbaseVar 1)) 0,
   .natConst (c vRHB) 32, .natAdd (c vRHB) (c vRHB) 0, .natAdd (c vRHB) (c vRHB) 0,
   .natConst (c vONE) 1]

theorem opsA_fold (m : Mem) (n N2 : ℕ) (h0 : m.nat 0 = n) (h47 : m.nat (c vNNL) = N2) :
    let M := opsA.foldl (fun m o => o.apply m) m
    M.nat (c vSLOT) = N2 + 2 * n + 102 ∧ M.nat (c vHBL) = Kend + 2 + N2 + n ∧
    M.nat (c (baseVar 0)) = 3 ∧ M.nat (c (baseVar 1)) = Kend ∧ M.nat (c (baseVar 2)) = 2 + N2 ∧
    M.nat (c (baseVar 3)) = Kend + 2 + N2 + n ∧ M.nat 0 = n ∧ M.nat (c vNNL) = N2 ∧
    (∀ a, a ≠ c vSLOT → a ≠ c vHBL → a ≠ c (baseVar 0) → a ≠ c (baseVar 1) →
      a ≠ c (baseVar 2) → a ≠ c (baseVar 3) → M.nat a = m.nat a) ∧ M.real = m.real := by
  intro M
  simp only [M, opsA, List.foldl_cons, List.foldl_nil, Op.apply]
  simp only [c, vSLOT, vHBL, vNNL, baseVar, K0, Function.update_apply] at h47 ⊢
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [h0, h47] <;> try omega
  intro a h1 h2 h3 h4 h5 h6
  simp [h1, h2, h3, h4, h5, h6]

end Solver
end WSL

namespace WSL
namespace Solver
open WilliamsonShmoys

theorem opsC_fold (m : Mem) (n B39 SL : ℕ) (h0 : m.nat 0 = n) (h39 : m.nat (c (baseVar 39)) = B39)
    (hS : m.nat (c vSLOT) = SL) :
    let M := opsC.foldl (fun m o => o.apply m) m
    M.nat (c vHB) = B39 + 4 * SL ∧ M.nat (c (rbaseVar 0)) = 16 ∧
    M.nat (c (rbaseVar 1)) = 16 + n ∧ M.nat (c vRHB) = 32 + 2 * n ∧ M.nat (c vONE) = 1 ∧
    (∀ a, a ≠ c vHB → a ≠ c (rbaseVar 0) → a ≠ c (rbaseVar 1) → a ≠ c vRHB → a ≠ c vONE →
      M.nat a = m.nat a) ∧ M.real = m.real := by
  intro M
  simp only [M, opsC, List.foldl_cons, List.foldl_nil, Op.apply]
  simp only [c, vSLOT, vHB, vRHB, vONE, rbaseVar, baseVar, K0, Function.update_apply] at h39 hS ⊢
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [h0, h39, hS] <;> try omega
  intro a h1 h2 h3 h4 h5
  simp [h1, h2, h3, h4, h5]

/-- Ops that only write constants/sums into a set of destinations. -/
def SimpleDst (D : ℕ → Prop) : Op → Prop
  | .natConst d _ => D d
  | .natAdd d _ _ => D d
  | _ => False

theorem foldl_frame (D : ℕ → Prop) (l : List Op) (hl : ∀ o ∈ l, SimpleDst D o) (m : Mem) :
    (∀ a, ¬ D a → (l.foldl (fun m o => o.apply m) m).nat a = m.nat a) ∧
      (l.foldl (fun m o => o.apply m) m).real = m.real := by
  induction l generalizing m with
  | nil => exact ⟨fun _ _ => rfl, rfl⟩
  | cons o l ih =>
      simp only [List.foldl_cons]
      obtain ⟨ih1, ih2⟩ := ih (fun o' ho' => hl o' (by simp [ho'])) (o.apply m)
      have ho := hl o (by simp)
      refine ⟨fun a ha => ?_, ?_⟩
      · rw [ih1 a ha]
        cases o with
        | natConst d v =>
            simp only [Op.apply, SimpleDst] at ho ⊢
            rw [Function.update_of_ne (fun (e : a = d) => ha (e ▸ ho))]
        | natAdd d l r =>
            simp only [Op.apply, SimpleDst] at ho ⊢
            rw [Function.update_of_ne (fun (e : a = d) => ha (e ▸ ho))]
        | _ => exact absurd ho id
      · rw [ih2]
        cases o <;> first | rfl | exact absurd ho id

def setupOps : List Op := opsA ++ chainOps 36 ++ opsC

def setupStmt : Stmt :=
  packStmt ;; cst ONE 1 ;; squareG (c vNNL) (c vCNT) ;; seqList (setupOps.map Stmt.op)

def VarRegion (a : ℕ) : Prop := K0 ≤ a ∧ a < Kend

theorem setupOps_dst : ∀ o ∈ setupOps, SimpleDst VarRegion o := by
  intro o ho
  simp only [setupOps, List.mem_append] at ho
  rcases ho with (ho | ho) | ho
  · simp only [opsA, List.mem_cons, List.mem_nil_iff, or_false] at ho
    rcases ho with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;>
      simp [SimpleDst, VarRegion, c, vSLOT, vHBL, baseVar, K0, Kend]
  · simp only [chainOps, List.mem_map, List.mem_range] at ho
    obtain ⟨t, ht, rfl⟩ := ho
    simp [SimpleDst, VarRegion, c, baseVar, K0, Kend]; omega
  · simp only [opsC, List.mem_cons, List.mem_nil_iff, or_false] at ho
    rcases ho with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;>
      simp [SimpleDst, VarRegion, c, vHB, vRHB, vONE, rbaseVar, K0, Kend]

theorem setupOps_length : setupOps.length = 62 := by
  simp [setupOps, opsA, opsC, chainOps]

end Solver
end WSL

namespace WSL
namespace Solver
open WilliamsonShmoys

structure SetupPost (n w P : ℕ) (m0 M : Mem) : Prop where
  n0 : M.nat 0 = n
  w1 : M.nat 1 = w
  pk : M.nat 2 = P
  vnn : M.nat (c vNNL) = nn n
  bases : ∀ A < 40, M.nat (c (baseVar A)) = abase n A
  hb : M.nat (c vHB) = hbase n
  rb0 : M.nat (c (rbaseVar 0)) = rabase n 0
  rb1 : M.nat (c (rbaseVar 1)) = rabase n 1
  rhb : M.nat (c vRHB) = rhbase n
  one : M.nat (c vONE) = 1
  frame : ∀ a, a ≠ 2 → ¬ VarRegion a → M.nat a = m0.nat a
  real : M.real = m0.real

theorem setupOps_fold (m : Mem) (n : ℕ) (h0 : m.nat 0 = n) (h47 : m.nat (c vNNL) = nn n) :
    let M := setupOps.foldl (fun m o => o.apply m) m
    M.nat (c vNNL) = nn n ∧ (∀ A < 40, M.nat (c (baseVar A)) = abase n A) ∧
    M.nat (c vHB) = hbase n ∧ M.nat (c (rbaseVar 0)) = rabase n 0 ∧
    M.nat (c (rbaseVar 1)) = rabase n 1 ∧ M.nat (c vRHB) = rhbase n ∧ M.nat (c vONE) = 1 ∧
    M.nat 0 = n := by
  intro M
  simp only [M, setupOps, List.foldl_append]
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := opsA_fold m n (nn n) h0 h47
  set MA := opsA.foldl (fun m o => o.apply m) m
  obtain ⟨b1, b2, b3⟩ := chain_fold MA (Kend + 2 + nn n + n) (nn n + 2 * n + 102) a6 a1 36 le_rfl
  set MB := (chainOps 36).foldl (fun m o => o.apply m) MA
  have nb : ∀ a, (∀ t, t < 36 → a ≠ c (baseVar (4 + t))) → MB.nat a = MA.nat a := b2
  have hB39 : MB.nat (c (baseVar 39)) = Kend + 2 + nn n + n + 36 * (nn n + 2 * n + 102) := b1 36 le_rfl
  have hBS : MB.nat (c vSLOT) = nn n + 2 * n + 102 := by
    rw [nb _ (fun t _ => by unfold c baseVar vSLOT; omega), a1]
  have hB0 : MB.nat 0 = n := by rw [nb _ (fun t _ => by unfold c baseVar K0; omega), a7]
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := opsC_fold MB n _ _ hB0 hB39 hBS
  set MC := opsC.foldl (fun m o => o.apply m) MB
  have keepC : ∀ a, a ≠ c vHB → a ≠ c (rbaseVar 0) → a ≠ c (rbaseVar 1) → a ≠ c vRHB →
      a ≠ c vONE → MC.nat a = MB.nat a := c6
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, c5, ?_⟩
  · rw [keepC _ (by decide) (by decide) (by decide) (by decide) (by decide),
      nb _ (fun t _ => by unfold c baseVar vNNL; omega), a8]
  · intro A hA
    rw [keepC _ (by unfold c baseVar vHB; omega) (by unfold c baseVar rbaseVar; omega)
      (by unfold c baseVar rbaseVar; omega) (by unfold c baseVar vRHB; omega)
      (by unfold c baseVar vONE; omega)]
    by_cases h3 : 3 ≤ A
    · have := b1 (A - 3) (by omega)
      rw [show 3 + (A - 3) = A by omega] at this
      rw [this]
      simp only [abase]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      rfl
    · rw [nb _ (fun t _ => by unfold c baseVar; omega)]
      interval_cases A
      · rw [a3]; rfl
      · rw [a4]; rfl
      · rw [a5]; rfl
  · rw [c1]; unfold hbase HB SLOT NA; ring
  · rw [c2]; rfl
  · rw [c3]; rfl
  · rw [c4]; rfl
  · rw [keepC _ (by decide) (by decide) (by decide) (by decide) (by decide), hB0]

end Solver
end WSL

namespace WSL
namespace Solver
open WilliamsonShmoys

theorem runs_setup (m0 : Mem) (n w : ℕ) (h0 : m0.nat 0 = n) (h1 : m0.nat 1 = w) :
    Runs setupStmt m0 (fun M k => k = 4 * n + 269 ∧
      SetupPost n w (packVal m0.nat packAddrs 0) m0 M) := by
  unfold setupStmt
  refine Runs.exec_then (exec_pack m0) ?_
  set m1 : Mem := { m0 with nat := Function.update m0.nat 2 (packVal m0.nat packAddrs 0) }
  refine Runs.exec_then (exec_cst _ ONE 1) ?_
  have hONE2 : ({ m1 with nat := Function.update m1.nat ONE 1 } : Mem).nat ONE = 1 := by simp
  refine Runs.then (runs_squareG (c vNNL) (c vCNT) (by decide) (by decide) (by decide)
    (by decide) (by decide) _ hONE2) ?_
  rintro m3 k3 ⟨hk3, hnn, _, hfr3, hre3⟩
  refine ⟨_, _, runs_seqList_ops setupOps m3, ?_⟩
  set M := setupOps.foldl (fun m o => o.apply m) m3
  have hm2_0 : ({ m1 with nat := Function.update m1.nat ONE 1 } : Mem).nat 0 = n := by
    simp [m1, Function.update_of_ne (show (0:ℕ) ≠ ONE by decide),
      Function.update_of_ne (show (0:ℕ) ≠ 2 by decide), h0]
  have hm3_0 : m3.nat 0 = n := by rw [hfr3 0 (by decide) (by decide), hm2_0]
  have hm3_nn : m3.nat (c vNNL) = nn n := by rw [hnn, hm2_0]; rfl
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ := setupOps_fold m3 n hm3_0 hm3_nn
  obtain ⟨fr, fre⟩ := foldl_frame VarRegion setupOps setupOps_dst m3
  -- frame through the earlier steps
  have early : ∀ a, a ≠ 2 → ¬ VarRegion a → m3.nat a = m0.nat a := by
    intro a ha2 hv
    have hON : a ≠ ONE := fun e => hv (by subst e; unfold VarRegion ONE K0 Kend; omega)
    have hC1 : a ≠ c vNNL := fun e => hv (by subst e; unfold VarRegion c vNNL K0 Kend; omega)
    have hC2 : a ≠ c vCNT := fun e => hv (by subst e; unfold VarRegion c vCNT K0 Kend; omega)
    rw [hfr3 a hC1 hC2]
    simp [m1, Function.update_of_ne hON, Function.update_of_ne ha2]
  have hreal3 : m3.real = m0.real := by rw [hre3]
  have nVR : ∀ a, a ≤ 2 → ¬ VarRegion a := by
    intro a ha hv; unfold VarRegion K0 at hv; omega
  rw [hm2_0] at hk3
  refine ⟨by rw [setupOps_length]; omega, ?_⟩
  exact
    { n0 := f8
      w1 := by rw [fr 1 (nVR 1 (by decide)), early 1 (by decide) (nVR 1 (by decide)), h1]
      pk := by
        rw [fr 2 (nVR 2 le_rfl), hfr3 2 (by decide) (by decide)]
        simp [m1, Function.update_of_ne (show (2:ℕ) ≠ ONE by decide)]
      vnn := f1
      bases := f2
      hb := f3
      rb0 := f4
      rb1 := f5
      rhb := f6
      one := f7
      frame := fun a ha2 hv => by rw [fr a hv, early a ha2 hv]
      real := by rw [fre, hreal3] }

end Solver
end WSL
end

-- ===== from Solutions/WS/Init.lean =====
section
set_option autoImplicit false

namespace WSL
namespace Solver
open WilliamsonShmoys

/-- The adjacency-table bit at flat index `idx`. -/
def tbl (n : ℕ) (edge : Fin n → Fin n → Bool) (idx : ℕ) : ℕ :=
  if h : idx < n * n then
    (if edge ⟨idx / n, Nat.div_lt_of_lt_mul h⟩ ⟨idx % n, Nat.mod_lt _ (by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0; simp at h
      · exact h0)⟩ then 1 else 0)
  else 0

theorem input_nat (n k : ℕ) (edge : Fin n → Fin n → Bool) (weight : Fin n → ℝ) (idx : ℕ) :
    (planarRAMInput n k edge weight).natMem (2 + idx) = tbl n edge idx := by
  simp only [planarRAMInput, tbl]
  rw [if_neg (by omega), if_neg (by omega), show 2 + idx - 2 = idx by omega]
  by_cases h : idx < n * n
  · have h1 : idx / n < n := Nat.div_lt_of_lt_mul h
    have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0; simp at h
      · exact h0
    have h2 : idx % n < n := Nat.mod_lt _ hn
    rw [dif_pos h1, dif_pos h2, dif_pos h]
  · rw [dif_neg h]
    by_cases h1 : idx / n < n
    · exfalso; apply h
      have := Nat.div_add_mod idx n
      have h2 : idx % n < n := Nat.mod_lt _ (by
        rcases Nat.eq_zero_or_pos n with h0 | h0
        · subst h0; simp at h1
        · exact h0)
      nlinarith
    · rw [dif_neg h1]

theorem tbl_le_one (n : ℕ) (edge : Fin n → Fin n → Bool) (idx : ℕ) : tbl n edge idx ≤ 1 := by
  unfold tbl; split_ifs <;> omega

theorem tbl_entry (n : ℕ) (edge : Fin n → Fin n → Bool) (u v : Fin n) :
    tbl n edge (u.val * n + v.val) = if edge u v then 1 else 0 := by
  have hlt : u.val * n + v.val < n * n := by
    have := u.isLt; have := v.isLt; nlinarith
  have hn : 0 < n := by have := u.isLt; omega
  unfold tbl
  rw [dif_pos hlt]
  have e1 : (u.val * n + v.val) / n = u.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt v.isLt, Nat.zero_add]
  have e2 : (u.val * n + v.val) % n = v.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt v.isLt]
  have key : ∀ a b : Fin n, a.val = u.val → b.val = v.val → edge a b = edge u v := by
    intro a b ha hb; rw [Fin.ext ha, Fin.ext hb]
  rw [key _ _ e1 e2]

theorem input_zero (n k : ℕ) (edge : Fin n → Fin n → Bool) (weight : Fin n → ℝ) (a : ℕ)
    (ha : 2 + n * n ≤ a) : (planarRAMInput n k edge weight).natMem a = 0 := by
  obtain ⟨idx, rfl⟩ : ∃ idx, a = 2 + idx := ⟨a - 2, by omega⟩
  rw [input_nat]; unfold tbl; rw [dif_neg (by omega)]

/-- The initial abstract state read off the memory after setup. -/
def σinit (n : ℕ) (M : Mem) : AState where
  v := fun x => M.nat (cellOf x)
  a := fun A j => M.nat (abase n A + j)
  h := fun j => M.nat (hbase n + j)
  r := fun x => M.real x
  ra := fun A j => M.real (rabase n A + j)
  rh := fun j => M.real (rhbase n + j)

theorem rel_init (n w P : ℕ) (m0 M : Mem) (hS : SetupPost n w P m0 M) :
    Rel (layout n) (σinit n M) M := by
  refine
    { vars := fun x _ => rfl
      bases := ?_
      hb := ?_
      rbases := ?_
      rhb := ?_
      one := ?_
      arrs := fun A _ j _ => rfl
      heap := fun j => rfl
      rvars := fun x _ => rfl
      rarrs := fun A _ j _ => rfl
      rheap := fun j => rfl }
  · intro A hA
    simp only [layout, NA] at hA ⊢
    simp only [σinit]
    rw [cellOf_c _ (by unfold baseVar; omega)]
    exact hS.bases A hA
  · simp only [layout, σinit]; rw [cellOf_c _ (by decide)]; exact hS.hb
  · intro A hA
    simp only [layout] at hA ⊢
    simp only [σinit]
    rw [cellOf_c _ (by unfold rbaseVar; omega)]
    interval_cases A
    · exact hS.rb0
    · exact hS.rb1
  · simp only [layout, σinit]; rw [cellOf_c _ (by decide)]; exact hS.rhb
  · simp only [layout, σinit]; rw [cellOf_c _ (by decide)]; exact hS.one

/-- What the initial abstract state contains. -/
structure InitFacts (n w : ℕ) (edge : Fin n → Fin n → Bool) (weight : Fin n → ℝ)
    (σ : AState) : Prop where
  vN : σ.v vN = n
  vW : σ.v vW = w
  vPK : σ.v vPK = packVal (fun a => if 2 ≤ a then tbl n edge (a - 2) else 0) packAddrs 0
  vNN : σ.v vNNL = nn n
  tin1 : ∀ j < asize n aTIN1, σ.a aTIN1 j = tbl n edge (j + 1)
  tin2 : ∀ j < asize n aTIN2, σ.a aTIN2 j = tbl n edge (Kend - 2 + j)
  out : ∀ j < n, σ.a aOUT j = 0
  high : ∀ A, 3 ≤ A → A < NA → ∀ j < asize n A, σ.a A j = 0
  heap : ∀ j, σ.h j = 0
  rv : ∀ x, σ.r x = if h : x < n then weight ⟨x, h⟩ else 0
  win1 : ∀ j (h : 16 + j < n), σ.ra raWIN1 j = weight ⟨16 + j, h⟩
  wt : ∀ j < n + 16, σ.ra raWT j = 0
  rheap : ∀ j, σ.rh j = 0

theorem init_facts (n w : ℕ) (edge : Fin n → Fin n → Bool) (weight : Fin n → ℝ) (M : Mem)
    (hS : SetupPost n w (packVal (planarRAMInput n w edge weight).natMem packAddrs 0)
      ⟨(planarRAMInput n w edge weight).natMem, (planarRAMInput n w edge weight).realMem⟩ M) :
    InitFacts n w edge weight (σinit n M) := by
  set inp := planarRAMInput n w edge weight
  have frame : ∀ a, a ≠ 2 → ¬ VarRegion a → M.nat a = inp.natMem a := hS.frame
  have hreal : M.real = inp.realMem := hS.real
  have hHB : HB n = Kend + 2 + nn n + n := rfl
  refine
    { vN := hS.n0, vW := hS.w1, vPK := ?_, vNN := ?_, tin1 := ?_, tin2 := ?_, out := ?_,
      high := ?_, heap := ?_, rv := ?_, win1 := ?_, wt := ?_, rheap := ?_ }
  · show M.nat 2 = _
    rw [hS.pk]
    apply packVal_congr
    intro a ha
    simp only [packAddrs, List.mem_map, List.mem_range] at ha
    obtain ⟨j, _, rfl⟩ := ha
    rw [if_pos (by unfold K0; omega)]
    have := input_nat n w edge weight (K0 + j - 2)
    rwa [show 2 + (K0 + j - 2) = K0 + j by unfold K0; omega] at this
  · show M.nat (cellOf vNNL) = _
    rw [cellOf_c _ (by decide)]; exact hS.vnn
  · intro j hj
    simp only [asize, aTIN1, if_true] at hj
    show M.nat (abase n 0 + j) = _
    simp only [abase, if_true]
    rw [frame _ (by omega) (by unfold VarRegion; unfold K0 at *; omega)]
    have := input_nat n w edge weight (j + 1)
    rwa [show 2 + (j + 1) = 3 + j by omega] at this
  · intro j hj
    simp only [asize, aTIN2] at hj
    show M.nat (abase n 1 + j) = _
    simp only [abase, if_neg (show (1:ℕ) ≠ 0 by decide), if_true]
    rw [frame _ (by unfold Kend; omega) (by unfold VarRegion; omega)]
    have := input_nat n w edge weight (Kend - 2 + j)
    rwa [show 2 + (Kend - 2 + j) = Kend + j by unfold Kend; omega] at this
  · intro j hj
    show M.nat (abase n 2 + j) = _
    simp only [abase, if_neg (show (2:ℕ) ≠ 0 by decide), if_neg (show (2:ℕ) ≠ 1 by decide),
      if_true]
    have hn1 : 1 ≤ n := by omega
    have hn : 1 ≤ n * n := by nlinarith
    show M.nat (2 + n * n + j) = 0
    rw [frame _ (by omega) (fun hv => output_cells_avoid n j hj _ hv.1 hv.2 rfl)]
    exact input_zero n w edge weight _ (by omega)
  · intro A hA3 hA j hj
    show M.nat (abase n A + j) = _
    simp only [abase, if_neg (show A ≠ 0 by omega), if_neg (show A ≠ 1 by omega),
      if_neg (show A ≠ 2 by omega)]
    have hK : Kend + 2 + n * n ≤ HB n := by unfold HB nn; omega
    rw [frame _ (by unfold Kend at hK; omega) (by unfold VarRegion; omega)]
    exact input_zero n w edge weight _ (by omega)
  · intro j
    show M.nat (hbase n + j) = _
    have hK : Kend + 2 + n * n ≤ hbase n := by unfold hbase HB nn; omega
    rw [frame _ (by unfold Kend at hK; omega) (by unfold VarRegion; omega)]
    exact input_zero n w edge weight _ (by omega)
  · intro x
    show M.real x = _
    rw [hreal]; rfl
  · intro j h
    show M.real (rabase n 0 + j) = _
    rw [hreal]
    simp only [rabase, if_true, inp, planarRAMInput]
    rw [dif_pos h]
  · intro j hj
    show M.real (rabase n 1 + j) = _
    rw [hreal]
    simp only [rabase, if_neg (show (1:ℕ) ≠ 0 by decide), inp, planarRAMInput]
    rw [dif_neg (by omega)]
  · intro j
    show M.real (rhbase n + j) = _
    rw [hreal]
    simp only [rhbase, inp, planarRAMInput]
    rw [dif_neg (by omega)]

end Solver
end WSL
end

-- ===== from Solutions/WS/Phase1W.lean =====
section
/-! # Phase 1W: copy the weights into `WT`. -/

set_option autoImplicit false

namespace WSL
namespace Solver
open WilliamsonShmoys

theorem writable (n x : ℕ) (h1 : 47 ≤ x) (h2 : x < 101) : (layout n).Writable x := by
  refine ⟨by simp [layout, NV]; omega, ?_, ?_, ?_, ?_, ?_⟩
  · intro A hA; simp only [layout, baseVar, NA] at hA ⊢; omega
  · simp only [layout, vHB]; omega
  · intro A hA; simp only [layout, rbaseVar] at hA ⊢; omega
  · simp only [layout, vRHB]; omega
  · simp only [layout, vONE]; omega

theorem nv_lt (n x : ℕ) (h : x < 101) : x < (layout n).nv := by simp [layout, NV]; omega
theorem nr_lt (n x : ℕ) (h : x < 16) : x < (layout n).nr := by simp [layout, NR]; omega

@[simp] theorem rasize_WT (n : ℕ) : (layout n).rasize raWT = n + 16 := by
  simp [layout, rasize, raWT]
@[simp] theorem rasize_WIN1 (n : ℕ) : (layout n).rasize raWIN1 = n - 16 := by
  simp [layout, rasize, raWIN1]
theorem raWT_lt (n : ℕ) : raWT < (layout n).nra := by simp [layout, raWT]
theorem raWIN1_lt (n : ℕ) : raWIN1 < (layout n).nra := by simp [layout, raWIN1]

abbrev vI : ℕ := 51
abbrev vJ : ℕ := 52
abbrev vM : ℕ := 53
abbrev v16 : ℕ := 54

def wtSmall (n : ℕ) (x : ℕ) : Stmt := (layout n).setv vI x ;; (layout n).rseta raWT vI x

def wtLoopBody (n : ℕ) : Stmt :=
  (layout n).rgeta 0 raWIN1 vJ ;; (layout n).addv vI vJ v16 ;; (layout n).rseta raWT vI 0

def wtCopy (n : ℕ) : Stmt :=
  seqList ((List.range' 0 16).map (wtSmall n)) ;;
  (layout n).setv v16 16 ;; (layout n).subv vM vN v16 ;;
  (layout n).forUpA vJ vM (wtLoopBody n)

/-- Frame for phase-local work: only the listed variables and the given real cells/arrays change. -/
structure WFrame (σ σ' : AState) : Prop where
  v : ∀ x, x ≠ vI → x ≠ vJ → x ≠ vM → x ≠ v16 → σ'.v x = σ.v x
  a : σ'.a = σ.a
  h : σ'.h = σ.h
  rh : σ'.rh = σ.rh
  win : σ'.ra raWIN1 = σ.ra raWIN1

theorem runs_wtCopy (n : ℕ) (weight : Fin n → ℝ) (σ : AState) (m : Mem)
    (hR : Rel (layout n) σ m) (hN : σ.v vN = n)
    (hr : ∀ x < 16, σ.r x = if h : x < n then weight ⟨x, h⟩ else 0)
    (hwin : ∀ j (h : 16 + j < n), σ.ra raWIN1 j = weight ⟨16 + j, h⟩) :
    Runs (wtCopy n) m (fun m' k => k ≤ 8 * n + 100 ∧ ∃ σ', Rel (layout n) σ' m' ∧
      WFrame σ σ' ∧ ∀ i (h : i < n), σ'.ra raWT i = weight ⟨i, h⟩) := by
  have hL := layout_wf n
  set L := layout n
  unfold wtCopy
  apply Runs.seq
  -- unrolled part
  have hsmall := runs_seqList_range' (wtSmall n)
    (fun j m' acc => acc = 3 * j ∧ ∃ σ', Rel L σ' m' ∧ WFrame σ σ' ∧ σ'.r = σ.r ∧
      ∀ y < j, σ'.ra raWT y = σ.r y) 16 0
    (by
      intro j _ hj m' acc ⟨hacc, σ', hR', hF, hrr, hW⟩
      unfold wtSmall
      refine (runs_setv hL hR' (writable n vI (by decide) (by decide)) j).then ?_
      rintro m1 _ ⟨rfl, hR1⟩
      refine (runs_rseta hL hR1 (raWT_lt n) (nv_lt n vI (by decide))
        (nr_lt n j (by omega)) (by simp [L]; omega)).mono ?_
      rintro m2 _ ⟨rfl, hR2⟩
      refine ⟨by omega, _, hR2, ?_, ?_, ?_⟩
      · exact ⟨fun x h1 h2 h3 h4 => by simp [Function.update_of_ne h1, hF.v x h1 h2 h3 h4],
          by simp [hF.a], by simp [hF.h], by simp [hF.rh],
          by simp [Function.update_of_ne (show raWIN1 ≠ raWT by decide), hF.win]⟩
      · simp [hrr]
      · intro y hy
        simp only [AState.setRA_ra, AState.setV_v, Function.update_self, AState.setV_r]
        by_cases hyj : y = j
        · subst hyj; simp [hrr]
        · rw [Function.update_of_ne hyj]; simp [hW y (by omega)])
    m 0 ⟨rfl, σ, hR, ⟨fun _ _ _ _ _ => rfl, rfl, rfl, rfl, rfl⟩, rfl, fun y hy => absurd hy (by omega)⟩
  refine hsmall.mono ?_
  rintro m1 k1 ⟨hk1, σ1, hR1, hF1, hr1, hW1⟩
  simp only [Nat.zero_add] at hk1 ⊢
  refine (runs_setv hL hR1 (writable n v16 (by decide) (by decide)) 16).then ?_
  rintro m2 _ ⟨rfl, hR2⟩
  refine (runs_subv hL hR2 (writable n vM (by decide) (by decide)) (nv_lt n vN (by decide))
    (nv_lt n v16 (by decide))).then ?_
  rintro m3 _ ⟨rfl, hR3⟩
  set σ3 := (σ1.setV v16 16).setV vM ((σ1.setV v16 16).v vN - (σ1.setV v16 16).v v16)
  have hσ3N : σ3.v vM = n - 16 := by
    simp [σ3, Function.update_of_ne (show vN ≠ v16 by decide),
      hF1.v vN (by decide) (by decide) (by decide) (by decide), hN]
  have h16 : σ3.v v16 = 16 := by simp [σ3, Function.update_of_ne (show v16 ≠ vM by decide)]
  have hF3 : WFrame σ σ3 :=
    ⟨fun x h1 h2 h3 h4 => by
      simp [σ3, Function.update_of_ne h3, Function.update_of_ne h4, hF1.v x h1 h2 h3 h4],
      by simp [σ3, hF1.a], by simp [σ3, hF1.h], by simp [σ3, hF1.rh], by simp [σ3, hF1.win]⟩
  have := runs_forUpA hL vJ vM (wtLoopBody n)
    (fun j σ' acc => acc = 1 + 1 + 1 + 8 * j ∧ WFrame σ σ' ∧ σ'.v v16 = 16 ∧
      ∀ y (h : y < 16 + j), y < n → σ'.ra raWT y = if h' : y < n then weight ⟨y, h'⟩ else 0)
    (fun m' acc => acc ≤ 8 * n + 100 - 64 - 2 ∧ ∃ σ', Rel L σ' m' ∧ WFrame σ σ' ∧
      ∀ i (h : i < n), σ'.ra raWT i = weight ⟨i, h⟩)
    (n - 16) (writable n vJ (by decide) (by decide)) (nv_lt n vM (by decide)) (by decide)
    (by
      intro j σ' acc c' ⟨h1, h2, h3, h4⟩
      refine ⟨h1, ⟨fun x a1 a2 a3 a4 => ?_, h2.a, h2.h, h2.rh, h2.win⟩, ?_, h4⟩
      · simp [Function.update_of_ne a2, h2.v x a1 a2 a3 a4]
      · simp [Function.update_of_ne (show v16 ≠ vJ by decide), h3])
    (by
      intro j σ' m' acc hj hR' hjv hM ⟨hacc, hF', h16', hW'⟩
      unfold wtLoopBody
      refine (runs_rgeta hL hR' (nr_lt n 0 (by decide)) (raWIN1_lt n)
        (nv_lt n vJ (by decide)) (by simp [L]; omega)).then ?_
      rintro m1 _ ⟨rfl, hR1'⟩
      refine (runs_addv hL hR1' (writable n vI (by decide) (by decide)) (nv_lt n vJ (by decide))
        (nv_lt n v16 (by decide))).then ?_
      rintro m2 _ ⟨rfl, hR2'⟩
      refine (runs_rseta hL hR2' (raWT_lt n) (nv_lt n vI (by decide))
        (nr_lt n 0 (by decide)) (by simp [L, Function.update_of_ne
          (show vJ ≠ vI by decide), hjv, h16']; omega)).mono ?_
      rintro m3 _ ⟨rfl, hR3'⟩
      refine ⟨_, hR3', ?_, ?_, ?_⟩
      · simp [Function.update_of_ne (show vJ ≠ vI by decide), hjv]
      · simp [Function.update_of_ne (show vM ≠ vI by decide), hM]
      · refine ⟨by omega, ⟨fun x a1 a2 a3 a4 => ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
        · simp [Function.update_of_ne a1, hF'.v x a1 a2 a3 a4]
        · simp [hF'.a]
        · simp [hF'.h]
        · simp [hF'.rh]
        · simp [Function.update_of_ne (show raWIN1 ≠ raWT by decide), hF'.win]
        · simp [Function.update_of_ne (show v16 ≠ vI by decide), h16']
        · intro y hy hyn
          simp only [AState.setRA_ra, AState.setV_v, AState.setV_ra, AState.setR_ra,
            AState.setR_v, AState.setV_r, AState.setR_r, Function.update_self]
          rw [hjv, h16']
          by_cases hy' : y = j + 16
          · subst hy'
            rw [Function.update_self, dif_pos hyn, hF'.win, hwin j (by omega)]
            congr 1; ext; simp; omega
          · rw [Function.update_of_ne hy']
            exact hW' y (by omega) hyn)
    (by
      intro σ' m' acc hR' hjv _ ⟨hacc, hF', _, hW'⟩
      refine ⟨by omega, σ', hR', hF', fun i hi => ?_⟩
      rw [hW' i (by omega) hi, dif_pos hi])
    σ3 m3 _ hR3 hσ3N
    ⟨rfl, hF3, h16, fun y hy hyn => by
      simp only [σ3, AState.setV_ra]
      rw [hW1 y (by omega), hr y (by omega)]⟩
  refine this.mono ?_
  rintro m' k ⟨hk, σ', hR', hF', hW'⟩
  exact ⟨by omega, σ', hR', hF', hW'⟩

end Solver
end WSL
end

-- ===== from Solutions/WS/Phase1P.lean =====
section
/-! # Phase 1P: decode the packed variable-region bits into `PATCH`. -/

set_option autoImplicit false

namespace WSL
namespace Solver
open WilliamsonShmoys

/-- Value of the `k` bits `b j, …, b (j+k-1)`, most significant first. -/
def bitsVal (b : ℕ → ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | j, k + 1 => b j * 2 ^ k + bitsVal b (j + 1) k

theorem bitsVal_lt (b : ℕ → ℕ) (hb : ∀ j, b j ≤ 1) : ∀ k j, bitsVal b j k < 2 ^ k := by
  intro k
  induction k with
  | zero => intro j; simp [bitsVal]
  | succ k ih =>
      intro j
      simp only [bitsVal, pow_succ]
      have := ih (j + 1)
      have := hb j
      interval_cases (b j) <;> omega

theorem foldl_bits (f : ℕ → ℕ) : ∀ (k j x : ℕ),
    ((List.range' j k).map (fun t => K0 + t)).foldl (fun acc a => 2 * acc + f a) x =
      x * 2 ^ k + bitsVal (fun t => f (K0 + t)) j k := by
  intro k
  induction k with
  | zero => intro j x; simp [bitsVal]
  | succ k ih =>
      intro j x
      simp only [List.range'_succ, List.map_cons, List.foldl_cons, bitsVal]
      rw [ih (j + 1) (2 * x + f (K0 + j)), pow_succ]
      ring

theorem packVal_bits (f : ℕ → ℕ) :
    packVal f packAddrs 0 = bitsVal (fun t => f (K0 + t)) 0 101 := by
  unfold packVal packAddrs
  rw [List.range_eq_range', foldl_bits]
  simp

abbrev vE : ℕ := 55
abbrev vCUR : ℕ := 56
abbrev v101 : ℕ := 57
abbrev v100 : ℕ := 58
abbrev vP : ℕ := 59
abbrev vT : ℕ := 60
abbrev vB : ℕ := 61

@[simp] theorem asize_POW (n : ℕ) : (layout n).asize aPOW = 101 := by
  simp [layout, asize, hsize, aPOW, aPATCH, NA]
@[simp] theorem asize_PATCH (n : ℕ) : (layout n).asize aPATCH = 101 := by
  simp [layout, asize, hsize, aPOW, aPATCH, NA]
theorem aPOW_lt (n : ℕ) : aPOW < (layout n).na := by simp [layout, aPOW, NA]
theorem aPATCH_lt (n : ℕ) : aPATCH < (layout n).na := by simp [layout, aPATCH, NA]

def powLoop (n : ℕ) : Stmt :=
  (layout n).setv vCUR 1 ;; (layout n).setv v101 101 ;;
  (layout n).forUpA vE v101 ((layout n).seta aPOW vE vCUR ;; (layout n).addv vCUR vCUR vCUR)

def decodeBody (n : ℕ) : Stmt :=
  (layout n).subv vE v100 vJ ;; (layout n).geta vT aPOW vE ;;
  .ite ((layout n).cLe vT vP) ((layout n).setv vB 1 ;; (layout n).subv vP vP vT)
    ((layout n).setv vB 0) ;;
  (layout n).seta aPATCH vJ vB

def unpackStmt (n : ℕ) : Stmt :=
  powLoop n ;; (layout n).setv v100 100 ;; (layout n).setv vP 0 ;;
  (layout n).addv vP vP vPK ;; (layout n).forUpA vJ v101 (decodeBody n)

/-- Variables touched by the unpack phase. -/
def UVar (x : ℕ) : Prop := x = vE ∨ x = vCUR ∨ x = v101 ∨ x = v100 ∨ x = vP ∨ x = vT ∨ x = vB ∨
  x = vJ

structure UFrame (σ σ' : AState) : Prop where
  v : ∀ x, ¬ UVar x → σ'.v x = σ.v x
  a : ∀ A, A ≠ aPOW → A ≠ aPATCH → σ'.a A = σ.a A
  h : σ'.h = σ.h
  r : σ'.r = σ.r
  ra : σ'.ra = σ.ra
  rh : σ'.rh = σ.rh

theorem UFrame.refl (σ : AState) : UFrame σ σ := ⟨fun _ _ => rfl, fun _ _ _ => rfl, rfl, rfl, rfl, rfl⟩

theorem UFrame.setV {σ σ' : AState} (h : UFrame σ σ') (x c : ℕ) (hx : UVar x) :
    UFrame σ (σ'.setV x c) :=
  ⟨fun y hy => by
    simp [Function.update_of_ne (show y ≠ x from fun e => hy (e ▸ hx)), h.v y hy],
    fun A h1 h2 => by simp [h.a A h1 h2], by simp [h.h], by simp [h.r], by simp [h.ra],
    by simp [h.rh]⟩

theorem UFrame.setA {σ σ' : AState} (h : UFrame σ σ') (A j c : ℕ) (hA : A = aPOW ∨ A = aPATCH) :
    UFrame σ (σ'.setA A j c) :=
  ⟨fun y hy => by simp [h.v y hy],
    fun B h1 h2 => by
      have : B ≠ A := by rcases hA with rfl | rfl <;> assumption
      simp [Function.update_of_ne this, h.a B h1 h2], by simp [h.h], by simp [h.r], by simp [h.ra],
    by simp [h.rh]⟩

theorem runs_powLoop (n : ℕ) (σ : AState) (m : Mem) (hR : Rel (layout n) σ m) :
    Runs (powLoop n) m (fun m' k => k = 2 + 2 + 6 * 101 ∧ ∃ σ', Rel (layout n) σ' m' ∧
      UFrame σ σ' ∧ σ'.v v101 = 101 ∧ ∀ e < 101, σ'.a aPOW e = 2 ^ e) := by
  have hL := layout_wf n
  set L := layout n
  unfold powLoop
  refine (runs_setv hL hR (writable n vCUR (by decide) (by decide)) 1).then ?_
  rintro m1 _ ⟨rfl, hR1⟩
  refine (runs_setv hL hR1 (writable n v101 (by decide) (by decide)) 101).then ?_
  rintro m2 _ ⟨rfl, hR2⟩
  have := runs_forUpA hL vE v101 (L.seta aPOW vE vCUR ;; L.addv vCUR vCUR vCUR)
    (fun j σ' acc => acc = 1 + 1 + 1 + 6 * j ∧ UFrame σ σ' ∧ σ'.v vCUR = 2 ^ j ∧
      ∀ e < j, σ'.a aPOW e = 2 ^ e)
    (fun m' acc => acc = 1 + 1 + 2 + 6 * 101 ∧ ∃ σ', Rel L σ' m' ∧ UFrame σ σ' ∧
      σ'.v v101 = 101 ∧ ∀ e < 101, σ'.a aPOW e = 2 ^ e)
    101 (writable n vE (by decide) (by decide)) (nv_lt n v101 (by decide)) (by decide)
    (by
      intro j σ' acc c ⟨h1, h2, h3, h4⟩
      exact ⟨h1, h2.setV vE c (by simp [UVar]),
        by simp [Function.update_of_ne (show vCUR ≠ vE by decide), h3], by simpa using h4⟩)
    (by
      intro j σ' m' acc hj hR' hjv h101 ⟨hacc, hF, hcur, hpow⟩
      refine (runs_seta hL hR' (aPOW_lt n) (nv_lt n vE (by decide)) (nv_lt n vCUR (by decide))
        (by simp [L, hjv]; omega)).then ?_
      rintro m1 _ ⟨rfl, hR1'⟩
      refine (runs_addv hL hR1' (writable n vCUR (by decide) (by decide))
        (nv_lt n vCUR (by decide)) (nv_lt n vCUR (by decide))).mono ?_
      rintro m2 _ ⟨rfl, hR2'⟩
      refine ⟨_, hR2', by simp [Function.update_of_ne (show vE ≠ vCUR by decide), hjv],
        by simp [Function.update_of_ne (show v101 ≠ vCUR by decide), h101], by omega,
        (hF.setA aPOW _ _ (Or.inl rfl)).setV vCUR _ (by simp [UVar]), ?_, ?_⟩
      · simp [hcur, pow_succ]; ring
      · intro e he
        simp only [AState.setV_a, AState.setA_a, Function.update_self]
        by_cases hej : e = j
        · subst hej; simp [hjv, hcur]
        · rw [Function.update_of_ne (by rw [hjv]; exact hej)]; exact hpow e (by omega))
    (by
      intro σ' m' acc hR' _ h101 ⟨hacc, hF, _, hpow⟩
      exact ⟨by omega, σ', hR', hF, h101, hpow⟩)
    _ m2 _ hR2 (by simp [Function.update_of_ne (show v101 ≠ vCUR by decide)] )
    ⟨rfl, (UFrame.refl σ).setV vCUR 1 (by simp [UVar]) |>.setV v101 101 (by simp [UVar]),
      by simp [Function.update_of_ne (show vCUR ≠ v101 by decide)], fun e he => absurd he (by omega)⟩
  refine this.mono ?_
  rintro m' k ⟨hk, σ', hR', hF, h101, hpow⟩
  exact ⟨by omega, σ', hR', hF, h101, hpow⟩

end Solver
end WSL

namespace WSL
namespace Solver
open WilliamsonShmoys

theorem bitsVal_step (b : ℕ → ℕ) (hb : ∀ j, b j ≤ 1) (j k : ℕ) :
    (2 ^ k ≤ bitsVal b j (k + 1) ↔ b j = 1) ∧
      bitsVal b j (k + 1) = b j * 2 ^ k + bitsVal b (j + 1) k := by
  have hlt := bitsVal_lt b hb k (j + 1)
  refine ⟨?_, rfl⟩
  simp only [bitsVal]
  have := hb j
  interval_cases (b j) <;> simp <;> omega

theorem runs_unpack (n : ℕ) (b : ℕ → ℕ) (hb : ∀ j, b j ≤ 1) (σ : AState) (m : Mem)
    (hR : Rel (layout n) σ m) (hPK : σ.v vPK = bitsVal b 0 101) :
    Runs (unpackStmt n) m (fun m' k => k ≤ 3000 ∧ ∃ σ', Rel (layout n) σ' m' ∧
      UFrame σ σ' ∧ ∀ t < 101, σ'.a aPATCH t = b t) := by
  have hL := layout_wf n
  set L := layout n
  unfold unpackStmt
  refine (runs_powLoop n σ m hR).then ?_
  rintro m1 _ ⟨rfl, σ1, hR1, hF1, h1_101, hpow1⟩
  refine (runs_setv hL hR1 (writable n v100 (by decide) (by decide)) 100).then ?_
  rintro m2 _ ⟨rfl, hR2⟩
  refine (runs_setv hL hR2 (writable n vP (by decide) (by decide)) 0).then ?_
  rintro m3 _ ⟨rfl, hR3⟩
  refine (runs_addv hL hR3 (writable n vP (by decide) (by decide)) (nv_lt n vP (by decide))
    (nv_lt n vPK (by decide))).then ?_
  rintro m4 _ ⟨rfl, hR4⟩
  set σ4 := ((σ1.setV v100 100).setV vP 0).setV vP
    (((σ1.setV v100 100).setV vP 0).v vP + ((σ1.setV v100 100).setV vP 0).v vPK)
  have hF4 : UFrame σ σ4 :=
    ((hF1.setV v100 100 (by simp [UVar])).setV vP 0 (by simp [UVar])).setV vP _ (by simp [UVar])
  have h4P : σ4.v vP = bitsVal b 0 101 := by
    simp [σ4, Function.update_of_ne (show vPK ≠ vP by decide),
      Function.update_of_ne (show vPK ≠ v100 by decide)]
    rw [hF1.v vPK (by simp [UVar, vPK, vE, vCUR, v101, v100, vP, vT, vB, vJ]), hPK]
  have h4_101 : σ4.v v101 = 101 := by
    simp [σ4, Function.update_of_ne (show v101 ≠ vP by decide),
      Function.update_of_ne (show v101 ≠ v100 by decide), h1_101]
  have h4_100 : σ4.v v100 = 100 := by
    simp [σ4, Function.update_of_ne (show v100 ≠ vP by decide)]
  have h4pow : ∀ e < 101, σ4.a aPOW e = 2 ^ e := by simpa [σ4] using hpow1
  have := runs_forUpA hL vJ v101 (decodeBody n)
    (fun j σ' acc => acc ≤ 1000 + 12 * j ∧ UFrame σ σ' ∧ σ'.v v100 = 100 ∧
      σ'.v vP = bitsVal b j (101 - j) ∧ (∀ e < 101, σ'.a aPOW e = 2 ^ e) ∧
      ∀ t < j, σ'.a aPATCH t = b t)
    (fun m' acc => acc ≤ 2500 ∧ ∃ σ', Rel L σ' m' ∧ UFrame σ σ' ∧
      ∀ t < 101, σ'.a aPATCH t = b t)
    101 (writable n vJ (by decide) (by decide)) (nv_lt n v101 (by decide)) (by decide)
    (by
      intro j σ' acc c ⟨h1, h2, h3, h4, h5, h6⟩
      refine ⟨h1, h2.setV vJ c (by simp [UVar]), ?_, ?_, by simpa using h5, by simpa using h6⟩
      · simp [Function.update_of_ne (show v100 ≠ vJ by decide), h3]
      · simp [Function.update_of_ne (show vP ≠ vJ by decide), h4])
    (by
      intro j σ' m' acc hj hR' hjv h101 ⟨hacc, hF, h100, hP, hpow, hpat⟩
      unfold decodeBody
      refine (runs_subv hL hR' (writable n vE (by decide) (by decide)) (nv_lt n v100 (by decide))
        (nv_lt n vJ (by decide))).then ?_
      rintro m1 _ ⟨rfl, hR1'⟩
      refine (runs_geta hL hR1' (writable n vT (by decide) (by decide)) (aPOW_lt n)
        (nv_lt n vE (by decide)) (by simp [L, h100, hjv]; omega)).then ?_
      rintro m2 _ ⟨rfl, hR2'⟩
      set σ2 := (σ'.setV vE (σ'.v v100 - σ'.v vJ)).setV vT
        ((σ'.setV vE (σ'.v v100 - σ'.v vJ)).a aPOW ((σ'.setV vE (σ'.v v100 - σ'.v vJ)).v vE))
      have hT2 : σ2.v vT = 2 ^ (100 - j) := by
        simp [σ2, h100, hjv, hpow (100 - j) (by omega)]
      have hP2 : σ2.v vP = bitsVal b j (101 - j) := by
        simp [σ2, Function.update_of_ne (show vP ≠ vT by decide),
          Function.update_of_ne (show vP ≠ vE by decide), hP]
      obtain ⟨hiff, hsplit⟩ := bitsVal_step b hb j (100 - j)
      rw [show 100 - j + 1 = 101 - j by omega] at hiff hsplit
      have hF2 : UFrame σ σ2 := (hF.setV vE _ (by simp [UVar])).setV vT _ (by simp [UVar])
      apply Runs.seq
      apply Runs.ite
      · intro hc
        rw [cLe_eval hL hR2' (nv_lt n vT (by decide)) (nv_lt n vP (by decide)), hT2, hP2,
          hiff] at hc
        refine (runs_setv hL hR2' (writable n vB (by decide) (by decide)) 1).then ?_
        rintro m3 _ ⟨rfl, hR3'⟩
        refine (runs_subv hL hR3' (writable n vP (by decide) (by decide))
          (nv_lt n vP (by decide)) (nv_lt n vT (by decide))).mono ?_
        rintro m4 _ ⟨rfl, hR4'⟩
        refine (runs_seta hL hR4' (aPATCH_lt n) (nv_lt n vJ (by decide)) (nv_lt n vB (by decide))
          (by simp [L, σ2, Function.update_apply, hjv]; omega)).mono ?_
        rintro m5 _ ⟨rfl, hR5'⟩
        refine ⟨_, hR5', by simp [σ2, Function.update_apply, hjv],
          by simp [σ2, Function.update_apply, h101], ?_⟩
        refine ⟨by omega, ((hF2.setV vB 1 (by simp [UVar])).setV vP _ (by simp [UVar])).setA
            aPATCH _ _ (Or.inr rfl), by simp [σ2, Function.update_apply, h100], ?_, ?_, ?_⟩
        · have e1 : 101 - (j + 1) = 100 - j := by omega
          have hP' := hP2; have hT' := hT2
          simp only [σ2, AState.setV_v, Function.update_apply] at hP' hT'
          simp only [AState.setA_v, AState.setV_v, Function.update_apply]
          simp only [σ2, AState.setV_v, Function.update_apply] at *
          simp [hP, hpow (100 - j) (by omega), h100, hjv, e1, hsplit, hc]
        · intro e he
          simp [σ2, Function.update_apply, hpow e he]
        · intro t ht
          simp only [AState.setA_a, AState.setV_a, AState.setV_v, Function.update_apply]
          simp only [σ2, AState.setV_v, AState.setV_a, Function.update_apply]
          simp only [hjv]
          by_cases htj : t = j
          · subst htj; simp [hc]
          · simp [htj, hpat t (by omega)]
      · intro hc
        rw [cLe_eval hL hR2' (nv_lt n vT (by decide)) (nv_lt n vP (by decide)), hT2, hP2,
          hiff] at hc
        have hb0 : b j = 0 := by have := hb j; omega
        refine (runs_setv hL hR2' (writable n vB (by decide) (by decide)) 0).mono ?_
        rintro m3 _ ⟨rfl, hR3'⟩
        refine (runs_seta hL hR3' (aPATCH_lt n) (nv_lt n vJ (by decide)) (nv_lt n vB (by decide))
          (by simp [L, σ2, Function.update_apply, hjv]; omega)).mono ?_
        rintro m4 _ ⟨rfl, hR4'⟩
        refine ⟨_, hR4', by simp [σ2, Function.update_apply, hjv],
          by simp [σ2, Function.update_apply, h101], ?_⟩
        refine ⟨by omega, (hF2.setV vB 0 (by simp [UVar])).setA aPATCH _ _ (Or.inr rfl),
            by simp [σ2, Function.update_apply, h100], ?_, ?_, ?_⟩
        · have e1 : 101 - (j + 1) = 100 - j := by omega
          simp [σ2, Function.update_apply, hP, e1, hsplit, hb0]
        · intro e he
          simp [σ2, Function.update_apply, hpow e he]
        · intro t ht
          simp only [AState.setA_a, AState.setV_a, AState.setV_v, Function.update_apply]
          simp only [σ2, AState.setV_v, AState.setV_a, Function.update_apply]
          simp only [hjv]
          by_cases htj : t = j
          · subst htj; simp [hb0]
          · simp [htj, hpat t (by omega)])
    (by
      intro σ' m' acc hR' _ _ ⟨hacc, hF, _, _, _, hpat⟩
      exact ⟨by omega, σ', hR', hF, hpat⟩)
    σ4 _ 613 hR4 h4_101
    ⟨by omega, hF4, h4_100, by simpa using h4P, h4pow, fun t ht => absurd ht (by omega)⟩
  refine this.mono ?_
  rintro m' k ⟨hk, σ', hR', hF, hpat⟩
  exact ⟨by omega, σ', hR', hF, hpat⟩

end Solver
end WSL
end


