-- Prove2me | solution 1 for VecBalPoly.lemma_D_2
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T12:17:57.237881+00:00
-- url     : https://prove2.me/submissions/9a0b6fc4-ead5-4dff-925d-b4e87eae3a2d

import Mathlib
import Definitions.hex_97.hex_b5.Def_MatMulTimeLP_RealRAM
import Definitions.hex_19.hex_f6.Def_VecBalPoly_Admissible
import Definitions.hex_48.hex_6a.Def_VecBalPoly_realOps

section
set_option autoImplicit false

/-!
A small structured language over the deterministic part of the real RAM, its compiler to
`MatMulTimeLP.Program`, and total-correctness rules with bounds on steps and real operations.
-/

namespace VecBalPoly.Dev.RAM

open MatMulTimeLP

/-- The memory of the machine (a state without its program counter). -/
structure Mem where
  R : ℕ → ℝ
  N : ℕ → ℕ

/-- Straight-line admissible instructions. -/
inductive Op where
  | rconst (i : ℕ) (q : ℚ)
  | radd (i : ℕ) (j : ℕ) (k : ℕ)
  | rsub (i : ℕ) (j : ℕ) (k : ℕ)
  | rmul (i : ℕ) (j : ℕ) (k : ℕ)
  | rdiv (i : ℕ) (j : ℕ) (k : ℕ)
  | rload (i : ℕ) (j : ℕ)
  | rstore (i : ℕ) (j : ℕ)
  | nconst (i : ℕ) (m : ℕ)
  | nadd (i : ℕ) (j : ℕ) (k : ℕ)
  | nsub (i : ℕ) (j : ℕ) (k : ℕ)
  | nload (i : ℕ) (j : ℕ)
  | nstore (i : ℕ) (j : ℕ)

noncomputable def Op.toInstr : Op → Instr
  | .rconst i q => .rconst i (q : ℝ)
  | .radd i j k => .radd i j k
  | .rsub i j k => .rsub i j k
  | .rmul i j k => .rmul i j k
  | .rdiv i j k => .rdiv i j k
  | .rload i j => .rload i j
  | .rstore i j => .rstore i j
  | .nconst i m => .nconst i m
  | .nadd i j k => .nadd i j k
  | .nsub i j k => .nsub i j k
  | .nload i j => .nload i j
  | .nstore i j => .nstore i j

/-- The effect of a straight-line instruction on the memory. -/
noncomputable def Op.eff : Op → Mem → Mem
  | .rconst i q, m => ⟨Function.update m.R i (q : ℝ), m.N⟩
  | .radd i j k, m => ⟨Function.update m.R i (m.R j + m.R k), m.N⟩
  | .rsub i j k, m => ⟨Function.update m.R i (m.R j - m.R k), m.N⟩
  | .rmul i j k, m => ⟨Function.update m.R i (m.R j * m.R k), m.N⟩
  | .rdiv i j k, m => ⟨Function.update m.R i (m.R j / m.R k), m.N⟩
  | .rload i j, m => ⟨Function.update m.R i (m.R (m.N j)), m.N⟩
  | .rstore i j, m => ⟨Function.update m.R (m.N i) (m.R j), m.N⟩
  | .nconst i v, m => ⟨m.R, Function.update m.N i v⟩
  | .nadd i j k, m => ⟨m.R, Function.update m.N i (m.N j + m.N k)⟩
  | .nsub i j k, m => ⟨m.R, Function.update m.N i (m.N j - m.N k)⟩
  | .nload i j, m => ⟨m.R, Function.update m.N i (m.N (m.N j))⟩
  | .nstore i j, m => ⟨m.R, Function.update m.N (m.N i) (m.N j)⟩

/-- The number of counted real operations of a straight-line instruction. -/
def Op.cost : Op → ℕ
  | .radd _ _ _ => 1
  | .rsub _ _ _ => 1
  | .rmul _ _ _ => 1
  | .rdiv _ _ _ => 1
  | _ => 0

/-- Branch conditions. -/
inductive Cond where
  | rlt (i : ℕ) (j : ℕ)
  | nlt (i : ℕ) (j : ℕ)

def Cond.holds : Cond → Mem → Prop
  | .rlt i j, m => m.R i < m.R j
  | .nlt i j, m => m.N i < m.N j

def Cond.cost : Cond → ℕ
  | .rlt _ _ => 1
  | .nlt _ _ => 0

def Cond.instr : Cond → ℕ → Instr
  | .rlt i j, l => .rblt i j l
  | .nlt i j, l => .nblt i j l

/-- Structured programs. Unconditional jumps of the compiled code use `N[0] < N[1]`. -/
inductive Stmt where
  | skip
  | op (o : Op)
  | seq (a : Stmt) (b : Stmt)
  | ite (c : Cond) (a : Stmt) (b : Stmt)
  | loop (c : Cond) (body : Stmt)

def Stmt.size : Stmt → ℕ
  | .skip => 0
  | .op _ => 1
  | .seq a b => a.size + b.size
  | .ite _ a b => a.size + b.size + 2
  | .loop _ body => body.size + 3

/-- Compile a structured program to be placed at offset `off`. -/
noncomputable def compile : Stmt → ℕ → Program
  | .skip, _ => []
  | .op o, _ => [o.toInstr]
  | .seq a b, off => compile a off ++ compile b (off + a.size)
  | .ite c a b, off =>
      [c.instr (off + 1 + b.size + 1)] ++ (compile b (off + 1) ++
        ([Instr.nblt 0 1 (off + 1 + b.size + 1 + a.size)] ++ compile a (off + 1 + b.size + 1)))
  | .loop c body, off =>
      [c.instr (off + 2)] ++ ([Instr.nblt 0 1 (off + 2 + body.size + 1)] ++
        (compile body (off + 2) ++ [Instr.nblt 0 1 off]))

/-- The closed program of a structured program. -/
noncomputable def prog (S : Stmt) : Program := compile S 0 ++ [Instr.halt]

theorem compile_length (S : Stmt) : ∀ off, (compile S off).length = S.size := by
  induction S with
  | skip => intro off; rfl
  | op o => intro off; rfl
  | seq a b iha ihb => intro off; simp [compile, Stmt.size, iha, ihb]
  | ite c a b iha ihb => intro off; simp [compile, Stmt.size, iha, ihb]; omega
  | loop c body ih => intro off; simp [compile, Stmt.size, ih]

theorem op_admissible (o : Op) : InstrAdmissible o.toInstr := by
  cases o <;> simp [Op.toInstr, InstrAdmissible]

theorem cond_admissible (c : Cond) (l : ℕ) : InstrAdmissible (c.instr l) := by
  cases c <;> simp [Cond.instr, InstrAdmissible]

theorem compile_admissible (S : Stmt) : ∀ off, Admissible (compile S off) := by
  unfold Admissible
  induction S with
  | skip => intro off i hi; simp [compile] at hi
  | op o =>
      intro off i hi
      simp only [compile, List.mem_singleton] at hi
      subst hi; exact op_admissible o
  | seq a b iha ihb =>
      intro off i hi
      simp only [compile, List.mem_append] at hi
      rcases hi with h | h
      exacts [iha _ _ h, ihb _ _ h]
  | ite c a b iha ihb =>
      intro off i hi
      simp only [compile, List.mem_append, List.mem_singleton] at hi
      rcases hi with h | h | h | h
      · subst h; exact cond_admissible _ _
      · exact ihb _ _ h
      · subst h; simp [InstrAdmissible]
      · exact iha _ _ h
  | loop c body ih =>
      intro off i hi
      simp only [compile, List.mem_append, List.mem_singleton] at hi
      rcases hi with h | h | h | h
      · subst h; exact cond_admissible _ _
      · subst h; simp [InstrAdmissible]
      · exact ih _ _ h
      · subst h; simp [InstrAdmissible]

theorem prog_admissible (S : Stmt) : Admissible (prog S) := by
  intro i hi
  simp only [prog, List.mem_append, List.mem_singleton] at hi
  rcases hi with h | h
  · exact compile_admissible S 0 i h
  · subst h; simp [InstrAdmissible]

/-- The code `l` sits in `P` at offset `off`. -/
def CodeAt (P : Program) (off : ℕ) (l : List Instr) : Prop :=
  ∃ pre suf : List Instr, P = pre ++ l ++ suf ∧ pre.length = off

theorem CodeAt.left {P : Program} {off : ℕ} {a b : List Instr} (h : CodeAt P off (a ++ b)) :
    CodeAt P off a := by
  obtain ⟨pre, suf, h1, h2⟩ := h
  exact ⟨pre, b ++ suf, by simp [h1], h2⟩

theorem CodeAt.right {P : Program} {off : ℕ} {a b : List Instr} (h : CodeAt P off (a ++ b)) :
    CodeAt P (off + a.length) b := by
  obtain ⟨pre, suf, h1, h2⟩ := h
  exact ⟨pre ++ a, suf, by simp [h1], by simp [h2]⟩

theorem CodeAt.head {P : Program} {off : ℕ} {x : Instr} {l : List Instr}
    (h : CodeAt P off ([x] ++ l)) : P[off]? = some x := by
  obtain ⟨pre, suf, h1, h2⟩ := h
  subst h2
  simp [h1]

theorem CodeAt.tail {P : Program} {off : ℕ} {x : Instr} {l : List Instr}
    (h : CodeAt P off ([x] ++ l)) : CodeAt P (off + 1) l := h.right

/-- `Run P s t r s'`: from `s`, `t` unhalted deterministic steps of `P` lead to `s'`, of which `r`
are counted real operations. -/
inductive Run (P : Program) : State → ℕ → ℕ → State → Prop where
  | refl (s : State) : Run P s 0 0 s
  | snoc {s s1 s2 : State} {t r c : ℕ} : Run P s t r s1 → ¬ IsHalted P s1 →
      (∀ (ω : Tape) (t0 : ℕ), step P ω t0 s1 = s2) →
      (∀ (_ : DecidablePred (fun o => IsRealOp o)),
        c = if IsRealOp P[s1.pc]? then 1 else 0) →
      Run P s (t + 1) (r + c) s2

theorem Run.trans {P : Program} {s s1 s2 : State} {t1 r1 t2 r2 : ℕ}
    (h1 : Run P s t1 r1 s1) (h2 : Run P s1 t2 r2 s2) : Run P s (t1 + t2) (r1 + r2) s2 := by
  induction h2 with
  | refl => simpa using h1
  | snoc _ hh hs hc ih =>
      rw [← add_assoc, ← add_assoc]
      exact Run.snoc ih hh hs hc

/-- One-step run from the instruction at the program counter. -/
theorem Run.one {P : Program} {s s' : State} {i : Instr} (hi : P[s.pc]? = some i)
    (hh : i ≠ Instr.halt) (c : ℕ)
    (hs : ∀ (ω : Tape) (t0 : ℕ), step P ω t0 s = s')
    (hc : ∀ (_ : DecidablePred (fun o => IsRealOp o)),
      c = if IsRealOp (some i) then 1 else 0) :
    Run P s 1 c s' := by
  have h := Run.snoc (P := P) (c := c) (Run.refl s)
    (by simp [IsHalted, hi, hh]) hs (by simpa [hi] using hc)
  simpa using h

theorem run_op {P : Program} {pc : ℕ} (o : Op) (m : Mem) (h : P[pc]? = some o.toInstr) :
    Run P ⟨pc, m.R, m.N⟩ 1 o.cost ⟨pc + 1, (o.eff m).R, (o.eff m).N⟩ := by
  refine Run.one (i := o.toInstr) h ?_ _ ?_ ?_
  · cases o <;> simp [Op.toInstr]
  · intro ω t0
    cases o <;> simp [step, h, Op.toInstr, Op.eff]
  · intro _
    cases o <;> simp [Op.toInstr, IsRealOp, Op.cost]

theorem run_cond_true {P : Program} {pc l : ℕ} (c : Cond) (m : Mem)
    (h : P[pc]? = some (c.instr l)) (hc : c.holds m) :
    Run P ⟨pc, m.R, m.N⟩ 1 c.cost ⟨l, m.R, m.N⟩ := by
  refine Run.one (i := c.instr l) h ?_ _ ?_ ?_
  · cases c <;> simp [Cond.instr]
  · intro ω t0
    cases c <;> simp only [Cond.holds] at hc <;> simp [step, h, Cond.instr, hc]
  · intro _
    cases c <;> simp [Cond.instr, IsRealOp, Cond.cost]

theorem run_cond_false {P : Program} {pc l : ℕ} (c : Cond) (m : Mem)
    (h : P[pc]? = some (c.instr l)) (hc : ¬ c.holds m) :
    Run P ⟨pc, m.R, m.N⟩ 1 c.cost ⟨pc + 1, m.R, m.N⟩ := by
  refine Run.one (i := c.instr l) h ?_ _ ?_ ?_
  · cases c <;> simp [Cond.instr]
  · intro ω t0
    cases c <;> simp only [Cond.holds] at hc <;> simp [step, h, Cond.instr, hc]
  · intro _
    cases c <;> simp [Cond.instr, IsRealOp, Cond.cost]

theorem run_jump {P : Program} {pc l : ℕ} (m : Mem)
    (h : P[pc]? = some (Instr.nblt 0 1 l)) (hc : m.N 0 < m.N 1) :
    Run P ⟨pc, m.R, m.N⟩ 1 0 ⟨l, m.R, m.N⟩ :=
  run_cond_true (Cond.nlt 0 1) m h hc

/-- Big-step semantics with the exact number of steps and of counted real operations of the
compiled code. -/
inductive Exec : Stmt → Mem → Mem → ℕ → ℕ → Prop where
  | skip (m : Mem) : Exec .skip m m 0 0
  | op (o : Op) (m : Mem) : Exec (.op o) m (o.eff m) 1 o.cost
  | seq {a b : Stmt} {m m1 m2 : Mem} {t1 r1 t2 r2 : ℕ} :
      Exec a m m1 t1 r1 → Exec b m1 m2 t2 r2 → Exec (.seq a b) m m2 (t1 + t2) (r1 + r2)
  | iteT {c : Cond} {a b : Stmt} {m m' : Mem} {t r : ℕ} :
      c.holds m → Exec a m m' t r → Exec (.ite c a b) m m' (1 + t) (c.cost + r)
  | iteF {c : Cond} {a b : Stmt} {m m' : Mem} {t r : ℕ} :
      ¬ c.holds m → Exec b m m' t r → m'.N 0 < m'.N 1 →
      Exec (.ite c a b) m m' (1 + t + 1) (c.cost + r)
  | loopF {c : Cond} {body : Stmt} {m : Mem} :
      ¬ c.holds m → m.N 0 < m.N 1 → Exec (.loop c body) m m 2 c.cost
  | loopT {c : Cond} {body : Stmt} {m m1 m2 : Mem} {t1 r1 t2 r2 : ℕ} :
      c.holds m → Exec body m m1 t1 r1 → m1.N 0 < m1.N 1 → Exec (.loop c body) m1 m2 t2 r2 →
      Exec (.loop c body) m m2 (1 + t1 + 1 + t2) (c.cost + r1 + r2)

/-- The compiled code simulates the big-step semantics. -/
theorem exec_run {P : Program} {S : Stmt} {m m' : Mem} {t r : ℕ} (h : Exec S m m' t r) :
    ∀ off, CodeAt P off (compile S off) →
      Run P ⟨off, m.R, m.N⟩ t r ⟨off + S.size, m'.R, m'.N⟩ := by
  induction h with
  | skip m => intro off _; exact Run.refl _
  | op o m =>
      intro off hc
      simp only [compile] at hc
      exact run_op o m (CodeAt.head (l := []) (by simpa using hc))
  | seq _ _ iha ihb =>
      intro off hc
      simp only [compile] at hc
      have h1 := iha off hc.left
      have hr := hc.right
      rw [compile_length] at hr
      have h2 := ihb _ hr
      simpa [Stmt.size, add_assoc] using h1.trans h2
  | @iteT c a b m m' t r hcond _ ih =>
      intro off hc
      simp only [compile] at hc
      have h0 := run_cond_true c m hc.head hcond
      have ha := hc.tail.right.tail
      rw [compile_length] at ha
      have h1 := ih _ ha
      have h2 := h0.trans h1
      have e : off + 1 + b.size + 1 + a.size = off + (Stmt.ite c a b).size := by
        simp [Stmt.size]; omega
      rw [e] at h2
      exact h2
  | @iteF c a b m m' t r hcond _ hj ih =>
      intro off hc
      simp only [compile] at hc
      have h0 := run_cond_false c m hc.head hcond
      have hb := hc.tail.left
      have h1 := ih _ hb
      have hj' := hc.tail.right
      rw [compile_length] at hj'
      have h2 := run_jump m' hj'.head hj
      have h3 := (h0.trans h1).trans h2
      have e : off + 1 + b.size + 1 + a.size = off + (Stmt.ite c a b).size := by
        simp [Stmt.size]; omega
      rw [e] at h3
      simpa using h3
  | @loopF c body m hcond hj =>
      intro off hc
      simp only [compile] at hc
      have h0 := run_cond_false c m hc.head hcond
      have h1 := run_jump m hc.tail.head hj
      have h2 := h0.trans h1
      have e : off + 2 + body.size + 1 = off + (Stmt.loop c body).size := by
        simp [Stmt.size]; omega
      rw [e] at h2
      simpa using h2
  | @loopT c body m m1 m2 t1 r1 t2 r2 hcond _ hj _ ih1 ih2 =>
      intro off hc
      have hc0 := hc
      simp only [compile] at hc
      have h0 := run_cond_true c m hc.head hcond
      have hb : CodeAt P (off + 2) (compile body (off + 2)) := hc.tail.tail.left
      have h1 := ih1 _ hb
      have hj' := hc.tail.tail.right
      rw [compile_length] at hj'
      have h2 := run_jump m1 (CodeAt.head (l := []) (by simpa using hj')) hj
      have h3 := ih2 off hc0
      have h4 := ((h0.trans h1).trans h2).trans h3
      simpa [add_assoc] using h4

theorem run_stateAt {P : Program} {input : List ℝ} {s : State} {t r : ℕ}
    (h : Run P (initState input) t r s) (ω : Tape) :
    stateAt P input ω t = s ∧ (∀ k < t, ¬ IsHalted P (stateAt P input ω k)) ∧
      realOps P input ω t = r := by
  classical
  induction h with
  | refl => exact ⟨rfl, fun k hk => absurd hk (Nat.not_lt_zero _), by simp [realOps]⟩
  | @snoc s1 s2 t r c _ hh hs hc ih =>
      obtain ⟨e1, e2, e3⟩ := ih
      refine ⟨?_, ?_, ?_⟩
      · simp only [stateAt, e1]; exact hs _ _
      · intro k hk
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h | h
        · exact e2 k h
        · subst h; rw [e1]; exact hh
      · unfold realOps at e3 ⊢
        rw [Finset.range_add_one, Finset.filter_insert]
        have hc' := hc (Classical.decPred _)
        split_ifs with h
        · rw [Finset.card_insert_of_notMem (by simp), e3, hc', if_pos]
          rwa [e1] at h
        · rw [e3, hc', if_neg]
          · simp
          · rwa [e1] at h

/-! ### Total-correctness rules -/

/-- From `m`, `S` terminates in a memory satisfying `Q`, within `T` steps and `r` real ops. -/
def Hoare (S : Stmt) (m : Mem) (Q : Mem → Prop) (T r : ℕ) : Prop :=
  ∃ (m' : Mem) (t k : ℕ), Exec S m m' t k ∧ t ≤ T ∧ k ≤ r ∧ Q m'

theorem Hoare.mono {S : Stmt} {m : Mem} {Q Q' : Mem → Prop} {T T' r r' : ℕ}
    (h : Hoare S m Q T r) (hQ : ∀ m', Q m' → Q' m') (hT : T ≤ T') (hr : r ≤ r') :
    Hoare S m Q' T' r' := by
  obtain ⟨m', t, k, he, ht, hk, hq⟩ := h
  exact ⟨m', t, k, he, ht.trans hT, hk.trans hr, hQ _ hq⟩

theorem Hoare.skip {m : Mem} {Q : Mem → Prop} {T r : ℕ} (h : Q m) : Hoare .skip m Q T r :=
  ⟨m, 0, 0, Exec.skip m, Nat.zero_le _, Nat.zero_le _, h⟩

theorem Hoare.op {o : Op} {m : Mem} {Q : Mem → Prop} (h : Q (o.eff m)) :
    Hoare (.op o) m Q 1 o.cost :=
  ⟨_, _, _, Exec.op o m, le_rfl, le_rfl, h⟩

theorem Hoare.seq {a b : Stmt} {m : Mem} {Q : Mem → Prop} {T1 T2 r1 r2 : ℕ}
    (h : Hoare a m (fun m1 => Hoare b m1 Q T2 r2) T1 r1) :
    Hoare (.seq a b) m Q (T1 + T2) (r1 + r2) := by
  obtain ⟨m1, t1, k1, he1, ht1, hk1, m2, t2, k2, he2, ht2, hk2, hq⟩ := h
  exact ⟨m2, _, _, Exec.seq he1 he2, by omega, by omega, hq⟩

/-- Sequencing with an intermediate assertion. -/
theorem Hoare.seq' {a b : Stmt} {m : Mem} {M Q : Mem → Prop} {T1 T2 r1 r2 : ℕ}
    (h1 : Hoare a m M T1 r1) (h2 : ∀ m1, M m1 → Hoare b m1 Q T2 r2) :
    Hoare (.seq a b) m Q (T1 + T2) (r1 + r2) :=
  Hoare.seq (h1.mono h2 le_rfl le_rfl)

theorem Hoare.ite {c : Cond} {a b : Stmt} {m : Mem} {Q : Mem → Prop} {T r : ℕ}
    (ht : c.holds m → Hoare a m Q T r)
    (hf : ¬ c.holds m → Hoare b m (fun m' => Q m' ∧ m'.N 0 < m'.N 1) T r) :
    Hoare (.ite c a b) m Q (T + 2) (r + c.cost) := by
  by_cases h : c.holds m
  · obtain ⟨m', t, k, he, h1, h2, hq⟩ := ht h
    exact ⟨m', _, _, Exec.iteT h he, by omega, by omega, hq⟩
  · obtain ⟨m', t, k, he, h1, h2, hq, hj⟩ := hf h
    exact ⟨m', _, _, Exec.iteF h he hj, by omega, by omega, hq⟩

/-- `while c do body`, with an invariant `I` and a decreasing measure `μ`. -/
theorem Hoare.loop {c : Cond} {body : Stmt} {I : Mem → Prop} {μ : Mem → ℕ} {T r : ℕ}
    (hjump : ∀ m, I m → m.N 0 < m.N 1)
    (hbody : ∀ m, I m → c.holds m → Hoare body m (fun m' => I m' ∧ μ m' < μ m) T r)
    (m : Mem) (hI : I m) :
    Hoare (.loop c body) m (fun m' => I m' ∧ ¬ c.holds m')
      (μ m * (T + 2) + 2) (μ m * (r + c.cost) + c.cost) := by
  induction hn : μ m using Nat.strong_induction_on generalizing m with
  | _ n ih =>
    subst hn
    by_cases h : c.holds m
    · obtain ⟨m1, t1, k1, he1, ht1, hk1, hI1, hlt⟩ := hbody m hI h
      obtain ⟨m2, t2, k2, he2, ht2, hk2, hq⟩ := ih (μ m1) hlt m1 hI1 rfl
      refine ⟨m2, _, _, Exec.loopT h he1 (hjump _ hI1) he2, ?_, ?_, hq⟩
      · have : (μ m1 + 1) * (T + 2) ≤ μ m * (T + 2) := Nat.mul_le_mul_right _ hlt
        nlinarith
      · have : (μ m1 + 1) * (r + c.cost) ≤ μ m * (r + c.cost) := Nat.mul_le_mul_right _ hlt
        nlinarith
    · exact ⟨m, _, _, Exec.loopF h (hjump _ hI), by omega, by omega, hI, h⟩

/-! ### Straight-line blocks -/

/-- A list of straight-line instructions. -/
def block : List Op → Stmt
  | [] => .skip
  | o :: l => .seq (.op o) (block l)

noncomputable def effs (l : List Op) (m : Mem) : Mem := l.foldl (fun m o => o.eff m) m

def costs (l : List Op) : ℕ := (l.map Op.cost).sum

theorem exec_block (l : List Op) : ∀ m, Exec (block l) m (effs l m) l.length (costs l) := by
  induction l with
  | nil => intro m; exact Exec.skip m
  | cons o l ih =>
      intro m
      have h := Exec.seq (Exec.op o m) (ih (o.eff m))
      simpa [block, effs, costs, add_comm] using h

theorem Hoare.block {l : List Op} {m : Mem} {Q : Mem → Prop} (h : Q (effs l m)) :
    Hoare (block l) m Q l.length (costs l) :=
  ⟨_, _, _, exec_block l m, le_rfl, le_rfl, h⟩

/-! ### Counting loops -/

/-- `N[i] := v`. -/
noncomputable def Mem.setN (m : Mem) (i v : ℕ) : Mem := ⟨m.R, Function.update m.N i v⟩

/-- `for N[i] = 0, …, N[n] - 1 do body`; uses `N[0] = 0` and `N[1] = 1`. -/
def forN (i n : ℕ) (body : Stmt) : Stmt :=
  .seq (.op (.nconst i 0)) (.loop (.nlt i n) (.seq body (.op (.nadd i i 1))))

/-- The rule for counting loops. `I k` is the invariant before iteration `k`; it is read on the
memory whose counter cell already holds `k`. -/
theorem Hoare.forN {i n K : ℕ} {body : Stmt} {I : ℕ → Mem → Prop} {T r : ℕ}
    (hi0 : i ≠ 0) (hi1 : i ≠ 1) (hin : i ≠ n) (m : Mem)
    (hz : m.N 0 = 0) (ho : m.N 1 = 1) (hn : m.N n = K) (hI : I 0 (m.setN i 0))
    (hbody : ∀ k, k < K → ∀ m1 : Mem, I k m1 → m1.N i = k → m1.N n = K → m1.N 0 = 0 →
      m1.N 1 = 1 →
      Hoare body m1 (fun m2 => I (k + 1) (m2.setN i (k + 1)) ∧ m2.N i = k ∧ m2.N n = K ∧
        m2.N 0 = 0 ∧ m2.N 1 = 1) T r) :
    Hoare (forN i n body) m (fun m' => I K m' ∧ m'.N i = K ∧ m'.N n = K ∧ m'.N 0 = 0 ∧
      m'.N 1 = 1) (K * (T + 3) + 3) (K * r) := by
  have hinit : Hoare (.op (.nconst i 0)) m (fun m1 => I (m1.N i) m1 ∧ m1.N i ≤ K ∧ m1.N n = K ∧
      m1.N 0 = 0 ∧ m1.N 1 = 1) 1 0 := by
    apply Hoare.op
    have e : (Op.nconst i 0).eff m = m.setN i 0 := rfl
    rw [e]
    simp [Mem.setN, Function.update_of_ne hin.symm, Function.update_of_ne hi0.symm,
      Function.update_of_ne hi1.symm, hz, ho, hn]
    simpa [Mem.setN] using hI
  have hloop : ∀ m1 : Mem, (I (m1.N i) m1 ∧ m1.N i ≤ K ∧ m1.N n = K ∧ m1.N 0 = 0 ∧ m1.N 1 = 1) →
      Hoare (.loop (.nlt i n) (.seq body (.op (.nadd i i 1)))) m1
        (fun m' => I K m' ∧ m'.N i = K ∧ m'.N n = K ∧ m'.N 0 = 0 ∧ m'.N 1 = 1)
        (K * (T + 3) + 2) (K * r) := by
    intro m1 h1
    have hL := Hoare.loop (c := .nlt i n) (body := .seq body (.op (.nadd i i 1)))
      (I := fun m1 => I (m1.N i) m1 ∧ m1.N i ≤ K ∧ m1.N n = K ∧ m1.N 0 = 0 ∧ m1.N 1 = 1)
      (μ := fun m => K - m.N i) (T := T + 1) (r := r)
      (fun m h => by rw [h.2.2.2.1, h.2.2.2.2]; exact Nat.one_pos)
      (fun m2 h hc => by
        obtain ⟨hI2, _, hn2, hz2, ho2⟩ := h
        simp only [Cond.holds, hn2] at hc
        have hb := hbody _ hc m2 hI2 rfl hn2 hz2 ho2
        have : Hoare (.seq body (.op (.nadd i i 1))) m2 (fun m' =>
            (I (m'.N i) m' ∧ m'.N i ≤ K ∧ m'.N n = K ∧ m'.N 0 = 0 ∧ m'.N 1 = 1) ∧
              K - m'.N i < K - m2.N i) (T + 1) (r + 0) := by
          refine Hoare.seq' hb (fun m3 h3 => ?_)
          obtain ⟨h31, h32, h33, h34, h35⟩ := h3
          apply Hoare.op
          have e : (Op.nadd i i 1).eff m3 = m3.setN i (m2.N i + 1) := by
            simp [Op.eff, Mem.setN, h32, h35]
          rw [e]
          have a1 : (m3.setN i (m2.N i + 1)).N i = m2.N i + 1 := by simp [Mem.setN]
          have a2 : (m3.setN i (m2.N i + 1)).N n = K := by
            simp [Mem.setN, Function.update_of_ne hin.symm, h33]
          have a3 : (m3.setN i (m2.N i + 1)).N 0 = 0 := by
            simp [Mem.setN, Function.update_of_ne hi0.symm, h34]
          have a4 : (m3.setN i (m2.N i + 1)).N 1 = 1 := by
            simp [Mem.setN, Function.update_of_ne hi1.symm, h35]
          rw [a1]
          exact ⟨⟨h31, hc, a2, a3, a4⟩, by omega⟩
        simpa using this)
      m1 h1
    refine hL.mono ?_ ?_ ?_
    · rintro m' ⟨⟨h1, h2, h3, h4, h5⟩, hc⟩
      simp only [Cond.holds, h3, not_lt] at hc
      have : m'.N i = K := le_antisymm h2 hc
      rw [this] at h1
      exact ⟨h1, this, h3, h4, h5⟩
    · have : (K - m1.N i) * (T + 3) ≤ K * (T + 3) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      have e : T + 1 + 2 = T + 3 := rfl
      rw [e]; omega
    · have : (K - m1.N i) * r ≤ K * r := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      simpa [Cond.cost] using this
  exact (Hoare.seq' (a := .op (.nconst i 0)) hinit hloop).mono (fun _ h => h) (by omega) (by omega)

/-! ### Index multiplication -/

/-- `N[d] := N[a] * N[b]` by repeated addition, with counter cell `c`. -/
def mulN (d a b c : ℕ) : Stmt :=
  .seq (.op (.nconst d 0)) (forN c b (.op (.nadd d d a)))

theorem Hoare.mulN {d a b c : ℕ} (m : Mem) (hz : m.N 0 = 0) (ho : m.N 1 = 1)
    (hd : d ≠ 0 ∧ d ≠ 1 ∧ d ≠ a ∧ d ≠ b ∧ d ≠ c)
    (hc : c ≠ 0 ∧ c ≠ 1 ∧ c ≠ a ∧ c ≠ b) :
    Hoare (mulN d a b c) m
      (fun m' => m' = (m.setN d (m.N a * m.N b)).setN c (m.N b)) (m.N b * 4 + 4) 0 := by
  obtain ⟨d0, d1, da, db, dc⟩ := hd
  obtain ⟨c0, c1, ca, cb⟩ := hc
  have hinit : Hoare (.op (.nconst d 0)) m (fun m1 => m1 = m.setN d 0) 1 0 := by
    apply Hoare.op; rfl
  refine (Hoare.seq' hinit (fun m1 h1 => ?_)).mono (fun _ h => h)
    (show 1 + (m.N b * (1 + 3) + 3) ≤ _ by omega) (show 0 + m.N b * 0 ≤ _ by simp)
  subst h1
  have hloop := Hoare.forN (i := c) (n := b) (K := m.N b) (body := .op (.nadd d d a))
    (I := fun k m2 => m2 = (m.setN d (k * m.N a)).setN c k) (T := 1) (r := 0)
    c0 c1 cb (m.setN d 0)
    (by simp [Mem.setN, Function.update_of_ne d0.symm, hz])
    (by simp [Mem.setN, Function.update_of_ne d1.symm, ho])
    (by simp [Mem.setN, Function.update_of_ne db.symm])
    (by simp)
    (fun k _ m2 hI _ _ _ _ => by
      subst hI
      apply Hoare.op
      have e : (Op.nadd d d a).eff ((m.setN d (k * m.N a)).setN c k)
          = (m.setN d ((k + 1) * m.N a)).setN c k := by
        simp only [Op.eff, Mem.setN, Mem.mk.injEq, true_and]
        funext x
        rcases eq_or_ne x d with h1 | h1
        · subst h1
          rw [Function.update_self, Function.update_of_ne dc,
            Function.update_of_ne dc, Function.update_self, Function.update_of_ne ca.symm,
            Function.update_of_ne da.symm, Function.update_self, add_mul, one_mul]
        · rw [Function.update_of_ne h1]
          rcases eq_or_ne x c with h2 | h2
          · subst h2; simp
          · simp [h1, h2]
      rw [e]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp [Mem.setN]
      · simp [Mem.setN]
      · simp [Mem.setN, Function.update_of_ne cb.symm, Function.update_of_ne db.symm]
      · simp [Mem.setN, Function.update_of_ne c0.symm, Function.update_of_ne d0.symm, hz]
      · simp [Mem.setN, Function.update_of_ne c1.symm, Function.update_of_ne d1.symm, ho])
  refine hloop.mono (fun m' h => ?_) le_rfl le_rfl
  rw [h.1, mul_comm]

/-! ### The closed program -/

theorem run_program {S : Stmt} {input : List ℝ} {Q : Mem → Prop} {T r : ℕ}
    (h : Hoare S ⟨fun i => input.getD i 0, fun _ => 0⟩ Q T r) (ω : Tape) :
    ∃ (t : ℕ) (m' : Mem), HaltsAt (prog S) input ω t ∧ t ≤ T ∧ realOps (prog S) input ω t ≤ r ∧
      (stateAt (prog S) input ω t).R = m'.R ∧ (stateAt (prog S) input ω t).N = m'.N ∧ Q m' := by
  obtain ⟨m', t, k, he, ht, hk, hq⟩ := h
  have hc : CodeAt (prog S) 0 (compile S 0) := ⟨[], [Instr.halt], by simp [prog], rfl⟩
  have hr := exec_run he 0 hc
  have hr' : Run (prog S) (initState input) t k ⟨0 + S.size, m'.R, m'.N⟩ := hr
  obtain ⟨e1, e2, e3⟩ := run_stateAt hr' ω
  refine ⟨t, m', ⟨?_, e2⟩, ht, e3 ▸ hk, by rw [e1], by rw [e1], hq⟩
  rw [e1]
  right
  simp [prog, compile_length]

end VecBalPoly.Dev.RAM
end

section
set_option autoImplicit false

/-!
The mathematics of Schur-complement elimination for finding a negative direction of a quadratic
form: matrices are functions `ℕ → ℕ → ℝ` read on `range s`.
-/

namespace VecBalPoly.Dev.D2

open Finset

/-- The quadratic form of `W` on `range s`. -/
def qf (s : ℕ) (W : ℕ → ℕ → ℝ) (y : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range s, ∑ j ∈ range s, y i * W i j * y j

/-- One back-substitution step at the pivot `k`. -/
noncomputable def bk (s : ℕ) (W : ℕ → ℕ → ℝ) (k : ℕ) (z : ℕ → ℝ) : ℕ → ℝ :=
  Function.update z k ((0 - ∑ j ∈ range s, W k j * z j) / W k k)

/-- Back-substitution through the pivots `ps` (most recent first). -/
noncomputable def back (s : ℕ) (W : ℕ → ℕ → ℝ) (ps : List ℕ) (y : ℕ → ℝ) : ℕ → ℝ :=
  ps.foldl (fun z k => bk s W k z) y

/-- The Schur complement update after removing `k` from the active set `A`. -/
noncomputable def schurW (W : ℕ → ℕ → ℝ) (A : Finset ℕ) (k : ℕ) : ℕ → ℕ → ℝ :=
  fun i j => if i ∈ A.erase k ∧ j ∈ A.erase k then W i j - W i k * W k j / W k k else W i j

/-- The invariant of the elimination: `W` on the active set `A` after the pivots `ps`
represents the form `q`. -/
structure Good (s : ℕ) (q : ℕ → ℕ → ℝ) (W : ℕ → ℕ → ℝ) (A : Finset ℕ) (ps : List ℕ) :
    Prop where
  sub : A ⊆ range s
  sym : ∀ i ∈ A, ∀ j ∈ A, W i j = W j i
  neg : ∃ y : ℕ → ℝ, (∀ i, i ∉ A → y i = 0) ∧ qf s W y < 0
  lift : ∀ y : ℕ → ℝ, (∀ i, i ∉ A → y i = 0) → qf s q (back s W ps y) = qf s W y
  disj : ∀ k ∈ ps, k ∉ A

theorem qf_update (s : ℕ) (W : ℕ → ℕ → ℝ) (y : ℕ → ℝ) (k : ℕ) (hk : k < s) (hy : y k = 0)
    (c : ℝ) :
    qf s W (Function.update y k c) = qf s W y + c * (∑ j ∈ range s, W k j * y j)
      + c * (∑ i ∈ range s, y i * W i k) + c * c * W k k := by
  have e : Function.update y k c = fun x => y x + (if x = k then c else 0) := by
    funext x
    by_cases h : x = k
    · subst h; simp [hy]
    · simp [h]
  have hk' : k ∈ range s := mem_range.mpr hk
  rw [e]
  unfold qf
  simp only [add_mul, mul_add, sum_add_distrib, ite_mul, mul_ite, zero_mul, mul_zero,
    sum_ite_irrel, sum_const_zero, sum_ite_eq', if_pos hk']
  rw [mul_sum, mul_sum]
  have a : ∑ x ∈ range s, c * W k x * y x = ∑ x ∈ range s, c * (W k x * y x) :=
    sum_congr rfl fun _ _ => by ring
  have b : ∑ x ∈ range s, y x * W x k * c = ∑ x ∈ range s, c * (y x * W x k) :=
    sum_congr rfl fun _ _ => by ring
  rw [a, b]
  ring

theorem col_eq_row (s : ℕ) (W : ℕ → ℕ → ℝ) (A : Finset ℕ)
    (sym : ∀ i ∈ A, ∀ j ∈ A, W i j = W j i) (y : ℕ → ℝ) (hy : ∀ i, i ∉ A → y i = 0)
    (k : ℕ) (hk : k ∈ A) :
    ∑ i ∈ range s, y i * W i k = ∑ j ∈ range s, W k j * y j := by
  refine sum_congr rfl fun i _ => ?_
  by_cases h : i ∈ A
  · rw [sym i h k hk, mul_comm]
  · rw [hy i h]; ring

theorem qf_schur (s : ℕ) (W : ℕ → ℕ → ℝ) (A : Finset ℕ) (k : ℕ) (y : ℕ → ℝ)
    (hy : ∀ i, i ∉ A.erase k → y i = 0) :
    qf s (schurW W A k) y = qf s W y
      - (∑ i ∈ range s, y i * W i k) * (∑ j ∈ range s, W k j * y j) / W k k := by
  unfold qf
  rw [sum_mul_sum, sum_div, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_div, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  unfold schurW
  split_ifs with h
  · ring
  · rcases not_and_or.mp h with h | h
    · rw [hy i h]; ring
    · rw [hy j h]; ring

theorem back_congr (s : ℕ) (W W' : ℕ → ℕ → ℝ) (ps : List ℕ)
    (h : ∀ k ∈ ps, ∀ j, W' k j = W k j) : ∀ y, back s W' ps y = back s W ps y := by
  induction ps with
  | nil => intro y; rfl
  | cons k ps ih =>
      intro y
      have e : bk s W' k y = bk s W k y := by
        unfold bk
        simp only [h k (List.mem_cons_self ..)]
      unfold back at ih ⊢
      simp only [List.foldl_cons, e]
      exact ih (fun k' hk' => h k' (List.mem_cons_of_mem _ hk')) _

theorem Good.schur {s : ℕ} {q W : ℕ → ℕ → ℝ} {A : Finset ℕ} {ps : List ℕ} (g : Good s q W A ps)
    {k : ℕ} (hk : k ∈ A) (ha : 0 < W k k) :
    Good s q (schurW W A k) (A.erase k) (k :: ps) := by
  have hks : k < s := mem_range.mp (g.sub hk)
  have ha' : W k k ≠ 0 := ha.ne'
  have row : ∀ k', k' ∉ A.erase k → ∀ j, schurW W A k k' j = W k' j := by
    intro k' h j
    unfold schurW
    rw [if_neg (fun hh => h hh.1)]
  have key : ∀ y : ℕ → ℝ, (∀ i, i ∉ A.erase k → y i = 0) → ∀ c : ℝ,
      qf s W (Function.update y k c) = qf s (schurW W A k) y
        + W k k * (c + (∑ j ∈ range s, W k j * y j) / W k k) ^ 2 := by
    intro y hy c
    have hyk : y k = 0 := hy k (by simp)
    have hyA : ∀ i, i ∉ A → y i = 0 := fun i hi => hy i (fun h => hi (mem_of_mem_erase h))
    rw [qf_update s W y k hks hyk, qf_schur s W A k y hy,
      col_eq_row s W A g.sym y hyA k hk]
    field_simp
    ring
  refine ⟨(erase_subset _ _).trans g.sub, ?_, ?_, ?_, ?_⟩
  · intro i hi j hj
    unfold schurW
    rw [if_pos ⟨hi, hj⟩, if_pos ⟨hj, hi⟩, g.sym i (mem_of_mem_erase hi) j (mem_of_mem_erase hj),
      g.sym i (mem_of_mem_erase hi) k hk, g.sym k hk j (mem_of_mem_erase hj)]
    ring
  · obtain ⟨y0, h0, hneg⟩ := g.neg
    refine ⟨Function.update y0 k 0, ?_, ?_⟩
    · intro i hi
      by_cases h : i = k
      · subst h; simp
      · rw [Function.update_of_ne h]
        exact h0 i (fun hA => hi (mem_erase.mpr ⟨h, hA⟩))
    · have hy : ∀ i, i ∉ A.erase k → Function.update y0 k 0 i = 0 := by
        intro i hi
        by_cases h : i = k
        · subst h; simp
        · rw [Function.update_of_ne h]
          exact h0 i (fun hA => hi (mem_erase.mpr ⟨h, hA⟩))
      have h := key _ hy (y0 k)
      rw [Function.update_idem, Function.update_eq_self] at h
      have : 0 ≤ W k k * (y0 k + (∑ j ∈ range s, W k j * Function.update y0 k 0 j) / W k k) ^ 2 :=
        mul_nonneg ha.le (sq_nonneg _)
      linarith
  · intro y hy
    have e1 : bk s (schurW W A k) k y = bk s W k y := by
      unfold bk
      simp only [row k (by simp)]
    have e2 : back s (schurW W A k) (k :: ps) y = back s W ps (bk s W k y) := by
      have : back s (schurW W A k) (k :: ps) y
          = back s (schurW W A k) ps (bk s (schurW W A k) k y) := rfl
      rw [this, e1]
      exact back_congr s W _ ps
        (fun k' hk' => row k' (fun h => g.disj k' hk' (mem_of_mem_erase h))) _
    have hz : ∀ i, i ∉ A → bk s W k y i = 0 := by
      intro i hi
      have hik : i ≠ k := fun h => hi (h ▸ hk)
      unfold bk
      rw [Function.update_of_ne hik]
      exact hy i (fun h => hi (mem_of_mem_erase h))
    rw [e2, g.lift _ hz]
    unfold bk
    rw [key y hy]
    have : (0 - ∑ j ∈ range s, W k j * y j) / W k k
        + (∑ j ∈ range s, W k j * y j) / W k k = 0 := by ring
    rw [this]
    ring
  · intro k' hk'
    rcases List.mem_cons.mp hk' with h | h
    · subst h; simp
    · exact fun hh => g.disj k' h (mem_of_mem_erase hh)

theorem qf_single (s : ℕ) (W : ℕ → ℕ → ℝ) (k : ℕ) (hk : k < s) (c : ℝ) :
    qf s W (Function.update (fun _ => 0) k c) = c * c * W k k := by
  rw [qf_update s W _ k hk rfl]
  simp [qf]

theorem qf_pair (s : ℕ) (W : ℕ → ℕ → ℝ) (j k : ℕ) (hj : j < s) (hk : k < s) (hjk : j ≠ k)
    (t : ℝ) :
    qf s W (Function.update (Function.update (fun _ => 0) j 1) k t)
      = W j j + t * W k j + t * W j k + t * t * W k k := by
  rw [qf_update s W _ k hk (by rw [Function.update_of_ne hjk.symm]), qf_single s W j hj]
  have a : ∑ x ∈ range s, W k x * Function.update (fun _ => (0 : ℝ)) j 1 x = W k j := by
    rw [sum_eq_single j]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (mem_range.mpr hj) h
  have b : ∑ x ∈ range s, Function.update (fun _ => (0 : ℝ)) j 1 x * W x k = W j k := by
    rw [sum_eq_single j]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (mem_range.mpr hj) h
  rw [a, b]
  ring

/-- If every active entry vanishes, the elimination invariant is contradictory. -/
theorem Good.not_all_zero {s : ℕ} {q W : ℕ → ℕ → ℝ} {A : Finset ℕ} {ps : List ℕ}
    (g : Good s q W A ps) (h : ∀ i ∈ A, ∀ j ∈ A, W i j = 0) : False := by
  obtain ⟨y, hy, hneg⟩ := g.neg
  have : qf s W y = 0 := by
    refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
    by_cases hi : i ∈ A
    · by_cases hj : j ∈ A
      · rw [h i hi j hj]; ring
      · rw [hy j hj]; ring
    · rw [hy i hi]; ring
  linarith

end VecBalPoly.Dev.D2
end

section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace VecBalPoly.Dev.D2

open VecBalPoly.Dev.RAM Finset MatMulTimeLP

/-! ### Layout

Index cells: 0 = zero, 1 = one, 2 = `s`, 3 = input length, 4 = base of `W`, 5 = base of `z`,
6, 7 = loop counters, 8 = pivot, 9 = address, 10 = multiplication counter, 11 = found flag,
12, 13 = selected indices, 14 = number of pivots, 15 = done flag, 16 = scratch, 17 = base of
the active-flag table (64), 18 = base of the pivot table, 19 = sign flag, 20, 21 = scratch.
Real cells 0..4 are registers once the matrix has been copied. -/

abbrev wbs (s : ℕ) : ℕ := 1 + s * s + s + 8
abbrev zbs (s : ℕ) : ℕ := wbs s + s * s

structure Lay (s : ℕ) (m : Mem) : Prop where
  z : m.N 0 = 0
  o : m.N 1 = 1
  s2 : m.N 2 = s
  len : m.N 3 = 1 + s * s
  wb : m.N 4 = wbs s
  zb : m.N 5 = zbs s
  act : m.N 17 = 64
  piv : m.N 18 = 64 + s

theorem Lay.congr {s : ℕ} {m m' : Mem} (h : Lay s m)
    (e : ∀ a, a < 6 ∨ a = 17 ∨ a = 18 → m'.N a = m.N a) : Lay s m' :=
  ⟨by rw [e 0 (by omega)]; exact h.z, by rw [e 1 (by omega)]; exact h.o,
   by rw [e 2 (by omega)]; exact h.s2, by rw [e 3 (by omega)]; exact h.len,
   by rw [e 4 (by omega)]; exact h.wb, by rw [e 5 (by omega)]; exact h.zb,
   by rw [e 17 (by omega)]; exact h.act, by rw [e 18 (by omega)]; exact h.piv⟩

/-- Only the index cells in `F` and the real registers `< 8` may have changed. -/
def Fr (F : List ℕ) (m0 m : Mem) : Prop :=
  (∀ a, 8 ≤ a → m.R a = m0.R a) ∧ (∀ a, a ∉ F → m.N a = m0.N a)

theorem Fr.trans {F : List ℕ} {m0 m1 m2 : Mem} (h1 : Fr F m0 m1) (h2 : Fr F m1 m2) :
    Fr F m0 m2 :=
  ⟨fun a ha => (h2.1 a ha).trans (h1.1 a ha), fun a ha => (h2.2 a ha).trans (h1.2 a ha)⟩

theorem cell_lt {s i j : ℕ} (hi : i < s) (hj : j < s) : i * s + j < s * s := by
  have : (i + 1) * s ≤ s * s := Nat.mul_le_mul_right _ hi
  nlinarith

theorem cell_inj {s i j i' j' : ℕ} (hj : j < s) (hj' : j' < s) (h : i * s + j = i' * s + j') :
    i = i' ∧ j = j' := by
  have hs : 0 < s := by omega
  have a : (i * s + j) / s = i := by
    rw [add_comm, Nat.add_mul_div_right _ _ hs, Nat.div_eq_of_lt hj, zero_add]
  have b : (i' * s + j') / s = i' := by
    rw [add_comm, Nat.add_mul_div_right _ _ hs, Nat.div_eq_of_lt hj', zero_add]
  have : i = i' := by rw [← a, ← b, h]
  subst this
  exact ⟨rfl, by omega⟩

/-- The matrix held in memory. -/
noncomputable def Wm (s : ℕ) (m : Mem) : ℕ → ℕ → ℝ :=
  fun i j => if i < s ∧ j < s then m.R (wbs s + i * s + j) else 0

/-- The vector held in memory. -/
noncomputable def zm (s : ℕ) (m : Mem) : ℕ → ℝ :=
  fun j => if j < s then m.R (zbs s + j) else 0

/-- The active set held in memory. -/
def actm (s : ℕ) (m : Mem) : Finset ℕ := (range s).filter (fun i => m.N (64 + i) = 1)

theorem mem_actm {s : ℕ} {m : Mem} {i : ℕ} : i ∈ actm s m ↔ i < s ∧ m.N (64 + i) = 1 := by
  simp [actm]

theorem Wm_eq {s : ℕ} {m : Mem} {i j : ℕ} (hi : i < s) (hj : j < s) :
    Wm s m i j = m.R (wbs s + i * s + j) := if_pos ⟨hi, hj⟩

theorem Wm_frame {s : ℕ} {F : List ℕ} {m0 m : Mem} (h : Fr F m0 m) : Wm s m = Wm s m0 := by
  funext i j
  unfold Wm
  split_ifs
  · exact h.1 _ (by simp only [wbs]; omega)
  · rfl

theorem zm_frame {s : ℕ} {F : List ℕ} {m0 m : Mem} (h : Fr F m0 m) : zm s m = zm s m0 := by
  funext j
  unfold zm
  split_ifs
  · exact h.1 _ (by simp only [zbs, wbs]; omega)
  · rfl

/-! ### Address computation -/

/-- `N[9] := N[base] + N[x] * N[2] + N[y]`. -/
def addr (base x y : ℕ) : Stmt :=
  .seq (mulN 9 x 2 10) (block [.nadd 9 9 base, .nadd 9 9 y])

theorem Hoare_addr {s : ℕ} (m : Mem) (hL : Lay s m) (base x y : ℕ)
    (hx : x ≠ 9 ∧ x ≠ 10) (hb : base ≠ 9 ∧ base ≠ 10) (hy : y ≠ 9 ∧ y ≠ 10) :
    Hoare (addr base x y) m (fun m' => m'.R = m.R ∧
      m'.N 9 = m.N base + m.N x * s + m.N y ∧ ∀ a, a ≠ 9 → a ≠ 10 → m'.N a = m.N a)
      (s * 4 + 6) 0 := by
  have h1 := Hoare.mulN (d := 9) (a := x) (b := 2) (c := 10) m hL.z hL.o
    ⟨by omega, by omega, hx.1.symm, by omega, by omega⟩
    ⟨by omega, by omega, hx.2.symm, by omega⟩
  rw [hL.s2] at h1
  refine (Hoare.seq' h1 (T2 := 2) (r2 := 0) (Q := fun m' => m'.R = m.R ∧
      m'.N 9 = m.N base + m.N x * s + m.N y ∧ ∀ a, a ≠ 9 → a ≠ 10 → m'.N a = m.N a)
      (fun m1 h => ?_)).mono (fun _ h => h) (by omega) (by omega)
  subst h
  apply Hoare.block
  refine ⟨rfl, ?_, ?_⟩
  · simp [effs, Op.eff, Mem.setN, Function.update_apply, hb.1, hb.2, hy.1, hy.2]
    ring
  · intro a h9 h10
    simp [effs, Op.eff, Mem.setN, Function.update_apply, h9, h10]

/-! ### Recovering `s` -/

def detect : Stmt :=
  .seq (.op (.rconst 2 2))
    (.ite (.rlt 2 0)
      (.seq (block [.rconst 2 3, .rconst 3 1, .nconst 2 3])
        (.loop (.rlt 2 0) (block [.radd 2 2 3, .nadd 2 2 1])))
      (.seq (.op (.rconst 2 1))
        (.ite (.rlt 2 0) (.op (.nconst 2 2)) (.op (.nconst 2 1)))))

theorem Hoare_detect (s : ℕ) (hs : 1 ≤ s) (m : Mem) (h0 : m.N 0 = 0) (h1 : m.N 1 = 1)
    (hR : m.R 0 = s) :
    Hoare detect m (fun m' => m'.N 0 = 0 ∧ m'.N 1 = 1 ∧ m'.N 2 = s ∧
      ∀ i j, j ≤ i → i < s → m'.R (1 + i * s + j) = m.R (1 + i * s + j))
      (4 * s + 30) (2 * s + 10) := by
  have ini : Hoare (.op (.rconst 2 2)) m
      (fun m1 => m1 = ⟨Function.update m.R 2 2, m.N⟩) 1 0 := by
    apply Hoare.op; simp [Op.eff]
  refine (Hoare.seq' ini (T2 := 4 * s + 20) (r2 := 2 * s + 5) (Q := fun m' => m'.N 0 = 0 ∧
      m'.N 1 = 1 ∧ m'.N 2 = s ∧
      ∀ i j, j ≤ i → i < s → m'.R (1 + i * s + j) = m.R (1 + i * s + j))
    (fun m1 e => ?_)).mono (fun _ h => h) (by omega) (by omega)
  subst e
  refine (Hoare.ite (T := 4 * s + 18) (r := 2 * s + 4) ?_ ?_).mono (fun _ h => h) (by omega)
    (by simp [Cond.cost])
  · intro hc
    have hs3 : 3 ≤ s := by
      simp [Cond.holds, Function.update_apply, hR] at hc
      exact_mod_cast hc
    have b : Hoare (block [.rconst 2 3, .rconst 3 1, .nconst 2 3])
        ⟨Function.update m.R 2 2, m.N⟩ (fun m2 => m2.R 0 = s ∧ m2.R 2 = (m2.N 2 : ℝ) ∧
          m2.R 3 = 1 ∧ m2.N 2 ≤ s ∧ m2.N 0 = 0 ∧ m2.N 1 = 1 ∧
          (∀ a, a ≠ 2 → a ≠ 3 → m2.R a = m.R a)) 3 0 := by
      apply Hoare.block
      simp only [effs, List.foldl, Op.eff]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [Function.update_apply, hR]
      · simp [Function.update_apply]
      · simp [Function.update_apply]
      · simp [Function.update_apply, hs3]
      · simp [Function.update_apply, h0]
      · simp [Function.update_apply, h1]
      · intro a a2 a3; simp [Function.update_apply, a2, a3]
    refine (Hoare.seq' b (T2 := s * 4 + 2) (r2 := s * 2 + 1) (fun m2 h2 => ?_)).mono
      (Q := fun m' => m'.N 0 = 0 ∧ m'.N 1 = 1 ∧ m'.N 2 = s ∧
        ∀ i j, j ≤ i → i < s → m'.R (1 + i * s + j) = m.R (1 + i * s + j))
      (fun _ h => h) (by omega) (by omega)
    have L := Hoare.loop (c := .rlt 2 0) (body := block [.radd 2 2 3, .nadd 2 2 1])
      (I := fun m2 => m2.R 0 = s ∧ m2.R 2 = (m2.N 2 : ℝ) ∧
          m2.R 3 = 1 ∧ m2.N 2 ≤ s ∧ m2.N 0 = 0 ∧ m2.N 1 = 1 ∧
          (∀ a, a ≠ 2 → a ≠ 3 → m2.R a = m.R a))
      (μ := fun m => s - m.N 2) (T := 2) (r := 1)
      (fun m h => by rw [h.2.2.2.2.1, h.2.2.2.2.2.1]; exact Nat.one_pos)
      (fun m3 h hc => by
        obtain ⟨a, b, c, d, e, f, g⟩ := h
        simp only [Cond.holds, a, b, Nat.cast_lt] at hc
        apply Hoare.block
        simp only [effs, List.foldl, Op.eff]
        refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
        · simp [Function.update_apply, a]
        · simp [Function.update_apply, b, c, f]
        · simp [Function.update_apply, c]
        · simp [Function.update_apply, f]; omega
        · simp [Function.update_apply, e]
        · simp [Function.update_apply, f]
        · intro x x2 x3; simp [Function.update_apply, x2, g x x2 x3]
        · simp [Function.update_apply, f]; omega)
      m2 h2
    refine L.mono ?_ ?_ ?_
    · rintro m' ⟨⟨a, b, c, d, e, f, g⟩, hc⟩
      simp only [Cond.holds, a, b, Nat.cast_lt, not_lt] at hc
      refine ⟨e, f, le_antisymm d hc, fun i j hji hi => g _ ?_ ?_⟩
      · rcases Nat.eq_zero_or_pos i with h | h
        · subst h
          have : j = 0 := by omega
          subst this; omega
        · have : s ≤ i * s := Nat.le_mul_of_pos_left _ h
          omega
      · rcases Nat.eq_zero_or_pos i with h | h
        · subst h
          have : j = 0 := by omega
          subst this; omega
        · have : s ≤ i * s := Nat.le_mul_of_pos_left _ h
          omega
    · have : s - m2.N 2 ≤ s := Nat.sub_le _ _
      omega
    · have : s - m2.N 2 ≤ s := Nat.sub_le _ _
      simp [Cond.cost]; try omega
  · intro hc
    have hs2 : s ≤ 2 := by
      simp [Cond.holds, Function.update_apply, hR] at hc
      exact_mod_cast hc
    have b : Hoare (.op (.rconst 2 1)) ⟨Function.update m.R 2 2, m.N⟩
        (fun m2 => m2 = ⟨Function.update m.R 2 1, m.N⟩) 1 0 := by
      apply Hoare.op; simp [Op.eff]
    have key : ∀ i j, j ≤ i → i < s → 1 + i * s + j ≠ 2 := by
      intro i j hji hi
      have : s = 1 ∨ s = 2 := by omega
      rcases this with h | h <;> subst h <;> omega
    refine (Hoare.seq' b (T2 := 3) (r2 := 1) (fun m2 h2 => ?_)).mono
      (Q := fun m' => (m'.N 0 = 0 ∧ m'.N 1 = 1 ∧ m'.N 2 = s ∧
        ∀ i j, j ≤ i → i < s → m'.R (1 + i * s + j) = m.R (1 + i * s + j)) ∧ m'.N 0 < m'.N 1)
      (fun _ h => h) (by omega) (by omega)
    subst h2
    refine (Hoare.ite (T := 1) (r := 0) ?_ ?_).mono (fun _ h => h) (by omega) (by simp [Cond.cost])
    · intro hc2
      simp [Cond.holds, Function.update_apply, hR] at hc2
      have : 1 < s := by exact_mod_cast hc2
      have es : s = 2 := by omega
      apply Hoare.op
      have c0 : Op.cost (.nconst 2 2) = 0 := rfl
      simp only [Op.eff]
      refine ⟨⟨by simp [h0], by simp [h1], by simp [es], fun i j a b => ?_⟩, by simp [h0, h1]⟩
      simp [Function.update_apply, key i j a b]
    · intro hc2
      simp [Cond.holds, Function.update_apply, hR] at hc2
      have : s ≤ 1 := by exact_mod_cast hc2
      have es : s = 1 := by omega
      apply Hoare.op
      simp only [Op.eff]
      refine ⟨⟨⟨by simp [h0], by simp [h1], by simp [es], fun i j a b => ?_⟩, by simp [h0, h1]⟩,
        by simp [h0, h1]⟩
      simp [Function.update_apply, key i j a b]

/-! ### Setting up the layout -/

def setup : Stmt :=
  .seq (mulN 21 2 2 10)
    (block [.nadd 3 21 1, .nconst 20 8, .nadd 4 3 2, .nadd 4 4 20, .nadd 5 4 21,
      .nconst 17 64, .nadd 18 17 2])

theorem Hoare_setup (s : ℕ) (m : Mem) (h0 : m.N 0 = 0) (h1 : m.N 1 = 1) (h2 : m.N 2 = s) :
    Hoare setup m (fun m' => Lay s m' ∧ m'.R = m.R) (s * 4 + 20) 0 := by
  have h := Hoare.mulN (d := 21) (a := 2) (b := 2) (c := 10) m h0 h1 (by omega) (by omega)
  rw [h2] at h
  refine (Hoare.seq' h (T2 := 7) (r2 := 0) (Q := fun m' => Lay s m' ∧ m'.R = m.R)
    (fun m1 e => ?_)).mono (fun _ h => h) (by omega) (by omega)
  subst e
  apply Hoare.block
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩ <;>
    simp [effs, Op.eff, Mem.setN, Function.update_apply, h0, h1, h2, wbs, zbs] <;> omega

/-! ### Copying the matrix -/

def copyBody : Stmt :=
  .seq (.ite (.nlt 6 7) (block [.nadd 16 7 0, .nadd 20 6 0])
      (block [.nadd 16 6 0, .nadd 20 7 0]))
    (.seq (mulN 9 16 2 10)
      (.seq (block [.nadd 9 9 1, .nadd 9 9 20, .rload 2 9])
        (.seq (addr 4 6 7) (.op (.rstore 9 2)))))

def copy : Stmt := forN 6 2 (forN 7 2 copyBody)

/-- Facts preserved while copying. -/
structure CInv (s : ℕ) (q : ℕ → ℕ → ℝ) (m : Mem) : Prop where
  lay : Lay s m
  src : ∀ i j, j ≤ i → i < s → m.R (1 + i * s + j) = q i j

theorem Hoare_copyBody (s : ℕ) (q : ℕ → ℕ → ℝ) (qsym : ∀ i j, q i j = q j i) (m : Mem)
    (hI : CInv s q m) (i j : ℕ) (hi : i < s) (hj : j < s) (e6 : m.N 6 = i) (e7 : m.N 7 = j) :
    Hoare copyBody m (fun m' => CInv s q m' ∧ m'.N 6 = i ∧ m'.N 7 = j ∧
      (∀ a, 8 ≤ a → m'.R a = if a = wbs s + i * s + j then q i j else m.R a))
      (s * 8 + 30) 0 := by
  obtain ⟨hL, hsrc⟩ := hI
  have a : Hoare (.ite (.nlt 6 7) (block [.nadd 16 7 0, .nadd 20 6 0])
      (block [.nadd 16 6 0, .nadd 20 7 0])) m (fun m1 => m1.R = m.R ∧ m1.N 16 = max i j ∧
        m1.N 20 = min i j ∧ ∀ x, x ≠ 16 → x ≠ 20 → m1.N x = m.N x) 4 0 := by
    refine (Hoare.ite (T := 2) (r := 0) ?_ ?_).mono (fun _ h => h) (by omega) (by simp [Cond.cost])
    · intro hc
      simp only [Cond.holds, e6, e7] at hc
      refine (Hoare.block ?_).mono (fun _ h => h) le_rfl (by simp [costs, Op.cost])
      simp only [effs, List.foldl, Op.eff]
      refine ⟨trivial, ?_, ?_, fun x a b => ?_⟩
      · simp [Function.update_apply, hL.z, e7]; omega
      · simp [Function.update_apply, hL.z, e6]; omega
      · simp [Function.update_apply, a, b]
    · intro hc
      simp only [Cond.holds, e6, e7] at hc
      refine (Hoare.block ?_).mono (fun _ h => h) le_rfl (by simp [costs, Op.cost])
      simp only [effs, List.foldl, Op.eff]
      refine ⟨⟨trivial, ?_, ?_, fun x a b => ?_⟩, ?_⟩
      · simp [Function.update_apply, hL.z, e6]; omega
      · simp [Function.update_apply, hL.z, e7]; omega
      · simp [Function.update_apply, a, b]
      · simp [Function.update_apply, hL.z, hL.o]
  refine (Hoare.seq' a (T2 := s * 8 + 20) (r2 := 0) (Q := fun m' => CInv s q m' ∧ m'.N 6 = i ∧
      m'.N 7 = j ∧
      (∀ a, 8 ≤ a → m'.R a = if a = wbs s + i * s + j then q i j else m.R a))
    (fun m1 h1 => ?_)).mono (fun _ h => h) (by omega) (by omega)
  obtain ⟨R1, h16, h20, N1⟩ := h1
  have hL1 : Lay s m1 := hL.congr (fun x hx => N1 x (by omega) (by omega))
  have b := Hoare.mulN (d := 9) (a := 16) (b := 2) (c := 10) m1 hL1.z hL1.o (by omega) (by omega)
  rw [hL1.s2, h16] at b
  refine (Hoare.seq' b (T2 := s * 4 + 12) (r2 := 0) (fun m2 h2 => ?_)).mono (fun _ h => h)
    (by omega) (by omega)
  have c : Hoare (block [.nadd 9 9 1, .nadd 9 9 20, .rload 2 9]) m2 (fun m3 =>
      m3.R = Function.update m.R 2 (q i j) ∧
      ∀ x, x ≠ 9 → x ≠ 10 → m3.N x = m1.N x) 3 0 := by
    apply Hoare.block
    subst h2
    have hmm : min i j ≤ max i j := min_le_max
    have hM : max i j < s := max_lt hi hj
    have hq : q (max i j) (min i j) = q i j := by
      rcases le_total i j with h | h
      · rw [max_eq_right h, min_eq_left h, qsym]
      · rw [max_eq_left h, min_eq_right h]
    have ad : max i j * s + 1 + min i j = 1 + max i j * s + min i j := by omega
    simp only [effs, List.foldl, Op.eff, Mem.setN]
    refine ⟨?_, fun x x9 x10 => ?_⟩
    · simp [Function.update_apply, hL1.o, h20, R1, ad, hsrc _ _ hmm hM, hq]
    · simp [Function.update_apply, x9, x10]
  refine (Hoare.seq' c (T2 := s * 4 + 8) (r2 := 0) (fun m3 h3 => ?_)).mono (fun _ h => h)
    (by omega) (by omega)
  obtain ⟨R3, N3⟩ := h3
  have hL3 : Lay s m3 := hL1.congr (fun x hx => N3 x (by omega) (by omega))
  have d := Hoare_addr m3 hL3 4 6 7 (by omega) (by omega) (by omega)
  refine (Hoare.seq' d (T2 := 1) (r2 := 0) (fun m4 h4 => ?_)).mono (fun _ h => h)
    (by omega) (by omega)
  obtain ⟨R4, h9, N4⟩ := h4
  have n6 : m3.N 6 = i := by rw [N3 6 (by omega) (by omega), N1 6 (by omega) (by omega), e6]
  have n7 : m3.N 7 = j := by rw [N3 7 (by omega) (by omega), N1 7 (by omega) (by omega), e7]
  rw [hL3.wb, n6, n7] at h9
  have hL4 : Lay s m4 := hL3.congr (fun x hx => N4 x (by omega) (by omega))
  apply Hoare.op
  simp only [Op.eff]
  have v : m4.R 2 = q i j := by rw [R4, R3]; simp
  have R' : ∀ a, 8 ≤ a → Function.update m4.R (m4.N 9) (m4.R 2) a
      = if a = wbs s + i * s + j then q i j else m.R a := by
    intro a ha
    rw [h9, v, Function.update_apply, R4, R3, Function.update_of_ne (show a ≠ 2 by omega)]
  refine ⟨⟨hL4.congr (fun _ _ => rfl), ?_⟩, ?_, ?_, R'⟩
  · intro i' j' hji hi'
    show Function.update m4.R (m4.N 9) (m4.R 2) (1 + i' * s + j') = q i' j'
    have hlt : i' * s + j' < s * s := cell_lt hi' (lt_of_le_of_lt hji hi')
    have ne2 : 1 + i' * s + j' ≠ 2 := by
      rcases Nat.eq_zero_or_pos i' with h | h
      · subst h
        have : j' = 0 := by omega
        subst this; omega
      · have : s ≤ i' * s := Nat.le_mul_of_pos_left _ h
        rcases Nat.lt_or_ge s 2 with h2 | h2
        · have : s = 1 := by omega
          subst this; omega
        · omega
    have ne9 : 1 + i' * s + j' ≠ wbs s + i * s + j := by
      simp only [wbs]; omega
    rw [h9, Function.update_of_ne ne9, R4, R3, Function.update_of_ne ne2]
    exact hsrc i' j' hji hi'
  · show m4.N 6 = i
    rw [N4 6 (by omega) (by omega), n6]
  · show m4.N 7 = j
    rw [N4 7 (by omega) (by omega), n7]

theorem Hoare_copy (s : ℕ) (q : ℕ → ℕ → ℝ) (qsym : ∀ i j, q i j = q j i) (m : Mem)
    (hI : CInv s q m) :
    Hoare copy m (fun m' => Lay s m' ∧ ∀ i j, i < s → j < s → m'.R (wbs s + i * s + j) = q i j)
      (s * (s * (s * 8 + 33) + 6) + 3) 0 := by
  have L := Hoare.forN (i := 6) (n := 2) (K := s) (body := forN 7 2 copyBody)
    (I := fun k m => CInv s q m ∧
      ∀ a b, a < k → b < s → m.R (wbs s + a * s + b) = q a b)
    (T := s * (s * 8 + 33) + 3) (r := 0)
    (by omega) (by omega) (by omega) m hI.lay.z hI.lay.o hI.lay.s2
    ⟨⟨hI.lay.congr (fun x hx => by
        simp [Mem.setN, Function.update_apply, show x ≠ 6 by omega]), hI.src⟩,
      fun a b h => absurd h (Nat.not_lt_zero _)⟩
    (fun i hi m1 h1 e6 e2 e0 e1 => by
      have M := Hoare.forN (i := 7) (n := 2) (K := s) (body := copyBody)
        (I := fun k m => CInv s q m ∧ m.N 6 = i ∧
          (∀ a b, a < i → b < s → m.R (wbs s + a * s + b) = q a b) ∧
          (∀ b, b < k → m.R (wbs s + i * s + b) = q i b))
        (T := s * 8 + 30) (r := 0)
        (by omega) (by omega) (by omega) m1 e0 e1 e2
        ⟨⟨h1.1.lay.congr (fun x hx => by
            simp [Mem.setN, Function.update_apply, show x ≠ 7 by omega]), h1.1.src⟩,
          by simp [Mem.setN, Function.update_apply, e6], h1.2,
          fun b h => absurd h (Nat.not_lt_zero _)⟩
        (fun j hj m2 h2 f7 f2 f0 f1 => by
          obtain ⟨c, g6, g1, g2⟩ := h2
          refine (Hoare_copyBody s q qsym m2 c i j hi hj g6 f7).mono ?_ le_rfl le_rfl
          rintro m3 ⟨c3, h6, h7, hR⟩
          refine ⟨⟨⟨c3.lay.congr (fun x hx => by
              simp [Mem.setN, Function.update_apply, show x ≠ 7 by omega]), c3.src⟩,
            by simp [Mem.setN, Function.update_apply, h6], ?_, ?_⟩, h7, c3.lay.s2, c3.lay.z,
            c3.lay.o⟩
          · intro a b ha hb
            show m3.R (wbs s + a * s + b) = q a b
            rw [hR _ (by simp only [wbs]; omega), if_neg, g1 a b ha hb]
            intro h
            have := (cell_inj hb hj (show a * s + b = i * s + j by omega)).1
            omega
          · intro b hb
            show m3.R (wbs s + i * s + b) = q i b
            rw [hR _ (by simp only [wbs]; omega)]
            split_ifs with h
            · have : b = j := by omega
              rw [this]
            · have : b ≠ j := fun e => h (by rw [e])
              exact g2 b (by omega))
      refine M.mono ?_ le_rfl (by simp)
      rintro m3 ⟨⟨c3, h6, g1, g2⟩, h7, h2', h0', h1'⟩
      refine ⟨⟨⟨c3.lay.congr (fun x hx => by
          simp [Mem.setN, Function.update_apply, show x ≠ 6 by omega]), c3.src⟩, ?_⟩, h6, h2',
        h0', h1'⟩
      intro a b ha hb
      show m3.R (wbs s + a * s + b) = q a b
      rcases Nat.lt_succ_iff_lt_or_eq.mp ha with h | h
      · exact g1 a b h hb
      · subst h; exact g2 b hb)
  refine L.mono ?_ le_rfl (by simp)
  rintro m' ⟨⟨c, h⟩, _⟩
  exact ⟨c.lay, fun i j hi hj => h i j hi hj⟩

/-! ### Initialising the tables -/

def initT : Stmt :=
  .seq (forN 6 2 (block [.nadd 9 17 6, .nstore 9 1, .rconst 2 0, .nadd 9 5 6, .rstore 9 2]))
    (block [.nconst 14 0, .nconst 15 0])

theorem Hoare_initT (s : ℕ) (m : Mem) (hL : Lay s m) :
    Hoare initT m (fun m' => Lay s m' ∧ (∀ i, i < s → m'.N (64 + i) = 1) ∧
      (∀ j, j < s → m'.R (zbs s + j) = 0) ∧ m'.N 14 = 0 ∧ m'.N 15 = 0 ∧
      (∀ a, 8 ≤ a → a < zbs s → m'.R a = m.R a))
      (s * 8 + 5) 0 := by
  have L := Hoare.forN (i := 6) (n := 2) (K := s)
    (body := block [.nadd 9 17 6, .nstore 9 1, .rconst 2 0, .nadd 9 5 6, .rstore 9 2])
    (I := fun k m' => Lay s m' ∧ (∀ i, i < k → m'.N (64 + i) = 1) ∧
      (∀ j, j < k → m'.R (zbs s + j) = 0) ∧ (∀ a, 8 ≤ a → a < zbs s → m'.R a = m.R a))
    (T := 5) (r := 0) (by omega) (by omega) (by omega) m hL.z hL.o hL.s2
    ⟨hL.congr (fun x hx => by simp [Mem.setN, Function.update_apply, show x ≠ 6 by omega]),
      fun i h => absurd h (Nat.not_lt_zero _), fun i h => absurd h (Nat.not_lt_zero _),
      fun _ _ _ => rfl⟩
    (fun k hk m1 h1 e6 e2 e0 e1 => by
      obtain ⟨l1, a1, z1, f1⟩ := h1
      apply Hoare.block
      have hz8 : 8 ≤ zbs s + k := by simp only [zbs, wbs]; omega
      have R' : (effs [.nadd 9 17 6, .nstore 9 1, .rconst 2 0, .nadd 9 5 6, .rstore 9 2] m1).R
          = Function.update (Function.update m1.R 2 0) (zbs s + k) 0 := by
        have e5' : 5 ≠ 64 + k := by omega
        have e6' : 6 ≠ 64 + k := by omega
        simp [effs, Op.eff, Function.update_apply, l1.act, e5', e6', l1.zb, e6]
      have N' : ∀ x, x ≠ 9 →
          (effs [.nadd 9 17 6, .nstore 9 1, .rconst 2 0, .nadd 9 5 6, .rstore 9 2] m1).N x
          = if x = 64 + k then 1 else m1.N x := by
        intro x x9
        simp [effs, Op.eff, Function.update_apply, l1.act, e6, e1, x9]
      have lay' : Lay s
          (effs [.nadd 9 17 6, .nstore 9 1, .rconst 2 0, .nadd 9 5 6, .rstore 9 2] m1) :=
        l1.congr (fun x hx => by rw [N' x (by omega), if_neg (by omega)])
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, lay'.z, lay'.o⟩
      · exact lay'.congr (fun x hx => by
          simp [Mem.setN, Function.update_apply, show x ≠ 6 by omega])
      · intro i hi
        simp only [Mem.setN]
        rw [Function.update_of_ne (by omega), N' _ (by omega)]
        split_ifs with h
        · rfl
        · exact a1 i (by omega)
      · intro j hj
        simp only [Mem.setN]
        rw [R', Function.update_apply]
        split_ifs with h
        · rfl
        · rw [Function.update_of_ne (by simp only [zbs, wbs]; omega)]
          exact z1 j (by omega)
      · intro a ha ha'
        simp only [Mem.setN]
        rw [R', Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact f1 a ha ha'
      · rw [N' 6 (by omega), if_neg (by omega), e6]
      · rw [N' 2 (by omega), if_neg (by omega), e2])
  refine (Hoare.seq' L (T2 := 2) (r2 := 0) (fun m1 h1 => ?_)).mono (fun _ h => h) (by omega)
    (by omega)
  obtain ⟨⟨l1, a1, z1, f1⟩, _⟩ := h1
  apply Hoare.block
  simp only [effs, List.foldl, Op.eff]
  refine ⟨l1.congr (fun x hx => by
      simp [Function.update_apply, show x ≠ 14 by omega, show x ≠ 15 by omega]), ?_, z1,
    by simp, by simp, f1⟩
  intro i hi
  simp [Function.update_apply, show 64 + i ≠ 14 by omega, show 64 + i ≠ 15 by omega, a1 i hi]

/-! ### Searching for a diagonal entry -/

def findDiag (c : Cond) : Stmt :=
  .seq (.op (.nconst 11 0))
    (forN 6 2 (.seq (block [.nadd 9 17 6, .nload 16 9])
      (.ite (.nlt 0 16)
        (.seq (addr 4 6 6)
          (.seq (block [.rload 1 9, .rconst 2 0])
            (.ite c (block [.nconst 11 1, .nadd 12 6 0]) .skip)))
        .skip)))

/-- The index cells written by the searches. -/
abbrev sF : List ℕ := [6, 7, 9, 10, 11, 12, 13, 16, 19]

theorem Fr_lay {s : ℕ} {m0 m : Mem} (h : Fr sF m0 m) (hL : Lay s m0) : Lay s m :=
  hL.congr (fun x hx => h.2 x (by simp [sF]; omega))

theorem Fr_actm {s : ℕ} {m0 m : Mem} (h : Fr sF m0 m) : actm s m = actm s m0 := by
  unfold actm
  refine filter_congr (fun i _ => ?_)
  rw [h.2 (64 + i) (by simp [sF]; omega)]

/-- The activity flags are `0` or `1`. -/
def Flags (s : ℕ) (m : Mem) : Prop := ∀ i, i < s → m.N (64 + i) = 0 ∨ m.N (64 + i) = 1

theorem Fr_flags {s : ℕ} {m0 m : Mem} (h : Fr sF m0 m) (hf : Flags s m0) : Flags s m := by
  intro i hi
  rw [h.2 (64 + i) (by simp [sF]; omega)]
  exact hf i hi

/-- Reading the flag of the index in `N[c]` into `N[16]`. -/
theorem Hoare_flag {s : ℕ} (m : Mem) (hL : Lay s m) (c i : ℕ) (hc : c ≠ 9) (e : m.N c = i) :
    Hoare (block [.nadd 9 17 c, .nload 16 9]) m (fun m' => Fr sF m m' ∧ m'.R = m.R ∧
      m'.N 16 = m.N (64 + i) ∧ ∀ x, x ≠ 9 → x ≠ 16 → m'.N x = m.N x) 2 0 := by
  apply Hoare.block
  have N' : ∀ x, x ≠ 9 → x ≠ 16 → (effs [.nadd 9 17 c, .nload 16 9] m).N x = m.N x := by
    intro x a b
    simp [effs, Op.eff, Function.update_apply, a, b]
  refine ⟨⟨fun _ _ => rfl, fun x hx => N' x ?_ ?_⟩, rfl, ?_, N'⟩
  · simp [sF] at hx; omega
  · simp [sF] at hx; omega
  · simp [effs, Op.eff, Function.update_apply, hL.act, e, show 64 + i ≠ 9 by omega]

def DiagPost (s : ℕ) (P : ℝ → Prop) (m0 m : Mem) : Prop :=
  (m.N 11 = 1 ∧ m.N 12 ∈ actm s m0 ∧ P (Wm s m0 (m.N 12) (m.N 12))) ∨
  (m.N 11 = 0 ∧ ∀ i ∈ actm s m0, ¬ P (Wm s m0 i i))

theorem Hoare_findDiag (s : ℕ) (c : Cond) (P : ℝ → Prop)
    (hc : ∀ m : Mem, m.R 2 = 0 → (c.holds m ↔ P (m.R 1))) (m : Mem) (hL : Lay s m)
    (hf : Flags s m) :
    Hoare (findDiag c) m (fun m' => Fr sF m m' ∧ DiagPost s P m m')
      (s * (s * 4 + 30) + 8) (s * c.cost) := by
  have ini : Hoare (.op (.nconst 11 0)) m
      (fun m1 => Fr sF m m1 ∧ m1.N 11 = 0) 1 0 := by
    apply Hoare.op
    refine ⟨⟨fun _ _ => rfl, fun x hx => ?_⟩, by simp [Op.eff]⟩
    simp [sF] at hx
    simp [Op.eff, Function.update_apply, show x ≠ 11 by omega]
  refine (Hoare.seq' ini (T2 := s * (s * 4 + 30) + 3) (r2 := s * c.cost)
    (Q := fun m' => Fr sF m m' ∧ DiagPost s P m m')
    (fun m1 h1 => ?_)).mono (fun _ h => h) (by omega) (by omega)
  obtain ⟨F1, f1⟩ := h1
  have L1 := Fr_lay F1 hL
  have setc : ∀ m' : Mem, ∀ k : ℕ, Fr sF m m' → Fr sF m (m'.setN 6 k) := by
    intro m' k h
    refine h.trans ⟨fun _ _ => rfl, fun x hx => ?_⟩
    simp [sF] at hx
    simp [Mem.setN, Function.update_apply, show x ≠ 6 by omega]
  have L := Hoare.forN (i := 6) (n := 2) (K := s)
    (I := fun k m' => Fr sF m m' ∧
      ((m'.N 11 = 1 ∧ m'.N 12 ∈ actm s m ∧ P (Wm s m (m'.N 12) (m'.N 12))) ∨
        (m'.N 11 = 0 ∧ ∀ i, i < k → i ∈ actm s m → ¬ P (Wm s m i i))))
    (body := .seq (block [.nadd 9 17 6, .nload 16 9])
      (.ite (.nlt 0 16)
        (.seq (addr 4 6 6)
          (.seq (block [.rload 1 9, .rconst 2 0])
            (.ite c (block [.nconst 11 1, .nadd 12 6 0]) .skip)))
        .skip))
    (T := s * 4 + 20) (r := c.cost) (by omega) (by omega) (by omega) m1 L1.z L1.o L1.s2
    ⟨setc _ _ F1, Or.inr ⟨by simp [Mem.setN, Function.update_apply, f1],
      fun i h => absurd h (Nat.not_lt_zero _)⟩⟩
    (fun k hk m2 h2 e6 e2 e0 e1 => by
      obtain ⟨F2, h2⟩ := h2
      have L2 := Fr_lay F2 hL
      refine (Hoare.seq' (Hoare_flag m2 L2 6 k (by omega) e6) (T2 := s * 4 + 16) (r2 := c.cost)
        (Q := fun m3 => (Fr sF m (m3.setN 6 (k + 1)) ∧
          (((m3.setN 6 (k+1)).N 11 = 1 ∧ (m3.setN 6 (k+1)).N 12 ∈ actm s m ∧
              P (Wm s m ((m3.setN 6 (k+1)).N 12) ((m3.setN 6 (k+1)).N 12))) ∨
            ((m3.setN 6 (k+1)).N 11 = 0 ∧
              ∀ i, i < k + 1 → i ∈ actm s m → ¬ P (Wm s m i i)))) ∧
          m3.N 6 = k ∧ m3.N 2 = s ∧ m3.N 0 = 0 ∧ m3.N 1 = 1)
        (fun m3 h3 => ?_)).mono (fun _ h => h) (by omega) (by omega)
      obtain ⟨F23, R3, v16, N3⟩ := h3
      have F3 := F2.trans F23
      have L3 := Fr_lay F3 hL
      have f6 : m3.N 6 = k := by rw [N3 6 (by omega) (by omega), e6]
      have f11 : m3.N 11 = m2.N 11 := N3 11 (by omega) (by omega)
      have f12 : m3.N 12 = m2.N 12 := N3 12 (by omega) (by omega)
      have flag : m3.N 16 = m.N (64 + k) := by
        rw [v16, F2.2 _ (by simp [sF]; omega)]
      -- the conclusion from a final memory `m4`
      have fin : ∀ m4 : Mem, Fr sF m m4 → m4.N 6 = k →
          ((m4.N 11 = 1 ∧ m4.N 12 ∈ actm s m ∧ P (Wm s m (m4.N 12) (m4.N 12))) ∨
            (m4.N 11 = 0 ∧ ∀ i, i < k + 1 → i ∈ actm s m → ¬ P (Wm s m i i))) →
          (Fr sF m (m4.setN 6 (k + 1)) ∧
          (((m4.setN 6 (k+1)).N 11 = 1 ∧ (m4.setN 6 (k+1)).N 12 ∈ actm s m ∧
              P (Wm s m ((m4.setN 6 (k+1)).N 12) ((m4.setN 6 (k+1)).N 12))) ∨
            ((m4.setN 6 (k+1)).N 11 = 0 ∧
              ∀ i, i < k + 1 → i ∈ actm s m → ¬ P (Wm s m i i)))) ∧
          m4.N 6 = k ∧ m4.N 2 = s ∧ m4.N 0 = 0 ∧ m4.N 1 = 1 := by
        intro m4 F4 g6 h
        have L4 := Fr_lay F4 hL
        refine ⟨⟨setc _ _ F4, ?_⟩, g6, L4.s2, L4.z, L4.o⟩
        have a : (m4.setN 6 (k+1)).N 11 = m4.N 11 := by simp [Mem.setN, Function.update_apply]
        have b : (m4.setN 6 (k+1)).N 12 = m4.N 12 := by simp [Mem.setN, Function.update_apply]
        rw [a, b]; exact h
      have keep : ¬ (k ∈ actm s m ∧ P (Wm s m k k)) →
          ((m2.N 11 = 1 ∧ m2.N 12 ∈ actm s m ∧ P (Wm s m (m2.N 12) (m2.N 12))) ∨
            (m2.N 11 = 0 ∧ ∀ i, i < k + 1 → i ∈ actm s m → ¬ P (Wm s m i i))) := by
        intro hn
        rcases h2 with h | ⟨a, b⟩
        · exact Or.inl h
        · refine Or.inr ⟨a, fun i hi hia hP => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
          · exact b i h hia hP
          · subst h; exact hn ⟨hia, hP⟩
      refine (Hoare.ite (T := s * 4 + 14) (r := c.cost) ?_ ?_).mono (fun _ h => h) (by omega)
        (by simp [Cond.cost])
      · intro hact
        simp only [Cond.holds, L3.z, flag] at hact
        have hk1 : m.N (64 + k) = 1 := by
          rcases hf k hk with h | h
          · omega
          · exact h
        have kA : k ∈ actm s m := mem_actm.mpr ⟨hk, hk1⟩
        refine (Hoare.seq' (Hoare_addr m3 L3 4 6 6 (by omega) (by omega) (by omega))
          (T2 := 6) (r2 := c.cost) (fun m4 h4 => ?_)).mono (fun _ h => h) (by omega) (by omega)
        obtain ⟨R4, h9, N4⟩ := h4
        rw [L3.wb, f6] at h9
        have b5 : Hoare (block [.rload 1 9, .rconst 2 0]) m4 (fun m5 => m5.N = m4.N ∧
            m5.R 1 = Wm s m k k ∧ m5.R 2 = 0 ∧ (∀ a, 8 ≤ a → m5.R a = m4.R a)) 2 0 := by
          apply Hoare.block
          simp only [effs, List.foldl, Op.eff]
          refine ⟨trivial, ?_, by simp, fun a ha => ?_⟩
          · rw [Function.update_of_ne (by omega), Function.update_self, h9, R4,
              ← Wm_eq hk hk, Wm_frame F3]
          · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        refine (Hoare.seq' b5 (T2 := 4) (r2 := c.cost) (fun m5 h5 => ?_)).mono (fun _ h => h)
          (by omega) (by omega)
        obtain ⟨N5, v1, v2, R5⟩ := h5
        have F5 : Fr sF m m5 := by
          refine F3.trans ⟨fun a ha => by rw [R5 a ha, R4], fun x hx => ?_⟩
          simp [sF] at hx
          rw [N5, N4 x (by omega) (by omega)]
        have g6 : m5.N 6 = k := by rw [N5, N4 6 (by omega) (by omega), f6]
        have g11 : m5.N 11 = m2.N 11 := by rw [N5, N4 11 (by omega) (by omega), f11]
        have g12 : m5.N 12 = m2.N 12 := by rw [N5, N4 12 (by omega) (by omega), f12]
        have L5 := Fr_lay F5 hL
        refine (Hoare.ite (T := 2) (r := 0) ?_ ?_).mono (fun _ h => h) (by omega) (by omega)
        · intro hcc
          rw [hc m5 v2, v1] at hcc
          refine (Hoare.block ?_).mono (fun _ h => h) le_rfl (by simp [costs, Op.cost])
          have N' : ∀ x, (effs [.nconst 11 1, .nadd 12 6 0] m5).N x
              = if x = 12 then k else if x = 11 then 1 else m5.N x := by
            intro x
            simp [effs, Op.eff, Function.update_apply, g6, L5.z]
          refine fin _ (F5.trans ⟨fun _ _ => rfl, fun x hx => ?_⟩) ?_ (Or.inl ⟨?_, ?_, ?_⟩)
          · simp [sF] at hx
            rw [N', if_neg (by omega), if_neg (by omega)]
          · rw [N']; simp [g6]
          · rw [N']; simp
          · rw [N', if_pos rfl]; exact kA
          · rw [N', if_pos rfl]; exact hcc
        · intro hcc
          rw [hc m5 v2, v1] at hcc
          apply Hoare.skip
          refine ⟨fin m5 F5 g6 ?_, by rw [L5.z, L5.o]; omega⟩
          rw [g11, g12]
          exact keep (fun h => hcc h.2)
      · intro hact
        simp only [Cond.holds, L3.z, flag, not_lt, Nat.le_zero] at hact
        apply Hoare.skip
        refine ⟨fin m3 F3 f6 ?_, by rw [L3.z, L3.o]; omega⟩
        rw [f11, f12]
        refine keep (fun h => ?_)
        have := (mem_actm.mp h.1).2
        omega)
  refine L.mono ?_ ?_ le_rfl
  · rintro m' ⟨⟨F, h⟩, _⟩
    refine ⟨F, ?_⟩
    rcases h with h | ⟨a, b⟩
    · exact Or.inl h
    · exact Or.inr ⟨a, fun i hi => b i (mem_actm.mp hi).1 hi⟩
  · have e : s * 4 + 20 + 3 ≤ s * 4 + 30 := by omega
    have := Nat.mul_le_mul_left s e
    omega

/-! ### Searching for an off-diagonal entry -/

def recS (b : ℕ) : Stmt := block [.nconst 11 1, .nadd 12 6 0, .nadd 13 7 0, .nconst 19 b]

def pairCore : Stmt :=
  .seq (addr 4 6 7)
    (.seq (block [.rload 1 9, .rconst 2 0])
      (.ite (.rlt 2 1) (recS 1) (.ite (.rlt 1 2) (recS 0) .skip)))

def pairBody : Stmt :=
  .seq (block [.nadd 9 17 6, .nload 16 9])
    (.ite (.nlt 0 16)
      (.seq (block [.nadd 9 17 7, .nload 16 9])
        (.ite (.nlt 0 16) pairCore .skip))
      .skip)

def findPair : Stmt := .seq (.op (.nconst 11 0)) (forN 6 2 (forN 7 2 pairBody))

def PFound (s : ℕ) (m0 m : Mem) : Prop :=
  m.N 11 = 1 ∧ m.N 12 ∈ actm s m0 ∧ m.N 13 ∈ actm s m0 ∧
    ((m.N 19 = 1 ∧ 0 < Wm s m0 (m.N 12) (m.N 13)) ∨
      (m.N 19 = 0 ∧ Wm s m0 (m.N 12) (m.N 13) < 0))

def PInv (s : ℕ) (m0 m : Mem) (i j : ℕ) : Prop :=
  PFound s m0 m ∨ (m.N 11 = 0 ∧
    (∀ a b, a < i → a ∈ actm s m0 → b ∈ actm s m0 → Wm s m0 a b = 0) ∧
    (∀ b, b < j → i ∈ actm s m0 → b ∈ actm s m0 → Wm s m0 i b = 0))

theorem PInv_congr {s : ℕ} {m0 m m' : Mem} {i j : ℕ}
    (h : ∀ x, x = 11 ∨ x = 12 ∨ x = 13 ∨ x = 19 → m'.N x = m.N x) (p : PInv s m0 m i j) :
    PInv s m0 m' i j := by
  unfold PInv PFound at p ⊢
  rw [h 11 (by omega), h 12 (by omega), h 13 (by omega), h 19 (by omega)]
  exact p

theorem Fr_setN {m0 m : Mem} (h : Fr sF m0 m) (c v : ℕ) (hc : c ∈ sF) :
    Fr sF m0 (m.setN c v) := by
  refine h.trans ⟨fun _ _ => rfl, fun x hx => ?_⟩
  have : x ≠ c := fun e => hx (e ▸ hc)
  simp [Mem.setN, Function.update_apply, this]

theorem Hoare_pairBody (s : ℕ) (m0 m : Mem) (h0 : Lay s m0) (hf : Flags s m0) (F : Fr sF m0 m)
    (i j : ℕ) (hi : i < s) (hj : j < s) (e6 : m.N 6 = i) (e7 : m.N 7 = j)
    (hI : PInv s m0 m i j) :
    Hoare pairBody m (fun m' => Fr sF m0 m' ∧ m'.N 6 = i ∧ m'.N 7 = j ∧ PInv s m0 m' i (j + 1))
      (s * 4 + 40) 2 := by
  have keep : ¬ (i ∈ actm s m0 ∧ j ∈ actm s m0 ∧ Wm s m0 i j ≠ 0) → PInv s m0 m i (j + 1) := by
    intro hn
    rcases hI with h | ⟨a, b, c⟩
    · exact Or.inl h
    · refine Or.inr ⟨a, b, fun x hx hia hxa => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hx with h | h
      · exact c x h hia hxa
      · subst h
        by_contra hne
        exact hn ⟨hia, hxa, hne⟩
  have flagv : ∀ m' : Mem, Fr sF m0 m' → ∀ k, m'.N (64 + k) = m0.N (64 + k) :=
    fun m' h k => h.2 _ (by simp [sF]; omega)
  have act : ∀ k, k < s → 0 < m0.N (64 + k) → k ∈ actm s m0 := by
    intro k hk h
    refine mem_actm.mpr ⟨hk, ?_⟩
    rcases hf k hk with h' | h'
    · omega
    · exact h'
  have nact : ∀ k, ¬ 0 < m0.N (64 + k) → k ∉ actm s m0 := by
    intro k h hk
    have := (mem_actm.mp hk).2
    omega
  have L := Fr_lay F h0
  refine (Hoare.seq' (Hoare_flag m L 6 i (by omega) e6) (T2 := s * 4 + 38) (r2 := 2)
    (Q := fun m' => Fr sF m0 m' ∧ m'.N 6 = i ∧ m'.N 7 = j ∧ PInv s m0 m' i (j + 1))
    (fun m1 h1 => ?_)).mono (fun _ h => h) (by omega) (by omega)
  obtain ⟨F1, R1, v1, N1⟩ := h1
  have F01 := F.trans F1
  have L1 := Fr_lay F01 h0
  have I1 : ¬ (i ∈ actm s m0 ∧ j ∈ actm s m0 ∧ Wm s m0 i j ≠ 0) → PInv s m0 m1 i (j + 1) :=
    fun h => PInv_congr (fun x hx => N1 x (by omega) (by omega)) (keep h)
  have f6 : m1.N 6 = i := by rw [N1 6 (by omega) (by omega), e6]
  have f7 : m1.N 7 = j := by rw [N1 7 (by omega) (by omega), e7]
  refine (Hoare.ite (T := s * 4 + 36) (r := 2) ?_ ?_).mono (fun _ h => h) (by omega)
    (by simp [Cond.cost])
  swap
  · intro hc
    simp only [Cond.holds, L1.z, v1, flagv m F] at hc
    apply Hoare.skip
    exact ⟨⟨F01, f6, f7, I1 (fun h => nact i hc h.1)⟩, by rw [L1.z, L1.o]; omega⟩
  intro hc
  simp only [Cond.holds, L1.z, v1, flagv m F] at hc
  have iA := act i hi hc
  refine (Hoare.seq' (Hoare_flag m1 L1 7 j (by omega) f7) (T2 := s * 4 + 32) (r2 := 2)
    (Q := fun m' => Fr sF m0 m' ∧ m'.N 6 = i ∧ m'.N 7 = j ∧ PInv s m0 m' i (j + 1))
    (fun m2 h2 => ?_)).mono (fun _ h => h) (by omega) (by omega)
  obtain ⟨F2, R2, v2, N2⟩ := h2
  have F02 := F01.trans F2
  have L2 := Fr_lay F02 h0
  have I2 : ¬ (i ∈ actm s m0 ∧ j ∈ actm s m0 ∧ Wm s m0 i j ≠ 0) → PInv s m0 m2 i (j + 1) :=
    fun h => PInv_congr (fun x hx => N2 x (by omega) (by omega)) (I1 h)
  have g6 : m2.N 6 = i := by rw [N2 6 (by omega) (by omega), f6]
  have g7 : m2.N 7 = j := by rw [N2 7 (by omega) (by omega), f7]
  refine (Hoare.ite (T := s * 4 + 30) (r := 2) ?_ ?_).mono (fun _ h => h) (by omega)
    (by simp [Cond.cost])
  swap
  · intro hc
    simp only [Cond.holds, L2.z, v2, flagv m1 F01] at hc
    apply Hoare.skip
    exact ⟨⟨F02, g6, g7, I2 (fun h => nact j hc h.2.1)⟩, by rw [L2.z, L2.o]; omega⟩
  intro hc
  simp only [Cond.holds, L2.z, v2, flagv m1 F01] at hc
  have jA := act j hj hc
  unfold pairCore
  refine (Hoare.seq' (Hoare_addr m2 L2 4 6 7 (by omega) (by omega) (by omega))
    (T2 := 20) (r2 := 2) (Q := fun m' => Fr sF m0 m' ∧ m'.N 6 = i ∧ m'.N 7 = j ∧
      PInv s m0 m' i (j + 1)) (fun m3 h3 => ?_)).mono (fun _ h => h) (by omega) (by omega)
  obtain ⟨R3, h9, N3⟩ := h3
  rw [L2.wb, g6, g7] at h9
  have b4 : Hoare (block [.rload 1 9, .rconst 2 0]) m3 (fun m4 => m4.N = m3.N ∧
      m4.R 1 = Wm s m0 i j ∧ m4.R 2 = 0 ∧ (∀ a, 8 ≤ a → m4.R a = m3.R a)) 2 0 := by
    apply Hoare.block
    simp only [effs, List.foldl, Op.eff]
    refine ⟨trivial, ?_, by simp, fun a ha => ?_⟩
    · rw [Function.update_of_ne (by omega), Function.update_self, h9, R3,
        ← Wm_eq hi hj, Wm_frame F02]
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  refine (Hoare.seq' b4 (T2 := 12) (r2 := 2) (fun m4 h4 => ?_)).mono (fun _ h => h)
    (by omega) (by omega)
  obtain ⟨N4, w1, w2, R4⟩ := h4
  have F4 : Fr sF m0 m4 := by
    refine F02.trans ⟨fun a ha => by rw [R4 a ha, R3], fun x hx => ?_⟩
    simp [sF] at hx
    rw [N4, N3 x (by omega) (by omega)]
  have k6 : m4.N 6 = i := by rw [N4, N3 6 (by omega) (by omega), g6]
  have k7 : m4.N 7 = j := by rw [N4, N3 7 (by omega) (by omega), g7]
  have L4 := Fr_lay F4 h0
  have rec_ : ∀ b : ℕ, (b = 1 ∧ 0 < Wm s m0 i j) ∨ (b = 0 ∧ Wm s m0 i j < 0) →
      Hoare (recS b) m4 (fun m' => (Fr sF m0 m' ∧ m'.N 6 = i ∧ m'.N 7 = j ∧
        PInv s m0 m' i (j + 1)) ∧ m'.N 0 < m'.N 1) 4 0 := by
    intro b hb
    refine (Hoare.block ?_).mono (fun _ h => h) le_rfl (by simp [costs, Op.cost])
    have N' : ∀ x, (effs [.nconst 11 1, .nadd 12 6 0, .nadd 13 7 0, .nconst 19 b] m4).N x
        = if x = 19 then b else if x = 13 then j else if x = 12 then i else
          if x = 11 then 1 else m4.N x := by
      intro x
      simp [effs, Op.eff, Function.update_apply, k6, k7, L4.z]
    refine ⟨⟨F4.trans ⟨fun _ _ => rfl, fun x hx => ?_⟩, ?_, ?_, Or.inl ⟨?_, ?_, ?_, ?_⟩⟩, ?_⟩
    · simp [sF] at hx
      rw [N', if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    · rw [N']; simpa using k6
    · rw [N']; simpa using k7
    · rw [N']; simp
    · rw [N']; simpa using iA
    · rw [N']; simpa using jA
    · simp only [N']; simpa using hb
    · rw [N', N']; simp [L4.z, L4.o]
  refine (Hoare.ite (T := 8) (r := 1) ?_ ?_).mono (fun _ h => h) (by omega) (by simp [Cond.cost])
  · intro hc
    simp only [Cond.holds, w1, w2] at hc
    exact (rec_ 1 (Or.inl ⟨rfl, hc⟩)).mono (fun _ h => h.1) (by omega) (by omega)
  · intro hc
    simp only [Cond.holds, w1, w2] at hc
    refine (Hoare.ite (T := 4) (r := 0) ?_ ?_).mono (fun _ h => h) (by omega) (by simp [Cond.cost])
    · intro hc'
      simp only [Cond.holds, w1, w2] at hc'
      exact rec_ 0 (Or.inr ⟨rfl, hc'⟩)
    · intro hc'
      simp only [Cond.holds, w1, w2] at hc'
      have hz : Wm s m0 i j = 0 := le_antisymm (not_lt.mp hc) (not_lt.mp hc')
      apply Hoare.skip
      refine ⟨⟨⟨F4, k6, k7, ?_⟩, by rw [L4.z, L4.o]; omega⟩, by rw [L4.z, L4.o]; omega⟩
      refine PInv_congr (fun x hx => ?_) (I2 (fun h => h.2.2 hz))
      rw [N4, N3 x (by omega) (by omega)]

theorem Hoare_findPair (s : ℕ) (m : Mem) (hL : Lay s m) (hf : Flags s m) :
    Hoare findPair m (fun m' => Fr sF m m' ∧ (PFound s m m' ∨
      (m'.N 11 = 0 ∧ ∀ i ∈ actm s m, ∀ j ∈ actm s m, Wm s m i j = 0)))
      (s * (s * (s * 4 + 43) + 6) + 10) (s * (s * 2)) := by
  have ini : Hoare (.op (.nconst 11 0)) m
      (fun m1 => Fr sF m m1 ∧ m1.N 11 = 0) 1 0 := by
    apply Hoare.op
    refine ⟨⟨fun _ _ => rfl, fun x hx => ?_⟩, by simp [Op.eff]⟩
    simp [sF] at hx
    simp [Op.eff, Function.update_apply, show x ≠ 11 by omega]
  refine (Hoare.seq' ini (T2 := s * (s * (s * 4 + 43) + 6) + 3) (r2 := s * (s * 2))
    (Q := fun m' => Fr sF m m' ∧ (PFound s m m' ∨
      (m'.N 11 = 0 ∧ ∀ i ∈ actm s m, ∀ j ∈ actm s m, Wm s m i j = 0)))
    (fun m1 h1 => ?_)).mono (fun _ h => h) (by omega) (by omega)
  obtain ⟨F1, f1⟩ := h1
  have L1 := Fr_lay F1 hL
  have L := Hoare.forN (i := 6) (n := 2) (K := s) (body := forN 7 2 pairBody)
    (I := fun k m' => Fr sF m m' ∧ PInv s m m' k 0)
    (T := s * (s * 4 + 43) + 3) (r := s * 2) (by omega) (by omega) (by omega) m1 L1.z L1.o L1.s2
    ⟨Fr_setN F1 _ _ (by simp [sF]), Or.inr ⟨by simp [Mem.setN, Function.update_apply, f1],
      fun a b h => absurd h (Nat.not_lt_zero _), fun b h => absurd h (Nat.not_lt_zero _)⟩⟩
    (fun i hi m2 h2 e6 e2 e0 e1 => by
      obtain ⟨F2, I2⟩ := h2
      have M := Hoare.forN (i := 7) (n := 2) (K := s) (body := pairBody)
        (I := fun k m' => Fr sF m m' ∧ m'.N 6 = i ∧ PInv s m m' i k)
        (T := s * 4 + 40) (r := 2) (by omega) (by omega) (by omega) m2 e0 e1 e2
        ⟨Fr_setN F2 _ _ (by simp [sF]), by simp [Mem.setN, Function.update_apply, e6],
          PInv_congr (m := m2) (fun x hx => by
            simp [Mem.setN, Function.update_apply, show x ≠ 7 by omega]) I2⟩
        (fun j hj m3 h3 f7 f2 f0 f1 => by
          obtain ⟨F3, g6, I3⟩ := h3
          refine (Hoare_pairBody s m m3 hL hf F3 i j hi hj g6 f7 I3).mono ?_ le_rfl le_rfl
          rintro m4 ⟨F4, h6, h7, I4⟩
          have L4 := Fr_lay F4 hL
          exact ⟨⟨Fr_setN F4 _ _ (by simp [sF]), by simp [Mem.setN, Function.update_apply, h6],
            PInv_congr (m := m4) (fun x hx => by
              simp [Mem.setN, Function.update_apply, show x ≠ 7 by omega]) I4⟩,
            h7, L4.s2, L4.z, L4.o⟩)
      refine M.mono ?_ le_rfl le_rfl
      rintro m3 ⟨⟨F3, g6, I3⟩, _, f2, f0, f1⟩
      refine ⟨⟨Fr_setN F3 _ _ (by simp [sF]), ?_⟩, g6, f2, f0, f1⟩
      refine PInv_congr (m := m3) (fun x hx => by
        simp [Mem.setN, Function.update_apply, show x ≠ 6 by omega]) ?_
      rcases I3 with h | ⟨a, b, c⟩
      · exact Or.inl h
      · refine Or.inr ⟨a, fun x y hx hxa hya => ?_, fun b h => absurd h (Nat.not_lt_zero _)⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hx with h | h
        · exact b x y h hxa hya
        · subst h; exact c y (mem_actm.mp hya).1 hxa hya)
  refine L.mono ?_ ?_ le_rfl
  · rintro m' ⟨⟨F, h⟩, _⟩
    refine ⟨F, ?_⟩
    rcases h with h | ⟨a, b, _⟩
    · exact Or.inl h
    · exact Or.inr ⟨a, fun i hi j hj => b i j (mem_actm.mp hi).1 hi hj⟩
  · have e : s * (s * 4 + 43) + 3 + 3 = s * (s * 4 + 43) + 6 := by omega
    rw [e]

/-! ### Writing the starting vector -/

def setUnit : Stmt := block [.nadd 9 5 12, .rconst 2 1, .rstore 9 2]

def setPair : Stmt :=
  .seq (block [.nadd 9 5 12, .rconst 2 1, .rstore 9 2, .nadd 9 5 13])
    (.seq (.ite (.nlt 0 19) (.op (.rconst 2 (-1))) (.op (.rconst 2 1))) (.op (.rstore 9 2)))

theorem Hoare_setUnit (s : ℕ) (m : Mem) (hL : Lay s m) (k : ℕ) (e : m.N 12 = k) :
    Hoare setUnit m (fun m' => (∀ x, x ≠ 9 → m'.N x = m.N x) ∧
      (∀ a, 8 ≤ a → m'.R a = if a = zbs s + k then 1 else m.R a)) 3 0 := by
  apply Hoare.block
  refine ⟨fun x hx => by simp [effs, Op.eff, Function.update_apply, hx], fun a ha => ?_⟩
  simp [effs, Op.eff, Function.update_apply, hL.zb, e, show a ≠ 2 by omega]

theorem Hoare_setPair (s : ℕ) (m : Mem) (hL : Lay s m) (j k : ℕ) (e : m.N 12 = j)
    (f : m.N 13 = k) :
    Hoare setPair m (fun m' => (∀ x, x ≠ 9 → m'.N x = m.N x) ∧
      (∀ a, 8 ≤ a → m'.R a = if a = zbs s + k then (if 0 < m.N 19 then -1 else 1)
        else if a = zbs s + j then 1 else m.R a)) 20 0 := by
  have b1 : Hoare (block [.nadd 9 5 12, .rconst 2 1, .rstore 9 2, .nadd 9 5 13]) m
      (fun m1 => (∀ x, x ≠ 9 → m1.N x = m.N x) ∧ m1.N 9 = zbs s + k ∧
        (∀ a, 8 ≤ a → m1.R a = if a = zbs s + j then 1 else m.R a)) 4 0 := by
    apply Hoare.block
    refine ⟨fun x hx => by simp [effs, Op.eff, Function.update_apply, hx], ?_, fun a ha => ?_⟩
    · simp [effs, Op.eff, Function.update_apply, hL.zb, f]
    · simp [effs, Op.eff, Function.update_apply, hL.zb, e, show a ≠ 2 by omega]
  refine (Hoare.seq' b1 (T2 := 4) (r2 := 0) (fun m1 h1 => ?_)).mono (fun _ h => h)
    (by omega) (by omega)
  obtain ⟨N1, h9, R1⟩ := h1
  have L1 : Lay s m1 := hL.congr (fun x hx => N1 x (by omega))
  have c : Hoare (.ite (.nlt 0 19) (.op (.rconst 2 (-1))) (.op (.rconst 2 1))) m1
      (fun m2 => m2.N = m1.N ∧ m2.R 2 = (if 0 < m.N 19 then -1 else 1) ∧
        (∀ a, 8 ≤ a → m2.R a = m1.R a)) 3 0 := by
    refine (Hoare.ite (T := 1) (r := 0) ?_ ?_).mono (fun _ h => h) (by omega) (by simp [Cond.cost])
    · intro hc
      simp only [Cond.holds, L1.z, N1 19 (by omega)] at hc
      apply Hoare.op
      refine ⟨rfl, by simp [Op.eff, hc], fun a ha => ?_⟩
      simp [Op.eff, Function.update_apply, show a ≠ 2 by omega]
    · intro hc
      simp only [Cond.holds, L1.z, N1 19 (by omega)] at hc
      apply Hoare.op
      refine ⟨⟨rfl, by simp [Op.eff, if_neg hc], fun a ha => ?_⟩, ?_⟩
      · simp [Op.eff, Function.update_apply, show a ≠ 2 by omega]
      · simp [Op.eff, L1.z, L1.o]
  refine (Hoare.seq' c (T2 := 1) (r2 := 0) (fun m2 h2 => ?_)).mono (fun _ h => h)
    (by omega) (by omega)
  obtain ⟨N2, v, R2⟩ := h2
  apply Hoare.op
  refine ⟨fun x hx => ?_, fun a ha => ?_⟩
  · simp only [Op.eff]; rw [N2, N1 x hx]
  · simp only [Op.eff]
    rw [Function.update_apply, N2, h9, v, R2 a ha, R1 a ha]

/-! ### The Schur complement step -/

def schurBody : Stmt :=
  .seq (addr 4 6 12) (.seq (.op (.rload 1 9))
    (.seq (addr 4 12 7) (.seq (.op (.rload 2 9)) (.seq (.op (.rmul 1 1 2))
      (.seq (addr 4 12 12) (.seq (.op (.rload 2 9)) (.seq (.op (.rdiv 1 1 2))
        (.seq (addr 4 6 7) (block [.rload 2 9, .rsub 2 2 1, .rstore 9 2])))))))))

theorem Hoare_load' {s : ℕ} (m : Mem) (hL : Lay s m) (x y dst i j : ℕ) (hx : x ≠ 9 ∧ x ≠ 10)
    (hy : y ≠ 9 ∧ y ≠ 10) (hd : dst < 8) (ei : m.N x = i) (ej : m.N y = j)
    {rest : Stmt} {Q : Mem → Prop} {T r : ℕ}
    (h : ∀ m' : Mem, Lay s m' → (∀ a, a ≠ 9 → a ≠ 10 → m'.N a = m.N a) →
      m'.R = Function.update m.R dst (m.R (wbs s + i * s + j)) → Hoare rest m' Q T r) :
    Hoare (.seq (addr 4 x y) (.seq (.op (.rload dst 9)) rest)) m Q (s * 4 + 7 + T) r := by
  have a := Hoare_addr m hL 4 x y hx (by omega) hy
  refine (Hoare.seq' a (T2 := 1 + T) (r2 := 0 + r) (Q := Q) (fun m1 h1 => ?_)).mono (fun _ h => h)
    (by omega) (by omega)
  obtain ⟨R1, h9, N1⟩ := h1
  rw [hL.wb, ei, ej] at h9
  have b : Hoare (.op (.rload dst 9)) m1 (fun m2 => m2.N = m1.N ∧
      m2.R = Function.update m.R dst (m.R (wbs s + i * s + j))) 1 0 := by
    apply Hoare.op
    refine ⟨rfl, ?_⟩
    simp only [Op.eff]
    rw [h9, R1]
  refine Hoare.seq' b (fun m2 h2 => ?_)
  obtain ⟨N2, R2⟩ := h2
  have N' : ∀ a, a ≠ 9 → a ≠ 10 → m2.N a = m.N a := fun a p q => by rw [N2]; exact N1 a p q
  exact h m2 (hL.congr (fun a ha => N' a (by omega) (by omega))) N' R2

theorem Hoare_schurBody (s : ℕ) (m : Mem) (hL : Lay s m) (i j p : ℕ) (e6 : m.N 6 = i)
    (e7 : m.N 7 = j) (e12 : m.N 12 = p) :
    Hoare schurBody m (fun m' => (∀ a, a ≠ 9 → a ≠ 10 → m'.N a = m.N a) ∧
      (∀ a, 8 ≤ a → m'.R a = if a = wbs s + i * s + j then
        m.R (wbs s + i * s + j) - m.R (wbs s + i * s + p) * m.R (wbs s + p * s + j)
          / m.R (wbs s + p * s + p) else m.R a)) (s * 16 + 40) 3 := by
  unfold schurBody
  have w8 : ∀ a b : ℕ, 8 ≤ wbs s + a * s + b := fun a b => by simp only [wbs]; omega
  have ne : ∀ a b d : ℕ, d < 8 → wbs s + a * s + b ≠ d := fun a b d h => by
    have := w8 a b; omega
  refine (Hoare_load' m hL 6 12 1 i p (by omega) (by omega) (by omega) e6 e12
    (T := s * 12 + 33) (r := 3) (fun m1 L1 N1 R1 => ?_)).mono (fun _ h => h) (by omega) le_rfl
  have a12 : m1.N 12 = p := by rw [N1 12 (by omega) (by omega), e12]
  have a7 : m1.N 7 = j := by rw [N1 7 (by omega) (by omega), e7]
  refine (Hoare_load' m1 L1 12 7 2 p j (by omega) (by omega) (by omega) a12 a7
    (T := s * 8 + 26) (r := 3) (fun m2 L2 N2 R2 => ?_)).mono (fun _ h => h) (by omega) le_rfl
  have mul : Hoare (.op (.rmul 1 1 2)) m2 (fun m3 => m3.N = m2.N ∧
      m3.R = Function.update m2.R 1 (m2.R 1 * m2.R 2)) 1 1 := by
    apply Hoare.op; exact ⟨rfl, rfl⟩
  refine (Hoare.seq' mul (T2 := s * 8 + 25) (r2 := 2) (fun m3 h3 => ?_)).mono (fun _ h => h)
    (by omega) (by omega)
  obtain ⟨N3, R3⟩ := h3
  have L3 : Lay s m3 := L2.congr (fun a _ => by rw [N3])
  have b12 : m3.N 12 = p := by
    rw [N3, N2 12 (by omega) (by omega), a12]
  refine (Hoare_load' m3 L3 12 12 2 p p (by omega) (by omega) (by omega) b12 b12
    (T := s * 4 + 18) (r := 2) (fun m4 L4 N4 R4 => ?_)).mono (fun _ h => h) (by omega) le_rfl
  have dv : Hoare (.op (.rdiv 1 1 2)) m4 (fun m5 => m5.N = m4.N ∧
      m5.R = Function.update m4.R 1 (m4.R 1 / m4.R 2)) 1 1 := by
    apply Hoare.op; exact ⟨rfl, rfl⟩
  refine (Hoare.seq' dv (T2 := s * 4 + 17) (r2 := 1) (fun m5 h5 => ?_)).mono (fun _ h => h)
    (by omega) (by omega)
  obtain ⟨N5, R5⟩ := h5
  have L5 : Lay s m5 := L4.congr (fun a _ => by rw [N5])
  have Nall : ∀ a, a ≠ 9 → a ≠ 10 → m5.N a = m.N a := by
    intro a p q
    rw [N5, N4 a p q, N3, N2 a p q, N1 a p q]
  have c6 : m5.N 6 = i := by rw [Nall 6 (by omega) (by omega), e6]
  have c7 : m5.N 7 = j := by rw [Nall 7 (by omega) (by omega), e7]
  refine (Hoare.seq' (Hoare_addr m5 L5 4 6 7 (by omega) (by omega) (by omega)) (T2 := 3) (r2 := 1)
    (fun m6 h6 => ?_)).mono (fun _ h => h) (by omega) (by omega)
  obtain ⟨R6, h9, N6⟩ := h6
  rw [L5.wb, c6, c7] at h9
  have R5' : ∀ a, 8 ≤ a → m5.R a = m.R a := by
    intro a ha
    have a1 : a ≠ 1 := by omega
    have a2 : a ≠ 2 := by omega
    rw [R5, Function.update_of_ne a1, R4, Function.update_of_ne a2, R3,
      Function.update_of_ne a1, R2, Function.update_of_ne a2, R1, Function.update_of_ne a1]
  have R1v : m5.R 1 = m.R (wbs s + i * s + p) * m.R (wbs s + p * s + j)
          / m.R (wbs s + p * s + p) := by
    have x1 : m3.R (wbs s + p * s + p) = m.R (wbs s + p * s + p) := by
      rw [R3, Function.update_of_ne (ne _ _ 1 (by omega)), R2,
        Function.update_of_ne (ne _ _ 2 (by omega)), R1,
        Function.update_of_ne (ne _ _ 1 (by omega))]
    have x2 : m1.R (wbs s + p * s + j) = m.R (wbs s + p * s + j) := by
      rw [R1, Function.update_of_ne (ne _ _ 1 (by omega))]
    have y2 : m2.R 2 = m.R (wbs s + p * s + j) := by rw [R2, Function.update_self, x2]
    have y1 : m2.R 1 = m.R (wbs s + i * s + p) := by
      rw [R2, Function.update_of_ne (by omega), R1, Function.update_self]
    have z1 : m4.R 1 = m.R (wbs s + i * s + p) * m.R (wbs s + p * s + j) := by
      rw [R4, Function.update_of_ne (by omega), R3, Function.update_self, y1, y2]
    have z2 : m4.R 2 = m.R (wbs s + p * s + p) := by rw [R4, Function.update_self, x1]
    rw [R5, Function.update_self, z1, z2]
  refine (Hoare.block ?_).mono (fun _ h => h) le_rfl (by simp [costs, Op.cost])
  refine ⟨fun a p q => ?_, fun a ha => ?_⟩
  · show m6.N a = m.N a
    rw [N6 a p q, Nall a p q]
  · simp only [effs, List.foldl, Op.eff]
    have a2 : a ≠ 2 := by omega
    rw [Function.update_apply, h9]
    simp only [Function.update_self, Function.update_of_ne (show (1:ℕ) ≠ 2 by omega), R6, R1v,
      R5' _ (w8 i j)]
    split_ifs
    · rfl
    · rw [Function.update_of_ne a2, Function.update_of_ne a2, R5' a ha]

def schurInner : Stmt :=
  .seq (block [.nadd 9 17 7, .nload 16 9]) (.ite (.nlt 0 16) schurBody .skip)

def schurOuter : Stmt :=
  .seq (block [.nadd 9 17 6, .nload 16 9]) (.ite (.nlt 0 16) (forN 7 2 schurInner) .skip)

def schur : Stmt :=
  .seq (block [.nadd 9 17 12, .nstore 9 0])
    (.seq (forN 6 2 schurOuter) (block [.nadd 9 18 14, .nstore 9 12, .nadd 14 14 1]))

/-- State of the update loops: the cells satisfying `D` have been updated. -/
structure SInv (s p : ℕ) (m0 m : Mem) (D : ℕ → ℕ → Prop) : Prop where
  frN : ∀ a, a ≠ 6 → a ≠ 7 → a ≠ 9 → a ≠ 10 → a ≠ 16 → m.N a = m0.N a
  out : ∀ a, 8 ≤ a → (a < wbs s ∨ wbs s + s * s ≤ a) → m.R a = m0.R a
  done : ∀ i j, i < s → j < s → D i j → m.R (wbs s + i * s + j) =
    m0.R (wbs s + i * s + j) - m0.R (wbs s + i * s + p) * m0.R (wbs s + p * s + j)
      / m0.R (wbs s + p * s + p)
  todo : ∀ i j, i < s → j < s → ¬ D i j →
    m.R (wbs s + i * s + j) = m0.R (wbs s + i * s + j)

theorem SInv.congr {s p : ℕ} {m0 m m' : Mem} {D D' : ℕ → ℕ → Prop} (h : SInv s p m0 m D)
    (hN : ∀ a, a ≠ 6 → a ≠ 7 → a ≠ 9 → a ≠ 10 → a ≠ 16 → m'.N a = m.N a)
    (hR : ∀ a, 8 ≤ a → m'.R a = m.R a)
    (hD : ∀ i j, i < s → j < s → (D' i j ↔ D i j)) : SInv s p m0 m' D' := by
  have w8 : ∀ a b : ℕ, 8 ≤ wbs s + a * s + b := fun a b => by simp only [wbs]; omega
  refine ⟨fun a a1 a2 a3 a4 a5 => ?_, fun a ha h' => ?_, fun i j hi hj d => ?_,
    fun i j hi hj d => ?_⟩
  · rw [hN a a1 a2 a3 a4 a5, h.frN a a1 a2 a3 a4 a5]
  · rw [hR a ha, h.out a ha h']
  · rw [hR _ (w8 i j), h.done i j hi hj ((hD i j hi hj).mp d)]
  · rw [hR _ (w8 i j), h.todo i j hi hj (fun x => d ((hD i j hi hj).mpr x))]

theorem SInv.lay {s p : ℕ} {m0 m : Mem} {D : ℕ → ℕ → Prop} (h : SInv s p m0 m D)
    (h0 : Lay s m0) : Lay s m :=
  h0.congr (fun a ha => h.frN a (by omega) (by omega) (by omega) (by omega) (by omega))

theorem Hoare_schurLoops (s p : ℕ) (hp : p < s) (m0 : Mem) (h0 : Lay s m0) (hf : Flags s m0)
    (e12 : m0.N 12 = p) (hpA : p ∉ actm s m0) :
    Hoare (forN 6 2 schurOuter) m0 (fun m' => SInv s p m0 m'
        (fun i j => i ∈ actm s m0 ∧ j ∈ actm s m0))
      (s * (s * (s * 16 + 50) + 20) + 3) (s * (s * 3)) := by
  have act : ∀ k, k < s → 0 < m0.N (64 + k) → k ∈ actm s m0 := by
    intro k hk h
    refine mem_actm.mpr ⟨hk, ?_⟩
    rcases hf k hk with h' | h'
    · omega
    · exact h'
  have nact : ∀ k, ¬ 0 < m0.N (64 + k) → k ∉ actm s m0 := by
    intro k h hk
    have := (mem_actm.mp hk).2
    omega
  have setc : ∀ (m : Mem) (c v : ℕ), (c = 6 ∨ c = 7) → ∀ a, a ≠ 6 → a ≠ 7 → a ≠ 9 → a ≠ 10 →
      a ≠ 16 → (m.setN c v).N a = m.N a := by
    intro m c v hc a a1 a2 _ _ _
    have : a ≠ c := by omega
    simp [Mem.setN, Function.update_apply, this]
  have L := Hoare.forN (i := 6) (n := 2) (K := s) (body := schurOuter)
    (I := fun k m => SInv s p m0 m (fun i j => i ∈ actm s m0 ∧ j ∈ actm s m0 ∧ i < k))
    (T := s * (s * 16 + 50) + 10) (r := s * 3) (by omega) (by omega) (by omega) m0 h0.z h0.o h0.s2
    ⟨setc _ _ _ (Or.inl rfl), fun _ _ _ => rfl, fun i j _ _ d => absurd d.2.2 (Nat.not_lt_zero _),
      fun _ _ _ _ _ => rfl⟩
    (fun i hi m1 I1 e6 e2 e0 e1 => by
      have L1 := I1.lay h0
      refine (Hoare.seq' (Hoare_flag m1 L1 6 i (by omega) e6) (T2 := s * (s * 16 + 50) + 8)
        (r2 := s * 3) (Q := fun m' => SInv s p m0 (m'.setN 6 (i + 1))
            (fun a b => a ∈ actm s m0 ∧ b ∈ actm s m0 ∧ a < i + 1) ∧ m'.N 6 = i ∧ m'.N 2 = s ∧
            m'.N 0 = 0 ∧ m'.N 1 = 1)
        (fun m2 h2 => ?_)).mono (fun _ h => h) (by omega) (by omega)
      obtain ⟨_, R2, v, N2⟩ := h2
      have I2 : SInv s p m0 m2 (fun a b => a ∈ actm s m0 ∧ b ∈ actm s m0 ∧ a < i) :=
        I1.congr (fun a _ _ a9 _ a16 => N2 a a9 a16) (fun a _ => by rw [R2])
          (fun _ _ _ _ => Iff.rfl)
      have L2 := I2.lay h0
      have f6 : m2.N 6 = i := by rw [N2 6 (by omega) (by omega), e6]
      have f12 : m2.N 12 = p := by
        rw [I2.frN 12 (by omega) (by omega) (by omega) (by omega) (by omega), e12]
      have flag : m2.N 16 = m0.N (64 + i) := by
        rw [v, I1.frN _ (by omega) (by omega) (by omega) (by omega) (by omega)]
      refine (Hoare.ite (T := s * (s * 16 + 50) + 6) (r := s * 3) ?_ ?_).mono (fun _ h => h)
        (by omega) (by simp [Cond.cost])
      swap
      · intro hc
        simp only [Cond.holds, L2.z, flag] at hc
        have iA := nact i hc
        apply Hoare.skip
        refine ⟨⟨?_, f6, L2.s2, L2.z, L2.o⟩, by rw [L2.z, L2.o]; omega⟩
        refine I2.congr (setc _ _ _ (Or.inl rfl)) (fun _ _ => rfl) (fun a b _ _ => ?_)
        constructor
        · rintro ⟨x, y, z⟩
          refine ⟨x, y, ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp z with h | h
          · exact h
          · exact absurd (h ▸ x) iA
        · rintro ⟨x, y, z⟩
          exact ⟨x, y, by omega⟩
      intro hc
      simp only [Cond.holds, L2.z, flag] at hc
      have iA := act i hi hc
      have M := Hoare.forN (i := 7) (n := 2) (K := s) (body := schurInner)
        (I := fun k m => SInv s p m0 m
            (fun a b => a ∈ actm s m0 ∧ b ∈ actm s m0 ∧ (a < i ∨ (a = i ∧ b < k))) ∧ m.N 6 = i)
        (T := s * 16 + 47) (r := 3) (by omega) (by omega) (by omega) m2 L2.z L2.o L2.s2
        ⟨I2.congr (setc _ _ _ (Or.inr rfl)) (fun _ _ => rfl) (fun a b _ _ => by simp),
          by simp [Mem.setN, Function.update_apply, f6]⟩
        (fun j hj m3 h3 g7 g2 g0 g1 => by
          obtain ⟨I3, g6⟩ := h3
          have L3 := I3.lay h0
          refine (Hoare.seq' (Hoare_flag m3 L3 7 j (by omega) g7) (T2 := s * 16 + 45)
            (r2 := 3) (Q := fun m' => (SInv s p m0 (m'.setN 7 (j + 1))
                (fun a b => a ∈ actm s m0 ∧ b ∈ actm s m0 ∧ (a < i ∨ (a = i ∧ b < j + 1))) ∧
                (m'.setN 7 (j + 1)).N 6 = i) ∧ m'.N 7 = j ∧ m'.N 2 = s ∧ m'.N 0 = 0 ∧ m'.N 1 = 1)
            (fun m4 h4 => ?_)).mono (fun _ h => h) (by omega) (by omega)
          obtain ⟨_, R4, w, N4⟩ := h4
          have I4 : SInv s p m0 m4
              (fun a b => a ∈ actm s m0 ∧ b ∈ actm s m0 ∧ (a < i ∨ (a = i ∧ b < j))) :=
            I3.congr (fun a _ _ a9 _ a16 => N4 a a9 a16) (fun a _ => by rw [R4])
              (fun _ _ _ _ => Iff.rfl)
          have L4 := I4.lay h0
          have k6 : m4.N 6 = i := by rw [N4 6 (by omega) (by omega), g6]
          have k7 : m4.N 7 = j := by rw [N4 7 (by omega) (by omega), g7]
          have k12 : m4.N 12 = p := by
            rw [I4.frN 12 (by omega) (by omega) (by omega) (by omega) (by omega), e12]
          have flagj : m4.N 16 = m0.N (64 + j) := by
            rw [w, I3.frN _ (by omega) (by omega) (by omega) (by omega) (by omega)]
          have fin : ∀ m5 : Mem, SInv s p m0 m5
              (fun a b => a ∈ actm s m0 ∧ b ∈ actm s m0 ∧ (a < i ∨ (a = i ∧ b < j + 1))) →
              m5.N 6 = i → m5.N 7 = j →
              (SInv s p m0 (m5.setN 7 (j + 1))
                (fun a b => a ∈ actm s m0 ∧ b ∈ actm s m0 ∧ (a < i ∨ (a = i ∧ b < j + 1))) ∧
                (m5.setN 7 (j + 1)).N 6 = i) ∧ m5.N 7 = j ∧ m5.N 2 = s ∧ m5.N 0 = 0 ∧
                m5.N 1 = 1 := by
            intro m5 I5 h6 h7
            have L5 := I5.lay h0
            exact ⟨⟨I5.congr (setc _ _ _ (Or.inr rfl)) (fun _ _ => rfl) (fun _ _ _ _ => Iff.rfl),
              by simp [Mem.setN, Function.update_apply, h6]⟩, h7, L5.s2, L5.z, L5.o⟩
          refine (Hoare.ite (T := s * 16 + 43) (r := 3) ?_ ?_).mono (fun _ h => h)
            (by omega) (by simp [Cond.cost])
          swap
          · intro hcj
            simp only [Cond.holds, L4.z, flagj] at hcj
            have jA := nact j hcj
            apply Hoare.skip
            refine ⟨fin m4 ?_ k6 k7, by rw [L4.z, L4.o]; omega⟩
            refine I4.congr (fun _ _ _ _ _ _ => rfl) (fun _ _ => rfl) (fun a b _ _ => ?_)
            constructor
            · rintro ⟨x, y, z⟩
              refine ⟨x, y, ?_⟩
              rcases z with z | ⟨z1, z2⟩
              · exact Or.inl z
              · rcases Nat.lt_succ_iff_lt_or_eq.mp z2 with h | h
                · exact Or.inr ⟨z1, h⟩
                · exact absurd (h ▸ y) jA
            · rintro ⟨x, y, z⟩
              exact ⟨x, y, by omega⟩
          intro hcj
          simp only [Cond.holds, L4.z, flagj] at hcj
          have jA := act j hj hcj
          refine (Hoare_schurBody s m4 L4 i j p k6 k7 k12).mono (fun m5 h5 => ?_) (by omega) le_rfl
          obtain ⟨N5, R5⟩ := h5
          have w8 : ∀ a b : ℕ, 8 ≤ wbs s + a * s + b := fun a b => by simp only [wbs]; omega
          have hip : i ≠ p := fun h => hpA (h ▸ iA)
          have hjp : j ≠ p := fun h => hpA (h ▸ jA)
          have v1 : m4.R (wbs s + i * s + j) = m0.R (wbs s + i * s + j) :=
            I4.todo i j hi hj (fun d => by omega)
          have v2 : m4.R (wbs s + i * s + p) = m0.R (wbs s + i * s + p) :=
            I4.todo i p hi hp (fun d => hpA d.2.1)
          have v3 : m4.R (wbs s + p * s + j) = m0.R (wbs s + p * s + j) :=
            I4.todo p j hp hj (fun d => hpA d.1)
          have v4 : m4.R (wbs s + p * s + p) = m0.R (wbs s + p * s + p) :=
            I4.todo p p hp hp (fun d => hpA d.1)
          rw [v1, v2, v3, v4] at R5
          have same : ∀ a b, a < s → b < s → wbs s + a * s + b = wbs s + i * s + j →
              a = i ∧ b = j := by
            intro a b _ hb h
            exact cell_inj hb hj (by omega)
          refine fin m5 ⟨?_, ?_, ?_, ?_⟩ (by rw [N5 6 (by omega) (by omega), k6])
            (by rw [N5 7 (by omega) (by omega), k7])
          · intro a a1 a2 a3 a4 a5
            rw [N5 a a3 a4, I4.frN a a1 a2 a3 a4 a5]
          · intro a ha ho
            rw [R5 a ha, if_neg, I4.out a ha ho]
            have := cell_lt hi hj
            omega
          · intro a b ha hb d
            rw [R5 _ (w8 a b)]
            split_ifs with h
            · obtain ⟨rfl, rfl⟩ := same a b ha hb h
              rfl
            · refine I4.done a b ha hb ⟨d.1, d.2.1, ?_⟩
              rcases d.2.2 with z | ⟨z1, z2⟩
              · exact Or.inl z
              · rcases Nat.lt_succ_iff_lt_or_eq.mp z2 with q | q
                · exact Or.inr ⟨z1, q⟩
                · exact absurd (by rw [z1, q]) h
          · intro a b ha hb d
            rw [R5 _ (w8 a b)]
            split_ifs with h
            · obtain ⟨rfl, rfl⟩ := same a b ha hb h
              exact absurd ⟨iA, jA, Or.inr ⟨rfl, Nat.lt_succ_self _⟩⟩ d
            · refine I4.todo a b ha hb (fun d' => d ⟨d'.1, d'.2.1, ?_⟩)
              rcases d'.2.2 with z | ⟨z1, z2⟩
              · exact Or.inl z
              · exact Or.inr ⟨z1, by omega⟩)
      refine M.mono ?_ ?_ le_rfl
      · rintro m3 ⟨⟨I3, g6⟩, _, g2, g0, g1⟩
        refine ⟨?_, g6, g2, g0, g1⟩
        refine I3.congr (setc _ _ _ (Or.inl rfl)) (fun _ _ => rfl) (fun a b _ hb => ?_)
        constructor
        · rintro ⟨x, y, z⟩
          exact ⟨x, y, by omega⟩
        · rintro ⟨x, y, z⟩
          refine ⟨x, y, ?_⟩
          rcases z with z | ⟨z1, _⟩
          · omega
          · omega
      · have e : s * 16 + 47 + 3 = s * 16 + 50 := by omega
        rw [e]; omega)
  refine L.mono ?_ ?_ le_rfl
  · rintro m' ⟨I, _⟩
    refine I.congr (fun _ _ _ _ _ _ => rfl) (fun _ _ => rfl) (fun a b _ _ => ?_)
    constructor
    · rintro ⟨x, y⟩
      exact ⟨x, y, (mem_actm.mp x).1⟩
    · rintro ⟨x, y, _⟩
      exact ⟨x, y⟩
  · have e : s * (s * 16 + 50) + 10 + 3 ≤ s * (s * 16 + 50) + 20 := by omega
    have := Nat.mul_le_mul_left s e
    omega

theorem Hoare_schur (s p c : ℕ) (m : Mem) (hL : Lay s m) (hf : Flags s m)
    (e12 : m.N 12 = p) (hpA : p ∈ actm s m) (e14 : m.N 14 = c) :
    Hoare schur m (fun m' => Lay s m' ∧ Flags s m' ∧ actm s m' = (actm s m).erase p ∧
      Wm s m' = schurW (Wm s m) (actm s m) p ∧ zm s m' = zm s m ∧ m'.N 14 = c + 1 ∧
      m'.N 15 = m.N 15 ∧ m'.N (64 + s + c) = p ∧
      (∀ t, t < c → m'.N (64 + s + t) = m.N (64 + s + t)))
      (s * (s * (s * 16 + 50) + 20) + 10) (s * (s * 3)) := by
  have hp : p < s := (mem_actm.mp hpA).1
  have b1 : Hoare (block [.nadd 9 17 12, .nstore 9 0]) m (fun m1 => m1.R = m.R ∧
      (∀ x, x ≠ 9 → m1.N x = if x = 64 + p then 0 else m.N x)) 2 0 := by
    apply Hoare.block
    refine ⟨rfl, fun x hx => ?_⟩
    simp [effs, Op.eff, Function.update_apply, hL.act, e12, hL.z, hx,
      show 0 ≠ 9 by omega]
  refine (Hoare.seq' b1 (T2 := s * (s * (s * 16 + 50) + 20) + 6) (r2 := s * (s * 3))
    (Q := fun m' => Lay s m' ∧ Flags s m' ∧ actm s m' = (actm s m).erase p ∧
      Wm s m' = schurW (Wm s m) (actm s m) p ∧ zm s m' = zm s m ∧ m'.N 14 = c + 1 ∧
      m'.N 15 = m.N 15 ∧ m'.N (64 + s + c) = p ∧
      (∀ t, t < c → m'.N (64 + s + t) = m.N (64 + s + t)))
    (fun m1 h1 => ?_)).mono (fun _ h => h) (by omega) (by omega)
  obtain ⟨R1, N1⟩ := h1
  have L1 : Lay s m1 := hL.congr (fun x hx => by rw [N1 x (by omega), if_neg (by omega)])
  have act1 : actm s m1 = (actm s m).erase p := by
    ext i
    rw [mem_erase, mem_actm, mem_actm, N1 _ (by omega)]
    by_cases h : i = p
    · subst h; simp
    · rw [if_neg (by omega)]
      exact ⟨fun x => ⟨h, x⟩, fun x => x.2⟩
  have f1 : Flags s m1 := by
    intro i hi
    rw [N1 _ (by omega)]
    split_ifs
    · exact Or.inl rfl
    · exact hf i hi
  have f12 : m1.N 12 = p := by rw [N1 12 (by omega), if_neg (by omega), e12]
  have loops := Hoare_schurLoops s p hp m1 L1 f1 f12 (by rw [act1]; simp)
  refine (Hoare.seq' loops (T2 := 3) (r2 := 0) (fun m2 I2 => ?_)).mono (fun _ h => h)
    (by omega) (by omega)
  have L2 := I2.lay L1
  have g12 : m2.N 12 = p := by
    rw [I2.frN 12 (by omega) (by omega) (by omega) (by omega) (by omega), f12]
  have g14 : m2.N 14 = c := by
    rw [I2.frN 14 (by omega) (by omega) (by omega) (by omega) (by omega), N1 14 (by omega),
      if_neg (by omega), e14]
  apply Hoare.block
  have R3 : (effs [.nadd 9 18 14, .nstore 9 12, .nadd 14 14 1] m2).R = m2.R := rfl
  have N3 : ∀ x, x ≠ 9 → (effs [.nadd 9 18 14, .nstore 9 12, .nadd 14 14 1] m2).N x
      = if x = 14 then c + 1 else if x = 64 + s + c then p else m2.N x := by
    intro x hx
    have a1 : 14 ≠ 64 + s + c := by omega
    have a2 : 1 ≠ 64 + s + c := by omega
    have a3 : 12 ≠ 64 + s + c := by omega
    simp [effs, Op.eff, Function.update_apply, L2.piv, g12, g14, L2.o, hx, a1, a2]
  generalize effs [.nadd 9 18 14, .nstore 9 12, .nadd 14 14 1] m2 = m3 at R3 N3 ⊢
  have L3 : Lay s m3 := L2.congr (fun x hx => by
    rw [N3 x (by omega), if_neg (by omega), if_neg (by omega)])
  have flag3 : ∀ i, i < s → m3.N (64 + i) = m1.N (64 + i) := by
    intro i hi
    rw [N3 _ (by omega), if_neg (by omega), if_neg (by omega),
      I2.frN _ (by omega) (by omega) (by omega) (by omega) (by omega)]
  have act3 : actm s m3 = (actm s m).erase p := by
    rw [← act1]
    unfold actm
    refine filter_congr (fun i hi => ?_)
    rw [flag3 i (mem_range.mp hi)]
  have w8 : ∀ a b : ℕ, 8 ≤ wbs s + a * s + b := fun a b => by simp only [wbs]; omega
  refine ⟨L3, ?_, act3, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [flag3 i hi]; exact f1 i hi
  · funext i j
    unfold schurW
    rw [← act1]
    by_cases h : i < s ∧ j < s
    · obtain ⟨hi, hj⟩ := h
      rw [Wm_eq hi hj, R3]
      split_ifs with d
      · rw [I2.done i j hi hj d, R1, Wm_eq hi hj, Wm_eq hi hp, Wm_eq hp hj, Wm_eq hp hp]
      · rw [I2.todo i j hi hj d, R1, Wm_eq hi hj]
    · have : ¬ (i ∈ actm s m1 ∧ j ∈ actm s m1) :=
        fun d => h ⟨(mem_actm.mp d.1).1, (mem_actm.mp d.2).1⟩
      rw [if_neg this]
      unfold Wm
      rw [if_neg h, if_neg h]
  · funext j
    unfold zm
    split_ifs
    · have h8 : 8 ≤ zbs s + j := by simp only [zbs, wbs]; omega
      rw [R3, I2.out _ h8 (Or.inr (by simp only [zbs]; omega)), R1]
    · rfl
  · rw [N3 14 (by omega), if_pos rfl]
  · rw [N3 15 (by omega), if_neg (by omega), if_neg (by omega),
      I2.frN 15 (by omega) (by omega) (by omega) (by omega) (by omega), N1 15 (by omega),
      if_neg (by omega)]
  · rw [N3 _ (by omega), if_neg (by omega), if_pos rfl]
  · intro t ht
    rw [N3 _ (by omega), if_neg (by omega), if_neg (by omega),
      I2.frN _ (by omega) (by omega) (by omega) (by omega) (by omega), N1 _ (by omega),
      if_neg (by omega)]

/-! ### The elimination loop -/

def mainBody : Stmt :=
  .seq (findDiag (.rlt 1 2))
    (.ite (.nlt 0 11) (.seq setUnit (.op (.nconst 15 1)))
      (.seq (findDiag (.rlt 2 1))
        (.ite (.nlt 0 11) schur (.seq findPair (.seq setPair (.op (.nconst 15 1)))))))

def mainLoop : Stmt := .loop (.nlt 15 1) mainBody

structure MInv (s : ℕ) (q : ℕ → ℕ → ℝ) (m : Mem) : Prop where
  lay : Lay s m
  flags : Flags s m
  data : ∃ ps : List ℕ, m.N 14 = ps.length ∧
    (∀ t < ps.length, m.N (64 + s + t) = ps.reverse.getD t 0) ∧ (∀ k ∈ ps, k < s) ∧
    ps.length + (actm s m).card ≤ s ∧ Good s q (Wm s m) (actm s m) ps ∧
    ((m.N 15 = 0 ∧ ∀ j, zm s m j = 0) ∨
      (m.N 15 = 1 ∧ (∀ j, j ∉ actm s m → zm s m j = 0) ∧ qf s (Wm s m) (zm s m) < 0))

def mu (s : ℕ) (m : Mem) : ℕ := (actm s m).card + (1 - m.N 15)

theorem zbs_ge (s j : ℕ) : 8 ≤ zbs s + j := by simp only [zbs, wbs]; omega

theorem zbs_gt (s i j : ℕ) (hi : i < s) (hj : j < s) (k : ℕ) : wbs s + i * s + j ≠ zbs s + k := by
  have := cell_lt hi hj
  simp only [zbs]; omega

/-- Finishing: `z` has just been written and the done flag is set. -/
theorem MInv_finish {s : ℕ} {q : ℕ → ℕ → ℝ} {m m' : Mem} (h : MInv s q m) (h15 : m.N 15 = 0)
    (hN : ∀ x, x = 14 ∨ x < 6 ∨ x = 17 ∨ x = 18 ∨ 64 ≤ x → m'.N x = m.N x)
    (h15' : m'.N 15 = 1)
    (hW : ∀ i j, i < s → j < s → m'.R (wbs s + i * s + j) = m.R (wbs s + i * s + j))
    (y : ℕ → ℝ) (hz : zm s m' = y) (hy : ∀ j, j ∉ actm s m → y j = 0)
    (hneg : qf s (Wm s m) y < 0) :
    MInv s q m' ∧ mu s m' < mu s m := by
  have hA : actm s m' = actm s m := by
    unfold actm
    exact filter_congr (fun i _ => by rw [hN (64 + i) (by omega)])
  have hWm : Wm s m' = Wm s m := by
    funext i j
    unfold Wm
    split_ifs with h
    · exact hW i j h.1 h.2
    · rfl
  obtain ⟨ps, p14, piv, plt, pcard, g, _⟩ := h.data
  refine ⟨⟨h.lay.congr (fun x hx => hN x (by omega)), fun i hi => ?_, ⟨ps, ?_, ?_, plt, ?_, ?_,
    Or.inr ⟨h15', ?_, ?_⟩⟩⟩, ?_⟩
  · rw [hN _ (by omega)]; exact h.flags i hi
  · rw [hN 14 (by omega)]; exact p14
  · intro t ht
    rw [hN _ (by omega)]; exact piv t ht
  · rw [hA]; exact pcard
  · rw [hA, hWm]; exact g
  · rw [hA, hz]; exact hy
  · rw [hWm, hz]; exact hneg
  · unfold mu
    rw [hA, h15, h15']; omega

/-- A search does not disturb the invariant. -/
theorem MInv_search {s : ℕ} {q : ℕ → ℕ → ℝ} {m m' : Mem} (h : MInv s q m) (F : Fr sF m m') :
    MInv s q m' ∧ m'.N 15 = m.N 15 ∧ mu s m' = mu s m := by
  have e : ∀ x, x = 14 ∨ x = 15 ∨ 64 ≤ x → m'.N x = m.N x := fun x hx =>
    F.2 x (by simp [sF]; omega)
  have e15 := e 15 (by omega)
  obtain ⟨ps, p14, piv, plt, pcard, g, st⟩ := h.data
  refine ⟨⟨Fr_lay F h.lay, Fr_flags F h.flags, ⟨ps, ?_, ?_, plt, ?_, ?_, ?_⟩⟩, e15, ?_⟩
  · rw [e 14 (by omega)]; exact p14
  · intro t ht
    rw [e _ (by omega)]; exact piv t ht
  · rw [Fr_actm F]; exact pcard
  · rw [Fr_actm F, Wm_frame F]; exact g
  · rw [Fr_actm F, Wm_frame F, zm_frame F, e15]; exact st
  · unfold mu
    rw [Fr_actm F, e15]

theorem getD_reverse_cons (ps : List ℕ) (p t : ℕ) (ht : t < (p :: ps).length) :
    (p :: ps).reverse.getD t 0 = if t < ps.length then ps.reverse.getD t 0 else p := by
  rw [List.reverse_cons]
  split_ifs with h
  · rw [List.getD_append _ _ _ _ (by simpa using h)]
  · have : t = ps.length := by simp at ht; omega
    subst this
    rw [List.getD_append_right _ _ _ _ (by simp)]
    simp

theorem Hoare_mainBody (s : ℕ) (q : ℕ → ℕ → ℝ) (m : Mem) (h : MInv s q m) (h15 : m.N 15 = 0) :
    Hoare mainBody m (fun m' => MInv s q m' ∧ mu s m' < mu s m)
      (3 * (s * (s * (s * 4 + 43) + 30) + 20) + s * (s * (s * 16 + 50) + 20) + 100)
      (s * 2 + s * (s * 3)) := by
  have ops : ∀ x : ℕ, x * (x * 2) ≤ x * (x * 3) := fun x =>
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
  have tm : s * (s * 4 + 30) ≤ s * (s * (s * 4 + 43) + 30) := by
    refine Nat.mul_le_mul_left _ ?_
    rcases Nat.eq_zero_or_pos s with h | h
    · subst h; omega
    · have : s * 4 ≤ s * (s * 4 + 43) := Nat.mul_le_mul_left _ (by omega)
      omega
  have tm2 : s * (s * (s * 4 + 43) + 6) ≤ s * (s * (s * 4 + 43) + 30) :=
    Nat.mul_le_mul_left _ (by omega)
  have d1 := Hoare_findDiag s (.rlt 1 2) (fun x => x < 0)
    (fun m h => by simp [Cond.holds, h]) m h.lay h.flags
  refine (Hoare.seq' d1
    (T2 := 2 * (s * (s * (s * 4 + 43) + 30) + 20) + s * (s * (s * 16 + 50) + 20) + 60)
    (r2 := s + s * (s * 3)) (Q := fun m' => MInv s q m' ∧ mu s m' < mu s m)
    (fun m1 h1 => ?_)).mono (fun _ h => h) (by omega) (by simp [Cond.cost]; omega)
  obtain ⟨F1, P1⟩ := h1
  obtain ⟨I1, e15, mu1⟩ := MInv_search h F1
  rw [h15] at e15
  have L1 := I1.lay
  rw [← mu1]
  refine (Hoare.ite
    (T := 2 * (s * (s * (s * 4 + 43) + 30) + 20) + s * (s * (s * 16 + 50) + 20) + 50)
    (r := s + s * (s * 3)) ?_ ?_).mono (fun _ h => h) (by omega) (by simp [Cond.cost])
  · intro hc
    simp only [Cond.holds, L1.z] at hc
    rcases P1 with ⟨_, kA, neg⟩ | ⟨z, _⟩
    swap
    · omega
    rw [← Fr_actm F1] at kA
    rw [← Wm_frame F1] at neg
    have hk : m1.N 12 < s := (mem_actm.mp kA).1
    refine (Hoare.seq' (Hoare_setUnit s m1 L1 (m1.N 12) rfl) (T2 := 1) (r2 := 0)
      (Q := fun m' => MInv s q m' ∧ mu s m' < mu s m1)
      (fun m2 h2 => ?_)).mono (fun _ h => h) (by omega) (by omega)
    obtain ⟨N2, R2⟩ := h2
    apply Hoare.op
    simp only [Op.eff]
    refine MInv_finish I1 e15 (fun x hx => ?_) (by simp) (fun i j hi hj => ?_)
      (Function.update (fun _ => 0) (m1.N 12) 1) ?_ (fun j hj => ?_) ?_
    · show Function.update m2.N 15 1 x = m1.N x
      rw [Function.update_of_ne (by omega), N2 x (by omega)]
    · show m2.R _ = _
      rw [R2 _ (by simp only [wbs]; omega), if_neg (zbs_gt s i j hi hj _)]
    · funext j
      obtain ⟨ps, _, _, _, _, _, st⟩ := I1.data
      have z0 : ∀ j, zm s m1 j = 0 := by
        rcases st with ⟨_, z⟩ | ⟨z, _⟩
        · exact z
        · omega
      unfold zm
      show (if j < s then m2.R (zbs s + j) else 0) = _
      rw [Function.update_apply]
      by_cases hj : j < s
      · rw [if_pos hj, R2 _ (zbs_ge _ _)]
        by_cases e : j = m1.N 12
        · rw [if_pos (by rw [e]), if_pos e]
        · rw [if_neg (by omega), if_neg e]
          have := z0 j
          rwa [zm, if_pos hj] at this
      · rw [if_neg hj, if_neg (by omega)]
    · rw [Function.update_of_ne (fun (e : j = m1.N 12) => hj (e ▸ kA))]
    · rw [qf_single s _ _ hk]
      simpa using neg
  · intro hc
    simp only [Cond.holds, L1.z] at hc
    have none1 : ∀ i ∈ actm s m1, ¬ Wm s m1 i i < 0 := by
      rcases P1 with ⟨a, _⟩ | ⟨_, b⟩
      · omega
      · rw [Fr_actm F1, Wm_frame F1]; exact b
    have d2 := Hoare_findDiag s (.rlt 2 1) (fun x => 0 < x)
      (fun m h => by simp [Cond.holds, h]) m1 L1 I1.flags
    refine (Hoare.seq' d2
      (T2 := (s * (s * (s * 4 + 43) + 30) + 20) + s * (s * (s * 16 + 50) + 20) + 30)
      (r2 := s * (s * 3))
      (Q := fun m' => (MInv s q m' ∧ mu s m' < mu s m1) ∧ m'.N 0 < m'.N 1)
      (fun m2 h2 => ?_)).mono (fun _ h => h) (by omega) (by simp [Cond.cost])
    obtain ⟨F2, P2⟩ := h2
    obtain ⟨I2, f15, mu2⟩ := MInv_search I1 F2
    rw [e15] at f15
    have L2 := I2.lay
    rw [← mu2]
    have jmp : ∀ m' : Mem, MInv s q m' ∧ mu s m' < mu s m2 →
        (MInv s q m' ∧ mu s m' < mu s m2) ∧ m'.N 0 < m'.N 1 :=
      fun m' h => ⟨h, by rw [h.1.lay.z, h.1.lay.o]; omega⟩
    refine (Hoare.ite
      (T := (s * (s * (s * 4 + 43) + 30) + 20) + s * (s * (s * 16 + 50) + 20) + 25)
      (r := s * (s * 3)) ?_ ?_).mono (fun _ h => h) (by omega) (by simp [Cond.cost])
    · intro hc2
      simp only [Cond.holds, L2.z] at hc2
      rcases P2 with ⟨_, kA, pos⟩ | ⟨z, _⟩
      swap
      · omega
      rw [← Fr_actm F2] at kA
      rw [← Wm_frame F2] at pos
      obtain ⟨ps, p14, piv, plt, pcard, g, st⟩ := I2.data
      have hk : m2.N 12 < s := (mem_actm.mp kA).1
      refine (Hoare_schur s (m2.N 12) ps.length m2 L2 I2.flags rfl kA p14).mono
        (fun m3 h3 => jmp _ ?_) (by omega) le_rfl
      obtain ⟨L3, f3, a3, w3, z3, c3, d3, piv3, keep3⟩ := h3
      have hcard : ((actm s m2).erase (m2.N 12)).card + 1 = (actm s m2).card :=
        card_erase_add_one kA
      refine ⟨⟨L3, f3, ⟨m2.N 12 :: ps, by simpa using c3, ?_, ?_, ?_, ?_, ?_⟩⟩, ?_⟩
      · intro t ht
        rw [getD_reverse_cons ps _ t ht]
        split_ifs with hh
        · rw [keep3 t hh]; exact piv t hh
        · have : t = ps.length := by simp at ht; omega
          rw [this]; exact piv3
      · intro k hk'
        rcases List.mem_cons.mp hk' with h | h
        · rw [h]; exact hk
        · exact plt k h
      · rw [a3]; simp only [List.length_cons]; omega
      · rw [a3, w3]; exact g.schur kA pos
      · rcases st with ⟨a, z⟩ | ⟨a, _⟩
        · exact Or.inl ⟨by rw [d3]; exact a, by rw [z3]; exact z⟩
        · omega
      · unfold mu
        rw [a3, d3]; omega
    · intro hc2
      simp only [Cond.holds, L2.z] at hc2
      have none2 : ∀ i ∈ actm s m2, ¬ 0 < Wm s m2 i i := by
        rcases P2 with ⟨a, _⟩ | ⟨_, b⟩
        · omega
        · rw [Fr_actm F2, Wm_frame F2]; exact b
      have diag : ∀ i ∈ actm s m2, Wm s m2 i i = 0 := by
        intro i hi
        refine le_antisymm (not_lt.mp (none2 i hi)) (not_lt.mp ?_)
        rw [Wm_frame F2]
        rw [Fr_actm F2] at hi
        exact none1 i hi
      refine (Hoare.seq' (Hoare_findPair s m2 L2 I2.flags) (T2 := 25) (r2 := 0)
        (Q := fun m' => (MInv s q m' ∧ mu s m' < mu s m2) ∧ m'.N 0 < m'.N 1)
        (fun m3 h3 => ?_)).mono (fun _ h => ⟨h, h.2⟩) (by omega) (by have := ops s; omega)
      obtain ⟨F3, P3⟩ := h3
      obtain ⟨I3, g15, mu3⟩ := MInv_search I2 F3
      rw [f15] at g15
      have L3 := I3.lay
      rw [← mu3]
      obtain ⟨ps, p14, piv, plt, pcard, g, st⟩ := I3.data
      have diag3 : ∀ i ∈ actm s m3, Wm s m3 i i = 0 := by
        rw [Fr_actm F3, Wm_frame F3]; exact diag
      rcases P3 with ⟨_, jA, kA, sg⟩ | ⟨_, allz⟩
      swap
      · rw [← Fr_actm F3, ← Wm_frame F3] at allz
        exact (g.not_all_zero allz).elim
      rw [← Fr_actm F3] at jA kA
      rw [← Wm_frame F3] at sg
      have hj : m3.N 12 < s := (mem_actm.mp jA).1
      have hk : m3.N 13 < s := (mem_actm.mp kA).1
      have hjk : m3.N 12 ≠ m3.N 13 := by
        intro e
        rw [← e] at sg
        rw [diag3 _ jA] at sg
        rcases sg with ⟨_, h⟩ | ⟨_, h⟩ <;> exact lt_irrefl _ h
      refine (Hoare.seq' (Hoare_setPair s m3 L3 _ _ rfl rfl) (T2 := 1) (r2 := 0)
        (Q := fun m' => (MInv s q m' ∧ mu s m' < mu s m3) ∧ m'.N 0 < m'.N 1)
        (fun m4 h4 => ?_)).mono (fun _ h => h) (by omega) (by omega)
      obtain ⟨N4, R4⟩ := h4
      apply Hoare.op
      simp only [Op.eff]
      have fin : MInv s q ⟨m4.R, Function.update m4.N 15 1⟩ ∧
          mu s ⟨m4.R, Function.update m4.N 15 1⟩ < mu s m3 := by
        refine MInv_finish I3 g15 (fun x hx => ?_) (by simp) (fun i j hi hj => ?_)
          (Function.update (Function.update (fun _ => 0) (m3.N 12) 1) (m3.N 13)
            (if 0 < m3.N 19 then -1 else 1)) ?_ (fun j hj' => ?_) ?_
        · show Function.update m4.N 15 1 x = m3.N x
          rw [Function.update_of_ne (by omega), N4 x (by omega)]
        · show m4.R _ = _
          rw [R4 _ (by simp only [wbs]; omega), if_neg (zbs_gt s i j hi hj _),
            if_neg (zbs_gt s i j hi hj _)]
        · funext j
          have z0 : ∀ j, zm s m3 j = 0 := by
            rcases st with ⟨_, z⟩ | ⟨z, _⟩
            · exact z
            · omega
          show (if j < s then m4.R (zbs s + j) else 0) = _
          rw [Function.update_apply, Function.update_apply]
          by_cases hj' : j < s
          · rw [if_pos hj', R4 _ (zbs_ge _ _)]
            by_cases e : j = m3.N 13
            · rw [if_pos (by rw [e]), if_pos e]
            · rw [if_neg (by omega), if_neg e]
              by_cases e' : j = m3.N 12
              · rw [if_pos (by rw [e']), if_pos e']
              · rw [if_neg (by omega), if_neg e']
                have := z0 j
                rwa [zm, if_pos hj'] at this
          · rw [if_neg hj', if_neg (by omega), if_neg (by omega)]
        · rw [Function.update_of_ne (fun (e : j = m3.N 13) => hj' (e ▸ kA)),
            Function.update_of_ne (fun (e : j = m3.N 12) => hj' (e ▸ jA))]
        · rw [qf_pair s _ _ _ hj hk hjk, diag3 _ jA, diag3 _ kA,
            g.sym _ kA _ jA]
          rcases sg with ⟨a, b⟩ | ⟨a, b⟩
          · rw [if_pos (by omega)]; linarith
          · rw [if_neg (by omega)]; linarith
      have z0 := fin.1.lay.z
      have z1 := fin.1.lay.o
      exact ⟨fin, by simp only at z0 z1 ⊢; omega⟩

theorem Hoare_mainLoop (s : ℕ) (q : ℕ → ℕ → ℝ) (m : Mem) (h : MInv s q m) :
    Hoare mainLoop m (fun m' => MInv s q m' ∧ m'.N 15 = 1)
      (mu s m * (3 * (s * (s * (s * 4 + 43) + 30) + 20) + s * (s * (s * 16 + 50) + 20) + 102) + 2)
      (mu s m * (s * 2 + s * (s * 3))) := by
  have L := Hoare.loop (c := .nlt 15 1) (body := mainBody) (I := MInv s q) (μ := mu s)
    (T := 3 * (s * (s * (s * 4 + 43) + 30) + 20) + s * (s * (s * 16 + 50) + 20) + 100)
    (r := s * 2 + s * (s * 3))
    (fun m h => by rw [h.lay.z, h.lay.o]; omega)
    (fun m h hc => by
      simp only [Cond.holds, h.lay.o] at hc
      exact Hoare_mainBody s q m h (by omega))
    m h
  refine L.mono ?_ le_rfl (by simp [Cond.cost])
  rintro m' ⟨I, hc⟩
  refine ⟨I, ?_⟩
  simp only [Cond.holds, I.lay.o] at hc
  obtain ⟨ps, _, _, _, _, _, st⟩ := I.data
  rcases st with ⟨a, _⟩ | ⟨a, _⟩
  · omega
  · exact a

/-! ### Back-substitution -/

def backTerm : Stmt :=
  .seq (addr 4 8 7) (.seq (.op (.rload 1 9))
    (block [.nadd 9 5 7, .rload 2 9, .rmul 1 1 2, .radd 4 4 1]))

def backBody : Stmt :=
  .seq (block [.nsub 14 14 1, .nadd 9 18 14, .nload 8 9, .rconst 4 0])
    (.seq (forN 7 2 backTerm)
      (.seq (addr 4 8 8) (block [.rload 1 9, .rconst 2 0, .rsub 2 2 4, .rdiv 2 2 1,
        .nadd 9 5 8, .rstore 9 2])))

def backLoop : Stmt := .loop (.nlt 0 14) backBody

structure BInv (s : ℕ) (W : ℕ → ℕ → ℝ) (ps : List ℕ) (y : ℕ → ℝ) (m : Mem) : Prop where
  lay : Lay s m
  le : m.N 14 ≤ ps.length
  piv : ∀ t < ps.length, m.N (64 + s + t) = ps.reverse.getD t 0
  hW : Wm s m = W
  hz : zm s m = back s W (ps.take (ps.length - m.N 14)) y

theorem Hoare_backBody (s : ℕ) (W : ℕ → ℕ → ℝ) (ps : List ℕ) (y : ℕ → ℝ)
    (plt : ∀ k ∈ ps, k < s) (m : Mem) (h : BInv s W ps y m) (hpos : 0 < m.N 14) :
    Hoare backBody m (fun m' => BInv s W ps y m' ∧ m'.N 14 < m.N 14)
      (s * (s * 4 + 20) + s * 4 + 30) (s * 2 + 2) := by
  obtain ⟨hL, hle, hpiv, hW, hz⟩ := h
  obtain ⟨c, hc⟩ : ∃ c, m.N 14 = c + 1 := ⟨m.N 14 - 1, by omega⟩
  have hidx : ps.length - c - 1 < ps.length := by omega
  obtain ⟨k, hk⟩ : ∃ k, ps[ps.length - c - 1]'hidx = k := ⟨_, rfl⟩
  have hks : k < s := plt k (hk ▸ List.getElem_mem _)
  have hpk : m.N (64 + s + c) = k := by
    rw [hpiv c (by omega), List.getD_eq_getElem _ _ (by simp; omega), List.getElem_reverse]
    rw [← hk]
    congr 1
    omega
  have htake : ps.take (ps.length - c) = ps.take (ps.length - (c + 1)) ++ [k] := by
    have e : ps.length - c = (ps.length - c - 1) + 1 := by omega
    have e' : ps.length - (c + 1) = ps.length - c - 1 := by omega
    rw [e', e, List.take_succ_eq_append_getElem hidx, hk]
    rfl
  have b1 : Hoare (block [.nsub 14 14 1, .nadd 9 18 14, .nload 8 9, .rconst 4 0]) m
      (fun m1 => m1.R = Function.update m.R 4 0 ∧ m1.N 14 = c ∧ m1.N 8 = k ∧
        ∀ x, x ≠ 8 → x ≠ 9 → x ≠ 14 → m1.N x = m.N x) 4 0 := by
    apply Hoare.block
    refine ⟨by simp [effs, Op.eff], ?_, ?_, fun x a b d => ?_⟩
    · simp [effs, Op.eff, Function.update_apply, hc, hL.o]
    · have a1 : 64 + s + c ≠ 14 := by omega
      have a2 : 64 + s + c ≠ 9 := by omega
      simp [effs, Op.eff, Function.update_apply, hc, hL.o, hL.piv, a1, a2, hpk]
    · simp [effs, Op.eff, Function.update_apply, a, b, d]
  refine (Hoare.seq' b1 (T2 := s * (s * 4 + 20) + s * 4 + 20) (r2 := s * 2 + 2)
    (Q := fun m' => BInv s W ps y m' ∧ m'.N 14 < m.N 14) (fun m1 h1 => ?_)).mono (fun _ h => h)
    (by omega) (by omega)
  obtain ⟨R1, g14, g8, N1⟩ := h1
  have L1 : Lay s m1 := hL.congr (fun x hx => N1 x (by omega) (by omega) (by omega))
  have w8 : ∀ a b : ℕ, 8 ≤ wbs s + a * s + b := fun a b => by simp only [wbs]; omega
  have M := Hoare.forN (i := 7) (n := 2) (K := s) (body := backTerm)
    (I := fun j m2 => Lay s m2 ∧ m2.N 8 = k ∧ m2.N 14 = c ∧
      (∀ x, x ≠ 7 → x ≠ 9 → x ≠ 10 → m2.N x = m1.N x) ∧ (∀ a, 8 ≤ a → m2.R a = m.R a) ∧
      m2.R 4 = ∑ x ∈ range j, W k x * zm s m x)
    (T := s * 4 + 17) (r := 2) (by omega) (by omega) (by omega) m1 L1.z L1.o L1.s2
    ⟨L1.congr (fun x hx => by simp [Mem.setN, Function.update_apply, show x ≠ 7 by omega]),
      by simp [Mem.setN, Function.update_apply, g8], by simp [Mem.setN, Function.update_apply, g14],
      fun x a _ _ => by simp [Mem.setN, Function.update_apply, a],
      fun a ha => by
        show m1.R a = m.R a
        rw [R1, Function.update_of_ne (by omega)],
      by
        show m1.R 4 = _
        rw [R1]; simp⟩
    (fun j hj m2 h2 f7 f2 f0 f1 => by
      obtain ⟨L2, k8, k14, N2, R2, acc⟩ := h2
      unfold backTerm
      refine (Hoare_load' m2 L2 8 7 1 k j (by omega) (by omega) (by omega) k8 f7
        (T := 4) (r := 2) (fun m3 L3 N3 R3 => ?_)).mono (fun _ h => h) (by omega) le_rfl
      apply Hoare.block
      have a7 : m3.N 7 = j := by rw [N3 7 (by omega) (by omega), f7]
      have N4 : ∀ x, x ≠ 9 → (effs [.nadd 9 5 7, .rload 2 9, .rmul 1 1 2, .radd 4 4 1] m3).N x
          = m3.N x := fun x hx => by simp [effs, Op.eff, Function.update_apply, hx]
      have R4 : ∀ a, 8 ≤ a → (effs [.nadd 9 5 7, .rload 2 9, .rmul 1 1 2, .radd 4 4 1] m3).R a
          = m3.R a := fun a ha => by
        simp [effs, Op.eff, Function.update_apply, show a ≠ 1 by omega, show a ≠ 2 by omega,
          show a ≠ 4 by omega]
      have V : (effs [.nadd 9 5 7, .rload 2 9, .rmul 1 1 2, .radd 4 4 1] m3).R 4
          = m3.R 4 + m3.R 1 * m3.R (zbs s + j) := by
        have a1 : zbs s + j ≠ 1 := by have := zbs_ge s j; omega
        simp [effs, Op.eff, Function.update_apply, L3.zb, a7]
      generalize effs [.nadd 9 5 7, .rload 2 9, .rmul 1 1 2, .radd 4 4 1] m3 = m4 at N4 R4 V ⊢
      have N' : ∀ x, x ≠ 9 → x ≠ 10 → m4.N x = m2.N x := fun x a b => by
        rw [N4 x a, N3 x a b]
      have L4 : Lay s m4 := L2.congr (fun x hx => N' x (by omega) (by omega))
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, L4.s2, L4.z, L4.o⟩
      · exact L4.congr (fun x hx => by
          simp [Mem.setN, Function.update_apply, show x ≠ 7 by omega])
      · show Function.update m4.N 7 (j + 1) 8 = k
        rw [Function.update_of_ne (by omega), N' 8 (by omega) (by omega), k8]
      · show Function.update m4.N 7 (j + 1) 14 = c
        rw [Function.update_of_ne (by omega), N' 14 (by omega) (by omega), k14]
      · intro x a b d
        show Function.update m4.N 7 (j + 1) x = m1.N x
        rw [Function.update_of_ne a, N' x b d, N2 x a b d]
      · intro a ha
        show m4.R a = m.R a
        rw [R4 a ha, R3, Function.update_of_ne (by omega), R2 a ha]
      · show m4.R 4 = _
        have e4 : m3.R 4 = m2.R 4 := by rw [R3, Function.update_of_ne (by omega)]
        have e1 : m3.R 1 = W k j := by
          rw [R3, Function.update_self, R2 _ (w8 k j), ← Wm_eq hks hj, hW]
        have ez : m3.R (zbs s + j) = zm s m j := by
          have := zbs_ge s j
          rw [R3, Function.update_of_ne (by omega), R2 _ this, zm, if_pos hj]
        rw [V, e4, e1, ez, acc, sum_range_succ]
      · rw [N' 7 (by omega) (by omega), f7])
  have eT : s * (s * 4 + 17 + 3) = s * (s * 4 + 20) := rfl
  refine (Hoare.seq' M (T2 := s * 4 + 15) (r2 := 2) (fun m2 h2 => ?_)).mono (fun _ h => h)
    (by omega) (by omega)
  obtain ⟨⟨L2, k8, k14, N2, R2, acc⟩, _⟩ := h2
  refine (Hoare.seq' (Hoare_addr m2 L2 4 8 8 (by omega) (by omega) (by omega)) (T2 := 6) (r2 := 2)
    (fun m3 h3 => ?_)).mono (fun _ h => h) (by omega) (by omega)
  obtain ⟨R3, h9, N3⟩ := h3
  rw [L2.wb, k8] at h9
  have L3 : Lay s m3 := L2.congr (fun x hx => N3 x (by omega) (by omega))
  have a8 : m3.N 8 = k := by rw [N3 8 (by omega) (by omega), k8]
  apply Hoare.block
  have N4 : ∀ x, x ≠ 9 → (effs [.rload 1 9, .rconst 2 0, .rsub 2 2 4, .rdiv 2 2 1,
      .nadd 9 5 8, .rstore 9 2] m3).N x = m3.N x := fun x hx => by
    simp [effs, Op.eff, Function.update_apply, hx]
  have R4 : ∀ a, 8 ≤ a → (effs [.rload 1 9, .rconst 2 0, .rsub 2 2 4, .rdiv 2 2 1,
      .nadd 9 5 8, .rstore 9 2] m3).R a
      = if a = zbs s + k then (0 - m3.R 4) / m3.R (m3.N 9) else m3.R a := fun a ha => by
    simp [effs, Op.eff, Function.update_apply, L3.zb, a8, show a ≠ 1 by omega,
      show a ≠ 2 by omega]
  generalize effs [.rload 1 9, .rconst 2 0, .rsub 2 2 4, .rdiv 2 2 1,
      .nadd 9 5 8, .rstore 9 2] m3 = m4 at N4 R4 ⊢
  have V1 : m3.R 4 = ∑ x ∈ range s, W k x * zm s m x := by rw [R3, acc]
  have V2 : m3.R (m3.N 9) = W k k := by
    rw [h9, R3, R2 _ (w8 k k), ← Wm_eq hks hks, hW]
  rw [V1, V2] at R4
  have N' : ∀ x, x ≠ 7 → x ≠ 9 → x ≠ 10 → m4.N x = m1.N x := fun x a b d => by
    rw [N4 x b, N3 x b d, N2 x a b d]
  have n14 : m4.N 14 = c := by rw [N' 14 (by omega) (by omega) (by omega), g14]
  have R34 : ∀ a, 8 ≤ a → a ≠ zbs s + k → m4.R a = m.R a := fun a ha ne => by
    rw [R4 a ha, if_neg ne, R3, R2 a ha]
  refine ⟨⟨L1.congr (fun x hx => N' x (by omega) (by omega) (by omega)), by omega, ?_, ?_, ?_⟩,
    by omega⟩
  · intro t ht
    rw [N' _ (by omega) (by omega) (by omega), N1 _ (by omega) (by omega) (by omega)]
    exact hpiv t ht
  · rw [← hW]
    funext i j
    unfold Wm
    split_ifs with d
    · exact R34 _ (w8 i j) (zbs_gt s i j d.1 d.2 _)
    · rfl
  · rw [n14, htake]
    have : back s W (ps.take (ps.length - (c + 1)) ++ [k]) y
        = bk s W k (back s W (ps.take (ps.length - (c + 1))) y) := by
      simp [back, List.foldl_append]
    rw [this, ← hc, ← hz]
    funext j
    unfold bk
    rw [Function.update_apply]
    show (if j < s then m4.R (zbs s + j) else 0) = _
    by_cases e : j = k
    · rw [if_pos e, if_pos (e ▸ hks), R4 _ (zbs_ge _ _), if_pos (by rw [e])]
    · rw [if_neg e]
      unfold zm
      split_ifs with hj
      · exact R34 _ (zbs_ge _ _) (by omega)
      · rfl

theorem Hoare_backLoop (s : ℕ) (W : ℕ → ℕ → ℝ) (ps : List ℕ) (y : ℕ → ℝ)
    (plt : ∀ k ∈ ps, k < s) (m : Mem) (h : BInv s W ps y m) :
    Hoare backLoop m (fun m' => Lay s m' ∧ zm s m' = back s W ps y)
      (m.N 14 * (s * (s * 4 + 20) + s * 4 + 32) + 2) (m.N 14 * (s * 2 + 2)) := by
  have L := Hoare.loop (c := .nlt 0 14) (body := backBody) (I := BInv s W ps y)
    (μ := fun m => m.N 14) (T := s * (s * 4 + 20) + s * 4 + 30) (r := s * 2 + 2)
    (fun m h => by rw [h.lay.z, h.lay.o]; omega)
    (fun m h hc => by
      simp only [Cond.holds, h.lay.z] at hc
      exact Hoare_backBody s W ps y plt m h hc)
    m h
  refine L.mono ?_ le_rfl (by simp [Cond.cost])
  rintro m' ⟨I, hc⟩
  simp only [Cond.holds, I.lay.z, not_lt, Nat.le_zero] at hc
  refine ⟨I.lay, ?_⟩
  rw [I.hz, hc]
  simp

/-! ### Output -/

def output : Stmt := forN 7 2 (block [.nadd 9 5 7, .rload 0 9, .nadd 9 3 7, .rstore 9 0])

theorem Hoare_output (s : ℕ) (m : Mem) (hL : Lay s m) :
    Hoare output m (fun m' => ∀ j < s, m'.R (1 + s * s + j) = zm s m j) (s * 7 + 3) 0 := by
  have L := Hoare.forN (i := 7) (n := 2) (K := s)
    (body := block [.nadd 9 5 7, .rload 0 9, .nadd 9 3 7, .rstore 9 0])
    (I := fun k m' => Lay s m' ∧ (∀ j < s, m'.R (zbs s + j) = zm s m j) ∧
      (∀ j < k, m'.R (1 + s * s + j) = zm s m j))
    (T := 4) (r := 0) (by omega) (by omega) (by omega) m hL.z hL.o hL.s2
    ⟨hL.congr (fun x hx => by simp [Mem.setN, Function.update_apply, show x ≠ 7 by omega]),
      fun j hj => by
        show m.R _ = _
        rw [zm, if_pos hj],
      fun j h => absurd h (Nat.not_lt_zero _)⟩
    (fun k hk m1 h1 e7 e2 e0 e1 => by
      obtain ⟨L1, z1, o1⟩ := h1
      apply Hoare.block
      have N' : ∀ x, x ≠ 9 → (effs [.nadd 9 5 7, .rload 0 9, .nadd 9 3 7, .rstore 9 0] m1).N x
          = m1.N x := fun x hx => by simp [effs, Op.eff, Function.update_apply, hx]
      have R' : ∀ a, a ≠ 0 → (effs [.nadd 9 5 7, .rload 0 9, .nadd 9 3 7, .rstore 9 0] m1).R a
          = if a = 1 + s * s + k then m1.R (zbs s + k) else m1.R a := fun a ha => by
        simp [effs, Op.eff, Function.update_apply, L1.zb, L1.len, e7, ha]
      generalize effs [.nadd 9 5 7, .rload 0 9, .nadd 9 3 7, .rstore 9 0] m1 = m2 at N' R' ⊢
      have L2 : Lay s m2 := L1.congr (fun x hx => N' x (by omega))
      refine ⟨⟨?_, ?_, ?_⟩, by rw [N' 7 (by omega), e7], L2.s2, L2.z, L2.o⟩
      · exact L2.congr (fun x hx => by
          simp [Mem.setN, Function.update_apply, show x ≠ 7 by omega])
      · intro j hj
        show m2.R (zbs s + j) = _
        have h8 := zbs_ge s j
        have ne : zbs s + j ≠ 1 + s * s + k := by simp only [zbs, wbs]; omega
        rw [R' _ (by omega), if_neg ne]
        exact z1 j hj
      · intro j hj
        show m2.R (1 + s * s + j) = _
        rw [R' _ (by omega)]
        split_ifs with e
        · have : j = k := by omega
          rw [this]; exact z1 k hk
        · exact o1 j (by omega))
  refine L.mono ?_ (by omega) (by simp)
  rintro m' ⟨⟨_, _, o⟩, _⟩
  exact o

/-! ### The whole program -/

def algo : Stmt :=
  .seq (.op (.nconst 1 1)) (.seq detect (.seq setup (.seq copy (.seq initT
    (.seq mainLoop (.seq backLoop output))))))

theorem matToList_getD (s : ℕ) (Q : Matrix (Fin s) (Fin s) ℝ) (i j : Fin s) :
    (matToList Q).getD (i.val * s + j.val) 0 = Q i j := by
  have e : matToList Q = List.ofFn (fun p : Fin (s * s) =>
      Q (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2) := by
    rw [List.ofFn_mul]
    unfold matToList vecToList
    rw [List.flatMap_def, ← List.ofFn_eq_map]
    congr 1
    congr 1
    funext a
    rw [← List.ofFn_eq_map]
    congr 1
    funext b
    have hlt : a.val * s + b.val < s * s := cell_lt a.isLt b.isLt
    have : (⟨a.val * s + b.val, hlt⟩ : Fin (s * s)) = finProdFinEquiv (a, b) := by
      apply Fin.ext
      simp [finProdFinEquiv]
      ring
    rw [this, Equiv.symm_apply_apply]
  have hlt : i.val * s + j.val < s * s := cell_lt i.isLt j.isLt
  rw [e, List.getD_eq_getElem _ _ (by simpa using hlt), List.getElem_ofFn]
  have : (⟨i.val * s + j.val, hlt⟩ : Fin (s * s)) = finProdFinEquiv (i, j) := by
    apply Fin.ext
    simp [finProdFinEquiv]
    ring
  rw [this, Equiv.symm_apply_apply]

/-- A bound on the number of steps of `algo`. -/
def stepBound (s : ℕ) : ℕ :=
  1 + ((4 * s + 30) + ((s * 4 + 20) + ((s * (s * (s * 8 + 33) + 6) + 3) + ((s * 8 + 5) +
    (((s + 1) * (3 * (s * (s * (s * 4 + 43) + 30) + 20) + s * (s * (s * 16 + 50) + 20) + 102) + 2)
      + ((s * (s * (s * 4 + 20) + s * 4 + 32) + 2) + (s * 7 + 3)))))))

/-- A bound on the number of real operations of `algo`. -/
def opBound (s : ℕ) : ℕ :=
  (2 * s + 10) + ((s + 1) * (s * 2 + s * (s * 3)) + s * (s * 2 + 2))

/-- The correctness of `algo` on a memory holding `s` and a symmetric matrix `q` with a negative
value. -/
theorem Hoare_algo (s : ℕ) (hs : 1 ≤ s) (q : ℕ → ℕ → ℝ) (qsym : ∀ i j, q i j = q j i)
    (hneg : ∃ y : ℕ → ℝ, (∀ i, i ∉ range s → y i = 0) ∧ qf s q y < 0)
    (m : Mem) (h0 : m.N 0 = 0) (hR : m.R 0 = s)
    (hin : ∀ i j, i < s → j < s → m.R (1 + i * s + j) = q i j) :
    Hoare algo m (fun m' => ∃ z : ℕ → ℝ, qf s q z < 0 ∧ ∀ j < s, m'.R (1 + s * s + j) = z j)
      (stepBound s) (opBound s) := by
  unfold algo stepBound opBound
  have one : Hoare (.op (.nconst 1 1)) m
      (fun m1 => m1 = ⟨m.R, Function.update m.N 1 1⟩) 1 0 := by
    apply Hoare.op; rfl
  refine (Hoare.seq' one (fun m1 e1 => ?_)).mono (fun _ h => h) le_rfl (Nat.zero_add _).le
  subst e1
  have det := Hoare_detect s hs ⟨m.R, Function.update m.N 1 1⟩ (by simp [h0]) (by simp) hR
  refine Hoare.seq' det (fun m2 h2 => ?_) |>.mono (fun _ h => h) le_rfl le_rfl
  obtain ⟨a0, a1, a2, src⟩ := h2
  refine (Hoare.seq' (Hoare_setup s m2 a0 a1 a2) (fun m3 h3 => ?_)).mono (fun _ h => h) le_rfl
    (Nat.zero_add _).le
  obtain ⟨L3, R3⟩ := h3
  have C3 : CInv s q m3 := by
    refine ⟨L3, fun i j hji hi => ?_⟩
    rw [R3, src i j hji hi]
    exact hin i j hi (lt_of_le_of_lt hji hi)
  refine (Hoare.seq' (Hoare_copy s q qsym m3 C3) (fun m4 h4 => ?_)).mono (fun _ h => h) le_rfl
    (Nat.zero_add _).le
  obtain ⟨L4, W4⟩ := h4
  refine (Hoare.seq' (Hoare_initT s m4 L4) (fun m5 h5 => ?_)).mono (fun _ h => h) le_rfl
    (Nat.zero_add _).le
  obtain ⟨L5, act5, z5, p5, d5, R5⟩ := h5
  have A5 : actm s m5 = range s := by
    unfold actm
    exact filter_true_of_mem (fun i hi => act5 i (mem_range.mp hi))
  have W5 : ∀ i j, i < s → j < s → Wm s m5 i j = q i j := by
    intro i j hi hj
    have := cell_lt hi hj
    rw [Wm_eq hi hj, R5 _ (by simp only [wbs]; omega) (by simp only [zbs]; omega), W4 i j hi hj]
  have qfW : ∀ y, qf s (Wm s m5) y = qf s q y := by
    intro y
    refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
    rw [W5 i j (mem_range.mp hi) (mem_range.mp hj)]
  have I5 : MInv s q m5 := by
    refine ⟨L5, fun i hi => Or.inr (act5 i hi), ⟨[], p5, fun t h => absurd h (Nat.not_lt_zero _),
      fun k h => absurd h (by simp), ?_, ?_, Or.inl ⟨d5, fun j => ?_⟩⟩⟩
    · rw [A5]; simp
    · rw [A5]
      refine ⟨Subset.refl _, ?_, ?_, ?_, fun k h => absurd h (by simp)⟩
      · intro i hi j hj
        rw [W5 i j (mem_range.mp hi) (mem_range.mp hj),
          W5 j i (mem_range.mp hj) (mem_range.mp hi), qsym]
      · obtain ⟨y, hy, hn⟩ := hneg
        exact ⟨y, hy, by rw [qfW]; exact hn⟩
      · intro y _
        rw [qfW]; rfl
    · unfold zm
      split_ifs with h
      · exact z5 j h
      · rfl
  have mu5 : mu s m5 ≤ s + 1 := by
    unfold mu
    rw [A5, d5]; simp
  refine (Hoare.seq' ((Hoare_mainLoop s q m5 I5).mono (fun _ h => h)
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ mu5) _) (Nat.mul_le_mul_right _ mu5))
    (fun m6 h6 => ?_)).mono (fun _ h => h) le_rfl le_rfl
  obtain ⟨I6, d6⟩ := h6
  obtain ⟨ps, p6, piv, plt, pcard, g, st⟩ := I6.data
  rcases st with ⟨a, _⟩ | ⟨_, supp, neg⟩
  · omega
  have B6 : BInv s (Wm s m6) ps (zm s m6) m6 :=
    ⟨I6.lay, p6.le, piv, rfl, by simp [p6, back]⟩
  have p6s : m6.N 14 ≤ s := by omega
  refine (Hoare.seq' ((Hoare_backLoop s _ ps _ plt m6 B6).mono (fun _ h => h)
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ p6s) _) (Nat.mul_le_mul_right _ p6s))
    (fun m7 h7 => ?_)).mono (fun _ h => h) le_rfl (Nat.add_zero _).le
  obtain ⟨L7, z7⟩ := h7
  refine (Hoare_output s m7 L7).mono (fun m8 h8 => ?_) le_rfl le_rfl
  refine ⟨zm s m7, ?_, h8⟩
  rw [z7, g.lift _ supp]
  exact neg

theorem opBound_le (s : ℕ) (hs : 1 ≤ s) : opBound s ≤ 40 * s ^ 3 := by
  unfold opBound
  have h2 : s ≤ s * s := Nat.le_mul_of_pos_left _ hs
  have h3 : s * s ≤ s * s * s := Nat.le_mul_of_pos_right _ hs
  have e : 40 * s ^ 3 = 40 * (s * s * s) := by ring
  have f : (2 * s + 10) + ((s + 1) * (s * 2 + s * (s * 3)) + s * (s * 2 + 2))
      = 3 * (s * s * s) + 7 * (s * s) + 6 * s + 10 := by ring
  rw [e, f]
  omega

end VecBalPoly.Dev.D2

namespace VecBalPoly

open Matrix

theorem chk_lemma_D_2 :
    ∃ P : MatMulTimeLP.Program, Admissible P ∧ ∃ C : ℝ,
      ∀ (s : ℕ) (Q : Matrix (Fin s) (Fin s) ℝ), Q.IsSymm →
        (∃ μ : ℝ, μ < 0 ∧ Module.End.HasEigenvalue (Matrix.toLin' Q) μ) →
        ∀ ω : MatMulTimeLP.Tape, ∃ t : ℕ,
          MatMulTimeLP.HaltsAt P ([(s : ℝ)] ++ MatMulTimeLP.matToList Q) ω t ∧
          (realOps P ([(s : ℝ)] ++ MatMulTimeLP.matToList Q) ω t : ℝ) ≤ C * (s : ℝ) ^ 3 ∧
          MatMulTimeLP.outputAt P ([(s : ℝ)] ++ MatMulTimeLP.matToList Q) ω t s ⬝ᵥ
            (Q *ᵥ MatMulTimeLP.outputAt P ([(s : ℝ)] ++ MatMulTimeLP.matToList Q) ω t s) < 0 := by
  refine ⟨Dev.RAM.prog Dev.D2.algo, Dev.RAM.prog_admissible _, 40, fun s Q hQ hμ ω => ?_⟩
  obtain ⟨μ, hμ, hev⟩ := hμ
  obtain ⟨v, hv⟩ := hev.exists_hasEigenvector
  have hv0 : v ≠ 0 := hv.2
  have hQv : Q *ᵥ v = μ • v := by
    have := hv.apply_eq_smul
    simpa [Matrix.toLin'_apply] using this
  have hs : 1 ≤ s := by
    rcases Nat.eq_zero_or_pos s with h | h
    · subst h
      exact absurd (funext (fun i => Fin.elim0 i)) hv0
    · exact h
  set q : ℕ → ℕ → ℝ := fun i j => if h : i < s ∧ j < s then Q ⟨i, h.1⟩ ⟨j, h.2⟩ else 0 with hq
  have qF : ∀ i j : Fin s, q i.val j.val = Q i j := by
    intro i j
    simp [hq, i.isLt, j.isLt]
  have qsym : ∀ i j, q i j = q j i := by
    intro i j
    by_cases h : i < s ∧ j < s
    · have h' : j < s ∧ i < s := ⟨h.2, h.1⟩
      simp only [hq, dif_pos h, dif_pos h']
      exact (hQ.apply _ _).symm
    · have h' : ¬ (j < s ∧ i < s) := fun x => h ⟨x.2, x.1⟩
      simp [hq, h, h']
  have qform : ∀ y : ℕ → ℝ, Dev.D2.qf s q y
      = (fun i : Fin s => y i.val) ⬝ᵥ (Q *ᵥ fun i : Fin s => y i.val) := by
    intro y
    unfold Dev.D2.qf dotProduct mulVec dotProduct
    rw [← Fin.sum_univ_eq_sum_range
      (fun i => ∑ j ∈ Finset.range s, y i * q i j * y j) s]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Fin.sum_univ_eq_sum_range (fun j => y i.val * q i.val j * y j) s, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [qF]; ring
  have hneg : ∃ y : ℕ → ℝ, (∀ i, i ∉ Finset.range s → y i = 0) ∧ Dev.D2.qf s q y < 0 := by
    refine ⟨fun i => if h : i < s then v ⟨i, h⟩ else 0, fun i hi => ?_, ?_⟩
    · simp only [Finset.mem_range] at hi
      simp [hi]
    · rw [qform]
      have e : (fun i : Fin s => if h : i.val < s then v ⟨i.val, h⟩ else 0) = v := by
        funext i; simp
      rw [e, hQv, dotProduct_smul, smul_eq_mul]
      refine mul_neg_of_neg_of_pos hμ ?_
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hv0
      exact Finset.sum_pos' (fun j _ => mul_self_nonneg _)
        ⟨i, Finset.mem_univ _, mul_self_pos.mpr hi⟩
  set input := [(s : ℝ)] ++ MatMulTimeLP.matToList Q with hinput
  have hin : ∀ i j, i < s → j < s → input.getD (1 + i * s + j) 0 = q i j := by
    intro i j hi hj
    have e : 1 + i * s + j = (i * s + j) + 1 := by omega
    rw [e, hinput, List.singleton_append, List.getD_cons_succ]
    rw [Dev.D2.matToList_getD s Q ⟨i, hi⟩ ⟨j, hj⟩]
    exact (qF ⟨i, hi⟩ ⟨j, hj⟩).symm
  have hlen : input.length = 1 + s * s := by
    simp [hinput, MatMulTimeLP.matToList, MatMulTimeLP.vecToList, List.length_flatMap,
      Function.comp_def]
    omega
  have H := Dev.D2.Hoare_algo s hs q qsym hneg
    ⟨fun i => input.getD i 0, fun _ => 0⟩ rfl (by simp [hinput]) hin
  obtain ⟨t, m', hh, _, hops, hR, _, z, hz, hout⟩ := Dev.RAM.run_program H ω
  refine ⟨t, hh, ?_, ?_⟩
  · have := hops.trans (Dev.D2.opBound_le s hs)
    exact_mod_cast this
  · have e : MatMulTimeLP.outputAt (Dev.RAM.prog Dev.D2.algo) input ω t s
        = fun i : Fin s => z i.val := by
      funext i
      unfold MatMulTimeLP.outputAt
      rw [hR, hlen]
      exact hout i.val i.isLt
    rw [e, ← qform]
    exact hz

end VecBalPoly
end

theorem solution : type_of% @VecBalPoly.chk_lemma_D_2 := @VecBalPoly.chk_lemma_D_2
