-- Prove2me | solution 1 for VecBalPoly.lemma_D_1
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T19:22:23.066074+00:00
-- url     : https://prove2.me/submissions/2b2c1ade-0217-4204-9b13-461d5f82616e

import Mathlib
import Definitions.hex_97.hex_b5.Def_MatMulTimeLP_RealRAM
import Definitions.hex_19.hex_f6.Def_VecBalPoly_Admissible
import Definitions.hex_48.hex_6a.Def_VecBalPoly_realOps
import Definitions.hex_7f.hex_13.Def_VecBalPoly_IsClean
import Definitions.hex_64.hex_0a.Def_VecBalPoly_u
import Definitions.hex_62.hex_3a.Def_VecBalPoly_L
import Definitions.hex_78.hex_4c.Def_VecBalPoly_Phi
import Definitions.hex_6e.hex_4e.Def_VecBalPoly_stateLayout

section
set_option autoImplicit false
set_option linter.all false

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
  | ite c a b iha ihb => intro off; simp [compile, Stmt.size, iha, ihb]; lia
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
        simp [Stmt.size]; lia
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
        simp [Stmt.size]; (clear * - ; omega)
      rw [e] at h3
      simpa using h3
  | @loopF c body m hcond hj =>
      intro off hc
      simp only [compile] at hc
      have h0 := run_cond_false c m hc.head hcond
      have h1 := run_jump m hc.tail.head hj
      have h2 := h0.trans h1
      have e : off + 2 + body.size + 1 = off + (Stmt.loop c body).size := by
        simp [Stmt.size]; lia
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

theorem Hoare.op {o : Op} {m : Mem} {Q : Mem → Prop} (h : Q (o.eff m)) :
    Hoare (.op o) m Q 1 o.cost :=
  ⟨_, _, _, Exec.op o m, le_rfl, le_rfl, h⟩

theorem Hoare.seq {a b : Stmt} {m : Mem} {Q : Mem → Prop} {T1 T2 r1 r2 : ℕ}
    (h : Hoare a m (fun m1 => Hoare b m1 Q T2 r2) T1 r1) :
    Hoare (.seq a b) m Q (T1 + T2) (r1 + r2) := by
  obtain ⟨m1, t1, k1, he1, ht1, hk1, m2, t2, k2, he2, ht2, hk2, hq⟩ := h
  exact ⟨m2, _, _, Exec.seq he1 he2, by lia, by lia, hq⟩

/-- Sequencing with an intermediate assertion. -/
theorem Hoare.seq' {a b : Stmt} {m : Mem} {M Q : Mem → Prop} {T1 T2 r1 r2 : ℕ}
    (h1 : Hoare a m M T1 r1) (h2 : ∀ m1, M m1 → Hoare b m1 Q T2 r2) :
    Hoare (.seq a b) m Q (T1 + T2) (r1 + r2) :=
  Hoare.seq (h1.mono h2 le_rfl le_rfl)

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
          exact ⟨⟨h31, hc, a2, a3, a4⟩, by lia⟩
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
      rw [e]; (clear * - this; omega)
    · have : (K - m1.N i) * r ≤ K * r := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      simpa [Cond.cost] using this
  exact (Hoare.seq' (a := .op (.nconst i 0)) hinit hloop).mono (fun _ h => h) (by (clear * - ; omega)) (by (clear * - ; omega))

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
    (show 1 + (m.N b * (1 + 3) + 3) ≤ _ by lia) (show 0 + m.N b * 0 ≤ _ by simp)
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
set_option linter.all false

namespace VecBalPoly.Dev.Static

open Matrix VecBalPoly

variable {m n : ℕ}

/-! ### Generic facts on quadratic forms restricted to a coordinate set -/

/-- unit vectors supported on `V` -/
def sph (V : Finset (Fin n)) : Set (Fin n → ℝ) :=
  {v | (∀ j, j ∉ V → v j = 0) ∧ ∑ j, v j ^ 2 = 1}

lemma isCompact_sph (V : Finset (Fin n)) : IsCompact (sph V) := by
  apply Metric.isCompact_of_isClosed_isBounded
  · have : sph V = (⋂ j, ⋂ _ : j ∉ V, {v : Fin n → ℝ | v j = 0}) ∩
        {v | ∑ j, v j ^ 2 = 1} := by
      ext v; simp [sph]
    rw [this]
    refine IsClosed.inter ?_ ?_
    · exact isClosed_iInter fun j => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply j) continuous_const
    · exact isClosed_eq (by fun_prop) continuous_const
  · refine (Metric.isBounded_closedBall (x := (0 : Fin n → ℝ)) (r := 1)).subset ?_
    intro v hv
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    have h1 : v j ^ 2 ≤ 1 := by
      rw [← hv.2]
      exact Finset.single_le_sum (f := fun k => v k ^ 2) (fun k _ => sq_nonneg _)
        (Finset.mem_univ j)
    rw [Real.norm_eq_abs]
    exact (sq_le_one_iff_abs_le_one _).1 h1

lemma single_mem_sph {V : Finset (Fin n)} {j : Fin n} (hj : j ∈ V) :
    (Pi.single j 1 : Fin n → ℝ) ∈ sph V := by
  refine ⟨fun k hk => ?_, ?_⟩
  · rw [Pi.single_eq_of_ne]; rintro rfl; exact hk hj
  · rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk; simp [Pi.single_eq_of_ne hk]
    · simp

lemma quad_smul (Q : Matrix (Fin n) (Fin n) ℝ) (a : ℝ) (z : Fin n → ℝ) :
    (a • z) ⬝ᵥ (Q *ᵥ (a • z)) = a ^ 2 * (z ⬝ᵥ (Q *ᵥ z)) := by
  rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]; ring

/-- If `vᵀQv ≤ c` on the unit sphere of `V`, then `zᵀQz ≤ c‖z‖²` on all vectors supported on `V`. -/
lemma quad_le_of_sph (Q : Matrix (Fin n) (Fin n) ℝ) (V : Finset (Fin n)) (c : ℝ)
    (h : ∀ v ∈ sph V, v ⬝ᵥ (Q *ᵥ v) ≤ c) (z : Fin n → ℝ) (hz : ∀ j, j ∉ V → z j = 0) :
    z ⬝ᵥ (Q *ᵥ z) ≤ c * ∑ j, z j ^ 2 := by
  set S := ∑ j, z j ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases hS0.eq_or_lt with h0 | hpos
  · have : z = 0 := by
      funext j
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (z k))).1
        (hS ▸ h0.symm) j (Finset.mem_univ j)
      simpa using this
    rw [this, ← h0]; simp
  · set a := (Real.sqrt S)⁻¹ with ha
    have ha2 : a ^ 2 = S⁻¹ := by rw [ha, inv_pow, Real.sq_sqrt hS0]
    have hmem : a • z ∈ sph V := by
      refine ⟨fun j hj => by simp [hz j hj], ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
      rw [← Finset.mul_sum, ← hS, ha2, inv_mul_cancel₀ hpos.ne']
    have := h _ hmem
    rw [quad_smul, ha2, inv_mul_le_iff₀ hpos] at this
    linarith [mul_comm S c]

lemma dot_quad (Q : Matrix (Fin n) (Fin n) ℝ) (x y : Fin n → ℝ) :
    x ⬝ᵥ (Q *ᵥ y) = ∑ j, ∑ k, x j * (Q j k * y k) := by
  simp only [dotProduct, mulVec, Finset.mul_sum]

/-- A form with nonnegative entries on `V × V` has a nonnegative maximiser on the unit sphere. -/
lemma exists_max_nonneg (Q : Matrix (Fin n) (Fin n) ℝ) (V : Finset (Fin n)) (hV : V.Nonempty)
    (hQ : ∀ j ∈ V, ∀ k ∈ V, 0 ≤ Q j k) :
    ∃ v ∈ sph V, (∀ j, 0 ≤ v j) ∧
      ∀ z : Fin n → ℝ, (∀ j, j ∉ V → z j = 0) → z ⬝ᵥ (Q *ᵥ z) ≤ (v ⬝ᵥ (Q *ᵥ v)) * ∑ j, z j ^ 2 := by
  obtain ⟨j0, hj0⟩ := hV
  have hcont : Continuous fun v : Fin n → ℝ => v ⬝ᵥ (Q *ᵥ v) := by
    simp only [dot_quad]; fun_prop
  obtain ⟨v, hv, hmax⟩ := (isCompact_sph V).exists_isMaxOn ⟨_, single_mem_sph hj0⟩
    hcont.continuousOn
  set a : Fin n → ℝ := fun j => |v j| with ha
  have hamem : a ∈ sph V := by
    refine ⟨fun j hj => by simp [ha, hv.1 j hj], ?_⟩
    simp only [ha, sq_abs]; exact hv.2
  have hle : v ⬝ᵥ (Q *ᵥ v) ≤ a ⬝ᵥ (Q *ᵥ a) := by
    rw [dot_quad, dot_quad]
    refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
    by_cases hj : j ∈ V
    · by_cases hk : k ∈ V
      · have h1 : v j * v k ≤ a j * a k := by
          simp only [ha, ← abs_mul]; exact le_abs_self _
        have := mul_le_mul_of_nonneg_left h1 (hQ j hj k hk)
        nlinarith
      · simp [ha, hv.1 k hk]
    · simp [ha, hv.1 j hj]
  refine ⟨a, hamem, fun j => abs_nonneg _, fun z hz => ?_⟩
  exact quad_le_of_sph Q V _ (fun w hw => le_trans (hmax hw) hle) z hz

/-- A maximiser of the Rayleigh quotient of a symmetric form is an eigenvector on `V`. -/
lemma eigen_of_max (Q : Matrix (Fin n) (Fin n) ℝ) (hsym : ∀ j k, Q j k = Q k j)
    (V : Finset (Fin n)) (v : Fin n → ℝ) (hv : v ∈ sph V) (c : ℝ) (hc : v ⬝ᵥ (Q *ᵥ v) = c)
    (hmax : ∀ z : Fin n → ℝ, (∀ j, j ∉ V → z j = 0) → z ⬝ᵥ (Q *ᵥ z) ≤ c * ∑ j, z j ^ 2) :
    ∀ j ∈ V, (Q *ᵥ v) j = c * v j := by
  intro j hj
  set u : Fin n → ℝ := Pi.single j 1 with hu
  have humem := single_mem_sph hj
  have h1 : u ⬝ᵥ (Q *ᵥ v) = (Q *ᵥ v) j := by simp [hu]
  have h2 : v ⬝ᵥ (Q *ᵥ u) = (Q *ᵥ v) j := by
    rw [dotProduct_mulVec]
    have : v ᵥ* Q = Q *ᵥ v := by
      funext k
      simp only [vecMul, mulVec, dotProduct]
      exact Finset.sum_congr rfl fun l _ => by rw [hsym l k, mul_comm]
    rw [this]; simp [hu]
  have h3 : ∑ k, v k * u k = v j := by
    change v ⬝ᵥ u = v j
    simp [hu]
  set a := (Q *ᵥ v) j - c * v j with ha
  set b := u ⬝ᵥ (Q *ᵥ u) - c with hb
  have key : ∀ t : ℝ, 2 * t * a + t ^ 2 * b ≤ 0 := by
    intro t
    have hz : ∀ k, k ∉ V → (v + t • u) k = 0 := fun k hk => by
      have := humem.1 k hk
      simp [hv.1 k hk, hu, this]
    have := hmax _ hz
    have hL : (v + t • u) ⬝ᵥ (Q *ᵥ (v + t • u)) =
        c + 2 * t * (Q *ᵥ v) j + t ^ 2 * (u ⬝ᵥ (Q *ᵥ u)) := by
      simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
        dotProduct_smul, smul_eq_mul, h1, h2, hc]
      ring
    have hR : ∑ k, (v + t • u) k ^ 2 = 1 + 2 * t * v j + t ^ 2 := by
      have : ∀ k, (v + t • u) k ^ 2 = v k ^ 2 + 2 * t * (v k * u k) + t ^ 2 * u k ^ 2 := by
        intro k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [h3, hv.2, hu, humem.2, mul_one]
    rw [hL, hR] at this
    rw [ha, hb]; nlinarith
  have ha0 : a = 0 := by
    set d := |b| + 1 with hd
    have hdpos : 0 < d := by positivity
    have := key (a / d)
    have e : 2 * (a / d) * a + (a / d) ^ 2 * b = a ^ 2 * (2 * d + b) / d ^ 2 := by
      field_simp
    rw [e, div_le_iff₀ (by positivity), zero_mul] at this
    have h4 : 0 < 2 * d + b := by
      have := neg_abs_le b
      have := abs_nonneg b
      rw [hd]; linarith
    have h5 : a ^ 2 ≤ 0 := by
      by_contra h
      push Not at h
      exact absurd this (not_le.2 (mul_pos h h4))
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h5 (sq_nonneg _))
  linarith

/-! ### The matrix `M` -/

open Classical in
/-- medium rows -/
noncomputable def med (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) : Finset (Fin m) :=
  Finset.univ.filter (fun i => IsMedium A st i)

open Classical in
/-- large rows -/
noncomputable def lar (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) : Finset (Fin m) :=
  Finset.univ.filter (fun i => IsLarge A st i)

lemma mem_med (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (i : Fin m) :
    i ∈ med A st ↔ IsMedium A st i := by simp [med]

lemma p_nonneg (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (i : Fin m) (j : Fin n) :
    0 ≤ p A st i j := sq_nonneg _

lemma w_nonneg (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (i : Fin m) (σ : Bool) :
    0 ≤ w A st i σ := by
  unfold w
  have : 0 ≤ st.r i ^ 4 := by positivity
  unfold K
  positivity

lemma eta_nonneg (k : ℕ) : 0 ≤ eta k := by unfold eta K; positivity

lemma eta_pos_of (V : Finset (Fin n)) (hV : V.Nonempty) : 0 < eta n := by
  obtain ⟨j, _⟩ := hV
  have : 0 < n := lt_of_le_of_lt (Nat.zero_le _) j.isLt
  unfold eta K; positivity

lemma W_apply (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (j k : Fin n) :
    W A st j k = ∑ i ∈ med A st, ∑ σ : Bool, w A st i σ * (p A st i j * p A st i k) := by
  unfold W med
  simp only [Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]

lemma B_apply (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (j k : Fin n) :
    B A st j k = (1 / K) * ∑ i ∈ lar A st, if j = k then p A st i j else 0 := by
  unfold B lar
  simp only [Matrix.smul_apply, Matrix.sum_apply, diagonal_apply, smul_eq_mul]

lemma M_apply (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (j k : Fin n) :
    M A st j k = (W A st + B A st) j k + eta n * (oneV st j * oneV st k) := by
  unfold M
  simp only [Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]

lemma N_symm (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (j k : Fin n) :
    (W A st + B A st) j k = (W A st + B A st) k j := by
  simp only [Matrix.add_apply, W_apply, B_apply]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun σ _ => by ring
  · congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : j = k
    · subst h; rfl
    · rw [if_neg h, if_neg (Ne.symm h)]

lemma M_symm (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (j k : Fin n) :
    M A st j k = M A st k j := by
  rw [M_apply, M_apply, N_symm, mul_comm (oneV st j)]

lemma N_nonneg (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (j k : Fin n) :
    0 ≤ (W A st + B A st) j k := by
  simp only [Matrix.add_apply, W_apply, B_apply]
  refine add_nonneg ?_ (mul_nonneg (by unfold K; norm_num) ?_)
  · exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun σ _ =>
      mul_nonneg (w_nonneg ..) (mul_nonneg (p_nonneg ..) (p_nonneg ..))
  · refine Finset.sum_nonneg fun i _ => ?_
    split_ifs
    exacts [p_nonneg .., le_rfl]

lemma eta_le_M (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) {j k : Fin n} (hj : j ∈ st.V)
    (hk : k ∈ st.V) : eta n ≤ M A st j k := by
  rw [M_apply]
  have := N_nonneg A st j k
  simp only [oneV, if_pos hj, if_pos hk, mul_one]
  linarith

lemma dot_vecMulVec (a x : Fin n → ℝ) : x ⬝ᵥ (vecMulVec a a *ᵥ x) = (a ⬝ᵥ x) ^ 2 := by
  have : vecMulVec a a *ᵥ x = (a ⬝ᵥ x) • a := by
    funext j
    simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [this, dotProduct_smul, smul_eq_mul, dotProduct_comm]; ring

lemma quad_W (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (x : Fin n → ℝ) :
    x ⬝ᵥ (W A st *ᵥ x) = ∑ i ∈ med A st, ∑ σ : Bool, w A st i σ * (p A st i ⬝ᵥ x) ^ 2 := by
  unfold W med
  simp only [sum_mulVec, dotProduct_sum, smul_mulVec, dotProduct_smul, smul_eq_mul,
    dot_vecMulVec]

lemma quad_B (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (x : Fin n → ℝ) :
    x ⬝ᵥ (B A st *ᵥ x) = (1 / K) * ∑ i ∈ lar A st, ∑ j, p A st i j * x j ^ 2 := by
  unfold B lar
  simp only [smul_mulVec, dotProduct_smul, sum_mulVec, dotProduct_sum, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [dotProduct, mulVec_diagonal]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma quad_M (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (x : Fin n → ℝ) :
    x ⬝ᵥ (M A st *ᵥ x) =
      x ⬝ᵥ ((W A st + B A st) *ᵥ x) + eta n * (oneV st ⬝ᵥ x) ^ 2 := by
  unfold M
  rw [add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, dot_vecMulVec, smul_eq_mul]

lemma quad_W_nonneg (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (x : Fin n → ℝ) :
    0 ≤ x ⬝ᵥ (W A st *ᵥ x) := by
  rw [quad_W]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun σ _ =>
    mul_nonneg (w_nonneg ..) (sq_nonneg _)

lemma quad_B_nonneg (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (x : Fin n → ℝ) :
    0 ≤ x ⬝ᵥ (B A st *ᵥ x) := by
  rw [quad_B]
  refine mul_nonneg (by unfold K; norm_num) ?_
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (p_nonneg ..) (sq_nonneg _)

lemma quad_M_nonneg (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (x : Fin n → ℝ) :
    0 ≤ x ⬝ᵥ (M A st *ᵥ x) := by
  rw [quad_M, add_mulVec, dotProduct_add]
  have := quad_W_nonneg A st x
  have := quad_B_nonneg A st x
  have := mul_nonneg (eta_nonneg n) (sq_nonneg (oneV st ⬝ᵥ x))
  linarith

/-! ### `L` as the largest Rayleigh value -/

/-- `L` is attained at a nonnegative unit vector and bounds the Rayleigh quotient. -/
theorem exists_L_max (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (hV : st.V.Nonempty) :
    ∃ v ∈ sph st.V, (∀ j, 0 ≤ v j) ∧ v ⬝ᵥ (M A st *ᵥ v) = L A st ∧
      ∀ z : Fin n → ℝ, (∀ j, j ∉ st.V → z j = 0) →
        z ⬝ᵥ (M A st *ᵥ z) ≤ L A st * ∑ j, z j ^ 2 := by
  obtain ⟨v, hv, hv0, hmax⟩ := exists_max_nonneg (M A st) st.V hV
    (fun j hj k hk => le_trans (eta_nonneg n) (eta_le_M A st hj hk))
  have hL : L A st = v ⬝ᵥ (M A st *ᵥ v) := by
    unfold L
    rw [if_neg hV.ne_empty]
    refine IsGreatest.csSup_eq ⟨⟨v, hv.1, hv.2, rfl⟩, ?_⟩
    rintro ρ ⟨z, hz, hz1, rfl⟩
    have := hmax z hz
    rwa [hz1, mul_one] at this
  rw [hL]
  exact ⟨v, hv, hv0, rfl, hmax⟩

/-- Every vector supported on `V` has `zᵀMz ≤ L‖z‖²` (no nonemptiness needed). -/
theorem quad_le_L (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (z : Fin n → ℝ)
    (hz : ∀ j, j ∉ st.V → z j = 0) : z ⬝ᵥ (M A st *ᵥ z) ≤ L A st * ∑ j, z j ^ 2 := by
  rcases st.V.eq_empty_or_nonempty with h | h
  · have : z = 0 := funext fun j => hz j (by simp [h])
    simp [this]
  · obtain ⟨_, _, _, _, hmax⟩ := exists_L_max A st h
    exact hmax z hz

lemma L_nonneg (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) : 0 ≤ L A st := by
  rcases st.V.eq_empty_or_nonempty with h | h
  · simp [L, h]
  · obtain ⟨v, _, _, hv, _⟩ := exists_L_max A st h
    rw [← hv]; exact quad_M_nonneg ..

/-- The top eigenvector of Lemma 4.3: strictly positive on `V`. -/
theorem exists_top (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (hV : st.V.Nonempty) :
    ∃ v : Fin n → ℝ, (∀ j, j ∉ st.V → v j = 0) ∧ ∑ j, v j ^ 2 = 1 ∧
      (∀ j ∈ st.V, 0 < v j) ∧ (∀ j ∈ st.V, (M A st *ᵥ v) j = L A st * v j) := by
  obtain ⟨v, hv, hv0, hval, hmax⟩ := exists_L_max A st hV
  have heig := eigen_of_max (M A st) (M_symm A st) st.V v hv (L A st) hval hmax
  have heta := eta_pos_of st.V hV
  have hex : ∃ k ∈ st.V, 0 < v k := by
    by_contra h
    push Not at h
    have : ∀ k, v k = 0 := fun k => by
      by_cases hk : k ∈ st.V
      · exact le_antisymm (h k hk) (hv0 k)
      · exact hv.1 k hk
    have h1 := hv.2
    simp [this] at h1
  obtain ⟨k0, hk0, hpos⟩ := hex
  refine ⟨v, hv.1, hv.2, fun j hj => ?_, heig⟩
  have h1 : 0 < (M A st *ᵥ v) j := by
    simp only [mulVec, dotProduct]
    refine Finset.sum_pos' (fun k _ => ?_) ⟨k0, Finset.mem_univ _, ?_⟩
    · by_cases hk : k ∈ st.V
      · exact mul_nonneg (le_trans heta.le (eta_le_M A st hj hk)) (hv0 k)
      · simp [hv.1 k hk]
    · exact mul_pos (lt_of_lt_of_le heta (eta_le_M A st hj hk0)) hpos
  rw [heig j hj] at h1
  exact pos_of_mul_pos_right h1 (L_nonneg A st)

lemma dot_eig_supp (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (v z : Fin n → ℝ) (c : ℝ)
    (hz : ∀ j, j ∉ st.V → z j = 0) (hv : ∀ j ∈ st.V, (M A st *ᵥ v) j = c * v j) :
    z ⬝ᵥ (M A st *ᵥ v) = c * (z ⬝ᵥ v) := by
  simp only [dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j ∈ st.V
  · rw [hv j hj]; ring
  · simp [hz j hj]

lemma dot_M_comm (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (x y : Fin n → ℝ) :
    x ⬝ᵥ (M A st *ᵥ y) = y ⬝ᵥ (M A st *ᵥ x) := by
  rw [dotProduct_mulVec, dotProduct_comm]
  congr 1
  funext k
  simp only [vecMul, mulVec, dotProduct]
  exact Finset.sum_congr rfl fun l _ => by rw [M_symm A st l k, mul_comm]

/-- Any eigenvalue (on `V`) with an eigenvector strictly positive on `V` equals `L`. -/
theorem eq_L_of_pos_eigen (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (hV : st.V.Nonempty)
    (v : Fin n → ℝ) (c : ℝ) (hs : ∀ j, j ∉ st.V → v j = 0) (hpos : ∀ j ∈ st.V, 0 < v j)
    (hv : ∀ j ∈ st.V, (M A st *ᵥ v) j = c * v j) : c = L A st := by
  obtain ⟨t, hts, _, htpos, hteig⟩ := exists_top A st hV
  have h1 := dot_eig_supp A st v t c hts hv
  have h2 := dot_eig_supp A st t v (L A st) hs hteig
  rw [dot_M_comm, h2, dotProduct_comm v t] at h1
  have h3 : 0 < t ⬝ᵥ v := by
    obtain ⟨j0, hj0⟩ := hV
    refine Finset.sum_pos' (fun k _ => ?_) ⟨j0, Finset.mem_univ _, mul_pos (htpos _ hj0) (hpos _ hj0)⟩
    by_cases hk : k ∈ st.V
    · exact (mul_pos (htpos _ hk) (hpos _ hk)).le
    · simp [hts k hk]
  exact (mul_right_cancel₀ h3.ne' h1).symm

/-- The spectral gap of Lemma 4.3, for any top eigenvector which is positive on `V`. -/
theorem gap (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (hV : st.V.Nonempty)
    (v : Fin n → ℝ) (hs : ∀ j, j ∉ st.V → v j = 0) (hv1 : ∑ j, v j ^ 2 = 1)
    (hpos : ∀ j ∈ st.V, 0 < v j) (hv : ∀ j ∈ st.V, (M A st *ᵥ v) j = L A st * v j)
    (z : Fin n → ℝ) (hz : ∀ j, j ∉ st.V → z j = 0) (hzv : z ⬝ᵥ v = 0) :
    z ⬝ᵥ (M A st *ᵥ z) ≤ (L A st - eta n) * ∑ j, z j ^ 2 := by
  obtain ⟨v0, hv0, hv00, hmax⟩ := exists_max_nonneg (W A st + B A st) st.V hV
    (fun j _ k _ => N_nonneg A st j k)
  set lamN := v0 ⬝ᵥ ((W A st + B A st) *ᵥ v0) with hlam
  have hone : ∀ y : Fin n → ℝ, (∀ j, j ∉ st.V → y j = 0) → oneV st ⬝ᵥ y = ∑ j, y j := by
    intro y hy
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ st.V
    · simp [oneV, hj]
    · simp [oneV, hj, hy j hj]
  have hsum1 : 1 ≤ (∑ j, v0 j) ^ 2 := by
    rw [← hv0.2]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun j _ => hv00 j
  have hLge : lamN + eta n ≤ L A st := by
    have h1 := quad_le_L A st v0 hv0.1
    rw [hv0.2, mul_one, quad_M, hone v0 hv0.1, ← hlam] at h1
    have := mul_le_mul_of_nonneg_left hsum1 (eta_nonneg n)
    linarith
  set a := ∑ j, z j with ha
  set b := -∑ j, v j with hb
  have hbne : b ≠ 0 := by
    obtain ⟨j0, hj0⟩ := hV
    have : 0 < ∑ j, v j := by
      refine Finset.sum_pos' (fun k _ => ?_) ⟨j0, Finset.mem_univ _, hpos _ hj0⟩
      by_cases hk : k ∈ st.V
      · exact (hpos _ hk).le
      · simp [hs k hk]
    rw [hb]; exact neg_ne_zero.2 this.ne'
  set y := a • v + b • z with hy
  have hys : ∀ j, j ∉ st.V → y j = 0 := fun j hj => by simp [hy, hs j hj, hz j hj]
  have hysum : ∑ j, y j = 0 := by
    simp only [hy, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← ha]
    rw [hb]; ring
  have h1 := hmax y hys
  have hyM : y ⬝ᵥ ((W A st + B A st) *ᵥ y) = y ⬝ᵥ (M A st *ᵥ y) := by
    rw [quad_M, hone y hys, hysum]; ring
  have hvv : v ⬝ᵥ (M A st *ᵥ v) = L A st := by
    rw [dot_eig_supp A st v v _ hs hv]
    have : v ⬝ᵥ v = 1 := by rw [← hv1]; simp only [dotProduct, sq]
    rw [this, mul_one]
  have hzMv : z ⬝ᵥ (M A st *ᵥ v) = 0 := by
    rw [dot_eig_supp A st v z _ hz hv, hzv, mul_zero]
  have hvMz : v ⬝ᵥ (M A st *ᵥ z) = 0 := by rw [dot_M_comm, hzMv]
  have hquad : y ⬝ᵥ (M A st *ᵥ y) = a ^ 2 * L A st + b ^ 2 * (z ⬝ᵥ (M A st *ᵥ z)) := by
    simp only [hy, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, hvv, hzMv, hvMz]
    ring
  have hnorm : ∑ j, y j ^ 2 = a ^ 2 + b ^ 2 * ∑ j, z j ^ 2 := by
    have : ∀ k, y k ^ 2 = a ^ 2 * v k ^ 2 + 2 * a * b * (z k * v k) + b ^ 2 * z k ^ 2 := by
      intro k; simp only [hy, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [show (∑ k, z k * v k) = 0 from hzv, hv1]; ring
  rw [hyM, hquad, hnorm] at h1
  have hZ : 0 ≤ ∑ j, z j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h2 : b ^ 2 * (z ⬝ᵥ (M A st *ᵥ z)) ≤ b ^ 2 * (lamN * ∑ j, z j ^ 2) := by
    have : a ^ 2 * lamN ≤ a ^ 2 * L A st :=
      mul_le_mul_of_nonneg_left (by linarith [eta_nonneg n]) (sq_nonneg _)
    nlinarith
  have h3 := le_of_mul_le_mul_left h2 (by positivity)
  exact h3.trans (mul_le_mul_of_nonneg_right (by linarith) hZ)

/-! ### Facts at a clean state -/

lemma sum_p (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (i : Fin m) :
    ∑ j, p A st i j = q A st i := by
  unfold p b q
  rw [← Finset.sum_subset (Finset.subset_univ (st.T i))]
  · exact Finset.sum_congr rfl fun j hj => by rw [if_pos hj]
  · intro j _ hj; rw [if_neg hj]; ring

lemma p_eq_zero (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (i : Fin m) (j : Fin n)
    (hj : j ∉ st.T i) : p A st i j = 0 := by
  simp [p, b, hj]

lemma oneV_supp (st : St m n) : ∀ j, j ∉ st.V → oneV st j = 0 := fun j hj => by
  simp [oneV, hj]

lemma sum_oneV_sq (st : St m n) : ∑ j, oneV st j ^ 2 = st.V.card := by
  have : ∀ j, oneV st j ^ 2 = if j ∈ st.V then 1 else 0 := fun j => by
    unfold oneV; split_ifs <;> norm_num
  simp only [this, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]

lemma q_nonneg (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (i : Fin m) : 0 ≤ q A st i :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

end VecBalPoly.Dev.Static

/-! ### Targets -/

section
open VecBalPoly VecBalPoly.Dev.Static
open Matrix

end

section
open VecBalPoly VecBalPoly.Dev.Static
open Classical

end

section
open VecBalPoly VecBalPoly.Dev.Static
open Matrix

end

section
open VecBalPoly VecBalPoly.Dev.Static
open Matrix

end
end

section
set_option autoImplicit false
set_option linter.all false

namespace VecBalPoly.Dev.Smooth

open Matrix VecBalPoly VecBalPoly.Dev.Static Filter Topology
open scoped ContDiff

variable {m n : ℕ}

/-! ### `max(t,0)^3` is `C²` -/

lemma hasDerivAt_max_pow (k : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => (max t 0) ^ (k + 2)) ((k + 2 : ℕ) * (max x 0) ^ (k + 1)) x := by
  rcases lt_trichotomy x 0 with h | h | h
  · have e : (fun t : ℝ => (max t 0) ^ (k + 2)) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds h] with t ht
      rw [max_eq_right (le_of_lt ht), zero_pow (by lia)]
    rw [max_eq_right h.le, zero_pow (by lia : k + 1 ≠ 0), mul_zero]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq e
  · subst h
    rw [max_self, zero_pow (by lia : k + 1 ≠ 0), mul_zero]
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [zero_add, max_self, zero_pow (by lia : k + 2 ≠ 0), sub_zero, smul_zero]
    refine Asymptotics.IsBigO.trans_isLittleO (g := fun t : ℝ => t ^ (k + 2)) ?_ ?_
    · refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun t => ?_)
      rw [one_mul, norm_pow, norm_pow]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (le_abs_self _) (abs_nonneg _)
    · exact Asymptotics.isLittleO_pow_id (by lia)
  · have e : (fun t : ℝ => (max t 0) ^ (k + 2)) =ᶠ[𝓝 x] fun t => t ^ (k + 2) := by
      filter_upwards [Ioi_mem_nhds h] with t ht
      rw [max_eq_left (le_of_lt ht)]
    rw [max_eq_left h.le]
    exact (hasDerivAt_pow (k + 2) x).congr_of_eventuallyEq e

lemma deriv_max_pow (k : ℕ) :
    deriv (fun t : ℝ => (max t 0) ^ (k + 2)) = fun x => ((k + 2 : ℕ) : ℝ) * (max x 0) ^ (k + 1) :=
  funext fun x => (hasDerivAt_max_pow k x).deriv

lemma contDiff_one_max_sq : ContDiff ℝ 1 (fun t : ℝ => (max t 0) ^ 2) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x => (hasDerivAt_max_pow 0 x).differentiableAt, ?_⟩
  rw [deriv_max_pow 0]
  fun_prop

/-- `t ↦ max(t,0)³` is `C²`. -/
theorem contDiff_max_cube : ContDiff ℝ 2 (fun t : ℝ => (max t 0) ^ 3) := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun x => (hasDerivAt_max_pow 1 x).differentiableAt, by simp, ?_⟩
  rw [deriv_max_pow 1]
  exact contDiff_const.mul contDiff_one_max_sq

/-! ### Smoothness of the entries of `M` -/

lemma contDiff_apply_n (j : Fin n) : ContDiff ℝ ∞ (fun y : Fin n → ℝ => y j) :=
  contDiff_apply ℝ ℝ j

lemma contDiff_u (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (i : Fin m) (σ : Bool) :
    ContDiff ℝ ∞ (fun y : Fin n → ℝ => u A { st with x := y } i σ) := by
  have hd : ContDiff ℝ ∞ (fun y : Fin n → ℝ => st.c i + ∑ j ∈ st.T i, A i j * y j) :=
    contDiff_const.add (ContDiff.sum fun j _ => contDiff_const.mul (contDiff_apply_n j))
  have hG : ContDiff ℝ ∞ (fun y : Fin n → ℝ => ∑ j ∈ st.T i, A i j ^ 2 * (1 - y j ^ 2)) :=
    ContDiff.sum fun j _ => contDiff_const.mul (contDiff_const.sub ((contDiff_apply_n j).pow 2))
  have := ((((contDiff_const (c := sgn σ)).mul hd).sub (contDiff_const (c := 2 * K ^ 3))).div_const
    (st.r i)).add (hG.div_const (2 * st.r i ^ 2))
  exact this.add (contDiff_const (c := 12 * K))

/-- Every entry of `M` is a smooth function of the coloring. -/
theorem contDiff_M (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (j k : Fin n) :
    ContDiff ℝ ∞ (fun y : Fin n → ℝ => M A { st with x := y } j k) := by
  have e : (fun y : Fin n → ℝ => M A { st with x := y } j k) = fun y =>
      (∑ i ∈ med A st, ∑ σ : Bool,
        K ^ 2 / (2 * st.r i ^ 4) * Real.exp (u A { st with x := y } i σ / (2 * K))
          * (p A st i j * p A st i k))
      + B A st j k + eta n * (oneV st j * oneV st k) := by
    funext y
    rw [M_apply, Matrix.add_apply, W_apply]
    rfl
  rw [e]
  refine ((ContDiff.sum fun i _ => ContDiff.sum fun σ _ => ?_).add contDiff_const).add
    contDiff_const
  exact (contDiff_const.mul (Real.contDiff_exp.comp
    ((contDiff_u A st i σ).div_const _))).mul contDiff_const

/-! ### The eigen-system and the inverse function theorem -/

/-- unknowns: coloring, vector, eigenvalue -/
abbrev E (n : ℕ) := (Fin n → ℝ) × ((Fin n → ℝ) × ℝ)

/-- the eigen-system `(y, v, l) ↦ (y, (M_V(y) v − l v ; v off V), ‖v‖²)` -/
noncomputable def sys (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (z : E n) : E n :=
  (z.1, fun j => if j ∈ st.V then
      (∑ k, M A { st with x := z.1 } j k * z.2.1 k) - z.2.2 * z.2.1 j else z.2.1 j,
    ∑ k, z.2.1 k ^ 2)

lemma contDiff_sys (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) : ContDiff ℝ ∞ (sys A st) := by
  have hv : ∀ k : Fin n, ContDiff ℝ ∞ (fun z : E n => z.2.1 k) := fun k =>
    (contDiff_apply_n k).comp (contDiff_fst.comp contDiff_snd)
  refine contDiff_fst.prodMk (ContDiff.prodMk (contDiff_pi.2 fun j => ?_)
    (ContDiff.sum fun k _ => (hv k).pow 2))
  split_ifs
  · refine (ContDiff.sum fun k _ => ?_).sub ((contDiff_snd.comp contDiff_snd).mul (hv j))
    exact ((contDiff_M A st j k).comp contDiff_fst).mul (hv k)
  · exact hv j

lemma sys_fderiv_injective (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (hV : st.V.Nonempty)
    (v : Fin n → ℝ) (hs : ∀ j, j ∉ st.V → v j = 0) (hv1 : ∑ j, v j ^ 2 = 1)
    (hpos : ∀ j ∈ st.V, 0 < v j) (hv : ∀ j ∈ st.V, (M A st *ᵥ v) j = L A st * v j)
    (δ : E n) (hδ : fderiv ℝ (sys A st) (st.x, v, L A st) δ = 0) : δ = 0 := by
  set z0 : E n := (st.x, v, L A st) with hz0
  have hsys : HasFDerivAt (sys A st) (fderiv ℝ (sys A st) z0) z0 :=
    ((contDiff_sys A st).differentiable (by simp) z0).hasFDerivAt
  -- first component
  have h1 : δ.1 = 0 := by
    have h := hsys.fst
    have h' : HasFDerivAt (fun z : E n => (sys A st z).1)
        (ContinuousLinearMap.fst ℝ (Fin n → ℝ) ((Fin n → ℝ) × ℝ)) z0 := hasFDerivAt_fst
    have := congrArg (fun T : E n →L[ℝ] (Fin n → ℝ) => T δ) (h.unique h')
    simp only [ContinuousLinearMap.comp_apply, hδ, map_zero,
      ContinuousLinearMap.coe_fst'] at this
    exact this.symm
  obtain ⟨δy, dv, dl⟩ := δ
  simp only at h1
  subst h1
  -- derivative along the line
  have hline : HasDerivAt (fun t : ℝ => z0 + t • ((0 : Fin n → ℝ), dv, dl))
      ((0 : Fin n → ℝ), dv, dl) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (((0 : Fin n → ℝ), dv, dl) : E n)).const_add z0
  have hcomp : HasDerivAt (fun t : ℝ => sys A st (z0 + t • ((0 : Fin n → ℝ), dv, dl))) 0 0 := by
    have h0 : z0 + (0 : ℝ) • (((0 : Fin n → ℝ), dv, dl) : E n) = z0 := by simp
    have := (h0.symm ▸ hsys : HasFDerivAt (sys A st) (fderiv ℝ (sys A st) z0)
      (z0 + (0 : ℝ) • (((0 : Fin n → ℝ), dv, dl) : E n))).comp_hasDerivAt (0 : ℝ) hline
    rw [hδ] at this
    exact this
  have hcomp2 := hcomp.hasFDerivAt.snd
  have hA : HasDerivAt (fun t : ℝ => (sys A st (z0 + t • ((0 : Fin n → ℝ), dv, dl))).2.1) 0 0 := by
    have := hcomp2.fst.hasDerivAt
    simpa using this
  have hN : HasDerivAt (fun t : ℝ => (sys A st (z0 + t • ((0 : Fin n → ℝ), dv, dl))).2.2) 0 0 := by
    have := hcomp2.snd.hasDerivAt
    simpa using this
  have hlin : ∀ (a b : ℝ), HasDerivAt (fun t : ℝ => a + t * b) b 0 := fun a b => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a
  have hx : ∀ t : ℝ, st.x + t • (0 : Fin n → ℝ) = st.x := fun t => by simp
  -- norm equation
  have hnorm : ∑ k, v k * dv k = 0 := by
    have h' : HasDerivAt (fun t : ℝ => ∑ k, (v k + t * dv k) ^ 2)
        (∑ k, 2 * (v k * dv k)) 0 := by
      refine HasDerivAt.fun_sum fun k _ => ?_
      have := (hlin (v k) (dv k)).fun_pow 2
      refine this.congr_deriv ?_
      simp; ring
    have := h'.unique hN
    rw [← Finset.mul_sum] at this
    linarith
  -- off `V`
  have hoff : ∀ j, j ∉ st.V → dv j = 0 := by
    intro j hj
    have h := hasDerivAt_pi.1 hA j
    have e : (fun t : ℝ => (sys A st (z0 + t • ((0 : Fin n → ℝ), dv, dl))).2.1 j)
        = fun t => v j + t * dv j := by
      funext t
      simp [sys, hj, hz0]
    rw [e] at h
    exact (hlin (v j) (dv j)).unique h
  have hon : ∀ j ∈ st.V, (M A st *ᵥ dv) j - L A st * dv j = dl * v j := by
    intro j hj
    have h := hasDerivAt_pi.1 hA j
    have e : (fun t : ℝ => (sys A st (z0 + t • ((0 : Fin n → ℝ), dv, dl))).2.1 j)
        = fun t => (∑ k, M A st j k * (v k + t * dv k))
            - (L A st + t * dl) * (v j + t * dv j) := by
      funext t
      simp only [sys, hz0, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, hx,
        if_pos hj, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [e] at h
    have h' : HasDerivAt (fun t : ℝ => (∑ k, M A st j k * (v k + t * dv k))
          - (L A st + t * dl) * (v j + t * dv j))
        ((∑ k, M A st j k * dv k) - (dl * v j + L A st * dv j)) 0 := by
      refine (HasDerivAt.fun_sum fun k _ => (hlin (v k) (dv k)).const_mul _).sub ?_
      exact ((hlin (L A st) dl).mul (hlin (v j) (dv j))).congr_deriv (by ring)
    have := h'.unique h
    rw [Pi.zero_apply] at this
    have e2 : (M A st *ᵥ dv) j = ∑ k, M A st j k * dv k := rfl
    rw [e2]; linarith
  have hdvv : dv ⬝ᵥ v = 0 := by
    rw [dotProduct_comm]; exact hnorm
  have hdl : dl = 0 := by
    have h1 : v ⬝ᵥ (M A st *ᵥ dv) = 0 := by
      rw [dot_M_comm, dot_eig_supp A st v dv _ hoff hv, hdvv, mul_zero]
    have h2 : v ⬝ᵥ (M A st *ᵥ dv) = ∑ j, (L A st * (v j * dv j) + dl * v j ^ 2) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j ∈ st.V
      · have := hon j hj
        rw [show (M A st *ᵥ dv) j = L A st * dv j + dl * v j by linarith]; ring
      · simp [hs j hj]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hnorm, hv1] at h2
    linarith
  have heig : ∀ j ∈ st.V, (M A st *ᵥ dv) j = L A st * dv j := fun j hj => by
    have := hon j hj
    rw [hdl, zero_mul] at this
    linarith
  have hg := gap A st hV v hs hv1 hpos hv dv hoff hdvv
  rw [dot_eig_supp A st dv dv _ hoff heig] at hg
  have hsq : dv ⬝ᵥ dv = ∑ j, dv j ^ 2 := by simp only [dotProduct, sq]
  rw [hsq] at hg
  have heta := eta_pos_of st.V hV
  have hZ : 0 ≤ ∑ j, dv j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hZ0 : ∑ j, dv j ^ 2 = 0 := by
    have : eta n * ∑ j, dv j ^ 2 ≤ 0 := by linarith
    exact le_antisymm (nonpos_of_mul_nonpos_right this heta) hZ
  have hdv : dv = 0 := by
    funext j
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (dv k))).1 hZ0 j
      (Finset.mem_univ j)
    simpa using this
  rw [hdv, hdl]; rfl

/-- `L` is smooth in the coloring at the state's own coloring (nonempty active set). -/
theorem contDiffAt_L (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (hV : st.V.Nonempty) :
    ContDiffAt ℝ ∞ (fun y : Fin n → ℝ => L A { st with x := y }) st.x := by
  obtain ⟨v, hs, hv1, hpos, hv⟩ := exists_top A st hV
  set z0 : E n := (st.x, v, L A st) with hz0
  have hsys : HasFDerivAt (sys A st) (fderiv ℝ (sys A st) z0) z0 :=
    ((contDiff_sys A st).differentiable (by simp) z0).hasFDerivAt
  have hinj : Function.Injective (fderiv ℝ (sys A st) z0).toLinearMap := by
    refine (injective_iff_map_eq_zero _).2 fun δ hδ => ?_
    exact sys_fderiv_injective A st hV v hs hv1 hpos hv δ hδ
  set e : E n ≃L[ℝ] E n :=
    (LinearEquiv.ofInjectiveEndo (fderiv ℝ (sys A st) z0).toLinearMap hinj).toContinuousLinearEquiv
    with he
  have hf' : HasFDerivAt (sys A st) (e : E n →L[ℝ] E n) z0 := by
    have : (e : E n →L[ℝ] E n) = fderiv ℝ (sys A st) z0 := by
      exact ContinuousLinearMap.coe_injective rfl
    rw [this]; exact hsys
  have hf : ContDiffAt ℝ ∞ (sys A st) z0 := (contDiff_sys A st).contDiffAt
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set g := hf.localInverse hf' hn with hg
  have hgs : ContDiffAt ℝ ∞ g (sys A st z0) := hf.to_localInverse hf' hn
  have hg0 : g (sys A st z0) = z0 := hf.localInverse_apply_image hf' hn
  have hright : ∀ᶠ w in 𝓝 (sys A st z0), sys A st (g w) = w :=
    (hf.hasStrictFDerivAt' hf' hn).eventually_right_inverse
  have hval : sys A st z0 = (st.x, (0 : Fin n → ℝ), (1 : ℝ)) := by
    refine Prod.ext rfl (Prod.ext (funext fun j => ?_) hv1)
    simp only [sys, hz0, Pi.zero_apply]
    split_ifs with hj
    · have e1 : (∑ k, M A st j k * v k) = (M A st *ᵥ v) j := rfl
      change (∑ k, M A st j k * v k) - L A st * v j = 0
      rw [e1, hv j hj, sub_self]
    · exact hs j hj
  set ι : (Fin n → ℝ) → E n := fun y => (y, (0 : Fin n → ℝ), (1 : ℝ)) with hι
  have hιs : ContDiff ℝ ∞ ι := contDiff_id.prodMk contDiff_const
  have hι0 : ι st.x = sys A st z0 := hval.symm
  have hcomp : ContDiffAt ℝ ∞ (fun y => g (ι y)) st.x :=
    ContDiffAt.comp (g := g) (f := ι) st.x (hι0 ▸ hgs) hιs.contDiffAt
  have hlam : ContDiffAt ℝ ∞ (fun y => (g (ι y)).2.2) st.x := hcomp.snd.snd
  refine hlam.congr_of_eventuallyEq ?_
  have hT : Tendsto ι (𝓝 st.x) (𝓝 (sys A st z0)) := by
    rw [← hι0]; exact hιs.continuous.tendsto _
  have h1 : ∀ᶠ y in 𝓝 st.x, sys A st (g (ι y)) = ι y := hT.eventually hright
  have h2 : ∀ᶠ y in 𝓝 st.x, ∀ j ∈ st.V, 0 < (g (ι y)).2.1 j := by
    have hc : ContinuousAt (fun y => g (ι y)) st.x := hcomp.continuousAt
    have hx0 : g (ι st.x) = z0 := by rw [hι0, hg0]
    rw [eventually_all_finset]
    intro j hj
    have hcj : ContinuousAt (fun y => (g (ι y)).2.1 j) st.x :=
      (continuous_apply j).continuousAt.comp hc.snd.fst
    refine hcj.eventually_const_lt ?_
    show 0 < (g (ι st.x)).2.1 j
    rw [hx0]; exact hpos j hj
  filter_upwards [h1, h2] with y hy1 hy2
  set zz := g (ι y) with hzz
  have hy : zz.1 = y := congrArg Prod.fst hy1
  have heq : ∀ j, (sys A st zz).2.1 j = 0 := fun j => by rw [hy1]; rfl
  have hsupp : ∀ j, j ∉ st.V → zz.2.1 j = 0 := fun j hj => by
    have := heq j
    simpa [sys, hj] using this
  have heig : ∀ j ∈ st.V, (M A { st with x := y } *ᵥ zz.2.1) j = zz.2.2 * zz.2.1 j := by
    intro j hj
    have := heq j
    simp only [sys, if_pos hj, hy] at this
    exact sub_eq_zero.1 this
  exact (eq_L_of_pos_eigen A { st with x := y } hV zz.2.1 zz.2.2 hsupp hy2 heig).symm

/-- `L` is a smooth function of the coloring, for every state (`V, Tᵢ, cᵢ, rᵢ` fixed). -/
theorem contDiff_L_all (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) :
    ContDiff ℝ ∞ (fun y : Fin n → ℝ => L A { st with x := y }) := by
  rcases st.V.eq_empty_or_nonempty with h | h
  · have : (fun y : Fin n → ℝ => L A { st with x := y }) = fun _ => 0 := by
      funext y; simp [L, h]
    rw [this]; exact contDiff_const
  · rw [contDiff_iff_contDiffAt]
    intro y
    exact contDiffAt_L A { st with x := y } h

/-- `Φ(y) = max(L(y) − 1, 0)³ − η‖y‖²` is `C²` (every state). -/
theorem contDiff_phiAt (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) :
    ContDiff ℝ 2 (phiAt A st) := by
  have hL : ContDiff ℝ 2 (fun y : Fin n → ℝ => L A { st with x := y }) :=
    (contDiff_L_all A st).of_le (WithTop.coe_le_coe.2 le_top)
  have h1 := contDiff_max_cube.comp (hL.sub (contDiff_const (c := (1 : ℝ))))
  have h2 : ContDiff ℝ 2 (fun y : Fin n → ℝ => eta n * ∑ j, y j ^ 2) :=
    contDiff_const.mul (ContDiff.sum fun j _ => (contDiff_apply ℝ ℝ j).pow 2)
  exact h1.sub h2

end VecBalPoly.Dev.Smooth
end

section
set_option autoImplicit false
set_option linter.all false

namespace VecBalPoly.Dev.C1

open Matrix VecBalPoly VecBalPoly.Dev.Static VecBalPoly.Dev.Smooth Filter Topology
open scoped ContDiff

variable {m n : ℕ}

/-! ### A smooth top eigenvector -/

/-- Near the state's coloring there is a smooth unit top eigenvector. -/
lemma exists_smooth_eigvec (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (hV : st.V.Nonempty) :
    ∃ vf : (Fin n → ℝ) → (Fin n → ℝ), ContDiffAt ℝ ∞ vf st.x ∧ ∀ᶠ y in 𝓝 st.x,
      (∀ j, j ∉ st.V → vf y j = 0) ∧ ∑ j, vf y j ^ 2 = 1 ∧ (∀ j ∈ st.V, 0 < vf y j) ∧
      (∀ j ∈ st.V, (M A { st with x := y } *ᵥ vf y) j = L A { st with x := y } * vf y j) := by
  obtain ⟨v, hs, hv1, hpos, hv⟩ := exists_top A st hV
  set z0 : E n := (st.x, v, L A st) with hz0
  have hsys : HasFDerivAt (sys A st) (fderiv ℝ (sys A st) z0) z0 :=
    ((contDiff_sys A st).differentiable (by simp) z0).hasFDerivAt
  have hinj : Function.Injective (fderiv ℝ (sys A st) z0).toLinearMap := by
    refine (injective_iff_map_eq_zero _).2 fun δ hδ => ?_
    exact sys_fderiv_injective A st hV v hs hv1 hpos hv δ hδ
  set e : E n ≃L[ℝ] E n :=
    (LinearEquiv.ofInjectiveEndo (fderiv ℝ (sys A st) z0).toLinearMap hinj).toContinuousLinearEquiv
    with he
  have hf' : HasFDerivAt (sys A st) (e : E n →L[ℝ] E n) z0 := by
    have : (e : E n →L[ℝ] E n) = fderiv ℝ (sys A st) z0 := by
      exact ContinuousLinearMap.coe_injective rfl
    rw [this]; exact hsys
  have hf : ContDiffAt ℝ ∞ (sys A st) z0 := (contDiff_sys A st).contDiffAt
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set g := hf.localInverse hf' hn with hg
  have hgs : ContDiffAt ℝ ∞ g (sys A st z0) := hf.to_localInverse hf' hn
  have hg0 : g (sys A st z0) = z0 := hf.localInverse_apply_image hf' hn
  have hright : ∀ᶠ w in 𝓝 (sys A st z0), sys A st (g w) = w :=
    (hf.hasStrictFDerivAt' hf' hn).eventually_right_inverse
  have hval : sys A st z0 = (st.x, (0 : Fin n → ℝ), (1 : ℝ)) := by
    refine Prod.ext rfl (Prod.ext (funext fun j => ?_) hv1)
    simp only [sys, hz0, Pi.zero_apply]
    split_ifs with hj
    · have e1 : (∑ k, M A st j k * v k) = (M A st *ᵥ v) j := rfl
      change (∑ k, M A st j k * v k) - L A st * v j = 0
      rw [e1, hv j hj, sub_self]
    · exact hs j hj
  set ι : (Fin n → ℝ) → E n := fun y => (y, (0 : Fin n → ℝ), (1 : ℝ)) with hι
  have hιs : ContDiff ℝ ∞ ι := contDiff_id.prodMk contDiff_const
  have hι0 : ι st.x = sys A st z0 := hval.symm
  have hcomp : ContDiffAt ℝ ∞ (fun y => g (ι y)) st.x :=
    ContDiffAt.comp (g := g) (f := ι) st.x (hι0 ▸ hgs) hιs.contDiffAt
  refine ⟨fun y => (g (ι y)).2.1, hcomp.snd.fst, ?_⟩
  have hT : Tendsto ι (𝓝 st.x) (𝓝 (sys A st z0)) := by
    rw [← hι0]; exact hιs.continuous.tendsto _
  have h1 : ∀ᶠ y in 𝓝 st.x, sys A st (g (ι y)) = ι y := hT.eventually hright
  have h2 : ∀ᶠ y in 𝓝 st.x, ∀ j ∈ st.V, 0 < (g (ι y)).2.1 j := by
    have hc : ContinuousAt (fun y => g (ι y)) st.x := hcomp.continuousAt
    have hx0 : g (ι st.x) = z0 := by rw [hι0, hg0]
    rw [eventually_all_finset]
    intro j hj
    have hcj : ContinuousAt (fun y => (g (ι y)).2.1 j) st.x :=
      (continuous_apply j).continuousAt.comp hc.snd.fst
    refine hcj.eventually_const_lt ?_
    show 0 < (g (ι st.x)).2.1 j
    rw [hx0]; exact hpos j hj
  filter_upwards [h1, h2] with y hy1 hy2
  set zz := g (ι y) with hzz
  have hy : zz.1 = y := congrArg Prod.fst hy1
  have heq : ∀ j, (sys A st zz).2.1 j = 0 := fun j => by rw [hy1]; rfl
  have hsupp : ∀ j, j ∉ st.V → zz.2.1 j = 0 := fun j hj => by
    have := heq j
    simpa [sys, hj] using this
  have heig : ∀ j ∈ st.V, (M A { st with x := y } *ᵥ zz.2.1) j = zz.2.2 * zz.2.1 j := by
    intro j hj
    have := heq j
    simp only [sys, if_pos hj, hy] at this
    exact sub_eq_zero.1 this
  have hnorm : ∑ j, zz.2.1 j ^ 2 = 1 := congrArg (fun z : E n => z.2.2) hy1
  have hL : zz.2.2 = L A { st with x := y } :=
    eq_L_of_pos_eigen A { st with x := y } hV zz.2.1 zz.2.2 hsupp hy2 heig
  exact ⟨hsupp, hnorm, hy2, fun j hj => by rw [← hL]; exact heig j hj⟩

/-! ### Norms and forms -/

noncomputable def nrm (a : Fin n → ℝ) : ℝ := Real.sqrt (∑ j, a j ^ 2)

lemma nrm_nonneg (a : Fin n → ℝ) : 0 ≤ nrm a := Real.sqrt_nonneg _

lemma nrm_sq (a : Fin n → ℝ) : nrm a ^ 2 = ∑ j, a j ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma dot_self_nrm (a : Fin n → ℝ) : a ⬝ᵥ a = nrm a ^ 2 := by
  rw [nrm_sq]; simp only [dotProduct, sq]

lemma abs_dot_le (a b : Fin n → ℝ) : |a ⬝ᵥ b| ≤ nrm a * nrm b := by
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg (nrm_nonneg _) (nrm_nonneg _))
  rw [mul_pow, nrm_sq, nrm_sq]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b

/-- the bilinear form of a coefficient array -/
def form (X : Fin n → Fin n → ℝ) (a b : Fin n → ℝ) : ℝ := ∑ j, ∑ k, a j * X j k * b k

lemma form_eq (X : Fin n → Fin n → ℝ) (a b : Fin n → ℝ) :
    form X a b = a ⬝ᵥ (Matrix.of X *ᵥ b) := by
  simp only [form, dotProduct, mulVec, Matrix.of_apply, Finset.mul_sum, mul_assoc]

lemma form_symm (X : Fin n → Fin n → ℝ) (hX : ∀ j k, X j k = X k j) (a b : Fin n → ℝ) :
    form X a b = form X b a := by
  unfold form
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by rw [hX]; ring

lemma hasDerivAt_form {X : ℝ → Fin n → Fin n → ℝ} {a b : ℝ → Fin n → ℝ}
    {X' : Fin n → Fin n → ℝ} {a' b' : Fin n → ℝ} {s : ℝ}
    (hX : ∀ j k, HasDerivAt (fun t => X t j k) (X' j k) s)
    (ha : ∀ j, HasDerivAt (fun t => a t j) (a' j) s)
    (hb : ∀ j, HasDerivAt (fun t => b t j) (b' j) s) :
    HasDerivAt (fun t => form (X t) (a t) (b t))
      (form (X s) a' (b s) + form X' (a s) (b s) + form (X s) (a s) b') s := by
  have h : HasDerivAt (fun t => ∑ j, ∑ k, a t j * X t j k * b t k)
      (∑ j, ∑ k, ((a' j * X s j k + a s j * X' j k) * b s k + a s j * X s j k * b' k)) s :=
    HasDerivAt.fun_sum fun j _ => HasDerivAt.fun_sum fun k _ => ((ha j).mul (hX j k)).mul (hb k)
  refine h.congr_deriv ?_
  unfold form
  simp only [add_mul, Finset.sum_add_distrib]

/-! ### Data along the segment -/

section Line

variable (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (k : Fin n → ℝ)

/-- the state at parameter `s` of the segment -/
def stL (s : ℝ) : St m n := { st with x := st.x + s • k }

noncomputable def uL (i : Fin m) (σ : Bool) (s : ℝ) : ℝ := u A (stL st k s) i σ

noncomputable def u1 (i : Fin m) (σ : Bool) (s : ℝ) : ℝ :=
  sgn σ * (∑ j ∈ st.T i, A i j * k j) / st.r i
    - (∑ j ∈ st.T i, A i j ^ 2 * (st.x j + s * k j) * k j) / st.r i ^ 2

lemma hasDerivAt_uL (i : Fin m) (σ : Bool) (s : ℝ) :
    HasDerivAt (uL A st k i σ) (u1 A st k i σ s) s := by
  have hy : ∀ j : Fin n, HasDerivAt (fun t : ℝ => st.x j + t * k j) (k j) s := fun j => by
    simpa using ((hasDerivAt_id s).mul_const (k j)).const_add (st.x j)
  have hd : HasDerivAt (fun t : ℝ => st.c i + ∑ j ∈ st.T i, A i j * (st.x j + t * k j))
      (∑ j ∈ st.T i, A i j * k j) s :=
    (HasDerivAt.fun_sum fun j _ => (hy j).const_mul (A i j)).const_add _
  have hG : HasDerivAt (fun t : ℝ => ∑ j ∈ st.T i, A i j ^ 2 * (1 - (st.x j + t * k j) ^ 2))
      (∑ j ∈ st.T i, A i j ^ 2 * -(2 * (st.x j + s * k j) * k j)) s := by
    refine HasDerivAt.fun_sum fun j _ => ?_
    refine ((((hy j).fun_pow 2).const_sub 1).const_mul (A i j ^ 2)).congr_deriv ?_
    push_cast; ring
  have h := ((((hd.const_mul (sgn σ)).sub_const (2 * K ^ 3)).div_const (st.r i)).add
    (hG.div_const (2 * st.r i ^ 2))).add_const (12 * K)
  refine h.congr_deriv ?_
  have : ∑ j ∈ st.T i, A i j ^ 2 * -(2 * (st.x j + s * k j) * k j)
      = -2 * ∑ j ∈ st.T i, A i j ^ 2 * (st.x j + s * k j) * k j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [this]; unfold u1; ring

/-! ### Bounds on the segment -/

variable (hcl : IsClean A st) (ε : ℝ) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 4)
  (hk : ∑ j, k j ^ 2 ≤ ε ^ 2) (hcube : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ j, |st.x j + s * k j| ≤ 1)

include hcl in
lemma med_facts (i : Fin m) (hi : i ∈ med A st) :
    0 < st.r i ^ 2 ∧ q A st i ≤ st.r i ^ 2 ∧ ∀ j ∈ st.T i, (A i j / st.r i) ^ 2 ≤ 1 / 16 := by
  obtain ⟨_, _, _, hspread, hscale, _⟩ := hcl
  have hmed := (mem_med A st i).1 hi
  obtain ⟨hq1, _, _⟩ := hscale i hmed
  have hr2 : 0 < st.r i ^ 2 := lt_of_lt_of_le hmed.1 hq1
  refine ⟨hr2, hq1, fun j hj => ?_⟩
  have h1 := hspread i j hj
  have hK : (K : ℝ) = 16 := rfl
  rw [hK] at h1
  rw [div_pow, div_le_iff₀ hr2]
  linarith

end Line

/-! ### Derivative bounds for the top eigenvalue -/

section Main

variable (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (k : Fin n → ℝ)

end Main

/-! ### Taylor and assembly -/

end VecBalPoly.Dev.C1

section
open VecBalPoly VecBalPoly.Dev.C1 VecBalPoly.Dev.Smooth

end
end

section
set_option autoImplicit false
set_option linter.all false

namespace VecBalPoly.Dev.D1

open Matrix VecBalPoly VecBalPoly.Dev.Static VecBalPoly.Dev.Smooth VecBalPoly.Dev.C1 Filter Topology
open scoped ContDiff

variable {m n : ℕ}

/-! ### Exponential approximation -/

/-- `((1 - b/2^k)⁻¹)^(2^k)`, an approximation of `exp b` for `b ≤ 0`. -/
noncomputable def eap (k : ℕ) (b : ℝ) : ℝ := ((1 - b / 2 ^ k)⁻¹) ^ (2 ^ k)

lemma pow_ge_two (t : ℝ) (ht : 0 ≤ t) (N : ℕ) :
    1 + N * t + (N : ℝ) * (N - 1) / 2 * t ^ 2 ≤ (1 + t) ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
      have h1 := mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1 + t)
      rw [pow_succ]
      refine le_trans ?_ h1
      have hN : 0 ≤ (N : ℝ) * (N - 1) := by
        rcases Nat.eq_zero_or_pos N with h | h
        · simp [h]
        · have : (1 : ℝ) ≤ N := by exact_mod_cast h
          exact mul_nonneg (by linarith) (by linarith)
      have := mul_nonneg (mul_nonneg hN (sq_nonneg t)) ht
      push_cast
      nlinarith

lemma eap_err (k : ℕ) (hk : 1 ≤ k) (b : ℝ) (hb : b ≤ 0) :
    |eap k b - Real.exp b| ≤ 2 / 2 ^ k := by
  set N : ℕ := 2 ^ k with hN
  have hN2 : 2 ≤ N := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ k := Nat.pow_le_pow_right two_pos hk
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hNpos : (0 : ℝ) < N := by linarith
  have hcast : ((2 : ℝ) ^ k) = (N : ℝ) := by rw [hN]; push_cast; rfl
  obtain ⟨a, ha0, rfl⟩ : ∃ a : ℝ, 0 ≤ a ∧ b = -a := ⟨-b, by linarith, by ring⟩
  have e : eap k (-a) = ((1 + a / N) ^ N)⁻¹ := by
    unfold eap
    rw [← hN, hcast, inv_pow, neg_div, sub_neg_eq_add]
  rw [e, hcast]
  set t := a / (N : ℝ) with ht
  have ht0 : 0 ≤ t := div_nonneg ha0 hNpos.le
  have hat : a = N * t := by rw [ht]; field_simp
  have hPpos : 0 < (1 + t) ^ N := pow_pos (by linarith) _
  -- lower bound
  have hle : (1 + t) ^ N ≤ Real.exp a := by
    have h1 : 1 + t ≤ Real.exp t := by rw [add_comm]; exact Real.add_one_le_exp t
    refine le_trans (pow_le_pow_left₀ (by linarith) h1 N) ?_
    rw [← Real.exp_nat_mul, ← hat]
  have hlow : Real.exp (-a) ≤ ((1 + t) ^ N)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ hPpos hle
  rw [abs_of_nonneg (by linarith)]
  have hquad : 1 + a + a ^ 2 / 4 ≤ (1 + t) ^ N := by
    refine le_trans ?_ (pow_ge_two t ht0 N)
    have h1 : a ^ 2 / 4 ≤ (N : ℝ) * (N - 1) / 2 * t ^ 2 := by
      have : a ^ 2 = (N : ℝ) ^ 2 * t ^ 2 := by rw [hat]; ring
      rw [this]
      have h2 : (N : ℝ) ^ 2 / 4 ≤ (N : ℝ) * (N - 1) / 2 := by nlinarith
      have := mul_le_mul_of_nonneg_right h2 (sq_nonneg t)
      linarith
    rw [← hat]
    linarith
  by_cases hcase : a ^ 2 ≤ 2 * N
  · -- small argument
    have hlog : t - t ^ 2 / 2 ≤ Real.log (1 + t) := by
      have h := Real.le_log_one_add_of_nonneg ht0
      refine le_trans ?_ h
      rw [le_div_iff₀ (by linarith)]
      nlinarith [pow_nonneg ht0 3]
    have h2 : Real.exp (a - a ^ 2 / (2 * N)) ≤ (1 + t) ^ N := by
      have e1 : a - a ^ 2 / (2 * N) = N * (t - t ^ 2 / 2) := by
        rw [hat]; field_simp
      rw [e1]
      have := mul_le_mul_of_nonneg_left hlog hNpos.le
      refine le_trans (Real.exp_le_exp.2 this) ?_
      rw [Real.exp_nat_mul, Real.exp_log (by linarith)]
    have h3 : ((1 + t) ^ N)⁻¹ ≤ Real.exp (-a) * Real.exp (a ^ 2 / (2 * N)) := by
      rw [← Real.exp_add]
      have : -a + a ^ 2 / (2 * N) = -(a - a ^ 2 / (2 * N)) := by ring
      rw [this, Real.exp_neg]
      exact inv_anti₀ (Real.exp_pos _) h2
    set s := a ^ 2 / (2 * (N : ℝ)) with hs
    have hs0 : 0 ≤ s := by positivity
    have hs1 : s ≤ 1 := by rw [hs, div_le_one (by positivity)]; exact hcase
    have h4 : Real.exp s - 1 ≤ 2 * s := by
      have := Real.abs_exp_sub_one_le (x := s) (by rwa [abs_of_nonneg hs0])
      rw [abs_of_nonneg hs0] at this
      exact le_trans (le_abs_self _) this
    have h5 : Real.exp (-a) * a ^ 2 ≤ 2 := by
      have h6 := Real.quadratic_le_exp_of_nonneg ha0
      rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
      linarith
    calc ((1 + t) ^ N)⁻¹ - Real.exp (-a)
        ≤ Real.exp (-a) * (Real.exp s - 1) := by linarith
      _ ≤ Real.exp (-a) * (2 * s) := mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le
      _ = (Real.exp (-a) * a ^ 2) / N := by rw [hs]; field_simp
      _ ≤ 2 / N := div_le_div_of_nonneg_right h5 hNpos.le
  · push Not at hcase
    have h1 : ((1 + t) ^ N)⁻¹ ≤ 2 / N := by
      have h2 : (N : ℝ) / 2 ≤ (1 + t) ^ N := le_trans (by linarith) hquad
      have := inv_anti₀ (by positivity : (0 : ℝ) < N / 2) h2
      rwa [inv_div] at this
    have := (Real.exp_pos (-a)).le
    linarith

/-! ### Bilinear bounds -/

/-- `|aᵀXb| ≤ c‖a‖‖b‖`. -/
def BB (X : Fin n → Fin n → ℝ) (c : ℝ) : Prop := ∀ a b, |form X a b| ≤ c * (nrm a * nrm b)

def app (X : Fin n → Fin n → ℝ) (b : Fin n → ℝ) : Fin n → ℝ := fun a => ∑ c, X a c * b c

lemma form_app (X : Fin n → Fin n → ℝ) (a b : Fin n → ℝ) : form X a b = a ⬝ᵥ app X b := by
  unfold form dotProduct app
  simp only [Finset.mul_sum, mul_assoc]

lemma nrm_le_of_sq (a : Fin n → ℝ) (c : ℝ) (hc : 0 ≤ c) (h : ∑ j, a j ^ 2 ≤ c ^ 2) :
    nrm a ≤ c := by
  unfold nrm
  calc Real.sqrt (∑ j, a j ^ 2) ≤ Real.sqrt (c ^ 2) := Real.sqrt_le_sqrt h
    _ = c := Real.sqrt_sq hc

lemma le_of_sq_le_mul (x c : ℝ) (hx : 0 ≤ x) (hc : 0 ≤ c) (h : x ^ 2 ≤ c * x) : x ≤ c := by
  rcases hx.eq_or_lt with h0 | hpos
  · rwa [← h0]
  · exact le_of_mul_le_mul_right (by rw [← sq]; exact h) hpos

lemma nrm_app_le {X : Fin n → Fin n → ℝ} {c : ℝ} (hX : BB X c) (hc : 0 ≤ c) (b : Fin n → ℝ) :
    nrm (app X b) ≤ c * nrm b := by
  refine le_of_sq_le_mul _ _ (nrm_nonneg _) (mul_nonneg hc (nrm_nonneg _)) ?_
  have h := (le_abs_self _).trans (hX (app X b) b)
  rw [form_app, dot_self_nrm] at h
  linarith

lemma nrm_add_le (a b : Fin n → ℝ) : nrm (a + b) ≤ nrm a + nrm b := by
  refine nrm_le_of_sq _ _ (add_nonneg (nrm_nonneg _) (nrm_nonneg _)) ?_
  have h := (le_abs_self _).trans (abs_dot_le a b)
  have e : ∑ j, (a + b) j ^ 2 = nrm a ^ 2 + 2 * (a ⬝ᵥ b) + nrm b ^ 2 := by
    rw [nrm_sq, nrm_sq]
    unfold dotProduct
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by simp only [Pi.add_apply]; ring
  rw [e]; nlinarith

lemma nrm_smul (c : ℝ) (a : Fin n → ℝ) : nrm (c • a) = |c| * nrm a := by
  unfold nrm
  have : ∑ j, (c • a) j ^ 2 = c ^ 2 * ∑ j, a j ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

lemma app_sub (X : Fin n → Fin n → ℝ) (a b : Fin n → ℝ) : app X (a - b) = app X a - app X b := by
  funext j
  simp only [app, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

lemma form_sub_vec (X : Fin n → Fin n → ℝ) (a b c d : Fin n → ℝ) :
    form X a b - form X c d = form X (a - c) b + form X c (b - d) := by
  simp only [form_app, app_sub, sub_dotProduct, dotProduct_sub]; ring

/-- Changing the matrix and the (unit) vectors of a form. -/
lemma form_pert {X Y : Fin n → Fin n → ℝ} {c δ t : ℝ} (hX : BB X c) (hD : BB (fun a b => Y a b - X a b) δ)
    (hc : 0 ≤ c) (hδ : 0 ≤ δ) (u v : Fin n → ℝ) (hu : nrm u = 1) (hv : nrm v = 1)
    (ht : nrm (u - v) ≤ t) : |form Y u u - form X v v| ≤ δ + 2 * c * t := by
  have e : form Y u u - form X v v
      = form (fun a b => Y a b - X a b) u u + (form X u u - form X v v) := by
    have : form (fun a b => Y a b - X a b) u u = form Y u u - form X u u := by
      unfold form
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [this]; ring
  rw [e, form_sub_vec]
  have h1 := hD u u
  rw [hu, mul_one, mul_one] at h1
  have h2 := hX (u - v) u
  rw [hu, mul_one] at h2
  have h3 := hX v (u - v)
  rw [hv, one_mul] at h3
  have h4 := mul_le_mul_of_nonneg_left ht hc
  refine (abs_add_le _ _).trans ?_
  have := abs_add_le (form X (u - v) u) (form X v (u - v))
  linarith

lemma app_pert {X Y : Fin n → Fin n → ℝ} {c δ t : ℝ} (hX : BB X c) (hD : BB (fun a b => Y a b - X a b) δ)
    (hc : 0 ≤ c) (hδ : 0 ≤ δ) (u v : Fin n → ℝ) (hu : nrm u = 1)
    (ht : nrm (u - v) ≤ t) : nrm (app Y u - app X v) ≤ δ + c * t := by
  have e : app Y u - app X v = app (fun a b => Y a b - X a b) u + app X (u - v) := by
    funext j
    simp only [app, Pi.sub_apply, Pi.add_apply, sub_mul, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [e]
  refine (nrm_add_le _ _).trans ?_
  have h1 := nrm_app_le hD hδ u
  rw [hu, mul_one] at h1
  have h2 := (nrm_app_le hX hc (u - v)).trans (mul_le_mul_of_nonneg_left ht hc)
  linarith

/-- Polarisation: a symmetric form with `0 ≤ Q(z) ≤ c‖z‖²` on a subspace is bounded by `c`. -/
lemma polar (X : Fin n → Fin n → ℝ) (hsym : ∀ j k, X j k = X k j) (c : ℝ)
    (S : Submodule ℝ (Fin n → ℝ))
    (h0 : ∀ z ∈ S, 0 ≤ form X z z) (h1 : ∀ z ∈ S, form X z z ≤ c * nrm z ^ 2)
    (a b : Fin n → ℝ) (ha : a ∈ S) (hb : b ∈ S) : |form X a b| ≤ c * (nrm a * nrm b) := by
  have hexp : ∀ (z w : Fin n → ℝ) (s t : ℝ),
      form X (s • z + t • w) (s • z + t • w)
        = s ^ 2 * form X z z + 2 * s * t * form X z w + t ^ 2 * form X w w := by
    intro z w s t
    have hs := form_symm X hsym w z
    simp only [form_eq] at hs ⊢
    simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, hs]
    ring
  have hnrm : ∀ (z w : Fin n → ℝ) (s t : ℝ), nrm (s • z + t • w) ^ 2
      = s ^ 2 * nrm z ^ 2 + 2 * s * t * (z ⬝ᵥ w) + t ^ 2 * nrm w ^ 2 := by
    intro z w s t
    rw [nrm_sq, nrm_sq, nrm_sq]
    unfold dotProduct
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rcases (nrm_nonneg a).eq_or_lt with hna | hna
  · have : a = 0 := by
      funext j
      have h2 := nrm_sq a
      rw [← hna] at h2
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (a k))).1
        (by rw [← h2]; norm_num) j (Finset.mem_univ j)
      simpa using this
    rw [← hna, this]; simp [form]
  rcases (nrm_nonneg b).eq_or_lt with hnb | hnb
  · have : b = 0 := by
      funext j
      have h2 := nrm_sq b
      rw [← hnb] at h2
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (b k))).1
        (by rw [← h2]; norm_num) j (Finset.mem_univ j)
      simpa using this
    rw [← hnb, this]; simp [form]
  set s := nrm b with hs
  set t := nrm a with ht
  have hp : s • a + t • b ∈ S := S.add_mem (S.smul_mem _ ha) (S.smul_mem _ hb)
  have hm : s • a + (-t) • b ∈ S := S.add_mem (S.smul_mem _ ha) (S.smul_mem _ hb)
  have u1 := h1 _ hp
  have u2 := h1 _ hm
  have l1 := h0 _ hp
  have l2 := h0 _ hm
  rw [hexp, hnrm, ← hs, ← ht] at u1 u2
  rw [hexp] at l1 l2
  have hst : 0 < s * t := mul_pos hnb hna
  have key : ∀ y : ℝ, 4 * s * t * y ≤ 4 * c * (s * t) ^ 2 → y ≤ c * (t * s) := by
    intro y hy
    have : (4 * (s * t)) * y ≤ (4 * (s * t)) * (c * (t * s)) := by nlinarith
    exact le_of_mul_le_mul_left this (by positivity)
  rw [abs_le]
  constructor
  · have := key (-form X a b) (by nlinarith)
    linarith
  · exact key (form X a b) (by nlinarith)

/-! ### The exact data at a state -/

section State

variable (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n)

/-- `∂u_{iσ}/∂y_k` at the coloring `y`. -/
noncomputable def du (y : Fin n → ℝ) (i : Fin m) (σ : Bool) (k : Fin n) : ℝ :=
  sgn σ * b A st i k / st.r i - p A st i k * y k / st.r i ^ 2

noncomputable def wy (y : Fin n → ℝ) (i : Fin m) (σ : Bool) : ℝ := w A { st with x := y } i σ

/-- `∂M/∂y_k`. -/
noncomputable def X1 (y : Fin n → ℝ) (k : Fin n) (a c : Fin n) : ℝ :=
  ∑ i ∈ med A st, ∑ σ : Bool, wy A st y i σ * (du A st y i σ k / 32) * (p A st i a * p A st i c)

noncomputable def c2 (y : Fin n → ℝ) (i : Fin m) (σ : Bool) (j k : Fin n) : ℝ :=
  du A st y i σ j / 32 * (du A st y i σ k / 32)
    - (if j = k then p A st i j / st.r i ^ 2 else 0) / 32

/-- `∂²M/∂y_j∂y_k`. -/
noncomputable def X2 (y : Fin n → ℝ) (j k : Fin n) (a c : Fin n) : ℝ :=
  ∑ i ∈ med A st, ∑ σ : Bool, wy A st y i σ * c2 A st y i σ j k * (p A st i a * p A st i c)

lemma X1_symm (y : Fin n → ℝ) (k a c : Fin n) : X1 A st y k a c = X1 A st y k c a :=
  Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun σ _ => by ring

lemma line_apply (y : Fin n → ℝ) (j a : Fin n) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (y + s • (Pi.single j 1 : Fin n → ℝ)) a)
      ((Pi.single j 1 : Fin n → ℝ) a) t := by
  have := ((hasDerivAt_id t).mul_const ((Pi.single j 1 : Fin n → ℝ) a)).const_add (y a)
  rw [one_mul] at this
  exact this

lemma hasDerivAt_u_line (y : Fin n → ℝ) (j : Fin n) (i : Fin m) (σ : Bool) (t : ℝ) :
    HasDerivAt (fun s : ℝ => u A { st with x := y + s • Pi.single j 1 } i σ)
      (du A st (y + t • Pi.single j 1) i σ j) t := by
  have h := hasDerivAt_uL A { st with x := y } (Pi.single j 1) i σ t
  have e : uL A { st with x := y } (Pi.single j 1) i σ
      = fun s : ℝ => u A { st with x := y + s • Pi.single j 1 } i σ := rfl
  rw [e] at h
  refine h.congr_deriv ?_
  unfold C1.u1 du
  have s1 : (∑ l ∈ st.T i, A i l * (Pi.single j 1 : Fin n → ℝ) l) = b A st i j := by
    simp [VecBalPoly.b, Pi.single_apply]
  have s2 : (∑ l ∈ st.T i, A i l ^ 2 * (y l + t * (Pi.single j 1 : Fin n → ℝ) l)
        * (Pi.single j 1 : Fin n → ℝ) l)
      = p A st i j * (y + t • (Pi.single j 1 : Fin n → ℝ)) j := by
    have : ∀ l, A i l ^ 2 * (y l + t * (Pi.single j 1 : Fin n → ℝ) l)
          * (Pi.single j 1 : Fin n → ℝ) l
        = if l = j then A i j ^ 2 * (y j + t * 1) else 0 := by
      intro l
      by_cases h : l = j
      · subst h; simp
      · rw [if_neg h, Pi.single_eq_of_ne h, mul_zero]
    simp only [this, Finset.sum_ite_eq']
    unfold p VecBalPoly.b
    split_ifs <;> simp
  show sgn σ * (∑ l ∈ st.T i, A i l * (Pi.single j 1 : Fin n → ℝ) l) / st.r i
      - (∑ l ∈ st.T i, A i l ^ 2 * (y l + t * (Pi.single j 1 : Fin n → ℝ) l)
          * (Pi.single j 1 : Fin n → ℝ) l) / st.r i ^ 2 = _
  rw [s1, s2]

lemma hasDerivAt_du_line (y : Fin n → ℝ) (j k : Fin n) (i : Fin m) (σ : Bool) (t : ℝ) :
    HasDerivAt (fun s : ℝ => du A st (y + s • Pi.single j 1) i σ k)
      (-(if j = k then p A st i j / st.r i ^ 2 else 0)) t := by
  unfold du
  have := ((((line_apply y j k t).const_mul (p A st i k)).div_const (st.r i ^ 2))).const_sub
    (sgn σ * b A st i k / st.r i)
  refine this.congr_deriv ?_
  by_cases h : j = k
  · subst h; simp
  · rw [if_neg h, Pi.single_eq_of_ne (Ne.symm h)]; simp

lemma hasDerivAt_wy_line (y : Fin n → ℝ) (j : Fin n) (i : Fin m) (σ : Bool) (t : ℝ) :
    HasDerivAt (fun s : ℝ => wy A st (y + s • Pi.single j 1) i σ)
      (wy A st (y + t • Pi.single j 1) i σ * (du A st (y + t • Pi.single j 1) i σ j / 32)) t := by
  have h := (((hasDerivAt_u_line A st y j i σ t).div_const (2 * K)).exp).const_mul
    (K ^ 2 / (2 * st.r i ^ 4))
  refine h.congr_deriv ?_
  have hK : (2 * K : ℝ) = 32 := by unfold K; norm_num
  unfold wy w
  rw [hK]; ring

lemma hasDerivAt_M_line (y : Fin n → ℝ) (j a c : Fin n) (t : ℝ) :
    HasDerivAt (fun s : ℝ => M A { st with x := y + s • Pi.single j 1 } a c)
      (X1 A st (y + t • Pi.single j 1) j a c) t := by
  have e : (fun s : ℝ => M A { st with x := y + s • Pi.single j 1 } a c) = fun s =>
      (∑ i ∈ med A st, ∑ σ : Bool,
        wy A st (y + s • Pi.single j 1) i σ * (p A st i a * p A st i c))
      + (B A st a c + eta n * (oneV st a * oneV st c)) := by
    funext s
    rw [M_apply, Matrix.add_apply, W_apply, add_assoc]
    rfl
  rw [e]
  refine HasDerivAt.add_const _ ?_
  exact HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun σ _ =>
    (hasDerivAt_wy_line A st y j i σ t).mul_const _

lemma hasDerivAt_X1_line (y : Fin n → ℝ) (j k a c : Fin n) (t : ℝ) :
    HasDerivAt (fun s : ℝ => X1 A st (y + s • Pi.single j 1) k a c)
      (X2 A st (y + t • Pi.single j 1) j k a c) t := by
  refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun σ _ => ?_
  have := ((hasDerivAt_wy_line A st y j i σ t).fun_mul
    ((hasDerivAt_du_line A st y j k i σ t).div_const 32)).mul_const (p A st i a * p A st i c)
  refine this.congr_deriv ?_
  unfold c2; ring

/-! ### Derivatives of the top eigenvalue -/

variable (hV : st.V.Nonempty)

include hV in
/-- Hellmann–Feynman and the second-order formula along coordinate directions. -/
lemma lam_formulas (j k : Fin n) (v : Fin n → ℝ) (hvs : ∀ a, a ∉ st.V → v a = 0)
    (hvn : ∑ a, v a ^ 2 = 1) (hvp : ∀ a ∈ st.V, 0 < v a)
    (hve : ∀ a ∈ st.V, (M A st *ᵥ v) a = L A st * v a) :
    fderiv ℝ (fun y => L A { st with x := y }) st.x (Pi.single k 1)
        = form (X1 A st st.x k) v v ∧
    ∃ v1 : Fin n → ℝ, (∀ a, a ∉ st.V → v1 a = 0) ∧ v ⬝ᵥ v1 = 0 ∧
      (∀ a ∈ st.V, app (X1 A st st.x j) v a + (M A st *ᵥ v1) a
        = form (X1 A st st.x j) v v * v a + L A st * v1 a) ∧
      HasDerivAt (fun t : ℝ => fderiv ℝ (fun y => L A { st with x := y })
          (st.x + t • Pi.single j 1) (Pi.single k 1))
        (form (X2 A st st.x j k) v v + 2 * form (X1 A st st.x k) v1 v) 0 := by
  obtain ⟨vf, hvf, hev⟩ := exists_smooth_eigvec A st hV
  set lam : (Fin n → ℝ) → ℝ := fun y => L A { st with x := y } with hlam
  have hlamd : Differentiable ℝ lam := (contDiff_L_all A st).differentiable (by simp)
  have hline : ∀ (y : Fin n → ℝ) (d : Fin n) (t : ℝ),
      HasDerivAt (fun s : ℝ => y + s • (Pi.single d 1 : Fin n → ℝ)) (Pi.single d 1) t := by
    intro y d t
    have := ((hasDerivAt_id t).smul_const (Pi.single d 1 : Fin n → ℝ)).const_add y
    simpa using this
  -- data near `x`
  have hnear : ∀ᶠ y in 𝓝 st.x, (∀ a, a ∉ st.V → vf y a = 0) ∧ ∑ a, vf y a ^ 2 = 1 ∧
      (∀ a ∈ st.V, 0 < vf y a) ∧
      (∀ a ∈ st.V, (M A { st with x := y } *ᵥ vf y) a = lam y * vf y a) := hev
  have hsm : ∀ᶠ y in 𝓝 st.x, DifferentiableAt ℝ vf y := by
    have h3 : ContDiffAt ℝ 3 vf st.x := hvf.of_le (WithTop.coe_le_coe.2 le_top)
    filter_upwards [h3.eventually (by simp)] with y hy
    exact hy.differentiableAt (by norm_num)
  -- Hellmann–Feynman at every point near `x`
  have HF : ∀ᶠ y in 𝓝 st.x, ∀ d : Fin n,
      fderiv ℝ lam y (Pi.single d 1) = form (X1 A st y d) (vf y) (vf y) := by
    filter_upwards [hnear.eventually_nhds, hsm, hnear] with y hy hyd hy0 d
    set V : ℝ → Fin n → ℝ := fun t => vf (y + t • Pi.single d 1) with hVd
    have h0 : y + (0 : ℝ) • (Pi.single d 1 : Fin n → ℝ) = y := by simp
    have hVD : DifferentiableAt ℝ V 0 := by
      have h1 : DifferentiableAt ℝ vf (y + (0 : ℝ) • Pi.single d 1) := h0.symm ▸ hyd
      exact h1.comp (0 : ℝ) (hline y d 0).differentiableAt
    set V' : Fin n → ℝ := deriv V 0 with hV'
    have hVa : ∀ a, HasDerivAt (fun t => V t a) (V' a) 0 := hasDerivAt_pi.1 hVD.hasDerivAt
    have hT : ∀ᶠ t in 𝓝 (0 : ℝ), (∀ a, a ∉ st.V → V t a = 0) ∧ ∑ a, V t a ^ 2 = 1 ∧
        (∀ a ∈ st.V, 0 < V t a) ∧ (∀ a ∈ st.V,
          (M A { st with x := y + t • Pi.single d 1 } *ᵥ V t) a
            = lam (y + t • Pi.single d 1) * V t a) := by
      have hc : Tendsto (fun t : ℝ => y + t • (Pi.single d 1 : Fin n → ℝ)) (𝓝 0) (𝓝 y) := by
        have := (hline y d 0).continuousAt.tendsto
        rwa [h0] at this
      exact hc.eventually hy
    have hV0 : V 0 = vf y := by simp only [hVd, h0]
    have hsupp' : ∀ a, a ∉ st.V → V' a = 0 := by
      intro a ha
      have : (fun t => V t a) =ᶠ[𝓝 0] fun _ => (0 : ℝ) := by
        filter_upwards [hT] with t ht using ht.1 a ha
      exact (hVa a).unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq this)
    have horth : V 0 ⬝ᵥ V' = 0 := by
      have hL' : HasDerivAt (fun t => ∑ a, V t a ^ 2) (∑ a, 2 * (V 0 a * V' a)) 0 := by
        refine HasDerivAt.fun_sum fun a _ => ?_
        refine ((hVa a).fun_pow 2).congr_deriv ?_
        push_cast; ring
      have heq : (fun t => ∑ a, V t a ^ 2) =ᶠ[𝓝 0] fun _ => (1 : ℝ) := by
        filter_upwards [hT] with t ht using ht.2.1
      have := hL'.unique ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq heq)
      rw [← Finset.mul_sum] at this
      unfold dotProduct
      linarith
    set Mt : ℝ → Fin n → Fin n → ℝ := fun t a c => M A { st with x := y + t • Pi.single d 1 } a c
      with hMt
    have hMd : ∀ a c, HasDerivAt (fun t => Mt t a c) (X1 A st y d a c) 0 := by
      intro a c
      have := hasDerivAt_M_line A st y d a c 0
      rwa [h0] at this
    have hF := hasDerivAt_form (X := Mt) (a := V) (b := V) (s := 0) hMd hVa hVa
    have heq : (fun t : ℝ => lam (y + t • Pi.single d 1)) =ᶠ[𝓝 0] fun t => form (Mt t) (V t) (V t) := by
      filter_upwards [hT] with t ht
      rw [form_app]
      have : V t ⬝ᵥ app (Mt t) (V t) = ∑ a, lam (y + t • Pi.single d 1) * V t a ^ 2 := by
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases ha : a ∈ st.V
        · have e : app (Mt t) (V t) a
              = (M A { st with x := y + t • Pi.single d 1 } *ᵥ V t) a := rfl
          rw [e, ht.2.2.2 a ha]; ring
        · rw [ht.1 a ha]; ring
      rw [this, ← Finset.mul_sum, ht.2.1, mul_one]
    have hlamline : HasDerivAt (fun t : ℝ => lam (y + t • Pi.single d 1))
        (fderiv ℝ lam y (Pi.single d 1)) 0 := by
      have h1 : HasFDerivAt lam (fderiv ℝ lam y) (y + (0 : ℝ) • Pi.single d 1) := by
        rw [h0]; exact (hlamd y).hasFDerivAt
      exact h1.comp_hasDerivAt (0 : ℝ) (hline y d 0)
    have := hlamline.unique (hF.congr_of_eventuallyEq heq)
    rw [this]
    -- the two eigenvector terms vanish
    have hMy : Mt 0 = fun a c => M A { st with x := y } a c := by
      funext a c; simp only [hMt, h0]
    have hz : form (Mt 0) (V 0) V' = 0 := by
      rw [form_symm (Mt 0) (fun a c => M_symm _ _ _ _), form_app]
      have : V' ⬝ᵥ app (Mt 0) (V 0) = lam y * (V 0 ⬝ᵥ V') := by
        unfold dotProduct
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases ha : a ∈ st.V
        · have e : app (Mt 0) (V 0) a = (M A { st with x := y } *ᵥ vf y) a := by
            rw [hMy, hV0]; rfl
          rw [e, hy0.2.2.2 a ha, hV0]; ring
        · rw [hsupp' a ha]; ring
      rw [this, horth, mul_zero]
    have hz' : form (Mt 0) V' (V 0) = 0 := by
      rw [form_symm (Mt 0) (fun a c => M_symm _ _ _ _)]; exact hz
    rw [hz, hz', hV0]; ring
  have h0 : st.x + (0 : ℝ) • (Pi.single j 1 : Fin n → ℝ) = st.x := by simp
  have hvv : vf st.x = v := by
    have h := hnear.self_of_nhds
    have hst : ({ st with x := st.x } : St m n) = st := rfl
    have hlx : lam st.x = L A st := rfl
    rw [hst, hlx] at h
    -- both are positive unit top eigenvectors
    have hz : ∀ a, a ∉ st.V → (vf st.x - (v ⬝ᵥ vf st.x) • v) a = 0 := fun a ha => by
      simp [h.1 a ha, hvs a ha]
    have hvv1 : v ⬝ᵥ v = 1 := by
      rw [← hvn]; simp only [dotProduct, sq]
    have hzv : (vf st.x - (v ⬝ᵥ vf st.x) • v) ⬝ᵥ v = 0 := by
      rw [sub_dotProduct, smul_dotProduct, hvv1, dotProduct_comm (vf st.x) v, smul_eq_mul]; ring
    have hzeig : ∀ a ∈ st.V, (M A st *ᵥ (vf st.x - (v ⬝ᵥ vf st.x) • v)) a
        = L A st * (vf st.x - (v ⬝ᵥ vf st.x) • v) a := by
      intro a ha
      rw [mulVec_sub, mulVec_smul]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h.2.2.2 a ha, hve a ha]
      ring
    have hg := gap A st hV v hvs hvn hvp hve _ hz hzv
    rw [dot_eig_supp A st _ _ _ hz hzeig] at hg
    set z := vf st.x - (v ⬝ᵥ vf st.x) • v with hzdef
    have hsq : z ⬝ᵥ z = ∑ a, z a ^ 2 := by simp only [dotProduct, sq]
    rw [hsq] at hg
    have heta := eta_pos_of st.V hV
    have hZ : 0 ≤ ∑ a, z a ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hZ0 : ∑ a, z a ^ 2 = 0 := by
      have : eta n * ∑ a, z a ^ 2 ≤ 0 := by linarith
      exact le_antisymm (nonpos_of_mul_nonpos_right this heta) hZ
    have hz0 : z = 0 := by
      funext a
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (z k))).1 hZ0 a
        (Finset.mem_univ a)
      simpa using this
    set c := v ⬝ᵥ vf st.x with hc
    have heq : vf st.x = c • v := sub_eq_zero.1 hz0
    have hc2 : c ^ 2 = 1 := by
      have h2 := h.2.1
      rw [heq] at h2
      have : ∑ a, (c • v) a ^ 2 = c ^ 2 * ∑ a, v a ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
      rw [this, hvn, mul_one] at h2
      exact h2
    have hc0 : 0 ≤ c := by
      refine Finset.sum_nonneg fun a _ => ?_
      by_cases ha : a ∈ st.V
      · exact mul_nonneg (hvp a ha).le (h.2.2.1 a ha).le
      · rw [hvs a ha, zero_mul]
    have : c = 1 := by nlinarith
    rw [heq, this, one_smul]
  refine ⟨?_, ?_⟩
  · have := HF.self_of_nhds k
    rwa [hvv] at this
  set V : ℝ → Fin n → ℝ := fun t => vf (st.x + t • Pi.single j 1) with hVd
  have hc : Tendsto (fun t : ℝ => st.x + t • (Pi.single j 1 : Fin n → ℝ)) (𝓝 0) (𝓝 st.x) := by
    have := (hline st.x j 0).continuousAt.tendsto
    rwa [h0] at this
  have hVD : DifferentiableAt ℝ V 0 := by
    have h1 : DifferentiableAt ℝ vf (st.x + (0 : ℝ) • Pi.single j 1) := h0.symm ▸ hsm.self_of_nhds
    exact h1.comp (0 : ℝ) (hline st.x j 0).differentiableAt
  set V' : Fin n → ℝ := deriv V 0 with hV'
  have hVa : ∀ a, HasDerivAt (fun t => V t a) (V' a) 0 := hasDerivAt_pi.1 hVD.hasDerivAt
  have hT := hc.eventually hnear
  have hV0 : V 0 = v := by simp only [hVd, h0, hvv]
  have hsupp' : ∀ a, a ∉ st.V → V' a = 0 := by
    intro a ha
    have : (fun t => V t a) =ᶠ[𝓝 0] fun _ => (0 : ℝ) := by
      filter_upwards [hT] with t ht using ht.1 a ha
    exact (hVa a).unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq this)
  have horth : v ⬝ᵥ V' = 0 := by
    have hL' : HasDerivAt (fun t => ∑ a, V t a ^ 2) (∑ a, 2 * (V 0 a * V' a)) 0 := by
      refine HasDerivAt.fun_sum fun a _ => ?_
      refine ((hVa a).fun_pow 2).congr_deriv ?_
      push_cast; ring
    have heq : (fun t => ∑ a, V t a ^ 2) =ᶠ[𝓝 0] fun _ => (1 : ℝ) := by
      filter_upwards [hT] with t ht using ht.2.1
    have := hL'.unique ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq heq)
    rw [← Finset.mul_sum, hV0] at this
    unfold dotProduct
    linarith
  set Mt : ℝ → Fin n → Fin n → ℝ := fun t a c => M A { st with x := st.x + t • Pi.single j 1 } a c
    with hMt
  have hMd : ∀ a c, HasDerivAt (fun t => Mt t a c) (X1 A st st.x j a c) 0 := by
    intro a c
    have := hasDerivAt_M_line A st st.x j a c 0
    rwa [h0] at this
  have hMy : ∀ a c, Mt 0 a c = M A st a c := by
    intro a c; simp only [hMt, h0]
  have hlamline : HasDerivAt (fun t : ℝ => lam (st.x + t • Pi.single j 1))
      (form (X1 A st st.x j) v v) 0 := by
    have h1 : HasFDerivAt lam (fderiv ℝ lam st.x) (st.x + (0 : ℝ) • Pi.single j 1) := by
      rw [h0]; exact (hlamd st.x).hasFDerivAt
    have := h1.comp_hasDerivAt (0 : ℝ) (hline st.x j 0)
    have e := HF.self_of_nhds j
    rw [hvv] at e
    rw [e] at this
    exact this
  refine ⟨V', hsupp', horth, fun a ha => ?_, ?_⟩
  · have hL' : HasDerivAt (fun t => ∑ c, Mt t a c * V t c)
        (∑ c, (X1 A st st.x j a c * V 0 c + Mt 0 a c * V' c)) 0 :=
      HasDerivAt.fun_sum fun c _ => (hMd a c).mul (hVa c)
    have hR := hlamline.mul (hVa a)
    have heq : (fun t => ∑ c, Mt t a c * V t c)
        =ᶠ[𝓝 0] fun t : ℝ => lam (st.x + t • Pi.single j 1) * V t a := by
      filter_upwards [hT] with t ht using ht.2.2.2 a ha
    have := hL'.unique (hR.congr_of_eventuallyEq heq)
    rw [Finset.sum_add_distrib] at this
    simp only [hMy, hV0, h0] at this
    exact this
  · have hF := hasDerivAt_form (X := fun t => X1 A st (st.x + t • Pi.single j 1) k)
      (a := V) (b := V) (s := 0) (X' := X2 A st st.x j k)
      (fun a c => by
        have := hasDerivAt_X1_line A st st.x j k a c 0
        rwa [h0] at this) hVa hVa
    have heq : (fun t : ℝ => fderiv ℝ lam (st.x + t • Pi.single j 1) (Pi.single k 1))
        =ᶠ[𝓝 0] fun t => form (X1 A st (st.x + t • Pi.single j 1) k) (V t) (V t) := by
      filter_upwards [hc.eventually HF] with t ht using ht k
    refine (hF.congr_of_eventuallyEq heq).congr_deriv ?_
    simp only [h0, hV0]
    rw [form_symm _ (X1_symm A st st.x k) v V']
    ring

/-! ### The potential -/

include hV in
/-- The gradient and the Hessian of `Φ` in terms of the derivatives of the top eigenvalue. -/
lemma phi_formulas (j k : Fin n) (v : Fin n → ℝ) (hvs : ∀ a, a ∉ st.V → v a = 0)
    (hvn : ∑ a, v a ^ 2 = 1) (hvp : ∀ a ∈ st.V, 0 < v a)
    (hve : ∀ a ∈ st.V, (M A st *ᵥ v) a = L A st * v a) :
    fderiv ℝ (phiAt A st) st.x (Pi.single k 1)
        = 3 * (max (L A st - 1) 0) ^ 2 * form (X1 A st st.x k) v v - 2 * eta n * st.x k ∧
    ∃ v1 : Fin n → ℝ, (∀ a, a ∉ st.V → v1 a = 0) ∧ v ⬝ᵥ v1 = 0 ∧
      (∀ a ∈ st.V, app (X1 A st st.x j) v a + (M A st *ᵥ v1) a
        = form (X1 A st st.x j) v v * v a + L A st * v1 a) ∧
      fderiv ℝ (fun y => fderiv ℝ (phiAt A st) y (Pi.single k 1)) st.x (Pi.single j 1)
        = 3 * (max (L A st - 1) 0) ^ 2
            * (form (X2 A st st.x j k) v v + 2 * form (X1 A st st.x k) v1 v)
          + 6 * max (L A st - 1) 0 * form (X1 A st st.x j) v v * form (X1 A st st.x k) v v
          - (if j = k then 2 * eta n else 0) := by
  set lam : (Fin n → ℝ) → ℝ := fun y => L A { st with x := y } with hlam
  have hlamC : ContDiff ℝ ∞ lam := contDiff_L_all A st
  have hlamd : Differentiable ℝ lam := hlamC.differentiable (by simp)
  have hline : ∀ (y : Fin n → ℝ) (d : Fin n) (t : ℝ),
      HasDerivAt (fun s : ℝ => y + s • (Pi.single d 1 : Fin n → ℝ)) (Pi.single d 1) t := by
    intro y d t
    have := ((hasDerivAt_id t).smul_const (Pi.single d 1 : Fin n → ℝ)).const_add y
    simpa using this
  have hphi : Differentiable ℝ (phiAt A st) :=
    (contDiff_phiAt A st).differentiable (by norm_num)
  have hphi' : Differentiable ℝ (fun y => fderiv ℝ (phiAt A st) y (Pi.single k 1)) :=
    (((contDiff_phiAt A st).fderiv_right (m := 1) (by norm_num)).clm_apply
      contDiff_const).differentiable (by norm_num)
  have hcomp : ∀ (f : (Fin n → ℝ) → ℝ), Differentiable ℝ f → ∀ (y : Fin n → ℝ) (d : Fin n),
      HasDerivAt (fun t : ℝ => f (y + t • Pi.single d 1)) (fderiv ℝ f y (Pi.single d 1)) 0 := by
    intro f hf y d
    have h0 : y + (0 : ℝ) • (Pi.single d 1 : Fin n → ℝ) = y := by simp
    have h1 : HasFDerivAt f (fderiv ℝ f y) (y + (0 : ℝ) • Pi.single d 1) := by
      rw [h0]; exact (hf y).hasFDerivAt
    exact h1.comp_hasDerivAt (0 : ℝ) (hline y d 0)
  -- first derivative at every point
  have first : ∀ y : Fin n → ℝ, fderiv ℝ (phiAt A st) y (Pi.single k 1)
      = 3 * (max (lam y - 1) 0) ^ 2 * fderiv ℝ lam y (Pi.single k 1) - 2 * eta n * y k := by
    intro y
    have h0 : y + (0 : ℝ) • (Pi.single k 1 : Fin n → ℝ) = y := by simp
    have h1 := hcomp (phiAt A st) hphi y k
    have hl := hcomp lam hlamd y k
    have hl0 : lam (y + (0 : ℝ) • (Pi.single k 1 : Fin n → ℝ)) = lam y := congrArg lam h0
    have a : HasDerivAt (fun t : ℝ => (max (lam (y + t • Pi.single k 1) - 1) 0) ^ 3)
        (3 * (max (lam y - 1) 0) ^ 2 * fderiv ℝ lam y (Pi.single k 1)) 0 := by
      have := (hasDerivAt_max_pow 1 (lam (y + (0 : ℝ) • Pi.single k 1) - 1)).comp (0 : ℝ)
        (hl.sub_const (1 : ℝ))
      rw [hl0] at this
      refine this.congr_deriv ?_
      push_cast; ring
    have hq : HasDerivAt (fun t : ℝ => ∑ a, (y + t • (Pi.single k 1 : Fin n → ℝ)) a ^ 2)
        (2 * y k) 0 := by
      have : HasDerivAt (fun t : ℝ => ∑ a, (y + t • (Pi.single k 1 : Fin n → ℝ)) a ^ 2)
          (∑ a, 2 * y a * (Pi.single k 1 : Fin n → ℝ) a) 0 := by
        refine HasDerivAt.fun_sum fun a _ => ?_
        refine ((line_apply y k a 0).fun_pow 2).congr_deriv ?_
        rw [h0]; push_cast; ring
      refine this.congr_deriv ?_
      rw [Finset.sum_eq_single k]
      · simp
      · intro a _ ha; simp [Pi.single_eq_of_ne ha]
      · simp
    have h2 := a.sub (hq.const_mul (eta n))
    have h3 : HasDerivAt (fun t : ℝ => phiAt A st (y + t • Pi.single k 1))
        (3 * (max (lam y - 1) 0) ^ 2 * fderiv ℝ lam y (Pi.single k 1) - eta n * (2 * y k)) 0 := h2
    rw [h1.unique h3]
    ring
  obtain ⟨hHF, v1, hs1, ho1, heq1, h2nd⟩ :=
    lam_formulas A st hV j k v hvs hvn hvp hve
  obtain ⟨hHFj, _⟩ := lam_formulas A st hV j j v hvs hvn hvp hve
  refine ⟨?_, v1, hs1, ho1, heq1, ?_⟩
  · rw [first st.x]
    have : lam st.x = L A st := rfl
    rw [this, hHF]
  · have h0 : st.x + (0 : ℝ) • (Pi.single j 1 : Fin n → ℝ) = st.x := by simp
    have h1 := hcomp _ hphi' st.x j
    have e : (fun t : ℝ => fderiv ℝ (phiAt A st) (st.x + t • Pi.single j 1) (Pi.single k 1))
        = fun t => 3 * (max (lam (st.x + t • Pi.single j 1) - 1) 0) ^ 2
            * fderiv ℝ lam (st.x + t • Pi.single j 1) (Pi.single k 1)
          - 2 * eta n * (st.x + t • (Pi.single j 1 : Fin n → ℝ)) k :=
      funext fun t => first _
    rw [e] at h1
    have hl := hcomp lam hlamd st.x j
    have hm : HasDerivAt (fun t : ℝ => (max (lam (st.x + t • Pi.single j 1) - 1) 0) ^ 2)
        (2 * max (L A st - 1) 0 * form (X1 A st st.x j) v v) 0 := by
      have a := (hasDerivAt_max_pow 0 (lam (st.x + (0 : ℝ) • Pi.single j 1) - 1)).comp (0 : ℝ)
        (HasDerivAt.sub_const (1 : ℝ)
          (show HasDerivAt (fun t : ℝ => lam (st.x + t • Pi.single j 1))
            (form (X1 A st st.x j) v v) 0 by rw [← hHFj]; exact hl))
      refine a.congr_deriv ?_
      rw [h0]
      have : lam st.x = L A st := rfl
      rw [this]
      norm_num
    have h3 := ((hm.const_mul 3).fun_mul h2nd).sub
      ((line_apply st.x j k 0).const_mul (2 * eta n))
    have := h1.unique h3
    rw [this, h0]
    have el : lam st.x = L A st := rfl
    have ef : fderiv ℝ lam st.x (Pi.single k 1) = form (X1 A st st.x k) v v := hHF
    have es : 2 * eta n * (Pi.single j 1 : Fin n → ℝ) k = if j = k then 2 * eta n else 0 := by
      by_cases h : j = k
      · subst h; simp
      · rw [if_neg h, Pi.single_eq_of_ne (Ne.symm h), mul_zero]
    rw [el, es]
    change 3 * (2 * max (L A st - 1) 0 * form (X1 A st st.x j) v v)
        * fderiv ℝ lam st.x (Pi.single k 1) + _ - _ = _
    rw [ef]
    ring

end State

end VecBalPoly.Dev.D1
end

section
set_option autoImplicit false
set_option linter.all false

namespace VecBalPoly.Dev.D1

open Matrix VecBalPoly VecBalPoly.Dev.Static VecBalPoly.Dev.Smooth VecBalPoly.Dev.C1

variable {m n : ℕ}

/-! ### Elimination without pivoting on `[[Z, Y], [Yᵀ, 0]]` -/

/-- One elimination step at pivot `k` (only the entries below and right of the pivot change). -/
noncomputable def elimStep (k : ℕ) (E : ℕ → ℕ → ℝ) : ℕ → ℕ → ℝ :=
  fun i j => if k < i ∧ k < j then E i j - E i k * E k j / E k k else E i j

noncomputable def elim (E : ℕ → ℕ → ℝ) : ℕ → (ℕ → ℕ → ℝ)
  | 0 => E
  | k + 1 => elimStep k (elim E k)

/-- `(E x)_i` over the index range `< D`. -/
noncomputable def mv (D : ℕ) (E : ℕ → ℕ → ℝ) (x : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑ j ∈ Finset.range D, E i j * x j

/-- Same, over the indices `k ≤ j < D`. -/
noncomputable def mvT (D k : ℕ) (E : ℕ → ℕ → ℝ) (x : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑ j ∈ Finset.Ico k D, E i j * x j

lemma elim_inv (D : ℕ) (E : ℕ → ℕ → ℝ) (x : ℕ → ℝ) :
    ∀ k, k ≤ D → (∀ l < k, elim E l l l ≠ 0) → (∀ i < k, mv D E x i = 0) →
      ∀ i, k ≤ i → mvT D k (elim E k) x i = mv D E x i := by
  intro k
  induction k with
  | zero =>
      intro _ _ _ i _
      unfold mvT mv elim
      rw [Finset.range_eq_Ico]
  | succ k ih =>
      intro hk hp h0 i hi
      have ih' := ih (by omega) (fun l hl => hp l (by omega)) (fun i hi => h0 i (by omega))
      have hkk := hp k (by omega)
      have hsplit : ∀ r, mvT D k (elim E k) x r
          = elim E k r k * x k + mvT D (k + 1) (elim E k) x r := by
        intro r
        unfold mvT
        rw [Finset.sum_eq_sum_Ico_succ_bot (show k < D by omega)]
      have hk0 := ih' k le_rfl
      rw [h0 k (by omega), hsplit] at hk0
      have hxk : x k = -(mvT D (k + 1) (elim E k) x k) / elim E k k k := by
        rw [eq_div_iff hkk]; linarith
      rw [← ih' i (by omega), hsplit]
      have : mvT D (k + 1) (elim E (k + 1)) x i
          = mvT D (k + 1) (elim E k) x i
            - elim E k i k / elim E k k k * mvT D (k + 1) (elim E k) x k := by
        unfold mvT
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj' := (Finset.mem_Ico.1 hj).1
        show elimStep k (elim E k) i j * x j = _
        unfold elimStep
        rw [if_pos ⟨by omega, by omega⟩]
        ring
      rw [this, hxk]
      ring

/-- The block matrix `[[Z, Y], [Yᵀ, 0]]` of size `2n`. -/
noncomputable def block (Z Y : Fin n → Fin n → ℝ) : ℕ → ℕ → ℝ := fun i j =>
  if hi : i < n then
    (if hj : j < n then Z ⟨i, hi⟩ ⟨j, hj⟩
     else if hj' : j - n < n then Y ⟨i, hi⟩ ⟨j - n, hj'⟩ else 0)
  else if hi' : i - n < n then
    (if hj : j < n then Y ⟨j, hj⟩ ⟨i - n, hi'⟩ else 0)
  else 0

noncomputable def ext2 (a h : Fin n → ℝ) : ℕ → ℝ := fun j =>
  if hj : j < n then a ⟨j, hj⟩ else if hj' : j - n < n then h ⟨j - n, hj'⟩ else 0

lemma sum_range_two (f : ℕ → ℝ) :
    ∑ j ∈ Finset.range (n + n), f j = ∑ j : Fin n, f j + ∑ j : Fin n, f (n + j) := by
  rw [Finset.sum_range_add, Fin.sum_univ_eq_sum_range, Fin.sum_univ_eq_sum_range (fun j => f (n + j))]

lemma mv_block_top (Z Y : Fin n → Fin n → ℝ) (a h : Fin n → ℝ) (i : Fin n) :
    mv (n + n) (block Z Y) (ext2 a h) i = ∑ j, Z i j * a j + ∑ j, Y i j * h j := by
  unfold mv
  rw [sum_range_two]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp [block, ext2]
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp [block, ext2]

lemma mv_block_bot (Z Y : Fin n → Fin n → ℝ) (a h : Fin n → ℝ) (i : Fin n) :
    mv (n + n) (block Z Y) (ext2 a h) (n + i) = ∑ j, Y j i * a j := by
  unfold mv
  rw [sum_range_two]
  have h2 : ∑ j : Fin n, block Z Y (n + i) (n + j) * ext2 a h (n + j) = 0 :=
    Finset.sum_eq_zero fun j _ => by simp [block]
  rw [h2, add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [block, ext2]

variable (Z Y : Fin n → Fin n → ℝ) (hsym : ∀ i j, Z i j = Z j i)
  (hpd : ∀ a : Fin n → ℝ, a ≠ 0 → 0 < ∑ i, a i * ∑ j, Z i j * a j)

include hpd in
/-- Pivots of a positive definite matrix are positive. -/
lemma pivot_pos : ∀ k, k < n → 0 < elim (block Z Y) k k k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    -- solve the leading block
    set Zk : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j =>
      Z ⟨i, i.isLt.trans hk⟩ ⟨j, j.isLt.trans hk⟩ with hZk
    -- extension of a vector on the first `k` coordinates
    let lift : (Fin k → ℝ) → ℝ → Fin n → ℝ := fun a s j =>
      if hj : (j : ℕ) < k then a ⟨j, hj⟩ else if (j : ℕ) = k then s else 0
    have hsum : ∀ (a : Fin k → ℝ) (s : ℝ) (f : Fin n → ℝ), ∑ j, f j * lift a s j
        = ∑ j : Fin k, f ⟨j, j.isLt.trans hk⟩ * a j + f ⟨k, hk⟩ * s := by
      intro a s f
      set g : ℕ → ℝ := fun j => if hj : j < n then f ⟨j, hj⟩ * lift a s ⟨j, hj⟩ else 0 with hg
      have e1 : ∑ j, f j * lift a s j = ∑ j ∈ Finset.range n, g j := by
        rw [← Fin.sum_univ_eq_sum_range]
        exact Finset.sum_congr rfl fun j _ => by simp [hg]
      have e2 : ∑ j ∈ Finset.range n, g j = ∑ j ∈ Finset.range (k + 1), g j := by
        refine (Finset.sum_subset (Finset.range_mono (by omega)) fun j hj hj' => ?_).symm
        rw [Finset.mem_range] at hj hj'
        simp only [hg, dif_pos hj, lift]
        rw [dif_neg (by omega), if_neg (by (clear * - hj'; omega)), mul_zero]
      rw [e1, e2, Finset.sum_range_succ, ← Fin.sum_univ_eq_sum_range]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => ?_
        have : (j : ℕ) < n := j.isLt.trans hk
        simp [hg, lift, this, j.isLt]
      · simp [hg, lift, hk]
    have hinj : Function.Injective Zk.mulVecLin := by
      refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
      by_contra hne
      have hl : lift a 0 ≠ 0 := by
        intro h
        apply hne
        funext j
        have := congrFun h ⟨j, j.isLt.trans hk⟩
        simpa [lift, j.isLt] using this
      have h1 := hpd _ hl
      have h2 : ∑ i, lift a 0 i * ∑ j, Z i j * lift a 0 j = 0 := by
        have : ∑ i, lift a 0 i * ∑ j, Z i j * lift a 0 j
            = ∑ i, (∑ j, Z i j * lift a 0 j) * lift a 0 i :=
          Finset.sum_congr rfl fun i _ => mul_comm _ _
        rw [this, hsum]
        rw [mul_zero, add_zero]
        refine Finset.sum_eq_zero fun i _ => ?_
        have h3 : ∑ j, Z ⟨i, i.isLt.trans hk⟩ j * lift a 0 j = (Zk *ᵥ a) i := by
          rw [hsum, mul_zero, add_zero]
          rfl
        have h4 : (Zk *ᵥ a) i = 0 := by
          have := congrFun ha i
          simpa using this
        rw [h3, h4, zero_mul]
      linarith
    have hsurj := LinearMap.surjective_of_injective hinj
    obtain ⟨a, ha⟩ := hsurj (fun i => -Z ⟨i, i.isLt.trans hk⟩ ⟨k, hk⟩)
    set x : Fin n → ℝ := lift a 1 with hx
    set X : ℕ → ℝ := ext2 x 0 with hX
    have htop : ∀ i (hi : i < n), mv (n + n) (block Z Y) X i = ∑ j, Z ⟨i, hi⟩ j * x j := by
      intro i hi
      have := mv_block_top Z Y x 0 ⟨i, hi⟩
      simpa using this
    have h0 : ∀ i < k, mv (n + n) (block Z Y) X i = 0 := by
      intro i hi
      rw [htop i (hi.trans hk), hx, hsum, mul_one]
      have := congrFun ha ⟨i, hi⟩
      simp only [mulVecLin_apply] at this
      have e : ∑ j : Fin k, Z ⟨i, hi.trans hk⟩ ⟨j, j.isLt.trans hk⟩ * a j = (Zk *ᵥ a) ⟨i, hi⟩ := rfl
      rw [e, this]; ring
    have hinv := elim_inv (n + n) (block Z Y) X k (by omega)
      (fun l hl => (ih l hl (hl.trans hk)).ne') h0 k le_rfl
    have hT : mvT (n + n) k (elim (block Z Y) k) X k = elim (block Z Y) k k k := by
      unfold mvT
      rw [Finset.sum_eq_single k]
      · simp [hX, ext2, hk, hx, lift]
      · intro j hj hjk
        have hj' := Finset.mem_Ico.1 hj
        have : X j = 0 := by
          rw [hX]
          unfold ext2
          split_ifs with h1 h2
          · simp only [hx, lift]
            rw [dif_neg (by omega), if_neg hjk]
          · rfl
          · rfl
        rw [this, mul_zero]
      · intro h
        exact absurd (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩) h
    rw [← hT, hinv]
    have hxne : x ≠ 0 := by
      intro h
      have := congrFun h ⟨k, hk⟩
      simp [hx, lift] at this
    have h1 := hpd x hxne
    have h2 : ∑ i, x i * ∑ j, Z i j * x j = mv (n + n) (block Z Y) X k := by
      rw [htop k hk]
      have : ∑ i, x i * ∑ j, Z i j * x j = ∑ i, (∑ j, Z i j * x j) * lift a 1 i :=
        Finset.sum_congr rfl fun i _ => by rw [mul_comm]
      rw [this, hsum, mul_one]
      have : ∑ i : Fin k, (∑ j, Z ⟨i, i.isLt.trans hk⟩ j * x j) * a i = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        have h3 := h0 i i.isLt
        rw [htop i (i.isLt.trans hk)] at h3
        rw [h3, zero_mul]
      rw [this, zero_add]
    linarith

include hpd in
/-- After `n` steps the lower right block is `-Yᵀ Z⁻¹ Y`. -/
lemma elim_result (sol : Fin n → Fin n → ℝ) (c : Fin n)
    (hsol : ∀ i, ∑ j, Z i j * sol c j = Y i c) (a : Fin n) :
    elim (block Z Y) n (n + a) (n + c) = -∑ j, Y j a * sol c j := by
  set x : Fin n → ℝ := fun j => -sol c j with hx
  set h : Fin n → ℝ := Pi.single c 1 with hh
  have h0 : ∀ i < n, mv (n + n) (block Z Y) (ext2 x h) i = 0 := by
    intro i hi
    have := mv_block_top Z Y x h ⟨i, hi⟩
    simp only at this
    rw [this]
    have e1 : ∑ j, Z ⟨i, hi⟩ j * x j = -Y ⟨i, hi⟩ c := by
      rw [← hsol ⟨i, hi⟩, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [hx]; ring
    have e2 : ∑ j, Y ⟨i, hi⟩ j * h j = Y ⟨i, hi⟩ c := by
      rw [Finset.sum_eq_single c]
      · simp [hh]
      · intro j _ hj; simp [hh, Pi.single_eq_of_ne hj]
      · simp
    rw [e1, e2]; ring
  have hinv := elim_inv (n + n) (block Z Y) (ext2 x h) n (by omega)
    (fun l hl => (pivot_pos Z Y hpd l hl).ne') h0 (n + a) (by omega)
  have hT : mvT (n + n) n (elim (block Z Y) n) (ext2 x h) (n + a)
      = elim (block Z Y) n (n + a) (n + c) := by
    unfold mvT
    rw [Finset.sum_eq_single (n + (c : ℕ))]
    · have : ext2 x h (n + c) = 1 := by
        unfold ext2
        rw [dif_neg (by omega), dif_pos (by omega)]
        have : (⟨n + (c : ℕ) - n, by omega⟩ : Fin n) = c := Fin.ext (by simp)
        rw [this, hh, Pi.single_eq_same]
      rw [this, mul_one]
    · intro j hj hjc
      have hj' := Finset.mem_Ico.1 hj
      have : ext2 x h j = 0 := by
        unfold ext2
        rw [dif_neg (by omega)]
        split_ifs with h2
        · rw [hh, Pi.single_eq_of_ne]
          intro e
          have := congrArg Fin.val e
          simp only at this
          omega
        · rfl
      rw [this, mul_zero]
    · intro h'
      exact absurd (Finset.mem_Ico.2 ⟨by omega, by omega⟩) h'
  rw [← hT, hinv, mv_block_bot, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [hx]; ring

end VecBalPoly.Dev.D1
end

section
set_option autoImplicit false
set_option linter.all false

namespace VecBalPoly.Dev.D1

open Matrix VecBalPoly VecBalPoly.Dev.Static VecBalPoly.Dev.Smooth VecBalPoly.Dev.C1

variable {m n : ℕ}

/-! ### Power iteration -/

lemma app_add (X : Fin n → Fin n → ℝ) (a b : Fin n → ℝ) : app X (a + b) = app X a + app X b := by
  funext j
  simp only [app, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma app_smul (X : Fin n → Fin n → ℝ) (s : ℝ) (a : Fin n → ℝ) : app X (s • a) = s • app X a := by
  funext j
  simp only [app, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

section Power

variable (V : Finset (Fin n)) (M0 Mt : Fin n → Fin n → ℝ) (v : Fin n → ℝ) (lam η δ : ℝ)
  (hsym : ∀ a c, M0 a c = M0 c a) (hM0 : ∀ a c, a ∉ V → M0 a c = 0)
  (hMt : ∀ a c, a ∉ V → Mt a c = 0)
  (hvs : ∀ a, a ∉ V → v a = 0) (hv1 : nrm v = 1) (hv0 : ∀ a, 0 ≤ v a)
  (heig : app M0 v = lam • v)
  (hpsd : ∀ z, (∀ a, a ∉ V → z a = 0) → 0 ≤ form M0 z z)
  (hgap : ∀ z, (∀ a, a ∉ V → z a = 0) → z ⬝ᵥ v = 0 → form M0 z z ≤ (lam - η) * nrm z ^ 2)
  (hη : 0 < η) (hη1 : η ≤ 1) (hlam : η ≤ lam) (hlam2 : lam ≤ 2) (hE : BB (fun a c => Mt a c - M0 a c) δ)
  (hδ : 0 ≤ δ) (hs1 : 4 * δ ≤ η ^ 2)
  (hs2 : δ * (1 + (Real.sqrt n + 16 * δ / η ^ 2)) ≤ η ^ 2 / 8)

include hsym hM0 hMt hvs hv1 heig hpsd hgap hη hη1 hlam hlam2 hE hδ hs1 hs2 in
lemma power_step (y : Fin n → ℝ) (hy : ∀ a, a ∉ V → y a = 0) (τ : ℝ) (hτ0 : 0 ≤ τ)
    (hτ : τ ≤ Real.sqrt n + 16 * δ / η ^ 2) (ha : 0 < v ⬝ᵥ y)
    (hz : nrm (y - (v ⬝ᵥ y) • v) ≤ τ * (v ⬝ᵥ y)) :
    0 < v ⬝ᵥ app Mt y ∧
      nrm (app Mt y - (v ⬝ᵥ app Mt y) • v)
        ≤ ((1 - η / 8) * τ + 2 * δ / η) * (v ⬝ᵥ app Mt y) := by
  set a := v ⬝ᵥ y with hadef
  set z := y - a • v with hzdef
  have hvv : v ⬝ᵥ v = 1 := by rw [dot_self_nrm, hv1, one_pow]
  have hzs : ∀ c, c ∉ V → z c = 0 := fun c hc => by simp [hzdef, hy c hc, hvs c hc]
  have hzv : z ⬝ᵥ v = 0 := by
    rw [hzdef, sub_dotProduct, smul_dotProduct, hvv, dotProduct_comm y v, ← hadef, smul_eq_mul]
    ring
  have hydec : y = a • v + z := by rw [hzdef]; abel
  have hyn : nrm y ≤ a * (1 + τ) := by
    rw [hydec]
    refine (nrm_add_le _ _).trans ?_
    rw [nrm_smul, hv1, abs_of_pos ha]
    linarith
  set e := app (fun c d => Mt c d - M0 c d) y with hedef
  have hMty : app Mt y = app M0 y + e := by
    funext c
    simp only [app, hedef, Pi.add_apply, sub_mul, Finset.sum_sub_distrib]
    ring
  have hen : nrm e ≤ δ * nrm y := nrm_app_le hE hδ y
  have hesupp : ∀ c, c ∉ V → e c = 0 := fun c hc => by
    simp [hedef, app, hMt c _ hc, hM0 c _ hc]
  set Mz := app M0 z with hMzdef
  have hMzs : ∀ c, c ∉ V → Mz c = 0 := fun c hc => by simp [hMzdef, app, hM0 c _ hc]
  have hvMz : v ⬝ᵥ Mz = 0 := by
    rw [hMzdef, ← form_app, form_symm M0 hsym, form_app, heig, dotProduct_smul, hzv, smul_zero]
  have hM0y : app M0 y = (a * lam) • v + Mz := by
    rw [hydec, app_add, app_smul, heig, smul_smul]
  have ha' : v ⬝ᵥ app Mt y = a * lam + v ⬝ᵥ e := by
    rw [hMty, hM0y, dotProduct_add, dotProduct_add, dotProduct_smul, hvv, hvMz, smul_eq_mul]
    ring
  -- bound on `M z`
  have hMzn : nrm Mz ≤ (lam - η) * nrm z := by
    let S : Submodule ℝ (Fin n → ℝ) :=
      { carrier := {w | (∀ c, c ∉ V → w c = 0) ∧ w ⬝ᵥ v = 0}
        add_mem' := fun {p q} hp hq =>
          ⟨fun c hc => by simp [hp.1 c hc, hq.1 c hc], by
            rw [add_dotProduct, hp.2, hq.2, add_zero]⟩
        zero_mem' := ⟨fun _ _ => rfl, zero_dotProduct _⟩
        smul_mem' := fun s p hp =>
          ⟨fun c hc => by simp [hp.1 c hc], by rw [smul_dotProduct, hp.2, smul_zero]⟩ }
    have hzS : z ∈ S := ⟨hzs, hzv⟩
    have hMzS : Mz ∈ S := ⟨hMzs, by rw [dotProduct_comm]; exact hvMz⟩
    have h := polar M0 hsym (lam - η) S (fun w hw => hpsd w hw.1)
      (fun w hw => hgap w hw.1 hw.2) Mz z hMzS hzS
    have h' := (le_abs_self _).trans h
    rw [form_app, ← hMzdef, dot_self_nrm] at h'
    have hlg : 0 ≤ lam - η := by linarith
    refine le_of_sq_le_mul _ _ (nrm_nonneg _) (mul_nonneg hlg (nrm_nonneg _)) ?_
    calc nrm Mz ^ 2 ≤ (lam - η) * (nrm Mz * nrm z) := h'
      _ = (lam - η) * nrm z * nrm Mz := by ring
  have hlam0 : 0 < lam := lt_of_lt_of_le hη hlam
  set τ' := (1 - η / 8) * τ + 2 * δ / η with hτ'
  have hτ'0 : 0 ≤ τ' := by
    have : 0 ≤ 1 - η / 8 := by linarith
    positivity
  have hD : δ * (1 + τ) ≤ η ^ 2 / 8 :=
    le_trans (mul_le_mul_of_nonneg_left (by linarith) hδ) hs2
  have hηsq : η ^ 2 ≤ lam * η := by
    rw [sq]; exact mul_le_mul_of_nonneg_right hlam hη.le
  have hD' : δ * (1 + τ) ≤ lam * (η / 8) := by linarith only [hD, hηsq]
  have hA : a * (lam - δ * (1 + τ)) ≤ v ⬝ᵥ app Mt y := by
    rw [ha']
    have h1 := abs_dot_le v e
    rw [hv1, one_mul] at h1
    have h2 : nrm e ≤ δ * (a * (1 + τ)) := hen.trans (mul_le_mul_of_nonneg_left hyn hδ)
    have := neg_abs_le (v ⬝ᵥ e)
    have e : a * (lam - δ * (1 + τ)) = a * lam - δ * (a * (1 + τ)) := by ring
    linarith only [e, h1, h2, this]
  have hApos : 0 < lam - δ * (1 + τ) := by
    have : lam * (η / 8) < lam * 1 := mul_lt_mul_of_pos_left (by linarith) hlam0
    linarith
  have ha'pos : 0 < v ⬝ᵥ app Mt y := lt_of_lt_of_le (mul_pos ha hApos) hA
  refine ⟨ha'pos, ?_⟩
  -- the orthogonal part
  have hz' : app Mt y - (v ⬝ᵥ app Mt y) • v = Mz + (e - (v ⬝ᵥ e) • v) := by
    rw [ha', hMty, hM0y, add_smul]
    abel
  have hproj : nrm (e - (v ⬝ᵥ e) • v) ≤ nrm e := by
    refine nrm_le_of_sq _ _ (nrm_nonneg _) ?_
    have : ∑ c, (e - (v ⬝ᵥ e) • v) c ^ 2 = nrm e ^ 2 - (v ⬝ᵥ e) ^ 2 := by
      have h1 : ∑ c, (e - (v ⬝ᵥ e) • v) c ^ 2
          = (e - (v ⬝ᵥ e) • v) ⬝ᵥ (e - (v ⬝ᵥ e) • v) := by
        simp only [dotProduct, sq]
      rw [h1, sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct, smul_dotProduct,
        dotProduct_smul, dotProduct_smul, hvv, dot_self_nrm, dotProduct_comm e v]
      simp only [smul_eq_mul]; ring
    rw [this]
    nlinarith [sq_nonneg (v ⬝ᵥ e)]
  have hzn : nrm (app Mt y - (v ⬝ᵥ app Mt y) • v)
      ≤ a * ((lam - η) * τ + δ * (1 + τ)) := by
    rw [hz']
    refine (nrm_add_le _ _).trans ?_
    have h1 : nrm Mz ≤ (lam - η) * (τ * a) :=
      hMzn.trans (mul_le_mul_of_nonneg_left hz (by linarith))
    have h2 : nrm (e - (v ⬝ᵥ e) • v) ≤ δ * (a * (1 + τ)) :=
      hproj.trans (hen.trans (mul_le_mul_of_nonneg_left hyn hδ))
    have e : a * ((lam - η) * τ + δ * (1 + τ)) = (lam - η) * (τ * a) + δ * (a * (1 + τ)) := by
      ring
    linarith only [e, h1, h2]
  refine hzn.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hA hτ'0))
  have key : (lam - η) * τ + δ * (1 + τ) ≤ τ' * (lam - δ * (1 + τ)) := by
    have h1 : lam * (1 - η / 8) ≤ lam - δ * (1 + τ) := by
      have e : lam * (1 - η / 8) = lam - lam * (η / 8) := by ring
      linarith only [e, hD']
    have h2 := mul_le_mul_of_nonneg_left h1 hτ'0
    refine le_trans ?_ h2
    have hq : 0 ≤ 1 - η / 8 := by linarith
    have e1 : τ' * (lam * (1 - η / 8))
        = lam * τ * (1 - η / 8) ^ 2 + 2 * δ * (lam / η) * (1 - η / 8) := by
      rw [hτ']; field_simp
    rw [e1]
    have h3 : lam * τ * (1 - η / 4) ≤ lam * τ * (1 - η / 8) ^ 2 :=
      mul_le_mul_of_nonneg_left
        (show 1 - η / 4 ≤ (1 - η / 8) ^ 2 by
          have e : (1 - η / 8) ^ 2 = 1 - η / 4 + (η / 8) ^ 2 := by ring
          rw [e]; exact le_add_of_nonneg_right (sq_nonneg _)) (mul_nonneg hlam0.le hτ0)
    have h4 : 1 ≤ lam / η := (one_le_div hη).2 hlam
    have h5 : 2 * δ * (7 / 8) ≤ 2 * δ * (lam / η) * (1 - η / 8) := by
      have : 2 * δ * 1 ≤ 2 * δ * (lam / η) :=
        mul_le_mul_of_nonneg_left h4 (by linarith)
      have := mul_le_mul this (show (7 : ℝ) / 8 ≤ 1 - η / 8 by linarith) (by norm_num)
        (mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * δ) (le_trans zero_le_one h4))
      linarith
    have h6 : δ * τ ≤ lam * τ * (η / 4) := by
      have : δ ≤ lam * (η / 4) := by linarith only [hs1, hηsq]
      have := mul_le_mul_of_nonneg_right this hτ0
      linarith
    have h8 : (lam - η) * τ ≤ lam * τ * (1 - η / 2) := by
      have : lam * (η / 2) ≤ η := by
        have := mul_le_mul_of_nonneg_right hlam2 (by positivity : 0 ≤ η / 2)
        linarith
      have := mul_le_mul_of_nonneg_right this hτ0
      linarith only [this]
    have h9 : δ * (1 + τ) = δ + δ * τ := by ring
    have h10 : (lam * τ) * (1 - η / 2) + lam * τ * (η / 4) = lam * τ * (1 - η / 4) := by ring
    linarith only [h3, h5, h6, h8, h9, h10, hδ]
  have := mul_le_mul_of_nonneg_left key ha.le
  linarith

include hsym hM0 hMt hvs hv1 hv0 heig hpsd hgap hη hη1 hlam hlam2 hE hδ hs1 hs2 in
lemma power_iter (oV : Fin n → ℝ) (hoV : ∀ a, oV a = if a ∈ V then 1 else 0) (T : ℕ) :
    (∀ a, a ∉ V → (app Mt)^[T] oV a = 0) ∧ 0 < v ⬝ᵥ (app Mt)^[T] oV ∧
      nrm ((app Mt)^[T] oV - (v ⬝ᵥ (app Mt)^[T] oV) • v)
        ≤ ((1 - η / 8) ^ T * Real.sqrt n + 16 * δ / η ^ 2)
          * (v ⬝ᵥ (app Mt)^[T] oV) := by
  set c := 16 * δ / η ^ 2 with hc
  have hc0 : 0 ≤ c := by positivity
  have hq0 : 0 ≤ 1 - η / 8 := by linarith
  have hq1 : 1 - η / 8 ≤ 1 := by linarith
  induction T with
  | zero =>
      simp only [Function.iterate_zero, id_eq, pow_zero, one_mul]
      have hsupp : ∀ a, a ∉ V → oV a = 0 := fun a ha => by rw [hoV, if_neg ha]
      have ha : v ⬝ᵥ oV = ∑ a, v a := by
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases h : a ∈ V
        · rw [hoV, if_pos h, mul_one]
        · rw [hvs a h, zero_mul]
      have hsq : ∑ a, v a ^ 2 = 1 := by rw [← nrm_sq, hv1, one_pow]
      have h1 : 1 ≤ ∑ a, v a := by
        have h2 := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := v)
          fun a _ => hv0 a
        rw [hsq] at h2
        have h3 : 0 ≤ ∑ a, v a := Finset.sum_nonneg fun a _ => hv0 a
        nlinarith only [h2, h3]
      rw [← ha] at h1
      refine ⟨hsupp, by linarith, ?_⟩
      have hoVn : nrm oV ^ 2 ≤ n := by
        rw [nrm_sq]
        have : ∀ a, oV a ^ 2 ≤ 1 := fun a => by
          rw [hoV]; split_ifs <;> norm_num
        have := Finset.sum_le_sum (s := Finset.univ) fun a _ => this a
        simpa using this
      have hz : nrm (oV - (v ⬝ᵥ oV) • v) ≤ Real.sqrt n := by
        refine nrm_le_of_sq _ _ (Real.sqrt_nonneg _) ?_
        rw [Real.sq_sqrt (Nat.cast_nonneg n)]
        have h4 : ∑ a, (oV - (v ⬝ᵥ oV) • v) a ^ 2
            = (oV - (v ⬝ᵥ oV) • v) ⬝ᵥ (oV - (v ⬝ᵥ oV) • v) := by
          simp only [dotProduct, sq]
        have hvv : v ⬝ᵥ v = 1 := by rw [dot_self_nrm, hv1, one_pow]
        rw [h4, sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct, smul_dotProduct,
          dotProduct_smul, dotProduct_smul, hvv, dot_self_nrm, dotProduct_comm oV v]
        simp only [smul_eq_mul]
        nlinarith only [hoVn, sq_nonneg (v ⬝ᵥ oV)]
      refine hz.trans ?_
      have h5 : Real.sqrt n * 1 ≤ (Real.sqrt n + c) * (v ⬝ᵥ oV) :=
        mul_le_mul (by linarith) h1 zero_le_one (add_nonneg (Real.sqrt_nonneg _) hc0)
      rwa [mul_one] at h5
  | succ T ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      rw [Function.iterate_succ_apply']
      set y := (app Mt)^[T] oV with hy
      set τ := (1 - η / 8) ^ T * Real.sqrt n + c with hτ
      have hτ0 : 0 ≤ τ := add_nonneg (mul_nonneg (pow_nonneg hq0 _) (Real.sqrt_nonneg _)) hc0
      have hτle : τ ≤ Real.sqrt n + c := by
        have := mul_le_mul_of_nonneg_right (pow_le_one₀ (n := T) hq0 hq1) (Real.sqrt_nonneg (n : ℝ))
        rw [one_mul] at this
        linarith
      have hstep := power_step V M0 Mt v lam η δ hsym hM0 hMt hvs hv1 heig hpsd hgap hη hη1 hlam
        hlam2 hE hδ hs1 hs2 y h1 τ hτ0 hτle h2 h3
      have e : (1 - η / 8) * τ + 2 * δ / η = (1 - η / 8) ^ (T + 1) * Real.sqrt n + c := by
        rw [hτ, hc, pow_succ]; field_simp; ring
      rw [e] at hstep
      exact ⟨fun a ha => by simp [app, hMt a _ ha], hstep⟩

end Power

/-! ### The numeric data -/

section Num

variable (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (k : ℕ)

noncomputable def Wf (q : Fin m → Bool → ℝ) (a c : Fin n) : ℝ :=
  ∑ i ∈ med A st, ∑ σ : Bool, q i σ * (p A st i a * p A st i c)

noncomputable def alpha (i : Fin m) (σ : Bool) : ℝ :=
  128 / st.r i ^ 4 * eap k (u A st i σ / 32)

noncomputable def base (a c : Fin n) : ℝ := B A st a c + eta n * (oneV st a * oneV st c)

noncomputable def Mn : Fin n → Fin n → ℝ := fun a c => Wf A st (alpha A st k) a c + base A st a c

noncomputable def yn : Fin n → ℝ := (app (Mn A st k))^[128 * n * k] (oneV st)

noncomputable def Nn : ℝ := ∑ j, yn A st k j ^ 2

noncomputable def ln : ℝ := form (Mn A st k) (yn A st k) (yn A st k) / Nn A st k

noncomputable def Zn (a c : Fin n) : ℝ :=
  (if a = c then ln A st k else 0) - Mn A st k a c + yn A st k a * yn A st k c / Nn A st k

noncomputable def X1n (j : Fin n) : Fin n → Fin n → ℝ :=
  Wf A st (fun i σ => alpha A st k i σ * (du A st st.x i σ j / 32))

noncomputable def X2n (j l : Fin n) : Fin n → Fin n → ℝ :=
  Wf A st (fun i σ => alpha A st k i σ * c2 A st st.x i σ j l)

noncomputable def Yn (a j : Fin n) : ℝ := app (X1n A st k j) (yn A st k) a

noncomputable def gv (j : Fin n) : ℝ :=
  form (X1n A st k j) (yn A st k) (yn A st k) / Nn A st k

noncomputable def Sn (j l : Fin n) : ℝ :=
  form (X2n A st k j l) (yn A st k) (yn A st k) / Nn A st k

noncomputable def mm : ℝ := max (ln A st k - 1) 0

noncomputable def gout (j : Fin n) : ℝ :=
  3 * mm A st k ^ 2 * gv A st k j - 2 * eta n * st.x j

/-- `R` is the value of `Yᵀ Z⁻¹ Y` at `(j, l)`. -/
noncomputable def Hout (R : ℝ) (j l : Fin n) : ℝ :=
  3 * mm A st k ^ 2 * (Sn A st k j l + 2 * (R / Nn A st k - gv A st k j * gv A st k l))
    + 6 * mm A st k * gv A st k j * gv A st k l - (if j = l then 2 * eta n else 0)

/-! ### Bounds for rank-one sums -/

lemma form_Wf (q : Fin m → Bool → ℝ) (a c : Fin n → ℝ) :
    form (Wf A st q) a c = ∑ x ∈ med A st ×ˢ (Finset.univ : Finset Bool),
      q x.1 x.2 * ((p A st x.1 ⬝ᵥ a) * (p A st x.1 ⬝ᵥ c)) := by
  rw [Finset.sum_product]
  have e : Matrix.of (Wf A st q) = ∑ i ∈ med A st, ∑ σ : Bool,
      (q i σ) • vecMulVec (p A st i) (p A st i) := by
    ext j l
    simp only [Matrix.of_apply, Wf, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply,
      smul_eq_mul]
  have hv : ∀ q : Fin n → ℝ, a ⬝ᵥ (vecMulVec q q *ᵥ c) = (q ⬝ᵥ a) * (q ⬝ᵥ c) := by
    intro q
    have : vecMulVec q q *ᵥ c = (q ⬝ᵥ c) • q := by
      funext j
      simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [this, dotProduct_smul, smul_eq_mul, dotProduct_comm a q, mul_comm]
  rw [form_eq, e]
  simp only [sum_mulVec, dotProduct_sum, smul_mulVec, dotProduct_smul, smul_eq_mul, hv]

variable (hcl : IsClean A st)

/-- restriction to the active coordinates -/
def res (a : Fin n → ℝ) : Fin n → ℝ := fun j => if j ∈ st.V then a j else 0

lemma nrm_res_le (a : Fin n → ℝ) : nrm (res st a) ≤ nrm a := by
  refine nrm_le_of_sq _ _ (nrm_nonneg _) ?_
  rw [nrm_sq]
  refine Finset.sum_le_sum fun j _ => ?_
  unfold res
  split_ifs
  · exact le_rfl
  · simpa using sq_nonneg (a j)

lemma res_supp (a : Fin n → ℝ) : ∀ j, j ∉ st.V → res st a j = 0 := fun _ hj => if_neg hj

include hcl in
lemma p_off (i : Fin m) (j : Fin n) (hj : j ∉ st.V) : p A st i j = 0 :=
  p_eq_zero A st i j (fun h => hj (hcl.2.2.1 i h))

include hcl in
lemma p_dot_res (i : Fin m) (a : Fin n → ℝ) : p A st i ⬝ᵥ res st a = p A st i ⬝ᵥ a := by
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j ∈ st.V
  · simp [res, hj]
  · rw [p_off A st hcl i j hj, zero_mul, zero_mul]

include hcl in
lemma M_off (a c : Fin n) (ha : a ∉ st.V) : M A st a c = 0 := by
  rw [M_apply, Matrix.add_apply, W_apply, B_apply]
  have h : ∀ i, p A st i a = 0 := fun i => p_off A st hcl i a ha
  have h1 : oneV st a = 0 := oneV_supp st a ha
  simp [h, h1]

lemma M_eq_Wf : (fun a c => M A st a c) = fun a c => Wf A st (w A st) a c + base A st a c := by
  funext a c
  rw [M_apply, Matrix.add_apply, W_apply, add_assoc]
  rfl

lemma Mn_sub (a c : Fin n) :
    Mn A st k a c - M A st a c = Wf A st (fun i σ => alpha A st k i σ - w A st i σ) a c := by
  have := congrFun (congrFun (M_eq_Wf A st) a) c
  rw [this]
  unfold Mn Wf
  rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun σ _ => by ring

include hcl in
/-- exact weights: `|q| ≤ γ w` gives bound `2γ`. -/
lemma BB_exact (hL : L A st ≤ 2) (q : Fin m → Bool → ℝ) (γ : ℝ) (hγ : 0 ≤ γ)
    (hq : ∀ i ∈ med A st, ∀ σ, |q i σ| ≤ γ * w A st i σ) : BB (Wf A st q) (γ * 2) := by
  intro a c
  rw [form_Wf]
  set I := med A st ×ˢ (Finset.univ : Finset Bool) with hI
  have hS : ∀ z : Fin n → ℝ, ∑ x ∈ I, w A st x.1 x.2 * (p A st x.1 ⬝ᵥ z) ^ 2 ≤ 2 * nrm z ^ 2 := by
    intro z
    have e : ∑ x ∈ I, w A st x.1 x.2 * (p A st x.1 ⬝ᵥ z) ^ 2
        = res st z ⬝ᵥ (W A st *ᵥ res st z) := by
      rw [quad_W, hI, Finset.sum_product]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun σ _ => by
        rw [p_dot_res A st hcl]
    rw [e]
    have h1 := quad_le_L A st (res st z) (res_supp st z)
    rw [quad_M, add_mulVec, dotProduct_add] at h1
    have h2 := quad_B_nonneg A st (res st z)
    have h3 := mul_nonneg (eta_nonneg n) (sq_nonneg (oneV st ⬝ᵥ res st z))
    have h4 : L A st * ∑ j, res st z j ^ 2 ≤ 2 * nrm z ^ 2 := by
      rw [← nrm_sq]
      exact mul_le_mul hL (pow_le_pow_left₀ (nrm_nonneg _) (nrm_res_le st z) 2)
        (sq_nonneg _) (by norm_num)
    linarith only [h1, h2, h3, h4]
  set P : Fin m × Bool → ℝ := fun x => Real.sqrt (w A st x.1 x.2) * |p A st x.1 ⬝ᵥ a| with hP
  set Q : Fin m × Bool → ℝ := fun x => Real.sqrt (w A st x.1 x.2) * |p A st x.1 ⬝ᵥ c| with hQ
  have hPQ : ∑ x ∈ I, P x * Q x ≤ 2 * (nrm a * nrm c) := by
    have h0 : 0 ≤ ∑ x ∈ I, P x * Q x := Finset.sum_nonneg fun x _ => by
      simp only [hP, hQ]; positivity
    have hsq : ∀ z : Fin n → ℝ, ∀ x : Fin m × Bool,
        (Real.sqrt (w A st x.1 x.2) * |p A st x.1 ⬝ᵥ z|) ^ 2
          = w A st x.1 x.2 * (p A st x.1 ⬝ᵥ z) ^ 2 := by
      intro z x
      rw [mul_pow, Real.sq_sqrt (w_nonneg ..), sq_abs]
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq I P Q
    have h2 : ∑ x ∈ I, P x ^ 2 ≤ 2 * nrm a ^ 2 := by
      simp only [hP, hsq]; exact hS a
    have h3 : ∑ x ∈ I, Q x ^ 2 ≤ 2 * nrm c ^ 2 := by
      simp only [hQ, hsq]; exact hS c
    have h4 := mul_le_mul h2 h3 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    have h5 : (∑ x ∈ I, P x * Q x) ^ 2 ≤ (2 * (nrm a * nrm c)) ^ 2 := by
      refine h1.trans (h4.trans (le_of_eq (by ring)))
    have := mul_nonneg (nrm_nonneg a) (nrm_nonneg c)
    exact (le_abs_self _).trans (abs_le_of_sq_le_sq h5 (by linarith))
  have hterm : ∀ x ∈ I, |q x.1 x.2 * ((p A st x.1 ⬝ᵥ a) * (p A st x.1 ⬝ᵥ c))|
      ≤ γ * (P x * Q x) := by
    intro x hx
    have hm := (Finset.mem_product.1 hx).1
    rw [abs_mul, abs_mul]
    have e : γ * (P x * Q x)
        = (γ * w A st x.1 x.2) * (|p A st x.1 ⬝ᵥ a| * |p A st x.1 ⬝ᵥ c|) := by
      simp only [hP, hQ]
      conv_rhs => rw [← Real.mul_self_sqrt (w_nonneg A st x.1 x.2)]
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (hq _ hm _) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [← Finset.mul_sum, mul_assoc]
  exact mul_le_mul_of_nonneg_left hPQ hγ

include hcl in
/-- perturbed weights: `|q| ≤ 128 ρ / r⁴` gives bound `256 m ρ`. -/
lemma BB_err (q : Fin m → Bool → ℝ) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hq : ∀ i ∈ med A st, ∀ σ, |q i σ| ≤ 128 / st.r i ^ 4 * ρ) :
    BB (Wf A st q) (256 * m * ρ) := by
  intro a c
  rw [form_Wf]
  have hterm : ∀ x ∈ med A st ×ˢ (Finset.univ : Finset Bool),
      |q x.1 x.2 * ((p A st x.1 ⬝ᵥ a) * (p A st x.1 ⬝ᵥ c))| ≤ 128 * ρ * (nrm a * nrm c) := by
    intro x hx
    have hm := (Finset.mem_product.1 hx).1
    obtain ⟨hr2, hqr, _⟩ := med_facts A st hcl x.1 hm
    have hnp : nrm (p A st x.1) ≤ st.r x.1 ^ 2 := by
      refine nrm_le_of_sq _ _ hr2.le ?_
      have h1 := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := p A st x.1)
        fun j _ => p_nonneg A st x.1 j
      rw [sum_p] at h1
      exact h1.trans (pow_le_pow_left₀ (q_nonneg A st x.1) hqr 2)
    have hpa : ∀ z : Fin n → ℝ, |p A st x.1 ⬝ᵥ z| ≤ st.r x.1 ^ 2 * nrm z := fun z =>
      (abs_dot_le _ _).trans (mul_le_mul_of_nonneg_right hnp (nrm_nonneg _))
    rw [abs_mul, abs_mul]
    have h2 := mul_le_mul (hpa a) (hpa c) (abs_nonneg _) (mul_nonneg hr2.le (nrm_nonneg _))
    have h3 := mul_le_mul (hq _ hm x.2) h2 (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (mul_nonneg (by positivity) hρ)
    refine h3.trans (le_of_eq ?_)
    have : st.r x.1 ≠ 0 := fun h => by simp [h] at hr2
    field_simp
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_product, Finset.card_univ, Fintype.card_bool]
  have hc : ((med A st).card : ℝ) ≤ m := by
    have := Finset.card_le_univ (med A st)
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  have h0 : 0 ≤ 128 * ρ * (nrm a * nrm c) :=
    mul_nonneg (mul_nonneg (by norm_num) hρ) (mul_nonneg (nrm_nonneg _) (nrm_nonneg _))
  have := mul_le_mul_of_nonneg_right hc h0
  push_cast
  nlinarith only [this]

include hcl in
lemma du_le (i : Fin m) (hi : i ∈ med A st) (σ : Bool) (j : Fin n) :
    |du A st st.x i σ j| ≤ 1 / 2 ∧ 0 ≤ p A st i j / st.r i ^ 2 ∧ p A st i j / st.r i ^ 2 ≤ 1 / 16 := by
  obtain ⟨hr2, _, ht⟩ := med_facts A st hcl i hi
  have hb : (b A st i j / st.r i) ^ 2 ≤ 1 / 16 := by
    unfold VecBalPoly.b
    split_ifs with h
    · exact ht j h
    · norm_num
  have e2 : p A st i j / st.r i ^ 2 = (b A st i j / st.r i) ^ 2 := by
    unfold p; rw [div_pow]
  refine ⟨?_, by rw [e2]; exact sq_nonneg _, by rw [e2]; exact hb⟩
  set s := b A st i j / st.r i with hs
  have h1 : |s| ≤ 1 / 4 := abs_le_of_sq_le_sq (le_trans hb (by norm_num)) (by norm_num)
  have e : du A st st.x i σ j = s * (sgn σ - s * st.x j) := by
    have e1 : p A st i j * st.x j / st.r i ^ 2 = s ^ 2 * st.x j := by
      rw [← e2]; ring
    unfold du
    rw [e1, show sgn σ * b A st i j / st.r i = sgn σ * s by rw [hs]; ring]
    ring
  rw [e, abs_mul]
  have h2 : |s * st.x j| ≤ 1 / 4 := by
    rw [abs_mul]
    exact le_trans (mul_le_of_le_one_right (abs_nonneg _) (hcl.1 j)) h1
  have h3 : |sgn σ - s * st.x j| ≤ 5 / 4 := by
    refine (abs_sub _ _).trans ?_
    have : |sgn σ| = 1 := by cases σ <;> simp [sgn]
    linarith only [this, h2]
  have := mul_le_mul h1 h3 (abs_nonneg _) (by norm_num)
  linarith only [this]

include hcl in
lemma c2_le (i : Fin m) (hi : i ∈ med A st) (σ : Bool) (j l : Fin n) :
    |c2 A st st.x i σ j l| ≤ 1 / 64 := by
  have h1 := (du_le A st hcl i hi σ j).1
  have h2 := (du_le A st hcl i hi σ l).1
  obtain ⟨_, h3, h4⟩ := du_le A st hcl i hi σ j
  have h5 : |du A st st.x i σ j / 32 * (du A st st.x i σ l / 32)| ≤ 1 / 2 / 32 * (1 / 2 / 32) := by
    rw [abs_mul, abs_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 32)]
    exact mul_le_mul (div_le_div_of_nonneg_right h1 (by norm_num))
      (div_le_div_of_nonneg_right h2 (by norm_num)) (by positivity) (by norm_num)
  have h6 : |(if j = l then p A st i j / st.r i ^ 2 else 0) / 32| ≤ 1 / 16 / 32 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 32)]
    refine div_le_div_of_nonneg_right ?_ (by norm_num)
    split_ifs
    · rw [abs_of_nonneg h3]; exact h4
    · norm_num
  unfold c2
  refine (abs_sub _ _).trans ?_
  linarith only [h5, h6]

end Num

/-! ### The error theorem -/

section Err

variable (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (k : ℕ) (ε : ℝ)

structure Hyp : Prop where
  clean : IsClean A st
  card : 16 < st.V.card
  lam : L A st ≤ 2
  med : ∀ i σ, IsMedium A st i → u A st i σ ≤ 0
  eps0 : 0 < ε
  eps1 : ε < 1
  m1 : 1 ≤ m
  big : 2 ^ 39 * (m : ℝ) * (n : ℝ) ^ 6 / ε ≤ 2 ^ k

/-- Everything the algorithm needs about its numeric data. -/
structure Concl : Prop where
  Npos : 0 < Nn A st k
  lnpos : 0 < ln A st k
  pd : ∀ a : Fin n → ℝ, a ≠ 0 → 0 < ∑ i, a i * ∑ j, Zn A st k i j * a j
  out : ∀ sol : Fin n → Fin n → ℝ, (∀ j a, ∑ c, Zn A st k a c * sol j c = Yn A st k a j) →
    ∀ j ∈ st.V, ∀ l ∈ st.V,
      |gout A st k j - gradPhi A st j| ≤ ε / (n : ℝ) ^ 2 ∧
      |Hout A st k (∑ a, Yn A st k a j * sol l a) j l - hessPhi A st j l| ≤ ε / (n : ℝ) ^ 2
  sym : ∀ sol : Fin n → Fin n → ℝ, (∀ j a, ∑ c, Zn A st k a c * sol j c = Yn A st k a j) →
    ∀ j l, Hout A st k (∑ a, Yn A st k a j * sol l a) j l
      = Hout A st k (∑ a, Yn A st k a l * sol j a) l j

lemma form_smul_vec (X : Fin n → Fin n → ℝ) (s t : ℝ) (a c : Fin n → ℝ) :
    form X (s • a) (t • c) = s * t * form X a c := by
  rw [form_app, form_app, app_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  ring

lemma BB_mono {X : Fin n → Fin n → ℝ} {c c' : ℝ} (h : BB X c) (hc : c ≤ c') : BB X c' := fun a b =>
  (h a b).trans (mul_le_mul_of_nonneg_right hc (mul_nonneg (nrm_nonneg _) (nrm_nonneg _)))

lemma half_pow_le (M : ℕ) (hM : 1 ≤ M) : (1 - 1 / (M : ℝ)) ^ M ≤ 1 / 2 := by
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have h0 : (0 : ℝ) ≤ 1 - 1 / M := by
    rw [sub_nonneg, div_le_one (by linarith)]; exact hMr
  have h1 : 1 - 1 / (M : ℝ) ≤ Real.exp (-(1 / M)) := by
    have := Real.add_one_le_exp (-(1 / (M : ℝ)))
    linarith only [this]
  refine (pow_le_pow_left₀ h0 h1 M).trans ?_
  rw [← Real.exp_nat_mul]
  have e : (M : ℝ) * -(1 / M) = -1 := by
    have : (M : ℝ) ≠ 0 := by linarith
    field_simp
  rw [e, Real.exp_neg, one_div]
  exact inv_anti₀ two_pos (by linarith only [Real.add_one_le_exp (1 : ℝ)])

theorem num_correct (h : Hyp A st k ε) : Concl A st k ε := by
  obtain ⟨hcl, hcard, hL, hmed, hε0, hε1, hm, hbig⟩ := h
  have hV : st.V.Nonempty := Finset.card_pos.1 (by omega)
  have hn : 17 ≤ n := by
    have := Finset.card_le_univ st.V
    rw [Fintype.card_fin] at this
    omega
  have hnr : (17 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm
  set η := eta n with hηdef
  have hη : 0 < η := eta_pos_of st.V hV
  have hηv : η = 1 / (16 * n) := rfl
  have hη1 : η ≤ 1 := by
    rw [hηv, div_le_one (by positivity)]; linarith
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · exfalso
      rw [h, pow_zero, div_le_one hε0] at hbig
      have h1 : (1 : ℝ) ≤ (n : ℝ) ^ 6 := one_le_pow₀ hn1
      have h2 : (1 : ℝ) ≤ (m : ℝ) * (n : ℝ) ^ 6 := by
        have := mul_le_mul hmr h1 zero_le_one (by linarith)
        linarith only [this]
      have e : (2 : ℝ) ^ 39 * m * (n : ℝ) ^ 6 = 2 ^ 39 * ((m : ℝ) * (n : ℝ) ^ 6) := by ring
      have : (2 : ℝ) ^ 39 * 1 ≤ 2 ^ 39 * ((m : ℝ) * (n : ℝ) ^ 6) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      have h3 : (1 : ℝ) < 2 ^ 39 := one_lt_pow₀ one_lt_two (by norm_num)
      linarith only [this, hbig, e, h3, hε1]
    · exact h
  -- `κ = ε / n⁴`
  set κ := ε / (n : ℝ) ^ 4 with hκ
  have hκ0 : 0 < κ := by positivity
  have hκ1 : κ ≤ 1 := by
    rw [hκ, div_le_one (by positivity)]
    exact le_trans hε1.le (one_le_pow₀ hn1)
  set ρ : ℝ := 2 / 2 ^ k with hρ
  have hρ0 : 0 < ρ := by positivity
  set δ : ℝ := 256 * m * ρ with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hinv : (1 : ℝ) / 2 ^ k ≤ ε / (2 ^ 39 * m * (n : ℝ) ^ 6) := by
    have h1 : 0 < 2 ^ 39 * (m : ℝ) * (n : ℝ) ^ 6 / ε := by positivity
    have := one_div_le_one_div_of_le h1 hbig
    rwa [one_div_div] at this
  have hδn : δ * (n : ℝ) ^ 2 ≤ κ / 2 ^ 30 := by
    have e1 : δ = 512 * m * (1 / 2 ^ k) := by rw [hδ, hρ]; ring
    have h1 : δ ≤ 512 * m * (ε / (2 ^ 39 * m * (n : ℝ) ^ 6)) := by
      rw [e1]; exact mul_le_mul_of_nonneg_left hinv (by positivity)
    have e2 : 512 * (m : ℝ) * (ε / (2 ^ 39 * m * (n : ℝ) ^ 6)) * (n : ℝ) ^ 2 = κ / 2 ^ 30 := by
      have : (m : ℝ) ≠ 0 := by linarith
      have : (n : ℝ) ≠ 0 := hn0.ne'
      rw [hκ]; field_simp; ring
    exact le_trans (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)) e2.le
  have hδκ : δ ≤ κ / 2 ^ 30 := by
    refine le_trans ?_ hδn
    exact le_mul_of_one_le_right hδ0 (one_le_pow₀ hn1)
  have hc : 16 * δ / η ^ 2 ≤ κ / 2 ^ 18 := by
    have e : 16 * δ / η ^ 2 = 2 ^ 12 * (δ * (n : ℝ) ^ 2) := by
      have : (n : ℝ) ≠ 0 := hn0.ne'
      rw [hηv]; field_simp; ring
    rw [e]
    have e2 : κ / 2 ^ 18 = 2 ^ 12 * (κ / 2 ^ 30) := by ring
    rw [e2]
    exact mul_le_mul_of_nonneg_left hδn (by positivity)
  -- the top eigenvector
  obtain ⟨v, hvs, hvn, hvp, hve⟩ := exists_top A st hV
  have hv1 : nrm v = 1 := by unfold nrm; rw [hvn, Real.sqrt_one]
  have hv0 : ∀ a, 0 ≤ v a := fun a => by
    by_cases ha : a ∈ st.V
    · exact (hvp a ha).le
    · rw [hvs a ha]
  set M0 : Fin n → Fin n → ℝ := fun a c => M A st a c with hM0
  have hM0s : ∀ a c, M0 a c = M0 c a := fun a c => M_symm A st a c
  have hM0o : ∀ a c, a ∉ st.V → M0 a c = 0 := fun a c ha => M_off A st hcl a c ha
  have happ : ∀ z, app M0 z = M A st *ᵥ z := fun z => rfl
  have hform : ∀ a c, form M0 a c = a ⬝ᵥ (M A st *ᵥ c) := fun a c => form_app _ _ _
  have heig : app M0 v = L A st • v := by
    funext a
    by_cases ha : a ∈ st.V
    · rw [happ, hve a ha]; rfl
    · simp [app, hM0o a _ ha, hvs a ha]
  have hpsd : ∀ z, 0 ≤ form M0 z z := fun z => by rw [hform]; exact quad_M_nonneg ..
  have hgap : ∀ z, (∀ a, a ∉ st.V → z a = 0) → z ⬝ᵥ v = 0 →
      form M0 z z ≤ (L A st - η) * nrm z ^ 2 := by
    intro z hz hzv
    rw [hform, nrm_sq]
    exact gap A st hV v hvs hvn hvp hve z hz hzv
  have hLη : η ≤ L A st := by
    have h1 := quad_le_L A st (oneV st) (oneV_supp st)
    rw [quad_M, add_mulVec, dotProduct_add, sum_oneV_sq] at h1
    have h2 : oneV st ⬝ᵥ oneV st = st.V.card := by
      rw [← sum_oneV_sq]; simp only [dotProduct, sq]
    rw [h2] at h1
    have h3 := quad_W_nonneg A st (oneV st)
    have h4 := quad_B_nonneg A st (oneV st)
    have hs : (1 : ℝ) ≤ st.V.card := by exact_mod_cast (show 1 ≤ st.V.card by omega)
    have hs0 : (0 : ℝ) < st.V.card := by linarith
    have h5 : η * st.V.card ≤ L A st := by
      refine le_of_mul_le_mul_right ?_ hs0
      have e : η * (st.V.card : ℝ) * st.V.card = eta n * (st.V.card : ℝ) ^ 2 := by
        rw [← hηdef]; ring
      linarith only [h1, h3, h4, e]
    exact le_trans (le_mul_of_one_le_right hη.le hs) h5
  have hL0 : 0 ≤ L A st := le_trans hη.le hLη
  -- error of the matrix
  have hu0 : ∀ i ∈ med A st, ∀ σ : Bool, u A st i σ / 32 ≤ 0 := fun i hi σ =>
    div_nonpos_of_nonpos_of_nonneg (hmed i σ ((mem_med A st i).1 hi)) (by norm_num)
  have halpha : ∀ i ∈ med A st, ∀ σ, |alpha A st k i σ - w A st i σ| ≤ 128 / st.r i ^ 4 * ρ := by
    intro i hi σ
    have hw : w A st i σ = 128 / st.r i ^ 4 * Real.exp (u A st i σ / 32) := by
      have hK : (2 * K : ℝ) = 32 := by unfold K; norm_num
      unfold w
      rw [hK]
      congr 1
      unfold K; ring
    unfold alpha
    rw [hw, ← mul_sub, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 128 / st.r i ^ 4)]
    exact mul_le_mul_of_nonneg_left (eap_err k hk1 _ (hu0 i hi σ)) (by positivity)
  have hE : BB (fun a c => Mn A st k a c - M0 a c) δ := by
    have e : (fun a c => Mn A st k a c - M0 a c)
        = Wf A st (fun i σ => alpha A st k i σ - w A st i σ) := by
      funext a c; exact Mn_sub A st k a c
    rw [e]
    exact BB_err A st hcl _ ρ hρ0.le halpha
  have hMto : ∀ a c, a ∉ st.V → Mn A st k a c = 0 := by
    intro a c ha
    have h1 := Mn_sub A st k a c
    have h2 : M A st a c = 0 := hM0o a c ha
    have h3 : Wf A st (fun i σ => alpha A st k i σ - w A st i σ) a c = 0 := by
      unfold Wf
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun σ _ => ?_
      rw [p_off A st hcl i a ha, zero_mul, mul_zero]
    rw [h2, h3, sub_zero] at h1
    exact h1
  have hδη : δ ≤ 1 / 2 ^ 30 := hδκ.trans (div_le_div_of_nonneg_right hκ1 (by positivity))
  have hs1 : 4 * δ ≤ η ^ 2 := by
    have h1 : δ * (n : ℝ) ^ 2 ≤ 1 / 2 ^ 30 :=
      hδn.trans (div_le_div_of_nonneg_right hκ1 (by positivity))
    have e : η ^ 2 = 1 / 256 / (n : ℝ) ^ 2 := by rw [hηv]; ring
    rw [e, le_div_iff₀ (by positivity)]
    have : (4 : ℝ) * (1 / 2 ^ 30) ≤ 1 / 256 := by norm_num
    linarith only [h1, this]
  have hsn : Real.sqrt n ≤ n := by
    rw [Real.sqrt_le_left hn0.le]
    exact le_self_pow₀ hn1 two_ne_zero
  have hs2 : δ * (1 + (Real.sqrt n + 16 * δ / η ^ 2)) ≤ η ^ 2 / 8 := by
    have h1 : 1 + (Real.sqrt n + 16 * δ / η ^ 2) ≤ 3 * n := by
      have : κ / 2 ^ 18 ≤ 1 :=
        (div_le_self hκ0.le (one_le_pow₀ one_le_two)).trans hκ1
      linarith only [hsn, hc, this, hn1]
    have h2 : δ * (n : ℝ) ^ 2 ≤ 1 / 2 ^ 30 :=
      hδn.trans (div_le_div_of_nonneg_right hκ1 (by positivity))
    refine (mul_le_mul_of_nonneg_left h1 hδ0).trans ?_
    have e : η ^ 2 / 8 = 1 / 2048 / (n : ℝ) ^ 2 := by rw [hηv]; ring
    rw [e, le_div_iff₀ (by positivity)]
    have h3 : δ * (n : ℝ) ^ 3 ≤ δ * (n : ℝ) ^ 6 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn1 (by norm_num)) hδ0
    have h4 : δ * (n : ℝ) ^ 6 ≤ 1 / 2 ^ 30 := by
      have e1 : δ = 512 * m * (1 / 2 ^ k) := by rw [hδ, hρ]; ring
      have h5 : δ ≤ 512 * m * (ε / (2 ^ 39 * m * (n : ℝ) ^ 6)) := by
        rw [e1]; exact mul_le_mul_of_nonneg_left hinv (by positivity)
      have e2 : 512 * (m : ℝ) * (ε / (2 ^ 39 * m * (n : ℝ) ^ 6)) * (n : ℝ) ^ 6 = ε / 2 ^ 30 := by
        have : (m : ℝ) ≠ 0 := by linarith
        have : (n : ℝ) ≠ 0 := hn0.ne'
        field_simp; ring
      exact le_trans (mul_le_mul_of_nonneg_right h5 (by positivity))
        (e2.le.trans (div_le_div_of_nonneg_right hε1.le (by positivity)))
    have e3 : δ * (3 * n) * (n : ℝ) ^ 2 = 3 * (δ * (n : ℝ) ^ 3) := by ring
    have : (3 : ℝ) * (1 / 2 ^ 30) ≤ 1 / 2048 := by norm_num
    linarith only [e3, h3, h4, this]
  -- power iteration
  obtain ⟨hys, hapos, hz⟩ := power_iter st.V M0 (Mn A st k) v (L A st) η δ hM0s hM0o hMto hvs hv1
    hv0 heig (fun z _ => hpsd z) hgap hη hη1 hLη hL hE hδ0 hs1 hs2 (oneV st) (fun _ => rfl)
    (128 * n * k)
  set y := yn A st k with hy
  have hyn : (app (Mn A st k))^[128 * n * k] (oneV st) = y := rfl
  rw [hyn] at hys hapos hz
  set τ := (1 - η / 8) ^ (128 * n * k) * Real.sqrt n + 16 * δ / η ^ 2 with hτ
  have hτ0 : 0 ≤ τ := by
    have : 0 ≤ 1 - η / 8 := by linarith only [hη1]
    exact add_nonneg (mul_nonneg (pow_nonneg this _) (Real.sqrt_nonneg _)) (by positivity)
  have hτle : τ ≤ κ / 2 ^ 17 := by
    have hpow : (1 - η / 8) ^ (128 * n * k) ≤ 1 / 2 ^ k := by
      have e : η / 8 = 1 / ((128 * n : ℕ) : ℝ) := by
        rw [hηv]; push_cast; ring
      rw [pow_mul, e]
      have h1 := half_pow_le (128 * n) (by omega)
      have h0 : (0 : ℝ) ≤ 1 - 1 / ((128 * n : ℕ) : ℝ) := by
        rw [← e]; linarith only [hη1]
      refine (pow_le_pow_left₀ (pow_nonneg h0 _) h1 k).trans (le_of_eq ?_)
      rw [div_pow, one_pow]
    have h2 : (1 - η / 8) ^ (128 * n * k) * Real.sqrt n ≤ κ / 2 ^ 39 := by
      refine (mul_le_mul (hpow.trans hinv) hsn (Real.sqrt_nonneg _) (by positivity)).trans ?_
      have e : ε / (2 ^ 39 * m * (n : ℝ) ^ 6) * n = κ / 2 ^ 39 / (m * n) := by
        have : (m : ℝ) ≠ 0 := by linarith
        have : (n : ℝ) ≠ 0 := hn0.ne'
        rw [hκ]; field_simp
      rw [e]
      refine div_le_self (by positivity) ?_
      have := mul_le_mul hmr hn1 zero_le_one (by linarith)
      linarith only [this]
    have : κ / 2 ^ 39 + κ / 2 ^ 18 ≤ κ / 2 ^ 17 := by linarith only [hκ0]
    linarith only [h2, hc, this]
  -- the unit vector
  set a := v ⬝ᵥ y with ha
  have hy0 : nrm y ≠ 0 := by
    intro h
    have := abs_dot_le v y
    rw [hv1, h, mul_zero, ← ha] at this
    have := le_abs_self a
    linarith
  have hynpos : 0 < nrm y := lt_of_le_of_ne (nrm_nonneg _) (Ne.symm hy0)
  have hN : Nn A st k = nrm y ^ 2 := by rw [nrm_sq]; rfl
  have hNpos : 0 < Nn A st k := by rw [hN]; positivity
  set uu : Fin n → ℝ := (nrm y)⁻¹ • y with huu
  have huu1 : nrm uu = 1 := by
    rw [huu, nrm_smul, abs_of_pos (inv_pos.2 hynpos), inv_mul_cancel₀ hy0]
  have huus : ∀ c, c ∉ st.V → uu c = 0 := fun c hc => by simp [huu, hys c hc]
  set t := nrm (uu - v) with ht
  have ht2 : t ≤ 2 * τ := by
    refine nrm_le_of_sq _ _ (by linarith only [hτ0]) ?_
    set c := v ⬝ᵥ uu with hcdef
    have hc' : c = a / nrm y := by
      rw [hcdef, huu, dotProduct_smul, ← ha, smul_eq_mul, inv_mul_eq_div]
    have hc0 : 0 < c := by rw [hc']; exact div_pos hapos hynpos
    have hvv : v ⬝ᵥ v = 1 := by rw [dot_self_nrm, hv1, one_pow]
    have huuu : uu ⬝ᵥ uu = 1 := by rw [dot_self_nrm, huu1, one_pow]
    have e1 : ∑ j, (uu - v) j ^ 2 = 2 - 2 * c := by
      have : ∑ j, (uu - v) j ^ 2 = (uu - v) ⬝ᵥ (uu - v) := by simp only [dotProduct, sq]
      rw [this, sub_dotProduct, dotProduct_sub, dotProduct_sub, huuu, hvv, dotProduct_comm uu v,
        ← hcdef]
      ring
    have hya : a ≤ nrm y := by
      have := (le_abs_self _).trans (abs_dot_le v y)
      rwa [hv1, one_mul, ← ha] at this
    have hc1 : c ≤ 1 := by rw [hc', div_le_one hynpos]; exact hya
    have hz2 : nrm (y - a • v) ^ 2 = nrm y ^ 2 - a ^ 2 := by
      rw [← dot_self_nrm, sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct,
        smul_dotProduct, dotProduct_smul, dotProduct_smul, hvv, dot_self_nrm, dotProduct_comm y v,
        ← ha]
      simp only [smul_eq_mul]; ring
    have h3 : nrm y ^ 2 - a ^ 2 ≤ (τ * nrm y) ^ 2 := by
      rw [← hz2]
      refine pow_le_pow_left₀ (nrm_nonneg _) (hz.trans ?_) 2
      exact mul_le_mul_of_nonneg_left hya hτ0
    have h4 : 1 - c ^ 2 ≤ τ ^ 2 := by
      have e : c ^ 2 = a ^ 2 / nrm y ^ 2 := by rw [hc', div_pow]
      rw [e, sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
      have e2 : (1 - τ ^ 2) * nrm y ^ 2 = nrm y ^ 2 - (τ * nrm y) ^ 2 := by ring
      linarith only [h3, e2]
    have h5 : 1 - c ≤ 1 - c ^ 2 := by
      have : c ^ 2 ≤ c := by
        rw [sq]; exact mul_le_of_le_one_left hc0.le hc1
      linarith only [this]
    rw [e1]
    have : (2 * τ) ^ 2 = 4 * τ ^ 2 := by ring
    rw [this]
    linarith only [h4, h5, sq_nonneg τ]
  have ht0 : 0 ≤ t := nrm_nonneg _
  set e := δ + t with he
  have he0 : 0 ≤ e := add_nonneg hδ0 ht0
  have hele : e ≤ κ / 2 ^ 15 := by
    have : κ / 2 ^ 30 + 2 * (κ / 2 ^ 17) ≤ κ / 2 ^ 15 := by linarith only [hκ0]
    linarith only [hδκ, ht2, hτle, this, he]
  have heη : e ≤ η / 100 := by
    have h1 : κ ≤ 1 / n := by
      rw [hκ]
      exact div_le_div₀ zero_le_one hε1.le hn0 (le_self_pow₀ hn1 (by norm_num))
    have h2 : κ / 2 ^ 15 ≤ 1 / n / 2 ^ 15 := div_le_div_of_nonneg_right h1 (by positivity)
    have h3 : 1 / (n : ℝ) / 2 ^ 15 ≤ η / 100 := by
      have e1 : η / 100 = 1 / n / 1600 := by rw [hηv]; ring
      rw [e1]
      exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num)
    exact hele.trans (h2.trans h3)
  have he1 : e ≤ 1 / 100 := heη.trans (div_le_div_of_nonneg_right hη1 (by norm_num))
  -- homogeneity
  have hhom : ∀ X : Fin n → Fin n → ℝ, form X y y / Nn A st k = form X uu uu := by
    intro X
    rw [huu, form_smul_vec, hN]
    field_simp
  -- bounds on the exact matrices
  have hBM : BB M0 2 := by
    intro p q
    let S : Submodule ℝ (Fin n → ℝ) :=
      { carrier := {w | ∀ c, c ∉ st.V → w c = 0}
        add_mem' := fun {p q} hp hq c hc => by simp [hp c hc, hq c hc]
        zero_mem' := fun _ _ => rfl
        smul_mem' := fun s p hp c hc => by simp [hp c hc] }
    have hres : ∀ p q, form M0 p q = form M0 (res st p) (res st q) := by
      intro p q
      unfold form
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
      by_cases ha : a ∈ st.V
      · by_cases hc : c ∈ st.V
        · simp [res, ha, hc]
        · rw [hM0s, hM0o c a hc]; ring
      · rw [hM0o a c ha]; ring
    have h1 := polar M0 hM0s 2 S (fun z _ => hpsd z)
      (fun z hz => by
        rw [hform, nrm_sq]
        exact (quad_le_L A st z hz).trans
          (mul_le_mul_of_nonneg_right hL (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
      (res st p) (res st q) (res_supp st p) (res_supp st q)
    rw [hres]
    exact h1.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul (nrm_res_le st p) (nrm_res_le st q) (nrm_nonneg _) (nrm_nonneg _)) (by norm_num))
  have hX1 : ∀ j, BB (X1 A st st.x j) 1 := by
    intro j
    have h1 := BB_exact A st hcl hL (fun i σ => w A st i σ * (du A st st.x i σ j / 32)) (1 / 64)
      (by norm_num) (fun i hi σ => by
        rw [abs_mul, abs_of_nonneg (w_nonneg ..), mul_comm (1 / 64 : ℝ)]
        refine mul_le_mul_of_nonneg_left ?_ (w_nonneg ..)
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 32)]
        linarith only [(du_le A st hcl i hi σ j).1])
    exact BB_mono h1 (by norm_num)
  have hX2 : ∀ j l, BB (X2 A st st.x j l) 1 := by
    intro j l
    have h1 := BB_exact A st hcl hL (fun i σ => w A st i σ * c2 A st st.x i σ j l) (1 / 64)
      (by norm_num) (fun i hi σ => by
        rw [abs_mul, abs_of_nonneg (w_nonneg ..), mul_comm (1 / 64 : ℝ)]
        exact mul_le_mul_of_nonneg_left (c2_le A st hcl i hi σ j l) (w_nonneg ..))
    exact BB_mono h1 (by norm_num)
  have hE1 : ∀ j, BB (fun a c => X1n A st k j a c - X1 A st st.x j a c) δ := by
    intro j
    have e1 : (fun a c => X1n A st k j a c - X1 A st st.x j a c) = Wf A st
        (fun i σ => (alpha A st k i σ - w A st i σ) * (du A st st.x i σ j / 32)) := by
      funext a c
      show Wf A st _ a c - Wf A st (fun i σ => w A st i σ * (du A st st.x i σ j / 32)) a c = _
      unfold Wf
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun σ _ => by ring
    rw [e1]
    refine BB_err A st hcl _ ρ hρ0.le (fun i hi σ => ?_)
    rw [abs_mul]
    refine le_trans (mul_le_of_le_one_right (abs_nonneg _) ?_) (halpha i hi σ)
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 32)]
    linarith only [(du_le A st hcl i hi σ j).1]
  have hE2 : ∀ j l, BB (fun a c => X2n A st k j l a c - X2 A st st.x j l a c) δ := by
    intro j l
    have e1 : (fun a c => X2n A st k j l a c - X2 A st st.x j l a c) = Wf A st
        (fun i σ => (alpha A st k i σ - w A st i σ) * c2 A st st.x i σ j l) := by
      funext a c
      show Wf A st _ a c - Wf A st (fun i σ => w A st i σ * c2 A st st.x i σ j l) a c = _
      unfold Wf
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun σ _ => by ring
    rw [e1]
    refine BB_err A st hcl _ ρ hρ0.le (fun i hi σ => ?_)
    rw [abs_mul]
    exact le_trans (mul_le_of_le_one_right (abs_nonneg _)
      ((c2_le A st hcl i hi σ j l).trans (by norm_num))) (halpha i hi σ)
  -- eigenvalue
  have hln : ln A st k = form (Mn A st k) uu uu := hhom _
  have hlnL : |ln A st k - L A st| ≤ 4 * e := by
    have h1 := form_pert hBM hE (by norm_num) hδ0 uu v huu1 hv1 le_rfl
    have h2 : form M0 v v = L A st := by
      rw [form_app, heig, dotProduct_smul, dot_self_nrm, hv1]; simp
    rw [h2, ← hln, ← ht] at h1
    linarith only [h1, he, hδ0]
  have hlnη : η / 2 ≤ ln A st k := by
    have := (abs_le.1 hlnL).1
    linarith only [this, hLη, heη, hη]
  have hlnpos : 0 < ln A st k := lt_of_lt_of_le (by linarith only [hη]) hlnη
  -- the matrix `Z`
  set Z0 : Fin n → Fin n → ℝ := fun a c => (if a = c then L A st else 0) - M0 a c + v a * v c
    with hZ0
  have hZform : ∀ (Mx : Fin n → Fin n → ℝ) (s : ℝ) (w p q : Fin n → ℝ),
      form (fun a c => (if a = c then s else 0) - Mx a c + w a * w c) p q
        = s * (p ⬝ᵥ q) - form Mx p q + (p ⬝ᵥ w) * (w ⬝ᵥ q) := by
    intro Mx s w p q
    have h1 : form (fun a c => if a = c then s else 0) p q = s * (p ⬝ᵥ q) := by
      unfold form dotProduct
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single a]
      · simp only [if_true]; ring
      · intro c _ hc; simp only [if_neg (Ne.symm hc)]; ring
      · simp
    have h2 : form (fun a c => w a * w c) p q = (p ⬝ᵥ w) * (w ⬝ᵥ q) := by
      unfold form dotProduct
      rw [Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by ring
    rw [← h1, ← h2]
    unfold form
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ => by ring
  have hZn : Zn A st k = fun a c =>
      (if a = c then ln A st k else 0) - Mn A st k a c + uu a * uu c := by
    funext a c
    unfold Zn
    rw [← hy, hN, huu]
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
  have hZdiff : ∀ p q, |form (Zn A st k) p q - form Z0 p q| ≤ 6 * e * (nrm p * nrm q) := by
    intro p q
    have e1 : form (Zn A st k) p q - form Z0 p q
        = (ln A st k - L A st) * (p ⬝ᵥ q) - form (fun a c => Mn A st k a c - M0 a c) p q
          + ((p ⬝ᵥ (uu - v)) * (uu ⬝ᵥ q) + (p ⬝ᵥ v) * ((uu - v) ⬝ᵥ q)) := by
      have h2 : form (fun a c => Mn A st k a c - M0 a c) p q
          = form (Mn A st k) p q - form M0 p q := by
        unfold form
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun c _ => by ring
      rw [hZn, hZ0, hZform, hZform, h2, dotProduct_sub, sub_dotProduct]
      ring
    have hpq := mul_nonneg (nrm_nonneg p) (nrm_nonneg q)
    have b1 : |(ln A st k - L A st) * (p ⬝ᵥ q)| ≤ 4 * e * (nrm p * nrm q) := by
      rw [abs_mul]
      exact mul_le_mul hlnL (abs_dot_le _ _) (abs_nonneg _) (by linarith only [he0])
    have b2 := hE p q
    have b3 : |(p ⬝ᵥ (uu - v)) * (uu ⬝ᵥ q)| ≤ t * (nrm p * nrm q) := by
      rw [abs_mul]
      have h1 := abs_dot_le p (uu - v)
      have h2 := abs_dot_le uu q
      rw [huu1, one_mul] at h2
      refine (mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg (nrm_nonneg _) (nrm_nonneg _))).trans
        (le_of_eq ?_)
      rw [← ht]; ring
    have b4 : |(p ⬝ᵥ v) * ((uu - v) ⬝ᵥ q)| ≤ t * (nrm p * nrm q) := by
      rw [abs_mul]
      have h1 := abs_dot_le p v
      have h2 := abs_dot_le (uu - v) q
      rw [hv1, mul_one] at h1
      refine (mul_le_mul h1 h2 (abs_nonneg _) (nrm_nonneg _)).trans (le_of_eq ?_)
      rw [← ht]; ring
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    refine (add_le_add (abs_sub _ _) (abs_add_le _ _)).trans ?_
    have : (4 * e + δ + 2 * t) * (nrm p * nrm q) ≤ 6 * e * (nrm p * nrm q) :=
      mul_le_mul_of_nonneg_right (by linarith only [he, hδ0, ht0]) hpq
    linarith only [b1, b2, b3, b4, this]
  -- `Z0` is positive definite
  have hvv : v ⬝ᵥ v = 1 := by rw [dot_self_nrm, hv1, one_pow]
  have hZ0pd : ∀ z, η * nrm z ^ 2 ≤ form Z0 z z := by
    intro z
    set zV := res st z with hzV
    set s := v ⬝ᵥ z with hs
    have hsV : v ⬝ᵥ zV = s := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j ∈ st.V
      · simp [hzV, res, hj]
      · rw [hvs j hj, zero_mul, zero_mul]
    set w := zV - s • v with hw
    have hws : ∀ c, c ∉ st.V → w c = 0 := fun c hc => by
      simp [hw, hzV, res, hc, hvs c hc]
    have hwv : w ⬝ᵥ v = 0 := by
      rw [hw, sub_dotProduct, smul_dotProduct, hvv, dotProduct_comm zV v, hsV, smul_eq_mul]; ring
    have hMz : form M0 z z = form M0 zV zV := by
      unfold form
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
      by_cases ha : a ∈ st.V
      · by_cases hc : c ∈ st.V
        · simp [hzV, res, ha, hc]
        · rw [hM0s, hM0o c a hc]; ring
      · rw [hM0o a c ha]; ring
    have hzVd : zV = s • v + w := by rw [hw]; abel
    have hMv : form M0 v v = L A st := by
      rw [form_app, heig, dotProduct_smul, hvv]; simp
    have hMwv : form M0 w v = 0 := by
      rw [form_app, heig, dotProduct_smul, hwv, smul_zero]
    have hMvw : form M0 v w = 0 := by rw [form_symm M0 hM0s]; exact hMwv
    have hMexp : form M0 zV zV = s ^ 2 * L A st + form M0 w w := by
      rw [form_app, hzVd, app_add, app_smul, add_dotProduct, dotProduct_add, dotProduct_add,
        smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_dotProduct, ← form_app,
        ← form_app, ← form_app, ← form_app, hMv, hMwv, hMvw]
      simp only [smul_eq_mul]; ring
    have hnzV : nrm zV ^ 2 = s ^ 2 + nrm w ^ 2 := by
      rw [← dot_self_nrm, ← dot_self_nrm, hzVd, add_dotProduct, dotProduct_add, dotProduct_add,
        smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_dotProduct, hvv, hwv,
        dotProduct_comm v w, hwv]
      simp only [smul_eq_mul]; ring
    have hzn : nrm zV ^ 2 ≤ nrm z ^ 2 :=
      pow_le_pow_left₀ (nrm_nonneg _) (nrm_res_le st z) 2
    rw [hZ0, hZform, dot_self_nrm, hMz, hMexp, dotProduct_comm z v, ← hs]
    have hg := hgap w hws hwv
    have h1 : η * (nrm z ^ 2 - nrm zV ^ 2) ≤ L A st * (nrm z ^ 2 - nrm zV ^ 2) :=
      mul_le_mul_of_nonneg_right hLη (by linarith only [hzn])
    have h2 : η * s ^ 2 ≤ 1 * s ^ 2 := mul_le_mul_of_nonneg_right hη1 (sq_nonneg _)
    rw [hnzV] at h1
    nlinarith only [h1, h2, hg]
  have hZnpd : ∀ z, η / 2 * nrm z ^ 2 ≤ form (Zn A st k) z z := by
    intro z
    have h1 := (abs_le.1 (hZdiff z z)).1
    have h2 := hZ0pd z
    have h3 : 6 * e * (nrm z * nrm z) ≤ η / 2 * nrm z ^ 2 := by
      rw [← sq]
      exact mul_le_mul_of_nonneg_right (by linarith only [heη, hη]) (sq_nonneg _)
    linarith only [h1, h2, h3]
  have hpd : ∀ z : Fin n → ℝ, z ≠ 0 → 0 < ∑ i, z i * ∑ j, Zn A st k i j * z j := by
    intro z hz0
    have e1 : ∑ i, z i * ∑ j, Zn A st k i j * z j = form (Zn A st k) z z := by
      rw [form_app]; rfl
    rw [e1]
    refine lt_of_lt_of_le (mul_pos (half_pos hη) (pow_pos ?_ 2)) (hZnpd z)
    refine lt_of_le_of_ne (nrm_nonneg _) (fun h => hz0 ?_)
    funext j
    have h2 := nrm_sq z
    rw [← h] at h2
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (z k))).1
      (by rw [← h2]; norm_num) j (Finset.mem_univ j)
    simpa using this
  -- consequences for a solution
  have hsym_sol : ∀ sol : Fin n → Fin n → ℝ,
      (∀ j a, ∑ c, Zn A st k a c * sol j c = Yn A st k a j) →
      ∀ j l, ∑ a, Yn A st k a j * sol l a = ∑ a, Yn A st k a l * sol j a := by
    intro sol hsol j l
    have hZs : ∀ a c, Zn A st k a c = Zn A st k c a := by
      intro a c
      have hMs : Mn A st k a c = Mn A st k c a := by
        unfold Mn Wf base
        have hB : B A st a c = B A st c a := by
          rw [B_apply, B_apply]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases h : a = c
          · subst h; rfl
          · rw [if_neg h, if_neg (Ne.symm h)]
        rw [hB]
        congr 1
        · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun σ _ => by ring
        · ring
      unfold Zn
      rw [hMs]
      by_cases h : a = c
      · subst h; rfl
      · rw [if_neg h, if_neg (Ne.symm h)]; ring
    have h1 : ∀ j l, ∑ a, Yn A st k a j * sol l a = form (Zn A st k) (sol j) (sol l) := by
      intro j l
      unfold form
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← hsol j a, Finset.sum_mul]
      exact Finset.sum_congr rfl fun c _ => by rw [hZs a c]; ring
    rw [h1, h1, form_symm _ hZs]
  refine ⟨hNpos, hlnpos, hpd, ?_, ?_⟩
  swap
  · intro sol hsol j l
    unfold Hout
    rw [hsym_sol sol hsol j l, mul_comm (gv A st k j) (gv A st k l)]
    have hS : Sn A st k j l = Sn A st k l j := by
      have : X2n A st k j l = X2n A st k l j := by
        unfold X2n
        congr 1
        funext i σ
        congr 1
        unfold c2
        by_cases h : j = l
        · subst h; rfl
        · rw [if_neg h, if_neg (Ne.symm h)]; ring
      unfold Sn; rw [this]
    have hd : (if j = l then 2 * eta n else 0) = (if l = j then 2 * eta n else 0) := by
      by_cases h : j = l
      · subst h; rfl
      · rw [if_neg h, if_neg (Ne.symm h)]
    rw [hS, hd]
    ring
  intro sol hsol j hj l hl
  -- gradient entries
  set lj := fun d => form (X1 A st st.x d) v v with hlj
  have hlj1 : ∀ d, |lj d| ≤ 1 := by
    intro d
    have := hX1 d v v
    rwa [hv1, mul_one, mul_one] at this
  have hgv : ∀ d, |gv A st k d - lj d| ≤ 2 * e := by
    intro d
    have h1 := form_pert (hX1 d) (hE1 d) zero_le_one hδ0 uu v huu1 hv1 le_rfl
    rw [← ht] at h1
    have e1 : gv A st k d = form (X1n A st k d) uu uu := hhom _
    rw [e1]
    linarith only [h1, he, hδ0]
  have hgv2 : ∀ d, |gv A st k d| ≤ 2 := by
    intro d
    have h1 := abs_sub_abs_le_abs_sub (gv A st k d) (lj d)
    linarith only [h1, hgv d, hlj1 d, he1]
  set m0 := max (L A st - 1) 0 with hm0
  have hm00 : 0 ≤ m0 := le_max_right _ _
  have hm01 : m0 ≤ 1 := max_le (by linarith only [hL]) zero_le_one
  have hmm0 : 0 ≤ mm A st k := le_max_right _ _
  have hmmd : |mm A st k - m0| ≤ 4 * e := by
    refine le_trans ?_ hlnL
    refine (abs_max_sub_max_le_abs _ _ _).trans (le_of_eq ?_)
    congr 1; ring
  have hmm2 : mm A st k ≤ 2 := by
    have := (abs_le.1 hmmd).2
    linarith only [this, hm01, he1]
  have hsq : |mm A st k ^ 2 - m0 ^ 2| ≤ 12 * e := by
    have e1 : mm A st k ^ 2 - m0 ^ 2 = (mm A st k - m0) * (mm A st k + m0) := by ring
    rw [e1, abs_mul, abs_of_nonneg (add_nonneg hmm0 hm00)]
    refine (mul_le_mul hmmd (show mm A st k + m0 ≤ 3 by linarith only [hmm2, hm01])
      (add_nonneg hmm0 hm00) (by linarith only [he0])).trans (le_of_eq (by ring))
  have hm02 : |m0 ^ 2| ≤ 1 := by
    rw [abs_of_nonneg (sq_nonneg _)]; exact pow_le_one₀ hm00 hm01
  have hfinal : ∀ C : ℝ, C ≤ 2 ^ 15 → C * (n : ℝ) ^ 2 * e ≤ ε / (n : ℝ) ^ 2 := by
    intro C hC
    have h1 : C * (n : ℝ) ^ 2 * e ≤ 2 ^ 15 * (n : ℝ) ^ 2 * (κ / 2 ^ 15) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hC (sq_nonneg _)) hele he0 (by positivity)
    refine h1.trans (le_of_eq ?_)
    have : (n : ℝ) ≠ 0 := hn0.ne'
    rw [hκ]; field_simp
  -- the potential derivatives
  obtain ⟨_, v1, hv1s, hv1o, hv1e, hhess⟩ := phi_formulas A st hV j l v hvs hvn hvp hve
  have hgrad := (phi_formulas A st hV j j v hvs hvn hvp hve).1
  have hgradj : gradPhi A st j = 3 * m0 ^ 2 * lj j - 2 * eta n * st.x j := by
    unfold gradPhi dPhi
    rw [if_pos hj, hgrad]
  have hhessjl : hessPhi A st j l = 3 * m0 ^ 2 * (form (X2 A st st.x j l) v v
        + 2 * form (X1 A st st.x l) v1 v) + 6 * m0 * lj j * lj l
        - (if j = l then 2 * eta n else 0) := by
    unfold hessPhi
    rw [if_pos ⟨hj, hl⟩, hhess]
  constructor
  · rw [hgradj]
    unfold gout
    have e1 : 3 * mm A st k ^ 2 * gv A st k j - 2 * eta n * st.x j
          - (3 * m0 ^ 2 * lj j - 2 * eta n * st.x j)
        = 3 * ((mm A st k ^ 2 - m0 ^ 2) * gv A st k j + m0 ^ 2 * (gv A st k j - lj j)) := by ring
    rw [e1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    have h1 : |(mm A st k ^ 2 - m0 ^ 2) * gv A st k j| ≤ 12 * e * 2 := by
      rw [abs_mul]
      exact mul_le_mul hsq (hgv2 j) (abs_nonneg _) (by linarith only [he0])
    have h2 : |m0 ^ 2 * (gv A st k j - lj j)| ≤ 1 * (2 * e) := by
      rw [abs_mul]
      exact mul_le_mul hm02 (hgv j) (abs_nonneg _) zero_le_one
    have h3 := abs_add_le ((mm A st k ^ 2 - m0 ^ 2) * gv A st k j)
      (m0 ^ 2 * (gv A st k j - lj j))
    have h4 : e ≤ (n : ℝ) ^ 2 * e := le_mul_of_one_le_left he0 (one_le_pow₀ hn1)
    have h5 := hfinal 78 (by norm_num)
    linarith only [h1, h2, h3, h4, h5]
  -- Hessian entries
  have hinj : Function.Injective (Matrix.of Z0).mulVecLin := by
    refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
    have h1 := hZ0pd z
    have e1 : form Z0 z z = 0 := by
      have e2 : app Z0 z = (Matrix.of Z0).mulVecLin z := rfl
      rw [form_app, e2, hz, dotProduct_zero]
    rw [e1] at h1
    have h2 : nrm z ^ 2 ≤ 0 :=
      nonpos_of_mul_nonpos_right h1 hη
    have h3 : ∑ i, z i ^ 2 = 0 := by
      rw [← nrm_sq]; exact le_antisymm h2 (sq_nonneg _)
    funext i
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (z k))).1 h3 i
      (Finset.mem_univ i)
    simpa using this
  set ww := fun d => app (X1 A st st.x d) v with hww
  have hZapp : ∀ z, app Z0 z = fun a => L A st * z a - app M0 z a + v a * (v ⬝ᵥ z) := by
    intro z
    funext a
    unfold app dotProduct
    simp only [hZ0, add_mul, sub_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true, mul_assoc,
      ← Finset.mul_sum]
  have hZv : app Z0 v = v := by
    rw [hZapp, heig, hvv]
    funext a
    simp
  obtain ⟨aj, haj⟩ := LinearMap.surjective_of_injective hinj (ww j)
  have haj' : app Z0 aj = ww j := haj
  have hwoff : ∀ d c, c ∉ st.V → ww d c = 0 := by
    intro d c hc
    refine Finset.sum_eq_zero fun c' _ => ?_
    have : X1 A st st.x d c c' = 0 := by
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun σ _ => ?_
      rw [p_off A st hcl i c hc, zero_mul, mul_zero]
    rw [this, zero_mul]
  have hv1eq : v1 = aj - lj j • v := by
    have h1 : app Z0 v1 = ww j - lj j • v := by
      rw [hZapp, hv1o]
      funext a
      simp only [mul_zero, add_zero, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      by_cases ha : a ∈ st.V
      · have h2 := hv1e a ha
        have e2 : app M0 v1 a = (M A st *ᵥ v1) a := rfl
        change app (X1 A st st.x j) v a + (M A st *ᵥ v1) a = lj j * v a + L A st * v1 a at h2
        rw [e2]
        change L A st * v1 a - (M A st *ᵥ v1) a = app (X1 A st st.x j) v a - lj j * v a
        linarith only [h2]
      · have e2 : app M0 v1 a = 0 := by simp [app, hM0o a _ ha]
        rw [e2, hv1s a ha, hwoff j a ha, hvs a ha]; ring
    have h2 : app Z0 (aj - lj j • v) = ww j - lj j • v := by
      rw [app_sub, app_smul, haj', hZv]
    exact hinj (h1.trans h2.symm)
  have hform1 : form (X1 A st st.x l) v1 v = ww l ⬝ᵥ aj - lj j * lj l := by
    rw [form_app, hv1eq, sub_dotProduct, smul_dotProduct, smul_eq_mul]
    congr 1
    · exact dotProduct_comm _ _
    · rw [← form_app]
  -- numeric solution
  set at_ := fun d => (nrm y)⁻¹ • sol d with hat
  set wt := fun d => app (X1n A st k d) uu with hwt
  have hsol' : ∀ d, app (Zn A st k) (at_ d) = wt d := by
    intro d
    rw [hat, hwt]
    simp only
    rw [app_smul, huu, app_smul]
    congr 1
    funext a
    exact hsol d a
  have hwtd : ∀ d, nrm (wt d - ww d) ≤ e := by
    intro d
    have h1 := app_pert (hX1 d) (hE1 d) zero_le_one hδ0 uu v huu1 le_rfl
    rw [← ht, one_mul] at h1
    exact h1
  have hwwn : ∀ d, nrm (ww d) ≤ 1 := by
    intro d
    have := nrm_app_le (hX1 d) zero_le_one v
    rwa [hv1, mul_one] at this
  have hwtn : ∀ d, nrm (wt d) ≤ 2 := by
    intro d
    have h1 := nrm_add_le (ww d) (wt d - ww d)
    rw [add_sub_cancel] at h1
    linarith only [h1, hwwn d, hwtd d, he1]
  -- bounds for solutions
  have solve_le : ∀ (Zx : Fin n → Fin n → ℝ) (c : ℝ), 0 < c →
      (∀ z, c * nrm z ^ 2 ≤ form Zx z z) → ∀ (z r : Fin n → ℝ) (B : ℝ), 0 ≤ B →
      form Zx z z ≤ B * nrm z → nrm z ≤ B / c := by
    intro Zx c hc hpos z r B hB h
    rw [le_div_iff₀ hc]
    refine le_of_sq_le_mul _ _ (mul_nonneg (nrm_nonneg _) hc.le) hB ?_
    have h1 := (hpos z).trans h
    have h2 := mul_le_mul_of_nonneg_left h1 hc.le
    have e1 : (nrm z * c) ^ 2 = c * (c * nrm z ^ 2) := by ring
    have e2 : B * (nrm z * c) = c * (B * nrm z) := by ring
    rw [e1, e2]; exact h2
  have hhalf : 0 < η / 2 := half_pos hη
  set h16 : ℝ := 16 * n with hh16
  have hh160 : 0 < h16 := by positivity
  have hηinv : η = 1 / h16 := hηv
  have hajn : nrm aj ≤ h16 := by
    have h1 : form Z0 aj aj ≤ 1 * nrm aj := by
      rw [form_app, haj']
      exact (le_abs_self _).trans ((abs_dot_le _ _).trans
        (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hwwn j) (nrm_nonneg _)))
    have := solve_le Z0 η hη hZ0pd aj aj 1 zero_le_one h1
    rwa [hηinv, one_div_one_div] at this
  have hatn : nrm (at_ j) ≤ 4 * h16 := by
    have h1 : form (Zn A st k) (at_ j) (at_ j) ≤ 2 * nrm (at_ j) := by
      rw [form_app, hsol']
      exact (le_abs_self _).trans ((abs_dot_le _ _).trans
        (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hwtn j) (nrm_nonneg _)))
    have := solve_le (Zn A st k) (η / 2) hhalf hZnpd (at_ j) (at_ j) 2 zero_le_two h1
    refine this.trans (le_of_eq ?_)
    rw [hηinv]; field_simp; ring
  have hdiff : nrm (at_ j - aj) ≤ 2 * h16 * (e + 6 * e * h16) := by
    set d := at_ j - aj with hd
    have h1 : form (Zn A st k) d d ≤ (e + 6 * e * h16) * nrm d := by
      have e1 : app (Zn A st k) d = (wt j - ww j) - (app (Zn A st k) aj - app Z0 aj) := by
        rw [hd, app_sub, hsol', haj']
        abel
      have e2 : form (Zn A st k) d d
          = d ⬝ᵥ (wt j - ww j) - (form (Zn A st k) d aj - form Z0 d aj) := by
        have e4 : d ⬝ᵥ (app (Zn A st k) aj - app Z0 aj)
            = form (Zn A st k) d aj - form Z0 d aj := by
          rw [dotProduct_sub, ← form_app, ← form_app]
        rw [form_app (Zn A st k) d d, e1, dotProduct_sub, e4]
      have h2 := (le_abs_self _).trans (abs_dot_le d (wt j - ww j))
      have h3 := (abs_le.1 (hZdiff d aj)).1
      have h4 : nrm d * nrm (wt j - ww j) ≤ nrm d * e :=
        mul_le_mul_of_nonneg_left (hwtd j) (nrm_nonneg _)
      have h5 : 6 * e * (nrm d * nrm aj) ≤ 6 * e * (nrm d * h16) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hajn (nrm_nonneg _))
          (by linarith only [he0])
      have e3 : (e + 6 * e * h16) * nrm d = nrm d * e + 6 * e * (nrm d * h16) := by ring
      linarith only [e2, h2, h3, h4, h5, e3]
    have := solve_le (Zn A st k) (η / 2) hhalf hZnpd d d _
      (add_nonneg he0 (mul_nonneg (by linarith only [he0]) hh160.le)) h1
    refine this.trans (le_of_eq ?_)
    rw [hηinv]; field_simp
  have hR : (∑ a, Yn A st k a j * sol l a) / Nn A st k = wt l ⬝ᵥ at_ j := by
    rw [hsym_sol sol hsol j l]
    have e1 : wt l ⬝ᵥ at_ j = (nrm y)⁻¹ * (nrm y)⁻¹ * ∑ a, Yn A st k a l * sol j a := by
      rw [hwt, hat]
      simp only
      rw [huu, app_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc]
      rfl
    rw [e1, hN]
    field_simp
  have hres : |wt l ⬝ᵥ at_ j - ww l ⬝ᵥ aj| ≤ 3200 * (n : ℝ) ^ 2 * e := by
    have e1 : wt l ⬝ᵥ at_ j - ww l ⬝ᵥ aj
        = (wt l - ww l) ⬝ᵥ at_ j + ww l ⬝ᵥ (at_ j - aj) := by
      rw [sub_dotProduct, dotProduct_sub]; ring
    have h1 : |(wt l - ww l) ⬝ᵥ at_ j| ≤ e * (4 * h16) :=
      (abs_dot_le _ _).trans (mul_le_mul (hwtd l) hatn (nrm_nonneg _) he0)
    have h2 : |ww l ⬝ᵥ (at_ j - aj)| ≤ 1 * (2 * h16 * (e + 6 * e * h16)) :=
      (abs_dot_le _ _).trans (mul_le_mul (hwwn l) hdiff (nrm_nonneg _) zero_le_one)
    have h3 : (n : ℝ) * e ≤ (n : ℝ) ^ 2 * e :=
      mul_le_mul_of_nonneg_right (le_self_pow₀ hn1 two_ne_zero) he0
    have e2 : e * (4 * h16) + 1 * (2 * h16 * (e + 6 * e * h16))
        = 96 * ((n : ℝ) * e) + 3072 * ((n : ℝ) ^ 2 * e) := by rw [hh16]; ring
    have h4 : 0 ≤ (n : ℝ) ^ 2 * e := mul_nonneg (sq_nonneg _) he0
    rw [e1]
    have h5 := abs_add_le ((wt l - ww l) ⬝ᵥ at_ j) (ww l ⬝ᵥ (at_ j - aj))
    linarith only [h1, h2, h3, e2, h4, h5]
  have hgg : |gv A st k j * gv A st k l - lj j * lj l| ≤ 6 * e := by
    have e1 : gv A st k j * gv A st k l - lj j * lj l
        = (gv A st k j - lj j) * gv A st k l + lj j * (gv A st k l - lj l) := by ring
    have h1 : |(gv A st k j - lj j) * gv A st k l| ≤ 2 * e * 2 := by
      rw [abs_mul]
      exact mul_le_mul (hgv j) (hgv2 l) (abs_nonneg _) (by linarith only [he0])
    have h2 : |lj j * (gv A st k l - lj l)| ≤ 1 * (2 * e) := by
      rw [abs_mul]
      exact mul_le_mul (hlj1 j) (hgv l) (abs_nonneg _) zero_le_one
    rw [e1]
    have := abs_add_le ((gv A st k j - lj j) * gv A st k l) (lj j * (gv A st k l - lj l))
    linarith only [h1, h2, this]
  have hSn : |Sn A st k j l - form (X2 A st st.x j l) v v| ≤ 2 * e := by
    have h1 := form_pert (hX2 j l) (hE2 j l) zero_le_one hδ0 uu v huu1 hv1 le_rfl
    rw [← ht] at h1
    have e1 : Sn A st k j l = form (X2n A st k j l) uu uu := hhom _
    rw [e1]
    linarith only [h1, he, hδ0]
  have hen : e ≤ (n : ℝ) ^ 2 * e := le_mul_of_one_le_left he0 (one_le_pow₀ hn1)
  set Ht := Sn A st k j l + 2 * (wt l ⬝ᵥ at_ j - gv A st k j * gv A st k l) with hHt
  set H0 := form (X2 A st st.x j l) v v + 2 * (ww l ⬝ᵥ aj - lj j * lj l) with hH0
  have hHd : |Ht - H0| ≤ 6500 * (n : ℝ) ^ 2 * e := by
    have e1 : Ht - H0 = (Sn A st k j l - form (X2 A st st.x j l) v v)
        + 2 * (wt l ⬝ᵥ at_ j - ww l ⬝ᵥ aj)
        - 2 * (gv A st k j * gv A st k l - lj j * lj l) := by rw [hHt, hH0]; ring
    have a1 := abs_le.1 hSn
    have a2 := abs_le.1 hres
    have a3 := abs_le.1 hgg
    rw [e1, abs_le]
    constructor
    · linarith only [a1.1, a2.1, a3.2, hen, he0]
    · linarith only [a1.2, a2.2, a3.1, hen, he0]
  have hH0b : |H0| ≤ 40 * n := by
    have h1 : |form (X2 A st st.x j l) v v| ≤ 1 := by
      have := hX2 j l v v
      rwa [hv1, mul_one, mul_one] at this
    have h2 : |ww l ⬝ᵥ aj| ≤ 1 * h16 :=
      (abs_dot_le _ _).trans (mul_le_mul (hwwn l) hajn (nrm_nonneg _) zero_le_one)
    have h3 : |lj j * lj l| ≤ 1 := by
      rw [abs_mul]
      exact mul_le_one₀ (hlj1 j) (abs_nonneg _) (hlj1 l)
    have a1 := abs_le.1 h1
    have a2 := abs_le.1 h2
    have a3 := abs_le.1 h3
    rw [hH0, abs_le]
    constructor
    · linarith only [a1.1, a2.1, a3.2, hh16, hnr]
    · linarith only [a1.2, a2.2, a3.1, hh16, hnr]
  have hHtb : |Ht| ≤ 41 * n := by
    have h1 : 6500 * (n : ℝ) ^ 2 * e ≤ n := by
      refine (hfinal 6500 (by norm_num)).trans ?_
      refine (div_le_self hε0.le (one_le_pow₀ hn1)).trans ?_
      linarith only [hε1, hn1]
    have h2 := abs_sub_abs_le_abs_sub Ht H0
    linarith only [h1, h2, hHd, hH0b]
  rw [hhessjl]
  unfold Hout
  rw [hR, hform1]
  have e1 : 3 * mm A st k ^ 2 * Ht + 6 * mm A st k * gv A st k j * gv A st k l
          - (if j = l then 2 * eta n else 0)
        - (3 * m0 ^ 2 * H0 + 6 * m0 * lj j * lj l - (if j = l then 2 * eta n else 0))
      = 3 * ((mm A st k ^ 2 - m0 ^ 2) * Ht + m0 ^ 2 * (Ht - H0))
        + 6 * ((mm A st k - m0) * (gv A st k j * gv A st k l)
          + m0 * (gv A st k j * gv A st k l - lj j * lj l)) := by ring
  rw [← hHt, ← hH0, e1]
  have b1 : |(mm A st k ^ 2 - m0 ^ 2) * Ht| ≤ 12 * e * (41 * n) := by
    rw [abs_mul]
    exact mul_le_mul hsq hHtb (abs_nonneg _) (by linarith only [he0])
  have b2 : |m0 ^ 2 * (Ht - H0)| ≤ 1 * (6500 * (n : ℝ) ^ 2 * e) := by
    rw [abs_mul]
    exact mul_le_mul hm02 hHd (abs_nonneg _) zero_le_one
  have b3 : |(mm A st k - m0) * (gv A st k j * gv A st k l)| ≤ 4 * e * (2 * 2) := by
    rw [abs_mul, abs_mul (gv A st k j)]
    exact mul_le_mul hmmd (mul_le_mul (hgv2 j) (hgv2 l) (abs_nonneg _) zero_le_two)
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by linarith only [he0])
  have b4 : |m0 * (gv A st k j * gv A st k l - lj j * lj l)| ≤ 1 * (6 * e) := by
    rw [abs_mul, abs_of_nonneg hm00]
    exact mul_le_mul hm01 hgg (abs_nonneg _) zero_le_one
  have h3 : (n : ℝ) * e ≤ (n : ℝ) ^ 2 * e :=
    mul_le_mul_of_nonneg_right (le_self_pow₀ hn1 two_ne_zero) he0
  have e2 : 12 * e * (41 * n) = 492 * ((n : ℝ) * e) := by ring
  have h5 := hfinal 21200 (by norm_num)
  have c1 := abs_add_le (3 * ((mm A st k ^ 2 - m0 ^ 2) * Ht + m0 ^ 2 * (Ht - H0)))
    (6 * ((mm A st k - m0) * (gv A st k j * gv A st k l)
          + m0 * (gv A st k j * gv A st k l - lj j * lj l)))
  rw [abs_mul 3, abs_mul 6, abs_of_pos (by norm_num : (0 : ℝ) < 3),
    abs_of_pos (by norm_num : (0 : ℝ) < 6)] at c1
  have c2 := abs_add_le ((mm A st k ^ 2 - m0 ^ 2) * Ht) (m0 ^ 2 * (Ht - H0))
  have c3 := abs_add_le ((mm A st k - m0) * (gv A st k j * gv A st k l))
    (m0 * (gv A st k j * gv A st k l - lj j * lj l))
  have h4 : 0 ≤ (n : ℝ) ^ 2 * e := mul_nonneg (sq_nonneg _) he0
  linarith only [b1, b2, b3, b4, h3, e2, h5, c1, c2, c3, hen, h4]

end Err

end VecBalPoly.Dev.D1
end

section
set_option autoImplicit false
set_option linter.all false

namespace VecBalPoly.Dev.D1P

open VecBalPoly.Dev.RAM MatMulTimeLP Finset

/-- Termination in a memory satisfying `Q` with at most `r` counted real operations. -/
def H (S : Stmt) (m : Mem) (Q : Mem → Prop) (r : ℕ) : Prop :=
  ∃ (m' : Mem) (t k : ℕ), Exec S m m' t k ∧ k ≤ r ∧ Q m'

theorem H.mono {S : Stmt} {m : Mem} {Q Q' : Mem → Prop} {r r' : ℕ} (h : H S m Q r)
    (hQ : ∀ m', Q m' → Q' m') (hr : r ≤ r') : H S m Q' r' := by
  obtain ⟨m', t, k, he, hk, hq⟩ := h
  exact ⟨m', t, k, he, hk.trans hr, hQ _ hq⟩

theorem H.skip {m : Mem} {Q : Mem → Prop} {r : ℕ} (h : Q m) : H .skip m Q r :=
  ⟨m, 0, 0, Exec.skip m, Nat.zero_le _, h⟩

theorem H.seq {a b : Stmt} {m : Mem} {M Q : Mem → Prop} {r1 r2 : ℕ}
    (h1 : H a m M r1) (h2 : ∀ m1, M m1 → H b m1 Q r2) : H (.seq a b) m Q (r1 + r2) := by
  obtain ⟨m1, t1, k1, he1, hk1, hm⟩ := h1
  obtain ⟨m2, t2, k2, he2, hk2, hq⟩ := h2 m1 hm
  exact ⟨m2, _, _, Exec.seq he1 he2, by lia, hq⟩

theorem H.block {l : List Op} {m : Mem} {Q : Mem → Prop} (h : Q (effs l m)) :
    H (RAM.block l) m Q (costs l) :=
  ⟨_, _, _, exec_block l m, le_rfl, h⟩

theorem H.ite {c : Cond} {a b : Stmt} {m : Mem} {Q : Mem → Prop} {r : ℕ}
    (ht : c.holds m → H a m Q r)
    (hf : ¬ c.holds m → H b m (fun m' => Q m' ∧ m'.N 0 < m'.N 1) r) :
    H (.ite c a b) m Q (r + c.cost) := by
  by_cases h : c.holds m
  · obtain ⟨m', t, k, he, hk, hq⟩ := ht h
    exact ⟨m', _, _, Exec.iteT h he, by lia, hq⟩
  · obtain ⟨m', t, k, he, hk, hq, hj⟩ := hf h
    exact ⟨m', _, _, Exec.iteF h he hj, by (clear * - hk; omega), hq⟩

theorem H.loop {c : Cond} {body : Stmt} {I : Mem → Prop} {μ : Mem → ℕ} {r : ℕ}
    (hjump : ∀ m, I m → m.N 0 < m.N 1)
    (hbody : ∀ m, I m → c.holds m → H body m (fun m' => I m' ∧ μ m' < μ m) r)
    (m : Mem) (hI : I m) :
    H (.loop c body) m (fun m' => I m' ∧ ¬ c.holds m') (μ m * (r + c.cost) + c.cost) := by
  induction hn : μ m using Nat.strong_induction_on generalizing m with
  | _ n ih =>
    subst hn
    by_cases h : c.holds m
    · obtain ⟨m1, t1, k1, he1, hk1, hI1, hlt⟩ := hbody m hI h
      obtain ⟨m2, t2, k2, he2, hk2, hq⟩ := ih (μ m1) hlt m1 hI1 rfl
      refine ⟨m2, _, _, Exec.loopT h he1 (hjump _ hI1) he2, ?_, hq⟩
      have : (μ m1 + 1) * (r + c.cost) ≤ μ m * (r + c.cost) := Nat.mul_le_mul_right _ hlt
      nlinarith
    · exact ⟨m, _, _, Exec.loopF h (hjump _ hI), by omega, hI, h⟩

/-- Counting loop `for N[c] < N[bnd]`. `J k` is the invariant before iteration `k`; it must not
depend on the counter cell. The body keeps all index cells `≤ c`. -/
theorem H.for_ {c bnd K : ℕ} {body : Stmt} {J : ℕ → Mem → Prop} {r : ℕ}
    (hc : 1 < c) (hb : bnd < c) (m : Mem)
    (h0 : m.N 0 = 0) (h1 : m.N 1 = 1) (hK : m.N bnd = K)
    (hJset : ∀ k m' v, J k m' → J k (m'.setN c v))
    (hJ : J 0 m)
    (hbody : ∀ k, k < K → ∀ m1 : Mem, J k m1 → m1.N c = k → (∀ x < c, m1.N x = m.N x) →
      H body m1 (fun m2 => J (k + 1) m2 ∧ ∀ x ≤ c, m2.N x = m1.N x) r) :
    H (forN c bnd body) m (fun m' => J K m' ∧ ∀ x < c, m'.N x = m.N x) (K * r) := by
  have hloop : ∀ d k, d + k = K → ∀ m1 : Mem, J k m1 → m1.N c = k → (∀ x < c, m1.N x = m.N x) →
      H (.loop (.nlt c bnd) (.seq body (.op (.nadd c c 1)))) m1
        (fun m' => J K m' ∧ ∀ x < c, m'.N x = m.N x) (d * r) := by
    intro d
    induction d with
    | zero =>
        intro k hk m1 hJ1 hc1 hN
        have e : k = K := by (clear * - hk; omega)
        have hf : ¬ Cond.holds (.nlt c bnd) m1 := by
          simp only [Cond.holds, hc1, hN bnd hb, hK]; (clear * - hk; omega)
        have hj : m1.N 0 < m1.N 1 := by
          rw [hN 0 (by omega), hN 1 hc, h0, h1]; exact Nat.one_pos
        exact ⟨m1, _, _, Exec.loopF hf hj, by simp [Cond.cost], e ▸ hJ1, hN⟩
    | succ d ih =>
        intro k hk m1 hJ1 hc1 hN
        have ht : Cond.holds (.nlt c bnd) m1 := by
          simp only [Cond.holds, hc1, hN bnd hb, hK]; (clear * - hk; omega)
        obtain ⟨m2, t2, k2, he2, hk2, hJ2, hN2⟩ := hbody k (by omega) m1 hJ1 hc1 hN
        set m3 := m2.setN c (k + 1) with hm3
        have e3 : (Op.nadd c c 1).eff m2 = m3 := by
          simp only [Op.eff, hm3, Mem.setN]
          rw [hN2 c le_rfl, hc1, hN2 1 (by omega), hN 1 hc, h1]
        have hb2 : Exec (.seq body (.op (.nadd c c 1))) m1 m3 (t2 + 1) (k2 + 0) :=
          Exec.seq he2 (e3 ▸ Exec.op (.nadd c c 1) m2)
        have hN3 : ∀ x < c, m3.N x = m.N x := by
          intro x hx
          simp only [hm3, Mem.setN, Function.update_of_ne (Nat.ne_of_lt hx)]
          rw [hN2 x hx.le, hN x hx]
        have hc3 : m3.N c = k + 1 := by simp [hm3, Mem.setN]
        have hj : m3.N 0 < m3.N 1 := by
          rw [hN3 0 (by omega), hN3 1 hc, h0, h1]; exact Nat.one_pos
        obtain ⟨m4, t4, k4, he4, hk4, hq⟩ :=
          ih (k + 1) (by (clear * - hk; omega)) m3 (hJset _ _ _ hJ2) hc3 hN3
        refine ⟨m4, _, _, Exec.loopT ht hb2 hj he4, ?_, hq⟩
        simp only [Cond.cost]
        rw [Nat.succ_mul]; (clear * - hk2 hk4; omega)
  set m1 := m.setN c 0 with hm1
  have e1 : (Op.nconst c 0).eff m = m1 := rfl
  have hN1 : ∀ x < c, m1.N x = m.N x := fun x hx => by
    simp [hm1, Mem.setN, Function.update_of_ne (Nat.ne_of_lt hx)]
  obtain ⟨m4, t4, k4, he4, hk4, hq⟩ :=
    hloop K 0 (by (clear * - ; omega)) m1 (hJset _ _ _ hJ) (by simp [hm1, Mem.setN]) hN1
  have h0e : Exec (.op (.nconst c 0)) m m1 1 0 := e1 ▸ Exec.op (.nconst c 0) m
  exact ⟨m4, _, _, Exec.seq h0e he4, by (clear * - hk4; omega), hq⟩

/-! ### Straight-line real code with indexed addresses -/

/-- The address `N[base] + N[i] * N[w] + N[j]`. -/
structure Ad where
  base : ℕ
  i : ℕ
  w : ℕ
  j : ℕ

def Ad.val (a : Ad) (N : ℕ → ℕ) : ℕ := N a.base + N a.i * N a.w + N a.j

def Ad.ok (a : Ad) : Prop := a.base < 100 ∧ a.i < 100 ∧ a.w < 100 ∧ a.j < 100

/-- Micro-instructions. -/
inductive RI where
  | load (reg : ℕ) (a : Ad)
  | store (a : Ad) (reg : ℕ)
  | add (d x y : ℕ)
  | sub (d x y : ℕ)
  | mul (d x y : ℕ)
  | div (d x y : ℕ)
  | const (d : ℕ) (q : ℚ)

noncomputable def RI.sem (N : ℕ → ℕ) (R : ℕ → ℝ) : RI → (ℕ → ℝ)
  | .load reg a => Function.update R reg (R (a.val N))
  | .store a reg => Function.update R (a.val N) (R reg)
  | .add d x y => Function.update R d (R x + R y)
  | .sub d x y => Function.update R d (R x - R y)
  | .mul d x y => Function.update R d (R x * R y)
  | .div d x y => Function.update R d (R x / R y)
  | .const d q => Function.update R d (q : ℝ)

def RI.cost : RI → ℕ
  | .add _ _ _ => 1
  | .sub _ _ _ => 1
  | .mul _ _ _ => 1
  | .div _ _ _ => 1
  | _ => 0

def RI.ok : RI → Prop
  | .load _ a => a.ok
  | .store a _ => a.ok
  | _ => True

/-- `N[100] := address`. -/
def addrS (a : Ad) : Stmt :=
  .seq (mulN 100 a.i a.w 101) (RAM.block [.nadd 100 100 a.base, .nadd 100 100 a.j])

def RI.stmt : RI → Stmt
  | .load reg a => .seq (addrS a) (.op (.rload reg 100))
  | .store a reg => .seq (addrS a) (.op (.rstore 100 reg))
  | .add d x y => .op (.radd d x y)
  | .sub d x y => .op (.rsub d x y)
  | .mul d x y => .op (.rmul d x y)
  | .div d x y => .op (.rdiv d x y)
  | .const d q => .op (.rconst d q)

def code : List RI → Stmt
  | [] => .skip
  | x :: l => .seq x.stmt (code l)

noncomputable def run (N : ℕ → ℕ) (l : List RI) (R : ℕ → ℝ) : ℕ → ℝ :=
  l.foldl (fun R x => x.sem N R) R

def cost (l : List RI) : ℕ := (l.map RI.cost).sum

/-- The real cell which an instruction writes. -/
def RI.dst (N : ℕ → ℕ) : RI → ℕ
  | .load reg _ => reg
  | .store a _ => a.val N
  | .add d _ _ => d
  | .sub d _ _ => d
  | .mul d _ _ => d
  | .div d _ _ => d
  | .const d _ => d

lemma run_cons (N : ℕ → ℕ) (x : RI) (l : List RI) (R : ℕ → ℝ) :
    run N (x :: l) R = run N l (x.sem N R) := rfl

lemma run_nil (N : ℕ → ℕ) (R : ℕ → ℝ) : run N [] R = R := rfl

lemma sem_frame (N : ℕ → ℕ) (x : RI) (R : ℕ → ℝ) (a : ℕ) (h : a ≠ x.dst N) :
    x.sem N R a = R a := by
  cases x <;> exact Function.update_of_ne h _ _

lemma run_frame (N : ℕ → ℕ) (l : List RI) (R : ℕ → ℝ) (a : ℕ) (h : ∀ x ∈ l, a ≠ x.dst N) :
    run N l R a = R a := by
  unfold run
  induction l generalizing R with
  | nil => rfl
  | cons x l ih =>
      rw [List.foldl_cons, ih _ (fun y hy => h y (List.mem_cons_of_mem _ hy)),
        sem_frame N x R a (h x (by simp))]

lemma H_addr (a : Ad) (ha : a.ok) (m : Mem) (h0 : m.N 0 = 0) (h1 : m.N 1 = 1) :
    H (addrS a) m (fun m' => m'.R = m.R ∧ m'.N 100 = a.val m.N ∧ ∀ x < 100, m'.N x = m.N x) 0 := by
  obtain ⟨hb, hi, hw, hj⟩ := ha
  obtain ⟨m1, t, k, he, _, hk, h⟩ := Hoare.mulN (d := 100) (a := a.i) (b := a.w) (c := 101) m
    h0 h1 ⟨by decide, by decide, by lia, by lia, by decide⟩ ⟨by decide, by decide, by lia, by lia⟩
  have h2 : H (RAM.block [.nadd 100 100 a.base, .nadd 100 100 a.j]) m1
      (fun m' => m'.R = m.R ∧ m'.N 100 = a.val m.N ∧ ∀ x < 100, m'.N x = m.N x) 0 := by
    apply H.block
    subst h
    have e1 : a.base ≠ 100 := by (clear * - hb; omega)
    have e2 : a.base ≠ 101 := by (clear * - hb; omega)
    have e3 : a.j ≠ 100 := by (clear * - hj; omega)
    have e4 : a.j ≠ 101 := by (clear * - hj; omega)
    refine ⟨rfl, ?_, fun x hx => ?_⟩
    · simp [effs, Op.eff, Mem.setN, Function.update_apply, e1, e2, e3, e4, Ad.val]
      (clear * - ; omega)
    · have f1 : x ≠ 100 := by (clear * - hx; omega)
      have f2 : x ≠ 101 := by (clear * - hx; omega)
      simp [effs, Op.eff, Mem.setN, Function.update_apply, f1, f2]
  have h3 : H (mulN 100 a.i a.w 101) m (fun m' => m' = m1) 0 :=
    ⟨m1, t, k, he, hk, rfl⟩
  exact H.seq h3 (fun m' e => e ▸ h2)

lemma H_ri (x : RI) (hx : x.ok) (m : Mem) (h0 : m.N 0 = 0) (h1 : m.N 1 = 1) :
    H x.stmt m (fun m' => m'.R = x.sem m.N m.R ∧ ∀ y < 100, m'.N y = m.N y) x.cost := by
  have simple : ∀ o : Op, (o.eff m).R = x.sem m.N m.R → (o.eff m).N = m.N → o.cost = x.cost →
      H (.op o) m (fun m' => m'.R = x.sem m.N m.R ∧ ∀ y < 100, m'.N y = m.N y) x.cost := by
    intro o hR hN hc
    exact ⟨_, _, _, Exec.op o m, hc.le, hR, fun y _ => by rw [hN]⟩
  cases x with
  | load reg a =>
      have h := H_addr a hx m h0 h1
      refine H.seq (r2 := 0) h (fun m1 ⟨hR, hA, hN⟩ => ?_)
      refine ⟨_, _, _, Exec.op _ m1, le_rfl, ?_, fun y hy => hN y hy⟩
      simp only [Op.eff, RI.sem, hR, hA]
  | store a reg =>
      have h := H_addr a hx m h0 h1
      refine H.seq (r2 := 0) h (fun m1 ⟨hR, hA, hN⟩ => ?_)
      refine ⟨_, _, _, Exec.op _ m1, le_rfl, ?_, fun y hy => hN y hy⟩
      simp only [Op.eff, RI.sem, hR, hA]
  | add d x y => exact simple (.radd d x y) rfl rfl rfl
  | sub d x y => exact simple (.rsub d x y) rfl rfl rfl
  | mul d x y => exact simple (.rmul d x y) rfl rfl rfl
  | div d x y => exact simple (.rdiv d x y) rfl rfl rfl
  | const d q => exact simple (.rconst d q) rfl rfl rfl

lemma Ad_val_congr (a : Ad) (ha : a.ok) (N N' : ℕ → ℕ) (h : ∀ y < 100, N' y = N y) :
    a.val N' = a.val N := by
  unfold Ad.val
  rw [h _ ha.1, h _ ha.2.1, h _ ha.2.2.1, h _ ha.2.2.2]

lemma sem_congr (x : RI) (hx : x.ok) (N N' : ℕ → ℕ) (h : ∀ y < 100, N' y = N y) (R : ℕ → ℝ) :
    x.sem N' R = x.sem N R := by
  cases x <;> simp only [RI.sem]
  all_goals rw [Ad_val_congr _ hx N N' h]

theorem H_code (l : List RI) (hl : ∀ x ∈ l, x.ok) (m : Mem) (h0 : m.N 0 = 0) (h1 : m.N 1 = 1) :
    H (code l) m (fun m' => m'.R = run m.N l m.R ∧ ∀ y < 100, m'.N y = m.N y) (cost l) := by
  induction l generalizing m with
  | nil => exact H.skip ⟨rfl, fun _ _ => rfl⟩
  | cons x l ih =>
      have hx := hl x (by simp)
      have hl' : ∀ y ∈ l, y.ok := fun y hy => hl y (by simp [hy])
      have e : cost (x :: l) = x.cost + cost l := by simp [cost]
      rw [e]
      refine H.seq (H_ri x hx m h0 h1) (fun m1 ⟨hR, hN⟩ => ?_)
      refine (ih hl' m1 (by rw [hN 0 (by decide), h0]) (by rw [hN 1 (by decide), h1])).mono
        (fun m2 ⟨hR2, hN2⟩ => ⟨?_, fun y hy => by rw [hN2 y hy, hN y hy]⟩) le_rfl
      rw [hR2, hR]
      unfold run
      rw [List.foldl_cons]
      have : ∀ (l : List RI), (∀ y ∈ l, y.ok) → ∀ R,
          l.foldl (fun R x => x.sem m1.N R) R = l.foldl (fun R x => x.sem m.N R) R := by
        intro l
        induction l with
        | nil => intro _ R; rfl
        | cons z l ih2 =>
            intro h R
            rw [List.foldl_cons, List.foldl_cons, sem_congr z (h z (by simp)) m.N m1.N hN]
            exact ih2 (fun y hy => h y (by simp [hy])) _
      exact this l hl' _

end VecBalPoly.Dev.D1P
end

section
set_option autoImplicit false
set_option linter.all false

namespace VecBalPoly.Dev.D1P

open VecBalPoly.Dev.RAM MatMulTimeLP Finset

/-! ### The memory layout -/

def vL (m n : ℕ) : ℕ := 3 + 2 * (m * n) + 2 * n + 2 * m
def vB (m n : ℕ) : ℕ := vL m n + n + n * n + 100
def vA (m n : ℕ) : ℕ := vB m n + 2
def vx (m n : ℕ) : ℕ := vA m n + m * n
def vV (m n : ℕ) : ℕ := vx m n + n
def vT (m n : ℕ) : ℕ := vV m n + n
def vc (m n : ℕ) : ℕ := vT m n + m * n
def vr (m n : ℕ) : ℕ := vc m n + m
def veps (m n : ℕ) : ℕ := vr m n + m
def vP (m n : ℕ) : ℕ := vB m n + vL m n
def vD1 (m n : ℕ) : ℕ := vP m n + n
def vD0 (m n : ℕ) : ℕ := vD1 m n + n
def vM (m n : ℕ) : ℕ := vD0 m n + n
def vY (m n : ℕ) : ℕ := vM m n + n * n
def vW (m n : ℕ) : ℕ := vY m n + n
def vg (m n : ℕ) : ℕ := vW m n + n
def vK (m n : ℕ) : ℕ := vg m n + n
def vS (m n : ℕ) : ℕ := vK m n + n * n
def vE (m n : ℕ) : ℕ := vS m n + n * n
def vEr (m n : ℕ) : ℕ := vE m n + n
def vEb (m n : ℕ) : ℕ := vE m n + n * (n + n)
def vEbr (m n : ℕ) : ℕ := vEb m n + n

attribute [irreducible] vL vB vA vx vV vT vc vr veps vP vD1 vD0 vM vY vW vg vK vS vE vEr vEb vEbr

/-- The index cells which hold the sizes and the array bases. -/
structure Par (m n : ℕ) (N : ℕ → ℕ) : Prop where
  i0 : N 0 = 0
  i1 : N 1 = 1
  i2 : N 2 = m
  i3 : N 3 = n
  i5 : N 5 = n * n
  i6 : N 6 = vL m n
  i7 : N 7 = vB m n
  i8 : N 8 = m * n
  i9 : N 9 = n + n
  i11 : N 11 = vA m n
  i12 : N 12 = vx m n
  i13 : N 13 = vV m n
  i14 : N 14 = vT m n
  i15 : N 15 = vc m n
  i16 : N 16 = vr m n
  i17 : N 17 = veps m n
  i18 : N 18 = vP m n
  i19 : N 19 = vD1 m n
  i20 : N 20 = vD0 m n
  i21 : N 21 = vM m n
  i22 : N 22 = vY m n
  i23 : N 23 = vW m n
  i24 : N 24 = vg m n
  i25 : N 25 = vK m n
  i26 : N 26 = vS m n
  i27 : N 27 = vE m n
  i28 : N 28 = vEr m n
  i29 : N 29 = vEb m n
  i30 : N 30 = vEbr m n
  i31 : N 31 = vL m n
  i32 : N 32 = vL m n + n

theorem Par.congr {m n : ℕ} {N N' : ℕ → ℕ} (h : Par m n N)
    (e : ∀ x ≤ 32, x ≠ 4 → x ≠ 10 → N' x = N x) : Par m n N' := by
  constructor <;> rw [e _ (by decide) (by decide) (by decide)]
  exacts [h.i0, h.i1, h.i2, h.i3, h.i5, h.i6, h.i7, h.i8, h.i9, h.i11, h.i12, h.i13, h.i14, h.i15,
    h.i16, h.i17, h.i18, h.i19, h.i20, h.i21, h.i22, h.i23, h.i24, h.i25, h.i26, h.i27, h.i28,
    h.i29, h.i30, h.i31, h.i32]

lemma cell_lt {a b i j : ℕ} (hi : i < a) (hj : j < b) : i * b + j < a * b := by
  have : (i + 1) * b ≤ a * b := Nat.mul_le_mul_right _ hi
  nlinarith

lemma cell_inj {w i j i' j' : ℕ} (hj : j < w) (hj' : j' < w) (h : i * w + j = i' * w + j') :
    i = i' ∧ j = j' := by
  have hs : 0 < w := by lia
  have a : (i * w + j) / w = i := by
    rw [add_comm, Nat.add_mul_div_right _ _ hs, Nat.div_eq_of_lt hj, zero_add]
  have b : (i' * w + j') / w = i' := by
    rw [add_comm, Nat.add_mul_div_right _ _ hs, Nat.div_eq_of_lt hj', zero_add]
  have : i = i' := by rw [← a, ← b, h]
  subst this
  exact ⟨rfl, by lia⟩

/-! ### Recovering `m` and `n` -/

def decodeA : Stmt :=
  .seq (RAM.block [.nconst 0 0, .nconst 1 1, .radd 0 0 1, .rmul 0 0 0, .radd 0 0 1, .rconst 1 1,
      .nconst 40 0, .nconst 47 0])
    (.seq (.loop (.rlt 1 0) (RAM.block [.radd 1 1 1, .nadd 40 40 1]))
      (RAM.block [.radd 1 1 1, .nadd 40 40 1]))

def decodeB : Stmt :=
  forN 41 40 (.seq (.op (.radd 0 0 0))
    (.ite (.rlt 0 1) (.op (.nadd 47 47 47))
      (RAM.block [.rsub 0 0 1, .nadd 47 47 47, .nadd 47 47 1])))

def decodeC : Stmt :=
  .seq (RAM.block [.nconst 42 0, .nconst 43 1, .nconst 44 1, .nadd 45 47 1])
    (.seq (.loop (.nlt 44 45)
        (.seq (RAM.block [.nadd 42 43 0, .nadd 43 43 1]) (mulN 44 43 43 46)))
      (.seq (mulN 44 42 42 46) (RAM.block [.nsub 3 47 44, .nsub 2 42 3])))

def decode : Stmt := .seq decodeA (.seq decodeB decodeC)

lemma decodeA_spec (f : ℕ) (m0 : Mem) (m n : ℕ) (hR0 : m0.R 0 = m) (hR1 : m0.R 1 = n)
    (hf : f = (m + n) * (m + n) + n) (J0 : ℕ) (hJ0 : f < 2 ^ J0) :
    H decodeA m0 (fun m' => ∃ J, J ≤ J0 + 1 ∧ f < 2 ^ J ∧ m'.R 0 = f ∧ m'.R 1 = 2 ^ J ∧
      m'.N 0 = 0 ∧ m'.N 1 = 1 ∧ m'.N 40 = J ∧ m'.N 47 = 0 ∧
      ∀ a, a ≠ 0 → a ≠ 1 → m'.R a = m0.R a) (2 * J0 + 6) := by
  have h1 : H (RAM.block [.nconst 0 0, .nconst 1 1, .radd 0 0 1, .rmul 0 0 0, .radd 0 0 1,
      .rconst 1 1, .nconst 40 0, .nconst 47 0]) m0 (fun m' => m'.R 0 = f ∧ m'.R 1 = 2 ^ 0 ∧
      m'.N 0 = 0 ∧ m'.N 1 = 1 ∧ m'.N 40 = 0 ∧ m'.N 47 = 0 ∧
      ∀ a, a ≠ 0 → a ≠ 1 → m'.R a = m0.R a) 3 := by
    apply H.block
    simp only [effs, List.foldl, Op.eff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun a a0 a1 => ?_⟩
    · simp [Function.update_apply, hR0, hR1, hf]
    · simp
    · simp [Function.update_apply]
    · simp [Function.update_apply]
    · simp [Function.update_apply]
    · simp [Function.update_apply]
    · simp [Function.update_apply, a0, a1]
  refine (H.seq (r2 := 2 * J0 + 3) h1 (fun m1 h => ?_)).mono (fun _ h => h) (by omega)
  obtain ⟨a0, a1, z, o, c40, c47, fr⟩ := h
  -- invariant of the doubling loop
  set I : Mem → Prop := fun m' => m'.R 0 = f ∧ m'.R 1 = 2 ^ (m'.N 40) ∧ m'.N 40 ≤ J0 ∧
    m'.N 0 = 0 ∧ m'.N 1 = 1 ∧ m'.N 47 = 0 ∧ ∀ a, a ≠ 0 → a ≠ 1 → m'.R a = m0.R a with hI
  have L := H.loop (c := .rlt 1 0) (body := RAM.block [.radd 1 1 1, .nadd 40 40 1]) (I := I)
    (μ := fun m' => J0 - m'.N 40) (r := 1)
    (fun m' h => by rw [h.2.2.2.1, h.2.2.2.2.1]; exact Nat.one_pos)
    (fun m2 h hc => by
      obtain ⟨b0, b1, bJ, bz, bo, b41, bfr⟩ := h
      have hlt : m2.N 40 < J0 := by
        simp only [Cond.holds, b0, b1] at hc
        have : 2 ^ m2.N 40 < f := by exact_mod_cast hc
        exact (Nat.pow_lt_pow_iff_right one_lt_two).1 (this.trans hJ0)
      apply H.block
      simp only [effs, List.foldl, Op.eff, hI]
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, fun a x y => ?_⟩, ?_⟩
      · simp [Function.update_apply, b0]
      · simp [Function.update_apply, b1, bo, pow_succ, mul_two]
      · simp [Function.update_apply, bo]; omega
      · simp [Function.update_apply, bz]
      · simp [Function.update_apply, bo]
      · simp [Function.update_apply, b41]
      · simp [Function.update_apply, y, bfr a x y]
      · simp [Function.update_apply, bo]; (clear * - hlt; omega))
    m1 ⟨a0, by rw [a1, c40], by (clear * - c40; omega), z, o, c47, fr⟩
  refine (H.seq (r2 := 1) L (fun m2 h2 => ?_)).mono (fun _ h => h) (by
    simp only [Cond.cost, c40, Nat.sub_zero]; omega)
  obtain ⟨⟨b0, b1, bJ, bz, bo, b41, bfr⟩, hc⟩ := h2
  have hfle : f ≤ 2 ^ m2.N 40 := by
    simp only [Cond.holds, b0, b1, not_lt] at hc
    exact_mod_cast hc
  apply H.block
  simp only [effs, List.foldl, Op.eff]
  refine ⟨m2.N 40 + 1, by (clear * - bJ; omega), ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun a x y => ?_⟩
  · refine lt_of_le_of_lt hfle (Nat.pow_lt_pow_right one_lt_two (by (clear * - ; omega)))
  · simp [Function.update_apply, b0]
  · simp [Function.update_apply, b1, pow_succ, mul_two]
  · simp [Function.update_apply, bz]
  · simp [Function.update_apply, bo]
  · simp [Function.update_apply, bo]
  · simp [Function.update_apply, b41]
  · simp [Function.update_apply, y, bfr a x y]

lemma decodeB_spec (f J : ℕ) (m0 : Mem) (hf : f < 2 ^ J) (h0 : m0.R 0 = f) (h1 : m0.R 1 = 2 ^ J)
    (z : m0.N 0 = 0) (o : m0.N 1 = 1) (c40 : m0.N 40 = J) (c47 : m0.N 47 = 0) :
    H decodeB m0 (fun m' => m'.N 47 = f ∧ m'.N 0 = 0 ∧ m'.N 1 = 1 ∧
      ∀ a, a ≠ 0 → a ≠ 1 → m'.R a = m0.R a) (J * 3) := by
  set I : ℕ → Mem → Prop := fun i m' => (∃ s : ℕ, m'.R 0 = s ∧ s < 2 ^ J ∧
      m'.N 47 * 2 ^ J + s = f * 2 ^ i) ∧ m'.R 1 = 2 ^ J ∧
    ∀ a, a ≠ 0 → a ≠ 1 → m'.R a = m0.R a with hI
  have L := H.for_ (c := 41) (bnd := 40) (K := J) (body := .seq (.op (.radd 0 0 0))
      (.ite (.rlt 0 1) (.op (.nadd 47 47 47))
        (RAM.block [.rsub 0 0 1, .nadd 47 47 47, .nadd 47 47 1]))) (J := I) (r := 3)
    (by decide) (by decide) m0 z o c40
    (fun i m' v h => by
      obtain ⟨⟨s, a, b, c⟩, d, e⟩ := h
      exact ⟨⟨s, a, b, by simpa [Mem.setN, Function.update_apply] using c⟩, d, e⟩)
    ⟨⟨f, h0, hf, by rw [c47]; simp⟩, h1, fun _ _ _ => rfl⟩
    (fun i hi m1 h hc hN => by
      obtain ⟨⟨s, b0, bs, bv⟩, b1, bfr⟩ := h
      have a : H (.op (.radd 0 0 0)) m1 (fun m2 => m2 = ⟨Function.update m1.R 0 (m1.R 0 + m1.R 0),
          m1.N⟩) 1 := ⟨_, _, _, Exec.op _ m1, le_rfl, rfl⟩
      refine (H.seq (r2 := 2) a (fun m2 e => ?_)).mono (fun _ h => h) (by decide)
      subst e
      have o1 : m1.N 1 = 1 := by rw [hN 1 (by decide), o]
      have z1 : m1.N 0 = 0 := by rw [hN 0 (by decide), z]
      have e0 : (Function.update m1.R 0 (m1.R 0 + m1.R 0)) 0 = ((2 * s : ℕ) : ℝ) := by
        simp [b0]; ring
      have e1 : (Function.update m1.R 0 (m1.R 0 + m1.R 0)) 1 = 2 ^ J := by
        simp [Function.update_apply, b1]
      have hrec : f * 2 ^ (i + 1) = (m1.N 47 + m1.N 47) * 2 ^ J + 2 * s := by
        rw [pow_succ, ← mul_assoc, ← bv]; ring
      refine (H.ite (r := 1) ?_ ?_).mono (fun _ h => h) (by simp [Cond.cost])
      · intro hlt
        simp only [Cond.holds, e0, e1] at hlt
        have hlt' : 2 * s < 2 ^ J := by exact_mod_cast hlt
        refine ⟨_, _, _, Exec.op _ _, Nat.zero_le _, ?_⟩
        simp only [Op.eff, hI]
        refine ⟨⟨⟨2 * s, e0, hlt', ?_⟩, e1, fun a x y => ?_⟩, fun x hx => ?_⟩
        · have e41 : (Function.update (Function.update m1.N 47 (m1.N 47 + m1.N 47)) 41 (i + 1)) 47
              = m1.N 47 + m1.N 47 := by simp [Function.update_apply]
          change (Function.update (Function.update m1.N 47 (m1.N 47 + m1.N 47)) 41 (i + 1)) 47
            * 2 ^ J + 2 * s = f * 2 ^ (i + 1)
          rw [e41, hrec]
        · simp [Function.update_apply, x, bfr a x y]
        · simp [Function.update_apply, show x ≠ 47 by (clear * - hx; omega)]
      · intro hnlt
        simp only [Cond.holds, e0, e1, not_lt] at hnlt
        have hge : 2 ^ J ≤ 2 * s := by exact_mod_cast hnlt
        refine (H.block (Q := fun m' => (I (i + 1) (m'.setN 41 (i + 1)) ∧
            ∀ x ≤ 41, m'.N x = m1.N x) ∧ m'.N 0 < m'.N 1) ?_).mono (fun _ h => h)
          (by simp [costs, Op.cost])
        simp only [effs, List.foldl, Op.eff, hI, Mem.setN]
        refine ⟨⟨⟨⟨2 * s - 2 ^ J, ?_, by (clear * - bs bv hge; omega), ?_⟩, ?_, fun a x y => ?_⟩, fun x hx => ?_⟩, ?_⟩
        · rw [Function.update_self, e0, e1, Nat.cast_sub hge]; push_cast; ring
        · have : (Function.update (Function.update m1.N 47 (m1.N 47 + m1.N 47)) 47
              (Function.update m1.N 47 (m1.N 47 + m1.N 47) 47
                + Function.update m1.N 47 (m1.N 47 + m1.N 47) 1)) 47
              = m1.N 47 + m1.N 47 + 1 := by
            simp [Function.update_apply, o1]
          have e2 : (m1.N 47 + m1.N 47 + 1) * 2 ^ J = (m1.N 47 + m1.N 47) * 2 ^ J + 2 ^ J := by ring
          rw [Function.update_of_ne (by decide : (47 : ℕ) ≠ 41), this, hrec, e2]; (clear * - bv hge e2; omega)
        · rw [Function.update_of_ne (by decide : (1 : ℕ) ≠ 0), e1]
        · simp [Function.update_apply, x, bfr a x y]
        · simp [Function.update_apply, show x ≠ 47 by omega]
        · simp [Function.update_apply, z1, o1])
  refine L.mono (fun m' h => ?_) le_rfl
  obtain ⟨⟨⟨s, b0, bs, bv⟩, b1, bfr⟩, hN⟩ := h
  have hs : s = 0 ∧ m'.N 47 = f := by
    rcases lt_trichotomy (m'.N 47) f with h | h | h
    · have : (m'.N 47 + 1) * 2 ^ J ≤ f * 2 ^ J := Nat.mul_le_mul_right _ h
      rw [add_mul, one_mul] at this
      (clear * - bs bv this; omega)
    · rw [h] at bv; (clear * - bv h; omega)
    · have : (f + 1) * 2 ^ J ≤ m'.N 47 * 2 ^ J := Nat.mul_le_mul_right _ h
      rw [add_mul, one_mul] at this
      have : 0 < 2 ^ J := pow_pos two_pos _
      omega
  exact ⟨hs.2, by rw [hN 0 (by decide), z], by rw [hN 1 (by decide), o], bfr⟩

lemma decodeC_spec (m n : ℕ) (hn : 1 ≤ n) (m0 : Mem)
    (z : m0.N 0 = 0) (o : m0.N 1 = 1) (c47 : m0.N 47 = (m + n) * (m + n) + n) (hm : 1 ≤ m) :
    H decodeC m0 (fun m' => m'.N 0 = 0 ∧ m'.N 1 = 1 ∧ m'.N 2 = m ∧ m'.N 3 = n ∧ m'.R = m0.R) 0 := by
  set s := m + n with hs
  set f := s * s + n with hf
  have hfs : f < (s + 1) * (s + 1) := by
    have : (s + 1) * (s + 1) = s * s + 2 * s + 1 := by ring
    lia
  have h1 : H (RAM.block [.nconst 42 0, .nconst 43 1, .nconst 44 1, .nadd 45 47 1]) m0
      (fun m' => m'.N 0 = 0 ∧ m'.N 1 = 1 ∧ m'.N 47 = f ∧ m'.N 42 = 0 ∧ m'.N 43 = 1 ∧
        m'.N 44 = 1 ∧ m'.N 45 = f + 1 ∧ m'.R = m0.R) 0 := by
    apply H.block
    simp [effs, Op.eff, Function.update_apply, z, o, c47]
  refine (H.seq (r2 := 0) h1 (fun m1 h => ?_)).mono (fun _ h => h) (by decide)
  set I : Mem → Prop := fun m' => m'.N 0 = 0 ∧ m'.N 1 = 1 ∧ m'.N 47 = f ∧
    m'.N 43 = m'.N 42 + 1 ∧ m'.N 44 = (m'.N 42 + 1) * (m'.N 42 + 1) ∧ m'.N 45 = f + 1 ∧
    m'.N 42 * m'.N 42 ≤ f ∧ m'.R = m0.R with hI
  have hI1 : I m1 := by
    obtain ⟨a, b, c, d, e, g, h', i⟩ := h
    exact ⟨a, b, c, by rw [d, e], by rw [d, g], h', by rw [d]; exact Nat.zero_le _, i⟩
  have L := H.loop (c := .nlt 44 45)
    (body := .seq (RAM.block [.nadd 42 43 0, .nadd 43 43 1]) (mulN 44 43 43 46)) (I := I)
    (μ := fun m' => s - m'.N 42) (r := 0)
    (fun m' h => by rw [h.1, h.2.1]; exact Nat.one_pos)
    (fun m2 h hc => by
      obtain ⟨a, b, c, d, e, g, hle, i⟩ := h
      have hsq : (m2.N 42 + 1) * (m2.N 42 + 1) ≤ f := by
        simp only [Cond.holds, e, g] at hc; lia
      have hlt : m2.N 42 < s := by
        by_contra hcon
        have : (s + 1) * (s + 1) ≤ (m2.N 42 + 1) * (m2.N 42 + 1) :=
          Nat.mul_le_mul (by (clear * - c47 h c g hcon; omega)) (by (clear * - c47 h c g hcon; omega))
        lia
      have k1 : H (RAM.block [.nadd 42 43 0, .nadd 43 43 1]) m2 (fun m3 => m3.N 0 = 0 ∧
          m3.N 1 = 1 ∧ m3.N 47 = f ∧ m3.N 42 = m2.N 42 + 1 ∧ m3.N 43 = m2.N 42 + 2 ∧
          m3.N 45 = f + 1 ∧ m3.R = m0.R) 0 := by
        apply H.block
        simp [effs, Op.eff, Function.update_apply, a, b, c, d, g, i]
      refine (H.seq (r2 := 0) k1 (fun m3 h3 => ?_)).mono (fun _ h => h) (by decide)
      obtain ⟨a3, b3, c3, d3, e3, g3, i3⟩ := h3
      obtain ⟨m4, t, k, he, _, hk, h4⟩ := Hoare.mulN (d := 44) (a := 43) (b := 43) (c := 46) m3
        a3 b3 (by decide) (by decide)
      refine ⟨m4, t, k, he, hk, ?_⟩
      have hN : ∀ x, x ≠ 44 → x ≠ 46 → m4.N x = m3.N x := fun x x1 x2 => by
        rw [h4]; simp [Mem.setN, Function.update_apply, x1, x2]
      have h44 : m4.N 44 = (m2.N 42 + 2) * (m2.N 42 + 2) := by
        rw [h4]; simp [Mem.setN, Function.update_apply, e3]
      have hR4 : m4.R = m3.R := by rw [h4]; rfl
      have e42 : m4.N 42 = m2.N 42 + 1 := by rw [hN 42 (by decide) (by decide), d3]
      refine ⟨⟨by rw [hN 0 (by decide) (by decide), a3], by rw [hN 1 (by decide) (by decide), b3],
        by rw [hN 47 (by decide) (by decide), c3],
        by rw [hN 43 (by decide) (by decide), e3, e42], by rw [h44, e42],
        by rw [hN 45 (by decide) (by decide), g3], by rw [e42]; exact hsq, by rw [hR4, i3]⟩, ?_⟩
      rw [e42]; lia)
    m1 hI1
  refine (H.seq (r2 := 0) L (fun m2 h2 => ?_)).mono (fun _ h => h) (by simp [Cond.cost])
  obtain ⟨⟨a, b, c, d, e, g, hle, i⟩, hc⟩ := h2
  have hgt : f < (m2.N 42 + 1) * (m2.N 42 + 1) := by
    simp only [Cond.holds, e, g, not_lt] at hc; lia
  have hs2 : m2.N 42 = s := by
    have h1 : m2.N 42 < s + 1 := by
      by_contra hcon
      have : (s + 1) * (s + 1) ≤ m2.N 42 * m2.N 42 := Nat.mul_le_mul (by (clear * - c47 h c g hcon; omega)) (by (clear * - c47 h c g hcon; omega))
      lia
    have h2 : s < m2.N 42 + 1 := by
      by_contra hcon
      have : (m2.N 42 + 1) * (m2.N 42 + 1) ≤ s * s := Nat.mul_le_mul (by (clear * - c47 h c g hcon; omega)) (by (clear * - c47 h c g hcon; omega))
      lia
    (clear * - c47 h c g h1 h2; omega)
  obtain ⟨m3, t, k, he, _, hk, h3⟩ := Hoare.mulN (d := 44) (a := 42) (b := 42) (c := 46) m2
    a b (by decide) (by decide)
  have k1 : H (mulN 44 42 42 46) m2 (fun m' => m' = m3) 0 := ⟨m3, t, k, he, hk, rfl⟩
  refine (H.seq (r2 := 0) k1 (fun m' e' => ?_)).mono (fun _ h => h) (by decide)
  subst e'
  apply H.block
  have hN : ∀ x, x ≠ 44 → x ≠ 46 → m'.N x = m2.N x := fun x x1 x2 => by
    rw [h3]; simp [Mem.setN, Function.update_apply, x1, x2]
  have h44 : m'.N 44 = s * s := by
    rw [h3]; simp [Mem.setN, Function.update_apply, hs2]
  have hR : m'.R = m2.R := by rw [h3]; rfl
  have n41 : m'.N 47 = f := by rw [hN 47 (by decide) (by decide), c]
  have n42 : m'.N 42 = s := by rw [hN 42 (by decide) (by decide), hs2]
  have n0 : m'.N 0 = 0 := by rw [hN 0 (by decide) (by decide), a]
  have n1 : m'.N 1 = 1 := by rw [hN 1 (by decide) (by decide), b]
  simp only [effs, List.foldl, Op.eff]
  refine ⟨?_, ?_, ?_, ?_, by rw [hR, i]⟩
  · simp [Function.update_apply, n0]
  · simp [Function.update_apply, n1]
  · simp [Function.update_apply, n41, n42, h44]; lia
  · simp [Function.update_apply, n41, h44]; lia

lemma decode_spec (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (m0 : Mem) (hR0 : m0.R 0 = m)
    (hR1 : m0.R 1 = n) :
    H decode m0 (fun m' => m'.N 0 = 0 ∧ m'.N 1 = 1 ∧ m'.N 2 = m ∧ m'.N 3 = n ∧
      ∀ a, a ≠ 0 → a ≠ 1 → m'.R a = m0.R a) (10 * (m + n) + 30) := by
  set f := (m + n) * (m + n) + n with hf
  set J0 := 2 * (m + n) + 2 with hJ0
  have hfJ : f < 2 ^ J0 := by
    have h1 : m + n + 1 ≤ 2 ^ (m + n + 1) := (Nat.lt_two_pow_self).le
    have h2 : (m + n + 1) * (m + n + 1) ≤ 2 ^ (m + n + 1) * 2 ^ (m + n + 1) := Nat.mul_le_mul h1 h1
    rw [← pow_add] at h2
    have e : m + n + 1 + (m + n + 1) = J0 := by lia
    rw [e] at h2
    have : (m + n + 1) * (m + n + 1) = (m + n) * (m + n) + 2 * (m + n) + 1 := by ring
    omega
  have A := decodeA_spec f m0 m n hR0 hR1 hf J0 hfJ
  refine (H.seq (r2 := (J0 + 1) * 3 + 0) A (fun m1 h => ?_)).mono (fun _ h => h) (by lia)
  obtain ⟨J, hJ, hfl, a0, a1, z, o, c40, c47, fr⟩ := h
  have B := decodeB_spec f J m1 hfl a0 a1 z o c40 c47
  refine H.seq (B.mono (fun _ h => h) (Nat.mul_le_mul_right _ hJ)) (fun m2 h2 => ?_)
  obtain ⟨d47, z2, o2, fr2⟩ := h2
  refine (decodeC_spec m n hn m2 z2 o2 d47 hm).mono (fun m3 h3 => ?_) le_rfl
  obtain ⟨z3, o3, a, b, e⟩ := h3
  exact ⟨z3, o3, a, b, fun x x0 x1 => by rw [e, fr2 x x0 x1, fr x x0 x1]⟩

/-! ### Setting up the layout -/

def setupA : Stmt :=
  .seq (mulN 8 2 3 46) (.seq (mulN 5 3 3 46)
    (RAM.block [.nadd 9 3 3, .nconst 6 3, .nadd 6 6 8, .nadd 6 6 8, .nadd 6 6 3, .nadd 6 6 3,
      .nadd 6 6 2, .nadd 6 6 2, .nconst 7 100, .nadd 7 7 6, .nadd 7 7 3, .nadd 7 7 5]))

def copy : Stmt := forN 50 6 (code [.load 0 ⟨0, 0, 0, 50⟩, .store ⟨7, 0, 0, 50⟩ 0])

def setupB : Stmt :=
  .seq (RAM.block [.nconst 33 2, .nadd 11 7 33, .nadd 12 11 8, .nadd 13 12 3, .nadd 14 13 3,
      .nadd 15 14 8, .nadd 16 15 2, .nadd 17 16 2, .nadd 18 7 6, .nadd 19 18 3, .nadd 20 19 3,
      .nadd 21 20 3, .nadd 22 21 5, .nadd 23 22 3, .nadd 24 23 3, .nadd 25 24 3, .nadd 26 25 5,
      .nadd 27 26 5, .nadd 28 27 3])
    (.seq (mulN 33 3 9 46)
      (RAM.block [.nadd 29 27 33, .nadd 30 29 3, .nadd 31 6 0, .nadd 32 6 3]))

def setup : Stmt := .seq setupA (.seq copy setupB)

lemma H_mulN (d a b c : ℕ) (m : Mem) (hz : m.N 0 = 0) (ho : m.N 1 = 1)
    (hd : d ≠ 0 ∧ d ≠ 1 ∧ d ≠ a ∧ d ≠ b ∧ d ≠ c) (hc : c ≠ 0 ∧ c ≠ 1 ∧ c ≠ a ∧ c ≠ b) :
    H (mulN d a b c) m (fun m' => m'.R = m.R ∧ m'.N d = m.N a * m.N b ∧
      ∀ x, x ≠ d → x ≠ c → m'.N x = m.N x) 0 := by
  obtain ⟨m1, t, k, he, _, hk, h⟩ := Hoare.mulN (d := d) (a := a) (b := b) (c := c) m hz ho hd hc
  refine ⟨m1, t, k, he, hk, by rw [h]; rfl, ?_, fun x x1 x2 => ?_⟩
  · rw [h]; simp [Mem.setN, Function.update_apply, hd.2.2.2.2]
  · rw [h]; simp [Mem.setN, Function.update_apply, x1, x2]

/-- After the first block of the setup. -/
structure SetA (m n : ℕ) (N : ℕ → ℕ) : Prop where
  i0 : N 0 = 0
  i1 : N 1 = 1
  i2 : N 2 = m
  i3 : N 3 = n
  i5 : N 5 = n * n
  i6 : N 6 = vL m n
  i7 : N 7 = vB m n
  i8 : N 8 = m * n
  i9 : N 9 = n + n

lemma SetA.congr {m n : ℕ} {N N' : ℕ → ℕ} (h : SetA m n N) (e : ∀ x < 10, N' x = N x) :
    SetA m n N' := by
  constructor <;> rw [e _ (by decide)]
  exacts [h.i0, h.i1, h.i2, h.i3, h.i5, h.i6, h.i7, h.i8, h.i9]

lemma setupA_spec (m n : ℕ) (m0 : Mem) (z : m0.N 0 = 0) (o : m0.N 1 = 1) (hm : m0.N 2 = m)
    (hn : m0.N 3 = n) : H setupA m0 (fun m' => SetA m n m'.N ∧ m'.R = m0.R) 0 := by
  have A := H_mulN 8 2 3 46 m0 z o (by decide) (by decide)
  refine (H.seq (r2 := 0) A (fun m1 h1 => ?_)).mono (fun _ h => h) (by decide)
  obtain ⟨R1, h8, N1⟩ := h1
  have B := H_mulN 5 3 3 46 m1 (by rw [N1 0 (by decide) (by decide), z])
    (by rw [N1 1 (by decide) (by decide), o]) (by decide) (by decide)
  refine (H.seq (r2 := 0) B (fun m2 h2 => ?_)).mono (fun _ h => h) (by decide)
  obtain ⟨R2, h5, N2⟩ := h2
  have a0 : m2.N 0 = 0 := by rw [N2 0 (by decide) (by decide), N1 0 (by decide) (by decide), z]
  have a1 : m2.N 1 = 1 := by rw [N2 1 (by decide) (by decide), N1 1 (by decide) (by decide), o]
  have a2 : m2.N 2 = m := by rw [N2 2 (by decide) (by decide), N1 2 (by decide) (by decide), hm]
  have a3 : m2.N 3 = n := by rw [N2 3 (by decide) (by decide), N1 3 (by decide) (by decide), hn]
  have a5 : m2.N 5 = n * n := by rw [h5, N1 3 (by decide) (by decide), hn]
  have a8 : m2.N 8 = m * n := by rw [N2 8 (by decide) (by decide), h8, hm, hn]
  apply H.block
  refine ⟨?_, by simp only [effs, List.foldl, Op.eff]; rw [R2, R1]⟩
  constructor <;> simp [effs, Op.eff, Function.update_apply, a0, a1, a2, a3, a5, a8, vB, vL] <;> lia

lemma copy_spec (m n : ℕ) (m0 : Mem) (h : SetA m n m0.N) :
    H copy m0 (fun m' => SetA m n m'.N ∧
      ∀ j, 2 ≤ j → j < vL m n → m'.R (vB m n + j) = m0.R j) 0 := by
  set I : ℕ → Mem → Prop := fun k m' => (∀ j, 2 ≤ j → j < k → m'.R (vB m n + j) = m0.R j) ∧
    (∀ a, 0 < a → a < vB m n → m'.R a = m0.R a) with hI
  have L := H.for_ (c := 50) (bnd := 6) (K := vL m n)
    (body := code [.load 0 ⟨0, 0, 0, 50⟩, .store ⟨7, 0, 0, 50⟩ 0]) (J := I) (r := 0)
    (by decide) (by decide) m0 h.i0 h.i1 h.i6
    (fun _ _ _ h => h) ⟨fun j _ hj => absurd hj (Nat.not_lt_zero _), fun _ _ _ => rfl⟩
    (fun k hk m1 h1 hc hN => by
      obtain ⟨h11, h12⟩ := h1
      have hs : SetA m n m1.N := h.congr (fun x hx => hN x (by omega))
      refine (H_code _ (by simp [RI.ok, Ad.ok]) m1 hs.i0 hs.i1).mono (fun m2 h2 => ?_)
        (by simp [cost, RI.cost])
      obtain ⟨hR, hN2⟩ := h2
      have e1 : (Ad.val ⟨0, 0, 0, 50⟩ m1.N) = k := by simp [Ad.val, hs.i0, hc]
      have e2 : (Ad.val ⟨7, 0, 0, 50⟩ m1.N) = vB m n + k := by simp [Ad.val, hs.i0, hs.i7, hc]
      have R2 : m2.R = Function.update (Function.update m1.R 0 (m1.R k)) (vB m n + k) (m1.R k) := by
        rw [hR]
        simp [run, RI.sem, e1, e2]
      have hB : 100 ≤ vB m n := by unfold vB; (clear * - ; omega)
      refine ⟨⟨fun j hj2 hj => ?_, fun a ha0 ha => ?_⟩, fun x hx => hN2 x (by (clear * - hx; omega))⟩
      · show m2.R (vB m n + j) = m0.R j
        rw [R2, Function.update_apply]
        split_ifs with e
        · have : j = k := by lia
          subst this
          exact h12 j (by omega) (by unfold vB; omega)
        · rw [Function.update_of_ne (by (clear * - hB hj2; omega))]
          exact h11 j hj2 (by lia)
      · show m2.R a = m0.R a
        rw [R2, Function.update_of_ne (by (clear * - hc e1 e2 ha; omega)), Function.update_of_ne (by (clear * - ha0; omega))]
        exact h12 a ha0 ha)
  refine L.mono (fun m' h' => ?_) (by simp)
  exact ⟨h.congr (fun x hx => h'.2 x (by omega)), h'.1.1⟩

lemma step_nadd {d a b v : ℕ} {l : List Op} {R : ℕ → ℝ} {N : ℕ → ℕ} {Q : Mem → Prop}
    (hv : N a + N b = v) (h : H (RAM.block l) ⟨R, Function.update N d v⟩ Q 0) :
    H (RAM.block (.nadd d a b :: l)) ⟨R, N⟩ Q 0 := by
  have e : (Op.nadd d a b).eff ⟨R, N⟩ = ⟨R, Function.update N d v⟩ := by
    simp only [Op.eff, hv]
  exact (H.seq (r1 := 0) (r2 := 0) (M := fun m' => m' = ⟨R, Function.update N d v⟩)
    ⟨_, _, _, Exec.op _ _, le_rfl, e⟩ (fun m' h' => h' ▸ h))

lemma step_nconst {d v : ℕ} {l : List Op} {R : ℕ → ℝ} {N : ℕ → ℕ} {Q : Mem → Prop}
    (h : H (RAM.block l) ⟨R, Function.update N d v⟩ Q 0) :
    H (RAM.block (.nconst d v :: l)) ⟨R, N⟩ Q 0 :=
  (H.seq (r1 := 0) (r2 := 0) (M := fun m' => m' = ⟨R, Function.update N d v⟩)
    ⟨_, _, _, Exec.op _ _, le_rfl, rfl⟩ (fun m' h' => h' ▸ h))

lemma setupB_spec (m n : ℕ) (m0 : Mem) (h : SetA m n m0.N) :
    H setupB m0 (fun m' => Par m n m'.N ∧ m'.R = m0.R) 0 := by
  set l1 : List Op := [.nconst 33 2, .nadd 11 7 33, .nadd 12 11 8, .nadd 13 12 3, .nadd 14 13 3,
      .nadd 15 14 8, .nadd 16 15 2, .nadd 17 16 2, .nadd 18 7 6, .nadd 19 18 3, .nadd 20 19 3,
      .nadd 21 20 3, .nadd 22 21 5, .nadd 23 22 3, .nadd 24 23 3, .nadd 25 24 3, .nadd 26 25 5,
      .nadd 27 26 5, .nadd 28 27 3] with hl1
  have A : H (RAM.block l1) m0 (fun m' => SetA m n m'.N ∧ m'.R = m0.R ∧
      m'.N 11 = vA m n ∧ m'.N 12 = vx m n ∧ m'.N 13 = vV m n ∧ m'.N 14 = vT m n ∧
      m'.N 15 = vc m n ∧ m'.N 16 = vr m n ∧ m'.N 17 = veps m n ∧ m'.N 18 = vP m n ∧
      m'.N 19 = vD1 m n ∧ m'.N 20 = vD0 m n ∧ m'.N 21 = vM m n ∧ m'.N 22 = vY m n ∧
      m'.N 23 = vW m n ∧ m'.N 24 = vg m n ∧ m'.N 25 = vK m n ∧ m'.N 26 = vS m n ∧
      m'.N 27 = vE m n ∧ m'.N 28 = vEr m n) 0 := by
    obtain ⟨R0, N0⟩ := m0
    have h0 : ∀ N' : ℕ → ℕ, (∀ x < 10, N' x = N0 x) → SetA m n N' := fun N' e => h.congr e
    obtain ⟨_, _, s2, s3, s5, s6, s7, s8, _⟩ := h
    simp only at s2 s3 s5 s6 s7 s8
    rw [hl1]
    refine step_nconst ?_
    refine step_nadd (v := vA m n) (by simp [Function.update_apply, s7, vA]) ?_
    refine step_nadd (v := vx m n) (by simp [Function.update_apply, s8, vx]) ?_
    refine step_nadd (v := vV m n) (by simp [Function.update_apply, s3, vV]) ?_
    refine step_nadd (v := vT m n) (by simp [Function.update_apply, s3, vT]) ?_
    refine step_nadd (v := vc m n) (by simp [Function.update_apply, s8, vc]) ?_
    refine step_nadd (v := vr m n) (by simp [Function.update_apply, s2, vr]) ?_
    refine step_nadd (v := veps m n) (by simp [Function.update_apply, s2, veps]) ?_
    refine step_nadd (v := vP m n) (by simp [Function.update_apply, s6, s7, vP]) ?_
    refine step_nadd (v := vD1 m n) (by simp [Function.update_apply, s3, vD1]) ?_
    refine step_nadd (v := vD0 m n) (by simp [Function.update_apply, s3, vD0]) ?_
    refine step_nadd (v := vM m n) (by simp [Function.update_apply, s3, vM]) ?_
    refine step_nadd (v := vY m n) (by simp [Function.update_apply, s5, vY]) ?_
    refine step_nadd (v := vW m n) (by simp [Function.update_apply, s3, vW]) ?_
    refine step_nadd (v := vg m n) (by simp [Function.update_apply, s3, vg]) ?_
    refine step_nadd (v := vK m n) (by simp [Function.update_apply, s3, vK]) ?_
    refine step_nadd (v := vS m n) (by simp [Function.update_apply, s5, vS]) ?_
    refine step_nadd (v := vE m n) (by simp [Function.update_apply, s5, vE]) ?_
    refine step_nadd (v := vEr m n) (by simp [Function.update_apply, s3, vEr]) ?_
    refine H.skip ⟨h0 _ (fun x hx => ?_), rfl, ?_⟩
    · simp (disch := omega) only [Function.update_of_ne]
    · simp only [Function.update_apply]
      norm_num
  refine (H.seq (r2 := 0) A (fun m1 h1 => ?_)).mono (fun _ h => h) (by decide)
  obtain ⟨s1, R1, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26,
    a27, a28⟩ := h1
  have B := H_mulN 33 3 9 46 m1 s1.i0 s1.i1 (by decide) (by decide)
  refine (H.seq (r2 := 0) B (fun m2 h2 => ?_)).mono (fun _ h => h) (by decide)
  obtain ⟨R2, h33, N2⟩ := h2
  rw [s1.i3, s1.i9] at h33
  have N2' : ∀ x, x < 33 → m2.N x = m1.N x := fun x hx => N2 x (by (clear * - hx; omega)) (by (clear * - hx; omega))
  apply H.block
  refine ⟨?_, by simp only [effs, List.foldl, Op.eff]; rw [R2, R1]⟩
  have K : ∀ x < 29, (effs [.nadd 29 27 33, .nadd 30 29 3, .nadd 31 6 0, .nadd 32 6 3] m2).N x
      = m1.N x := fun x hx => by
    simp only [effs, List.foldl, Op.eff]
    rw [Function.update_of_ne (by (clear * - hx; omega)), Function.update_of_ne (by (clear * - hx; omega)),
      Function.update_of_ne (by (clear * - hx; omega)), Function.update_of_ne (by (clear * - hx; omega)), N2' x (by (clear * - hx; omega))]
  have e27 : m2.N 27 = vE m n := by rw [N2' 27 (by norm_num), a27]
  have e3 : m2.N 3 = n := by rw [N2' 3 (by norm_num), s1.i3]
  have e6 : m2.N 6 = vL m n := by rw [N2' 6 (by norm_num), s1.i6]
  have e0 : m2.N 0 = 0 := by rw [N2' 0 (by norm_num), s1.i0]
  have K4 : (effs [.nadd 29 27 33, .nadd 30 29 3, .nadd 31 6 0, .nadd 32 6 3] m2).N 29 = vEb m n ∧
      (effs [.nadd 29 27 33, .nadd 30 29 3, .nadd 31 6 0, .nadd 32 6 3] m2).N 30 = vEbr m n ∧
      (effs [.nadd 29 27 33, .nadd 30 29 3, .nadd 31 6 0, .nadd 32 6 3] m2).N 31 = vL m n ∧
      (effs [.nadd 29 27 33, .nadd 30 29 3, .nadd 31 6 0, .nadd 32 6 3] m2).N 32
        = vL m n + n := by
    simp only [effs, List.foldl, Op.eff, Function.update_apply]
    norm_num only [if_true, if_false]
    rw [e27, h33, e3, e6, e0]
    simp only [vEb, vEbr, Nat.add_zero, and_self]
  constructor
  all_goals first
    | exact K4.1
    | exact K4.2.1
    | exact K4.2.2.1
    | exact K4.2.2.2
    | rw [K _ (by norm_num)]
  exacts [s1.i0, s1.i1, s1.i2, s1.i3, s1.i5, s1.i6, s1.i7, s1.i8, s1.i9, a11, a12, a13, a14, a15,
    a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28]

lemma setup_spec (m n : ℕ) (m0 : Mem) (z : m0.N 0 = 0) (o : m0.N 1 = 1) (hm : m0.N 2 = m)
    (hn : m0.N 3 = n) : H setup m0 (fun m' => Par m n m'.N ∧
      ∀ j, 2 ≤ j → j < vL m n → m'.R (vB m n + j) = m0.R j) 0 := by
  refine (H.seq (r2 := 0) (setupA_spec m n m0 z o hm hn) (fun m1 h1 => ?_)).mono (fun _ h => h)
    (by decide)
  obtain ⟨s1, R1⟩ := h1
  refine (H.seq (r2 := 0) (copy_spec m n m1 s1) (fun m2 h2 => ?_)).mono (fun _ h => h) (by decide)
  obtain ⟨s2, R2⟩ := h2
  refine (setupB_spec m n m2 s2).mono (fun m3 h3 => ?_) le_rfl
  exact ⟨h3.1, fun j j2 jl => by rw [h3.2, R2 j j2 jl, R1]⟩

end VecBalPoly.Dev.D1P
end

section
set_option autoImplicit false
set_option linter.all false

namespace VecBalPoly.Dev.D1P

open VecBalPoly.Dev.RAM MatMulTimeLP Finset

/-! ### Generic loop rules on the real cells -/

/-- A counting loop with an invariant on the real cells only. -/
theorem H.forR {c bnd K r : ℕ} {body : Stmt} (J : ℕ → (ℕ → ℝ) → Prop) (hc : 1 < c) (hb : bnd < c)
    (m : Mem) (h0 : m.N 0 = 0) (h1 : m.N 1 = 1) (hK : m.N bnd = K) (hJ : J 0 m.R)
    (hbody : ∀ k, k < K → ∀ m1 : Mem, J k m1.R → m1.N c = k → (∀ x < c, m1.N x = m.N x) →
      H body m1 (fun m2 => J (k + 1) m2.R ∧ ∀ x ≤ c, m2.N x = m1.N x) r) :
    H (forN c bnd body) m (fun m' => J K m'.R ∧ ∀ x < c, m'.N x = m.N x) (K * r) :=
  H.for_ (J := fun k m => J k m.R) hc hb m h0 h1 hK (fun _ _ _ h => h) hJ hbody

/-- Straight-line code, in the form used inside loops. -/
theorem H.codeK {l : List RI} {m : Mem} {Q : Mem → Prop} {c r : ℕ} (hl : ∀ x ∈ l, x.ok)
    (h0 : m.N 0 = 0) (h1 : m.N 1 = 1) (hr : cost l ≤ r) (hc : c < 100)
    (h : ∀ m' : Mem, m'.R = run m.N l m.R → (∀ y < 100, m'.N y = m.N y) → Q m') :
    H (code l) m Q r :=
  (H_code l hl m h0 h1).mono (fun m' hm => h m' hm.1 hm.2) hr

/-- `for i < K: body`, where iteration `i` rewrites the single cell `t i` to `val i`. -/
theorem H.map1 {c bnd K r : ℕ} {body : Stmt} (t : ℕ → ℕ) (val : ℕ → ℝ) (W : ℕ → Prop)
    (hc : 1 < c) (hb : bnd < c) (m : Mem) (h0 : m.N 0 = 0) (h1 : m.N 1 = 1) (hK : m.N bnd = K)
    (tinj : ∀ i < K, ∀ j < K, t i = t j → i = j) (tW : ∀ i < K, ¬ W (t i))
    (hbody : ∀ i, i < K → ∀ m1 : Mem, m1.N c = i → (∀ x < c, m1.N x = m.N x) →
      (∀ a, ¬ W a → (∀ i' < i, a ≠ t i') → m1.R a = m.R a) →
      H body m1 (fun m2 => m2.R (t i) = val i ∧ (∀ a, ¬ W a → a ≠ t i → m2.R a = m1.R a) ∧
        ∀ x ≤ c, m2.N x = m1.N x) r) :
    H (forN c bnd body) m (fun m' => (∀ i < K, m'.R (t i) = val i) ∧
      (∀ a, ¬ W a → (∀ i < K, a ≠ t i) → m'.R a = m.R a) ∧ ∀ x < c, m'.N x = m.N x) (K * r) := by
  refine (H.forR (fun k R => (∀ i < k, R (t i) = val i) ∧
    (∀ a, ¬ W a → (∀ i < k, a ≠ t i) → R a = m.R a)) hc hb m h0 h1 hK
    ⟨fun i hi => absurd hi (Nat.not_lt_zero _), fun _ _ _ => rfl⟩ (fun k hk m1 hJ hck hN => ?_)).mono
    (fun m' h => ⟨h.1.1, h.1.2, h.2⟩) le_rfl
  obtain ⟨J1, J2⟩ := hJ
  refine (hbody k hk m1 hck hN J2).mono (fun m2 h => ?_) le_rfl
  obtain ⟨e1, e2, e3⟩ := h
  refine ⟨⟨fun i hi => ?_, fun a ha hne => ?_⟩, e3⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
    · rw [e2 _ (tW i (h.trans hk)) (fun e => ?_), J1 i h]
      have := tinj i (h.trans hk) k hk e
      (clear * - hck h this; omega)
    · subst h; exact e1
  · rw [e2 a ha (hne k (Nat.lt_succ_self _))]
    exact J2 a ha (fun i hi => hne i (Nat.lt_succ_of_lt hi))

/-- Two nested loops, iteration `(i, j)` rewriting the single cell `t i j`. -/
theorem H.map2 {ci cj bi bj K L r : ℕ} {body : Stmt} (t : ℕ → ℕ → ℕ) (val : ℕ → ℕ → ℝ)
    (W : ℕ → Prop) (hci : 1 < ci) (hij : ci < cj) (hbi : bi < ci) (hbj : bj < ci) (m : Mem)
    (h0 : m.N 0 = 0) (h1 : m.N 1 = 1) (hK : m.N bi = K) (hL : m.N bj = L)
    (tinj : ∀ i < K, ∀ j < L, ∀ i' < K, ∀ j' < L, t i j = t i' j' → i = i' ∧ j = j')
    (tW : ∀ i < K, ∀ j < L, ¬ W (t i j))
    (hbody : ∀ i, i < K → ∀ j, j < L → ∀ m1 : Mem, m1.N ci = i → m1.N cj = j →
      (∀ x < ci, m1.N x = m.N x) →
      (∀ a, ¬ W a → (∀ i' < K, ∀ j' < L, (i' < i ∨ (i' = i ∧ j' < j)) → a ≠ t i' j') →
        m1.R a = m.R a) →
      H body m1 (fun m2 => m2.R (t i j) = val i j ∧
        (∀ a, ¬ W a → a ≠ t i j → m2.R a = m1.R a) ∧ ∀ x ≤ cj, m2.N x = m1.N x) r) :
    H (forN ci bi (forN cj bj body)) m (fun m' => (∀ i < K, ∀ j < L, m'.R (t i j) = val i j) ∧
      (∀ a, ¬ W a → (∀ i < K, ∀ j < L, a ≠ t i j) → m'.R a = m.R a) ∧
      ∀ x < ci, m'.N x = m.N x) (K * (L * r)) := by
  refine (H.forR (fun k R => (∀ i < k, ∀ j < L, R (t i j) = val i j) ∧
    (∀ a, ¬ W a → (∀ i < k, ∀ j < L, a ≠ t i j) → R a = m.R a)) hci hbi m h0 h1 hK
    ⟨fun i hi => absurd hi (Nat.not_lt_zero _), fun _ _ _ => rfl⟩ (fun i hi m1 hJ hck hN => ?_)).mono
    (fun m' h => ⟨h.1.1, h.1.2, h.2⟩) le_rfl
  obtain ⟨J1, J2⟩ := hJ
  have inner := H.map1 (c := cj) (bnd := bj) (K := L) (r := r) (body := body) (t i) (val i) W
    (by omega) (by omega) m1 (by rw [hN 0 (by omega), h0]) (by rw [hN 1 hci, h1])
    (by rw [hN bj hbj, hL]) (fun a ha b hb e => (tinj i hi a ha i hi b hb e).2) (tW i hi)
    (fun j hj m2 hcj hN2 fr => by
      refine hbody i hi j hj m2 (by rw [hN2 ci hij, hck]) hcj
        (fun x hx => by rw [hN2 x (by (clear * - hij hx; omega)), hN x hx]) (fun a ha hne => ?_)
      rw [fr a ha (fun j' hj' => hne i hi j' (hj'.trans hj) (Or.inr ⟨rfl, hj'⟩))]
      exact J2 a ha (fun i' hi' j' hj' => hne i' (hi'.trans hi) j' hj' (Or.inl hi')))
  refine inner.mono (fun m3 h => ?_) le_rfl
  obtain ⟨e1, e2, e3⟩ := h
  refine ⟨⟨fun i' hi' j hj => ?_, fun a ha hne => ?_⟩, fun x hx => e3 x (by (clear * - hij hx; omega))⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with h | h
    · rw [e2 _ (tW i' (h.trans hi) j hj) (fun j' hj' e => ?_), J1 i' h j hj]
      have := (tinj i' (h.trans hi) j hj i hi j' hj' e).1
      (clear * - hck h this; omega)
    · subst h; exact e1 j hj
  · rw [e2 a ha (fun j hj => hne i (Nat.lt_succ_self _) j hj)]
    exact J2 a ha (fun i' hi' j hj => hne i' (Nat.lt_succ_of_lt hi') j hj)

/-! ### Partial sums over `Fin` -/

noncomputable def psum {n : ℕ} (f : Fin n → ℝ) (K : ℕ) : ℝ :=
  ∑ i ∈ univ.filter (fun i : Fin n => (i : ℕ) < K), f i

lemma psum_zero {n : ℕ} (f : Fin n → ℝ) : psum f 0 = 0 := by simp [psum]

lemma psum_succ {n : ℕ} (f : Fin n → ℝ) (K : ℕ) (hK : K < n) :
    psum f (K + 1) = psum f K + f ⟨K, hK⟩ := by
  unfold psum
  have e : univ.filter (fun i : Fin n => (i : ℕ) < K + 1)
      = insert ⟨K, hK⟩ (univ.filter (fun i : Fin n => (i : ℕ) < K)) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
    lia
  rw [e, sum_insert (by simp), add_comm]

lemma psum_all {n : ℕ} (f : Fin n → ℝ) : psum f n = ∑ i, f i := by
  unfold psum
  rw [filter_true_of_mem (fun i _ => i.isLt)]

end VecBalPoly.Dev.D1P
end

section
set_option autoImplicit false
set_option linter.all false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace VecBalPoly.Dev.D1P

open VecBalPoly.Dev.RAM VecBalPoly.Dev.D1 VecBalPoly.Dev.Static MatMulTimeLP Finset
open Classical

variable {m n : ℕ}

attribute [local irreducible] Ad.val

/-! ### State predicates on the real cells -/

/-- The cells which hold the input. -/
structure Inp (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (R : ℕ → ℝ) : Prop where
  a : ∀ (i : Fin m) (j : Fin n), R (vA m n + i * n + j) = A i j
  x : ∀ j : Fin n, R (vx m n + j) = st.x j
  V : ∀ j : Fin n, R (vV m n + j) = if j ∈ st.V then 1 else 0
  T : ∀ (i : Fin m) (j : Fin n), R (vT m n + i * n + j) = if j ∈ st.T i then 1 else 0
  c : ∀ i : Fin m, R (vc m n + i) = st.c i
  r : ∀ i : Fin m, R (vr m n + i) = st.r i

/-- The global constants. -/
structure Glob (n k : ℕ) (R : ℕ → ℝ) : Prop where
  zero : R 10 = 0
  one : R 11 = 1
  p2k : R 15 = 2 ^ k
  eta : R 16 = eta n
  c256 : R 17 = 256

structure Base (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (k : ℕ) (R : ℕ → ℝ) : Prop where
  inp : Inp A st R
  glob : Glob n k R

lemma Base.congr {A : Matrix (Fin m) (Fin n) ℝ} {st : St m n} {k : ℕ} {R R' : ℕ → ℝ}
    (h : Base A st k R)
    (e : ∀ a, (10 ≤ a ∧ a < 20) ∨ (vA m n ≤ a ∧ a < vP m n) → R' a = R a) : Base A st k R' := by
  obtain ⟨⟨ha, hx, hV, hT, hc, hr⟩, ⟨g0, g1, g2, g3, g4⟩⟩ := h
  have inp : ∀ a, vA m n ≤ a → a < vP m n → R' a = R a := fun a x y => e a (Or.inr ⟨x, y⟩)
  have glo : ∀ a, 10 ≤ a → a < 20 → R' a = R a := fun a x y => e a (Or.inl ⟨x, y⟩)
  refine ⟨⟨fun i j => ?_, fun j => ?_, fun j => ?_, fun i j => ?_, fun i => ?_, fun i => ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · have := cell_lt i.isLt j.isLt
    rw [inp _ (by omega) (by simp only [vP, vA, vL]; omega), ha]
  · have := j.isLt
    rw [inp _ (by simp only [vx]; omega) (by simp only [vP, vx, vA, vL]; omega), hx]
  · have := j.isLt
    rw [inp _ (by simp only [vV, vx]; omega) (by simp only [vP, vV, vx, vA, vL]; omega), hV]
  · have := cell_lt i.isLt j.isLt
    rw [inp _ (by simp only [vT, vV, vx]; omega)
      (by simp only [vP, vT, vV, vx, vA, vL]; omega), hT]
  · have := i.isLt
    rw [inp _ (by simp only [vc, vT, vV, vx]; omega)
      (by simp only [vP, vc, vT, vV, vx, vA, vL]; lia), hc]
  · have := i.isLt
    rw [inp _ (by simp only [vr, vc, vT, vV, vx]; omega)
      (by simp only [vP, vr, vc, vT, vV, vx, vA, vL]; lia), hr]
  · rw [glo 10 (by decide) (by decide), g0]
  · rw [glo 11 (by decide) (by decide), g1]
  · rw [glo 15 (by decide) (by decide), g2]
  · rw [glo 16 (by decide) (by decide), g3]
  · rw [glo 17 (by decide) (by decide), g4]

lemma vB_ge (m n : ℕ) : 100 ≤ vB m n := by unfold vB; lia

/-! ### One row -/

def colBody : List RI :=
  [.load 40 ⟨11, 50, 3, 52⟩, .load 41 ⟨14, 50, 3, 52⟩, .mul 42 40 41, .mul 43 42 42,
    .store ⟨18, 0, 0, 52⟩ 43, .add 22 22 43, .load 44 ⟨12, 0, 0, 52⟩, .mul 45 42 44,
    .add 23 23 45, .mul 46 44 44, .sub 47 11 46, .mul 48 43 47, .add 24 24 48, .mul 49 42 31,
    .mul 50 43 44, .mul 51 50 32, .sub 52 49 51, .store ⟨19, 0, 0, 52⟩ 52, .sub 53 10 49,
    .sub 54 53 51, .store ⟨20, 0, 0, 52⟩ 54]

/-- The effect of one pass of the column loop. -/
lemma run_colBody (N : ℕ → ℕ) (R : ℕ → ℝ) (aA aT aX aP a1 a0 : ℕ)
    (e1 : Ad.val ⟨11, 50, 3, 52⟩ N = aA) (e2 : Ad.val ⟨14, 50, 3, 52⟩ N = aT)
    (e3 : Ad.val ⟨18, 0, 0, 52⟩ N = aP) (e4 : Ad.val ⟨12, 0, 0, 52⟩ N = aX)
    (e5 : Ad.val ⟨19, 0, 0, 52⟩ N = a1) (e6 : Ad.val ⟨20, 0, 0, 52⟩ N = a0)
    (o1 : 64 ≤ aA) (o2 : aA < aP) (o3 : 64 ≤ aT) (o4 : aT < aP) (o5 : 64 ≤ aX) (o6 : aX < aP)
    (o7 : aP < a1) (o8 : a1 < a0) (o9 : 64 ≤ aP) (b0 bv x0 pv ri r2i : ℝ)
    (va : R aA * R aT = b0) (vx' : R aX = x0) (hp : b0 * b0 = pv) (g10 : R 10 = 0)
    (g11 : R 11 = 1) (J31 : R 31 = ri) (J32 : R 32 = r2i) :
    run N colBody R 22 = R 22 + pv ∧ run N colBody R 23 = R 23 + b0 * x0 ∧
    run N colBody R 24 = R 24 + pv * (1 - x0 * x0) ∧ run N colBody R aP = pv ∧
    run N colBody R a1 = b0 * ri - pv * x0 * r2i ∧
    run N colBody R a0 = 0 - b0 * ri - pv * x0 * r2i := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    unfold colBody
    repeat
      rw [run_cons]
      try simp (disch := omega) only [RI.sem, e1, e2, e3, e4, e5, e6, Function.update_self,
        Function.update_of_ne, va, vx', hp, g10, g11, J31, J32]
    rw [run_nil]
    try simp (disch := omega) only [Function.update_self, Function.update_of_ne]

lemma frame_colBody (N : ℕ → ℕ) (R : ℕ → ℝ) (aP a1 a0 a : ℕ)
    (e3 : Ad.val ⟨18, 0, 0, 52⟩ N = aP) (e5 : Ad.val ⟨19, 0, 0, 52⟩ N = a1)
    (e6 : Ad.val ⟨20, 0, 0, 52⟩ N = a0) (h1 : ¬(40 ≤ a ∧ a < 60)) (h2 : a ≠ 22) (h3 : a ≠ 23)
    (h4 : a ≠ 24) (h5 : a ≠ aP) (h6 : a ≠ a1) (h7 : a ≠ a0) : run N colBody R a = R a := by
  refine run_frame _ _ _ _ (fun x hx => ?_)
  simp [colBody] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [RI.dst, e3, e5, e6] <;> lia

def expA : Bool → List RI
  | true => [.const 43 8192, .sub 44 23 43]
  | false => [.const 43 8192, .sub 45 10 23, .sub 44 45 43]

def expB : List RI :=
  [.mul 46 44 31, .const 47 2, .mul 49 47 30, .div 48 24 49, .add 50 46 48, .const 51 192,
    .add 52 50 51, .const 53 32, .div 54 52 53, .div 55 54 15, .sub 56 11 55, .div 57 11 56]

def areg : Bool → ℕ
  | true => 33
  | false => 34

def expS (σ : Bool) : Stmt :=
  .seq (code (expA σ ++ expB)) (.seq (forN 54 4 (code [.mul 57 57 57]))
    (code [.mul (areg σ) 42 57]))

def alphaCalc : Stmt :=
  .seq (code [.const 40 128, .mul 41 30 30, .div 42 40 41]) (.seq (expS true) (expS false))

def rowHead : List RI :=
  [.load 20 ⟨16, 0, 0, 50⟩, .load 21 ⟨15, 0, 0, 50⟩, .const 22 0, .add 23 21 22, .const 24 0,
    .mul 30 20 20, .div 31 11 20, .mul 32 31 31]

def rowPrep : Stmt :=
  .seq (code rowHead) (.seq (forN 52 3 (code colBody))
    (.seq (code [.const 33 0, .const 34 0])
      (.ite (.rlt 10 22) (.ite (.rlt 17 22) .skip alphaCalc) .skip)))

/-- The weight of a row, zero unless the row is medium. -/
noncomputable def aR (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (k : ℕ) (i : Fin m)
    (σ : Bool) : ℝ :=
  if IsMedium A st i then alpha A st k i σ else 0

/-- The data of row `i` left by `rowPrep`. -/
structure Row (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (k : ℕ) (i : Fin m) (R : ℕ → ℝ) :
    Prop where
  P : ∀ j : Fin n, R (vP m n + j) = p A st i j
  D1 : ∀ j : Fin n, R (vD1 m n + j) = du A st st.x i true j
  D0 : ∀ j : Fin n, R (vD0 m n + j) = du A st st.x i false j
  qr : R 22 = q A st i
  a1 : R 33 = aR A st k i true
  a0 : R 34 = aR A st k i false
  r2 : R 32 = (st.r i ^ 2)⁻¹

/-- Cells that `rowPrep` may change. -/
def rowW (m n : ℕ) (a : ℕ) : Prop :=
  (20 ≤ a ∧ a < 64 ∧ a ≠ 25 ∧ a ≠ 26) ∨ (vP m n ≤ a ∧ a < vM m n)

lemma expS_spec (σ : Bool) (k : ℕ) (m0 : Mem) (hP : Par m n m0.N) (hk : m0.N 4 = k)
    (coef d r G : ℝ) (h42 : m0.R 42 = coef) (h23 : m0.R 23 = d) (h31 : m0.R 31 = r⁻¹)
    (h30 : m0.R 30 = r ^ 2) (h24 : m0.R 24 = G) (g : Glob n k m0.R) (h50 : m0.N 50 < m) :
    H (expS σ) m0 (fun m' => m'.R (areg σ)
        = coef * eap k (((sgn σ * d - 8192) / r + G / (2 * r ^ 2) + 192) / 32) ∧
      (∀ a, ¬(43 ≤ a ∧ a < 60) → a ≠ areg σ → m'.R a = m0.R a) ∧
      ∀ x < 54, m'.N x = m0.N x) (k + 20) := by
  set b := ((sgn σ * d - 8192) / r + G / (2 * r ^ 2) + 192) / 32 with hb
  have A1 : H (code (expA σ ++ expB)) m0 (fun m' => m'.R 57 = (1 - b / 2 ^ k)⁻¹ ∧
      (∀ a, ¬(43 ≤ a ∧ a < 60) → m'.R a = m0.R a) ∧ ∀ y < 100, m'.N y = m0.N y) 11 := by
    refine H.codeK (c := 0) (by cases σ <;> simp [expA, expB, RI.ok]) hP.i0 hP.i1
      (by cases σ <;> simp [expA, expB, cost, RI.cost]) (by decide) (fun m' hR hN => ?_)
    refine ⟨?_, fun a ha => ?_, hN⟩
    · rw [hR, hb]
      cases σ <;>
        simp [run, expA, expB, RI.sem, Function.update_apply, h23, h31, h30, h24, g.zero, g.one,
          g.p2k, sgn] <;> ring
    · rw [hR]
      refine run_frame _ _ _ _ (fun x hx => ?_)
      cases σ <;> simp [expA, expB] at hx <;>
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl <;> simp only [RI.dst] <;> omega
  refine (H.seq (r2 := k + 1) A1 (fun m1 h1 => ?_)).mono (fun _ h => h) (by omega)
  obtain ⟨e57, fr, hN⟩ := h1
  set t := (1 - b / 2 ^ k)⁻¹ with ht
  have L := H.forR (c := 54) (bnd := 4) (K := k) (r := 1) (body := code [.mul 57 57 57])
    (fun j R => R 57 = t ^ (2 ^ j) ∧ ∀ a, a ≠ 57 → R a = m1.R a) (by decide) (by decide) m1
    (by rw [hN 0 (by decide), hP.i0]) (by rw [hN 1 (by decide), hP.i1])
    (by rw [hN 4 (by decide), hk]) ⟨by rw [e57, pow_zero, pow_one], fun _ _ => rfl⟩
    (fun j hj m2 hJ hc hN2 => by
      obtain ⟨J1, J2⟩ := hJ
      refine H.codeK (c := 0) (by simp [RI.ok])
        (by rw [hN2 0 (by decide), hN 0 (by decide), hP.i0])
        (by rw [hN2 1 (by decide), hN 1 (by decide), hP.i1]) (by simp [cost, RI.cost]) (by decide)
        (fun m3 hR hN3 => ⟨⟨?_, fun a ha => ?_⟩, fun x hx => hN3 x (by omega)⟩)
      · rw [hR]
        simp only [run, List.foldl, RI.sem, Function.update_self, J1]
        rw [← pow_add, pow_succ, mul_two]
      · rw [hR]
        simp only [run, List.foldl, RI.sem, Function.update_of_ne ha, J2 a ha])
  refine (H.seq (r2 := 1) L (fun m2 h2 => ?_)).mono (fun _ h => h) (by omega)
  obtain ⟨⟨e2, fr2⟩, hN2⟩ := h2
  refine H.codeK (c := 0) (by simp [RI.ok]) (by rw [hN2 0 (by decide), hN 0 (by decide), hP.i0])
    (by rw [hN2 1 (by decide), hN 1 (by decide), hP.i1]) (by simp [cost, RI.cost]) (by decide)
    (fun m3 hR hN3 => ⟨?_, fun a ha ha' => ?_, fun x hx => ?_⟩)
  · rw [hR]
    simp only [run, List.foldl, RI.sem, Function.update_self]
    rw [fr2 42 (by decide), fr 42 (by decide), h42, e2]
    rfl
  · rw [hR]
    simp only [run, List.foldl, RI.sem, Function.update_of_ne ha']
    rw [fr2 a (by (clear * - ha ha'; omega)), fr a ha]
  · rw [hN3 x (by omega), hN2 x hx, hN x (by omega)]

variable {A : Matrix (Fin m) (Fin n) ℝ} {st : St m n} {k : ℕ}

set_option maxHeartbeats 2000000 in
lemma rowPrep_spec (i : Fin m) (m0 : Mem) (hP : Par m n m0.N) (hk : m0.N 4 = k)
    (hB : Base A st k m0.R) (h50 : m0.N 50 = i) :
    H rowPrep m0 (fun m' => Row A st k i m'.R ∧ (∀ a, ¬ rowW m n a → m'.R a = m0.R a) ∧
      ∀ x ≤ 50, m'.N x = m0.N x) (20 * n + 2 * k + 60) := by
  have hvB := vB_ge m n
  have hi := i.isLt
  have hr_i : m0.R (vr m n + i) = st.r i := hB.inp.r i
  have hc_i : m0.R (vc m n + i) = st.c i := hB.inp.c i
  -- the head
  have A1 : H (code rowHead) m0 (fun m' => m'.R 22 = 0 ∧ m'.R 23 = st.c i ∧ m'.R 24 = 0 ∧
      m'.R 30 = st.r i ^ 2 ∧ m'.R 31 = (st.r i)⁻¹ ∧ m'.R 32 = (st.r i ^ 2)⁻¹ ∧
      (∀ a, ¬(20 ≤ a ∧ a < 64 ∧ a ≠ 25 ∧ a ≠ 26) → m'.R a = m0.R a) ∧
      ∀ y < 100, m'.N y = m0.N y) 4 := by
    refine H.codeK (c := 0) (by simp [rowHead, RI.ok, Ad.ok]) hP.i0 hP.i1
      (by simp [rowHead, cost, RI.cost]) (by decide) (fun m' hR hN => ?_)
    have e1 : (Ad.val ⟨16, 0, 0, 50⟩ m0.N) = vr m n + i := by simp [Ad.val, hP.i0, hP.i16, h50]
    have e2 : (Ad.val ⟨15, 0, 0, 50⟩ m0.N) = vc m n + i := by simp [Ad.val, hP.i0, hP.i15, h50]
    have n1 : vc m n + (i : ℕ) ≠ 20 := by simp only [vc, vT, vV, vx, vA]; lia
    have R20 : ∀ (R : ℕ → ℝ) (v : ℝ), Function.update R 20 v (vc m n + i) = R (vc m n + i) :=
      fun R v => Function.update_of_ne n1 _ _
    have g1 := hB.glob.one
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun a ha => ?_, hN⟩
    · rw [hR]; simp [run, rowHead, RI.sem, Function.update_apply, e1, e2]
    · rw [hR]; simp [run, rowHead, RI.sem, Function.update_apply, e1, e2, n1, hc_i]
    · rw [hR]; simp [run, rowHead, RI.sem, Function.update_apply, e1, e2]
    · rw [hR]; simp [run, rowHead, RI.sem, Function.update_apply, e1, e2, hr_i, sq]
    · rw [hR]; simp [run, rowHead, RI.sem, Function.update_apply, e1, e2, hr_i, g1]
    · rw [hR]; simp [run, rowHead, RI.sem, Function.update_apply, e1, e2, hr_i, g1, sq,
        mul_inv]
    · rw [hR]
      refine run_frame _ _ _ _ (fun x hx => ?_)
      simp [rowHead] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [RI.dst] <;> (clear * - ha; omega)
  refine (H.seq (r2 := 20 * n + 2 * k + 56) A1 (fun m1 h1 => ?_)).mono (fun _ h => h) (by lia)
  obtain ⟨f22, f23, f24, f30, f31, f32, fr1, N1⟩ := h1
  have hP1 : Par m n m1.N := hP.congr (fun x hx _ _ => N1 x (by (clear * - hx; omega)))
  have hB1 : Base A st k m1.R := hB.congr (fun a ha => fr1 a (by
    rcases ha with h | h
    · (clear * - h; omega)
    · simp only [vA] at h; (clear * - hvB h; omega)))
  -- the columns
  set bb := fun j : Fin n => b A st i j with hbb
  set fq := fun j : Fin n => p A st i j with hfq
  set fd := fun j : Fin n => b A st i j * st.x j with hfd
  set fG := fun j : Fin n => p A st i j * (1 - st.x j ^ 2) with hfG
  have L := H.forR (c := 52) (bnd := 3) (K := n) (r := 15) (body := code colBody)
    (fun K R => R 22 = psum fq K ∧ R 23 = st.c i + psum fd K ∧ R 24 = psum fG K ∧
      (∀ j : Fin n, (j : ℕ) < K → R (vP m n + j) = p A st i j ∧
        R (vD1 m n + j) = du A st st.x i true j ∧ R (vD0 m n + j) = du A st st.x i false j) ∧
      (∀ a, ¬ rowW m n a → R a = m1.R a) ∧ R 30 = st.r i ^ 2 ∧ R 31 = (st.r i)⁻¹ ∧
      R 32 = (st.r i ^ 2)⁻¹)
    (by decide) (by decide) m1 hP1.i0 hP1.i1 hP1.i3
    ⟨by rw [psum_zero, f22], by rw [psum_zero, add_zero, f23], by rw [psum_zero, f24],
      fun j hj => absurd hj (Nat.not_lt_zero _),
      fun _ _ => rfl, f30, f31, f32⟩
    (fun K hK m2 hJ hc hN2 => by
      obtain ⟨J22, J23, J24, Jarr, Jfr, J30, J31, J32⟩ := hJ
      set j : Fin n := ⟨K, hK⟩ with hj
      have hP2 : Par m n m2.N := hP1.congr (fun x hx _ _ => hN2 x (by omega))
      have h50' : m2.N 50 = i := by rw [hN2 50 (by decide), N1 50 (by decide), h50]
      have hB2 : Base A st k m2.R := hB1.congr (fun a ha => Jfr a (by
        unfold rowW
        rcases ha with h | h
        · simp only [vP]; (clear * - hvB hK h; omega)
        · simp only [vA, vM, vD0, vD1, vP] at h ⊢; (clear * - hvB hK h; omega)))
      have hij := cell_lt i.isLt hK
      refine H.codeK (c := 0) (by simp [colBody, RI.ok, Ad.ok]) hP2.i0 hP2.i1
        (by simp [colBody, cost, RI.cost]) (by decide) (fun m3 hR hN3 => ?_)
      have e1 : (Ad.val ⟨11, 50, 3, 52⟩ m2.N) = vA m n + i * n + K := by
        simp [Ad.val, hP2.i11, hP2.i3, h50', hc]
      have e2 : (Ad.val ⟨14, 50, 3, 52⟩ m2.N) = vT m n + i * n + K := by
        simp [Ad.val, hP2.i14, hP2.i3, h50', hc]
      have e3 : (Ad.val ⟨18, 0, 0, 52⟩ m2.N) = vP m n + K := by simp [Ad.val, hP2.i0, hP2.i18, hc]
      have e4 : (Ad.val ⟨12, 0, 0, 52⟩ m2.N) = vx m n + K := by simp [Ad.val, hP2.i0, hP2.i12, hc]
      have e5 : (Ad.val ⟨19, 0, 0, 52⟩ m2.N) = vD1 m n + K := by simp [Ad.val, hP2.i0, hP2.i19, hc]
      have e6 : (Ad.val ⟨20, 0, 0, 52⟩ m2.N) = vD0 m n + K := by simp [Ad.val, hP2.i0, hP2.i20, hc]
      have va : m2.R (vA m n + i * n + K) = A i j := hB2.inp.a i j
      have vt : m2.R (vT m n + i * n + K) = if j ∈ st.T i then 1 else 0 := hB2.inp.T i j
      have vx' : m2.R (vx m n + K) = st.x j := hB2.inp.x j
      have hb : A i j * (if j ∈ st.T i then (1 : ℝ) else 0) = b A st i j := by
        unfold VecBalPoly.b; split_ifs <;> simp
      have hp : b A st i j * b A st i j = p A st i j := by unfold p; rw [sq]
      obtain ⟨aA, haA⟩ : ∃ x, x = vA m n + i * n + K := ⟨_, rfl⟩
      obtain ⟨aT, haT⟩ : ∃ x, x = vT m n + i * n + K := ⟨_, rfl⟩
      obtain ⟨aX, haX⟩ : ∃ x, x = vx m n + K := ⟨_, rfl⟩
      obtain ⟨aP, haP⟩ : ∃ x, x = vP m n + K := ⟨_, rfl⟩
      obtain ⟨a1', ha1'⟩ : ∃ x, x = vD1 m n + K := ⟨_, rfl⟩
      obtain ⟨a0', ha0'⟩ : ∃ x, x = vD0 m n + K := ⟨_, rfl⟩
      rw [← haA] at e1 va
      rw [← haT] at e2 vt
      rw [← haX] at e4 vx'
      rw [← haP] at e3
      rw [← ha1'] at e5
      rw [← ha0'] at e6
      have order : 64 ≤ aA ∧ aA < vP m n ∧ 64 ≤ aT ∧ aT < vP m n ∧ 64 ≤ aX ∧ aX < vP m n ∧
          vP m n ≤ aP ∧ aP < a1' ∧ a1' < a0' ∧ 64 ≤ vP m n := by
        have g1 : vx m n = vA m n + m * n := by simp only [vx]
        have g2 : vV m n = vx m n + n := by simp only [vV]
        have g3 : vT m n = vV m n + n := by simp only [vT]
        have g4 : vP m n = vB m n + vL m n := by simp only [vP]
        have g5 : vA m n = vB m n + 2 := by simp only [vA]
        have g6 : vL m n = 3 + 2 * (m * n) + 2 * n + 2 * m := by simp only [vL]
        have g7 : vD1 m n = vP m n + n := by simp only [vD1]
        have g8 : vD0 m n = vD1 m n + n := by simp only [vD0]
        have b0 : 64 ≤ vA m n := by
          rw [g5]; exact Nat.le_add_right_of_le (le_trans (by norm_num) (vB_ge m n))
        have bx : 64 ≤ vx m n := by rw [g1]; exact Nat.le_add_right_of_le b0
        have bV : 64 ≤ vV m n := by rw [g2]; exact Nat.le_add_right_of_le bx
        have bT : 64 ≤ vT m n := by rw [g3]; exact Nat.le_add_right_of_le bV
        have b1 : vx m n + n ≤ vP m n := by
          rw [g4, g6, g1, g5]; clear * - ; omega
        have b2 : vT m n + m * n ≤ vP m n := by
          rw [g4, g6, g3, g2, g1, g5]; clear * - ; omega
        have bP : 64 ≤ vP m n := le_trans bx (le_trans (Nat.le_add_right _ _) b1)
        have b3 : vA m n + i * n + K < vP m n := by
          refine lt_of_lt_of_le ?_ (le_trans (Nat.le_add_right _ n) b1)
          rw [g1, add_assoc]; exact Nat.add_lt_add_left hij _
        have b4 : vT m n + i * n + K < vP m n := by
          refine lt_of_lt_of_le ?_ b2
          rw [add_assoc]; exact Nat.add_lt_add_left hij _
        have b5 : vx m n + K < vP m n := lt_of_lt_of_le (Nat.add_lt_add_left hK _) b1
        have b6 : vD1 m n + K < vD0 m n + K := by
          rw [g8]; exact Nat.add_lt_add_right (Nat.lt_add_of_pos_right (Nat.zero_lt_of_lt hK)) _
        have b7 : vP m n + K < vD1 m n + K := by
          rw [g7]; exact Nat.add_lt_add_right (Nat.lt_add_of_pos_right (Nat.zero_lt_of_lt hK)) _
        subst haA haT haX haP ha1' ha0'
        exact ⟨Nat.le_add_right_of_le (Nat.le_add_right_of_le b0), b3,
          Nat.le_add_right_of_le (Nat.le_add_right_of_le bT), b4, Nat.le_add_right_of_le bx, b5,
          Nat.le_add_right _ _, b7, b6, bP⟩
      obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10⟩ := order
      have key : m3.R = run m2.N colBody m2.R := hR
      have g10 := hB2.glob.zero
      have g11 := hB2.glob.one
      have G := run_colBody m2.N m2.R aA aT aX aP a1' a0' e1 e2 e3 e4 e5 e6 o1 (by lia) o3
        (by lia) o5 (by lia) o8 o9 (by lia) (b A st i j) 0 (st.x j) (p A st i j)
        (st.r i)⁻¹ (st.r i ^ 2)⁻¹ (by rw [va, vt, hb]) vx' hp g10 g11 J31 J32
      rw [← key] at G
      obtain ⟨R22, R23, R24', P1', P2', P3'⟩ := G
      have R24 : m3.R 24 = m2.R 24 + p A st i j * (1 - st.x j ^ 2) := by rw [R24', sq (st.x j)]
      have d1 : ∀ σ : Bool, du A st st.x i σ j
          = sgn σ * (b A st i j * (st.r i)⁻¹)
            - p A st i j * st.x j * (st.r i ^ 2)⁻¹ := by
        intro σ; unfold du; ring
      have P1 : m3.R (vP m n + K) = p A st i j := by rw [← haP]; exact P1'
      have P2 : m3.R (vD1 m n + K) = du A st st.x i true j := by
        rw [← ha1', P2', d1]; simp [sgn]
      have P3 : m3.R (vD0 m n + K) = du A st st.x i false j := by
        rw [← ha0', P3', d1]; simp [sgn]
      have other : ∀ a, ¬(40 ≤ a ∧ a < 60) → a ≠ 22 → a ≠ 23 → a ≠ 24 → a ≠ vP m n + K →
          a ≠ vD1 m n + K → a ≠ vD0 m n + K → m3.R a = m2.R a := by
        intro a h1 h2 h3 h4 h5 h6 h7
        rw [← haP] at h5
        rw [← ha1'] at h6
        rw [← ha0'] at h7
        rw [key, frame_colBody _ _ _ _ _ _ e3 e5 e6 h1 h2 h3 h4 h5 h6 h7]
      have far : ∀ a, 64 ≤ a → a ≠ vP m n + K → a ≠ vD1 m n + K → a ≠ vD0 m n + K →
          m3.R a = m2.R a := fun a ha h1 h2 h3 =>
        other a (by omega) (by omega) (by omega) (by omega) h1 h2 h3
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun x hx => hN3 x (by omega)⟩
      · rw [R22, J22, psum_succ fq K hK]
      · rw [R23, J23, psum_succ fd K hK, add_assoc]
      · rw [R24, J24, psum_succ fG K hK]
      · intro j' hj'
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with h | h
        · obtain ⟨a1, a2, a3⟩ := Jarr j' h
          have hj'n := j'.isLt
          refine ⟨?_, ?_, ?_⟩
          · rw [far _ (by simp only [vP]; (clear * - hvB hK; omega)) (by lia) (by simp only [vD1]; lia)
              (by simp only [vD0, vD1]; lia), a1]
          · rw [far _ (by simp only [vD1, vP]; (clear * - hvB hK; omega)) (by simp only [vD1]; lia) (by lia)
              (by simp only [vD0, vD1]; lia), a2]
          · rw [far _ (by simp only [vD0, vD1, vP]; (clear * - hvB hK; omega)) (by simp only [vD0, vD1]; lia)
              (by simp only [vD0]; lia) (by lia), a3]
        · have : j' = j := Fin.ext h
          rw [this]
          exact ⟨P1, P2, P3⟩
      · intro a ha
        have hh := ha
        unfold rowW at hh
        rw [other a (by lia) (by lia) (by lia) (by lia)
          (by simp only [vM, vD0, vD1] at hh; lia) (by simp only [vM, vD0, vD1] at hh ⊢; lia)
          (by simp only [vM, vD0, vD1] at hh ⊢; lia), Jfr a ha]
      · rw [← haP, ← ha1', ← ha0'] at other
        rw [other 30 (by decide) (by decide) (by decide) (by decide) (by lia)
          (by lia) (by lia), J30]
      · rw [← haP, ← ha1', ← ha0'] at other
        rw [other 31 (by decide) (by decide) (by decide) (by decide) (by lia)
          (by lia) (by lia), J31]
      · rw [← haP, ← ha1', ← ha0'] at other
        rw [other 32 (by decide) (by decide) (by decide) (by decide) (by lia)
          (by lia) (by lia), J32])
  refine (H.seq (r2 := 5 * n + 2 * k + 56) L (fun m2 h2 => ?_)).mono (fun _ h => h) (by lia)
  obtain ⟨⟨J22, J23, J24, Jarr, Jfr, J30, J31, J32⟩, N2⟩ := h2
  have hq : m2.R 22 = q A st i := by
    rw [J22, psum_all]
    unfold q
    simp only [hfq, p, VecBalPoly.b]
    simp only [ite_pow, zero_pow two_ne_zero]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  have hd : m2.R 23 = d A st i := by
    rw [J23, psum_all]
    unfold VecBalPoly.d
    simp only [hfd, VecBalPoly.b]
    simp only [ite_mul, zero_mul]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  have hG : m2.R 24 = G A st i := by
    rw [J24, psum_all]
    unfold VecBalPoly.G
    simp only [hfG, p, VecBalPoly.b]
    simp only [ite_pow, zero_pow two_ne_zero, ite_mul, zero_mul]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  have hP2 : Par m n m2.N := hP1.congr (fun x hx _ _ => N2 x (by omega))
  -- zero the weights
  have A3 : H (code [.const 33 0, .const 34 0]) m2 (fun m' => m'.R 33 = 0 ∧ m'.R 34 = 0 ∧
      (∀ a, a ≠ 33 → a ≠ 34 → m'.R a = m2.R a) ∧ ∀ y < 100, m'.N y = m2.N y) 0 := by
    refine H.codeK (c := 0) (by simp [RI.ok]) hP2.i0 hP2.i1 (by simp [cost, RI.cost]) (by decide)
      (fun m' hR hN => ⟨?_, ?_, fun a h1 h2 => ?_, hN⟩)
    · rw [hR]; simp [run, RI.sem, Function.update_apply]
    · rw [hR]; simp [run, RI.sem, Function.update_apply]
    · rw [hR]; simp [run, RI.sem, Function.update_apply, h1, h2]
  refine (H.seq (r2 := 2 * k + 56) A3 (fun m3 h3 => ?_)).mono (fun _ h => h) (by (clear * - ; omega))
  obtain ⟨z33, z34, fr3, N3⟩ := h3
  have hN3 : ∀ x ≤ 50, m3.N x = m0.N x := fun x hx => by
    rw [N3 x (by omega), N2 x (by omega), N1 x (by omega)]
  have hP3 : Par m n m3.N := hP2.congr (fun x hx _ _ => N3 x (by omega))
  have hrow3 : ∀ R' : ℕ → ℝ, (∀ a, ¬(33 ≤ a ∧ a < 60) → R' a = m3.R a) →
      R' 33 = aR A st k i true → R' 34 = aR A st k i false →
      Row A st k i R' ∧ (∀ a, ¬ rowW m n a → R' a = m0.R a) := by
    intro R' hfr h33 h34
    have far : ∀ a, 64 ≤ a → R' a = m2.R a := fun a ha => by
      rw [hfr a (by omega), fr3 a (by omega) (by omega)]
    have low : ∀ a, a < 33 → R' a = m2.R a := fun a ha => by
      rw [hfr a (by omega), fr3 a (by omega) (by omega)]
    refine ⟨⟨fun j => ?_, fun j => ?_, fun j => ?_, ?_, h33, h34, ?_⟩, fun a ha => ?_⟩
    · rw [far _ (by simp only [vP]; omega), (Jarr j j.isLt).1]
    · rw [far _ (by simp only [vD1, vP]; omega), (Jarr j j.isLt).2.1]
    · rw [far _ (by simp only [vD0, vD1, vP]; omega), (Jarr j j.isLt).2.2]
    · rw [low 22 (by decide), hq]
    · rw [low 32 (by decide), J32]
    · have hh := ha
      unfold rowW at hh
      rw [hfr a (by lia), fr3 a (by lia) (by lia), Jfr a ha, fr1 a (by lia)]
  have g3 : Glob n k m3.R := by
    refine (hB1.congr (R' := m3.R) (fun a ha => ?_)).glob
    have h' : (10 ≤ a ∧ a < 20) ∨ (64 ≤ a ∧ a < vP m n) := by
      rcases ha with h | h
      · exact Or.inl h
      · simp only [vA] at h; exact Or.inr ⟨by omega, h.2⟩
    rw [fr3 a (by simp only [vP] at h'; omega) (by simp only [vP] at h'; omega), Jfr a]
    unfold rowW
    simp only [vP] at h' ⊢
    lia
  have r22 : m3.R 22 = q A st i := by rw [fr3 22 (by decide) (by decide), hq]
  have hnm : ¬ IsMedium A st i → ∀ σ, aR A st k i σ = 0 := fun h σ => if_neg h
  refine (H.ite (r := 2 * k + 54) ?_ ?_).mono (fun _ h => h) (by simp [Cond.cost])
  · intro hpos
    simp only [Cond.holds, g3.zero, r22] at hpos
    refine (H.ite (r := 2 * k + 53) ?_ ?_).mono (fun _ h => h) (by simp [Cond.cost])
    · intro hlarge
      simp only [Cond.holds, g3.c256, r22] at hlarge
      have hm' : ¬ IsMedium A st i := fun h => by
        have := h.2
        rw [show (K : ℝ) ^ 2 = 256 by unfold K; norm_num] at this
        linarith
      apply H.skip
      obtain ⟨a, b'⟩ := hrow3 m3.R (fun _ _ => rfl) (by rw [z33, hnm hm']) (by rw [z34, hnm hm'])
      exact ⟨a, b', hN3⟩
    · intro hsmall
      simp only [Cond.holds, g3.c256, r22, not_lt] at hsmall
      have hmed : IsMedium A st i := ⟨hpos, by
        rw [show (K : ℝ) ^ 2 = 256 by unfold K; norm_num]; exact hsmall⟩
      have B1 : H (code [.const 40 128, .mul 41 30 30, .div 42 40 41]) m3
          (fun m' => m'.R 42 = 128 / st.r i ^ 4 ∧ (∀ a, ¬(40 ≤ a ∧ a < 43) → m'.R a = m3.R a) ∧
            ∀ y < 100, m'.N y = m3.N y) 2 := by
        refine H.codeK (c := 0) (by simp [RI.ok]) hP3.i0 hP3.i1 (by simp [cost, RI.cost]) (by decide)
          (fun m' hR hN => ⟨?_, fun a ha => ?_, hN⟩)
        · have : m3.R 30 = st.r i ^ 2 := by rw [fr3 30 (by decide) (by decide), J30]
          rw [hR]; simp [run, RI.sem, Function.update_apply, this]; ring
        · have e : ∀ x, 40 ≤ x → x < 43 → a ≠ x := fun x h1 h2 e => ha (e ▸ ⟨h1, h2⟩)
          rw [hR]
          simp (disch := (apply e <;> decide)) [run, RI.sem, Function.update_of_ne]
      unfold alphaCalc
      refine (H.seq (r2 := (k + 20) + (k + 20)) B1 (fun m4 h4 => ?_)).mono (fun _ h => h)
        (by omega)
      obtain ⟨c42, fr4, N4⟩ := h4
      have hP4 : Par m n m4.N := hP3.congr (fun x hx _ _ => N4 x (by omega))
      have g4 : Glob n k m4.R :=
        ⟨by rw [fr4 10 (by decide), g3.zero], by rw [fr4 11 (by decide), g3.one],
          by rw [fr4 15 (by decide), g3.p2k], by rw [fr4 16 (by decide), g3.eta],
          by rw [fr4 17 (by decide), g3.c256]⟩
      have k4 : m4.N 4 = k := by rw [N4 4 (by decide), hN3 4 (by decide), hk]
      have h504 : m4.N 50 < m := by rw [N4 50 (by decide), hN3 50 (by decide), h50]; exact i.isLt
      have low4 : ∀ a, 22 ≤ a → a < 33 → m4.R a = m2.R a := fun a h1 h2 => by
        rw [fr4 a (by omega), fr3 a (by omega) (by omega)]
      have halpha : ∀ σ : Bool, 128 / st.r i ^ 4 * eap k (((sgn σ * d A st i - 8192) / st.r i
          + G A st i / (2 * st.r i ^ 2) + 192) / 32) = aR A st k i σ := by
        intro σ
        unfold aR alpha u
        rw [if_pos hmed]
        have e1 : (2 : ℝ) * K ^ 3 = 8192 := by unfold K; norm_num
        have e2 : (12 : ℝ) * K = 192 := by unfold K; norm_num
        rw [e1, e2]
      have E1 := expS_spec (m := m) (n := n) true k m4 hP4 k4 (128 / st.r i ^ 4) (d A st i)
        (st.r i) (G A st i) c42 (by rw [low4 23 (by decide) (by decide), hd])
        (by rw [low4 31 (by decide) (by decide), J31]) (by rw [low4 30 (by decide) (by decide), J30])
        (by rw [low4 24 (by decide) (by decide), hG]) g4 h504
      refine H.seq E1 (fun m5 h5 => ?_)
      obtain ⟨c5, fr5, N5⟩ := h5
      have hP5 : Par m n m5.N := hP4.congr (fun x hx _ _ => N5 x (by omega))
      have keep : ∀ a, a < 40 → a ≠ 33 → m5.R a = m4.R a := fun a h1 h2 =>
        fr5 a (by omega) h2
      have g5 : Glob n k m5.R :=
        ⟨by rw [keep 10 (by decide) (by decide), g4.zero],
          by rw [keep 11 (by decide) (by decide), g4.one],
          by rw [keep 15 (by decide) (by decide), g4.p2k],
          by rw [keep 16 (by decide) (by decide), g4.eta],
          by rw [keep 17 (by decide) (by decide), g4.c256]⟩
      have E0 := expS_spec (m := m) (n := n) false k m5 hP5 (by rw [N5 4 (by decide), k4])
        (128 / st.r i ^ 4) (d A st i) (st.r i) (G A st i)
        (by rw [fr5 42 (by decide) (by simp [areg]), c42])
        (by rw [keep 23 (by decide) (by decide), low4 23 (by decide) (by decide), hd])
        (by rw [keep 31 (by decide) (by decide), low4 31 (by decide) (by decide), J31])
        (by rw [keep 30 (by decide) (by decide), low4 30 (by decide) (by decide), J30])
        (by rw [keep 24 (by decide) (by decide), low4 24 (by decide) (by decide), hG]) g5
        (by rw [N5 50 (by decide)]; exact h504)
      refine E0.mono (fun m6 h6 => ?_) le_rfl
      obtain ⟨c6, fr6, N6⟩ := h6
      have hN6 : ∀ x ≤ 50, m6.N x = m0.N x := fun x hx => by
        rw [N6 x (by omega), N5 x (by omega), N4 x (by omega), hN3 x hx]
      have h33 : m6.R 33 = aR A st k i true := by
        rw [fr6 33 (by decide) (by simp [areg]), ← halpha true]; exact c5
      have h34 : m6.R 34 = aR A st k i false := by rw [← halpha false]; exact c6
      have hfr : ∀ a, ¬(33 ≤ a ∧ a < 60) → m6.R a = m3.R a := fun a ha => by
        rw [fr6 a (by omega) (by simp only [areg]; omega),
          fr5 a (by omega) (by simp only [areg]; omega), fr4 a (by omega)]
      obtain ⟨a, b'⟩ := hrow3 m6.R hfr h33 h34
      refine ⟨⟨a, b', hN6⟩, ?_⟩
      rw [hN6 0 (by decide), hN6 1 (by decide), hP.i0, hP.i1]; exact Nat.one_pos
  · intro hnpos
    simp only [Cond.holds, g3.zero, r22] at hnpos
    have hm' : ¬ IsMedium A st i := fun h => hnpos h.1
    apply H.skip
    obtain ⟨a, b'⟩ := hrow3 m3.R (fun _ _ => rfl) (by rw [z33, hnm hm']) (by rw [z34, hnm hm'])
    refine ⟨⟨a, b', hN3⟩, ?_⟩
    rw [hN3 0 (by decide), hN3 1 (by decide), hP.i0, hP.i1]; exact Nat.one_pos

end VecBalPoly.Dev.D1P
end

section
set_option autoImplicit false
set_option linter.all false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace VecBalPoly.Dev.D1P

open VecBalPoly.Dev.RAM VecBalPoly.Dev.D1 VecBalPoly.Dev.Static MatMulTimeLP Finset Matrix
open Classical

variable {m n : ℕ}

attribute [local irreducible] Ad.val

variable {A : Matrix (Fin m) (Fin n) ℝ} {st : St m n} {k : ℕ}

lemma Base.keep {R R' : ℕ → ℝ} (h : Base A st k R)
    (e : ∀ a, a < vP m n → ¬(20 ≤ a ∧ a < 64) → R' a = R a) : Base A st k R' := by
  refine h.congr (fun a ha => e a ?_ ?_)
  · have := vB_ge m n
    rcases ha with h | h
    · simp only [vP]; lia
    · exact h.2
  · have := vB_ge m n
    rcases ha with h | h
    · omega
    · simp only [vA] at h; lia

lemma order (m n : ℕ) : 100 ≤ vP m n ∧ vP m n ≤ vD1 m n ∧ vD1 m n = vP m n + n ∧
    vD0 m n = vD1 m n + n ∧ vM m n = vD0 m n + n ∧ vY m n = vM m n + n * n ∧
    vW m n = vY m n + n ∧ vg m n = vW m n + n ∧ vK m n = vg m n + n ∧
    vS m n = vK m n + n * n ∧ vE m n = vS m n + n * n := by
  have := vB_ge m n
  refine ⟨by unfold vP; lia, by unfold vD1; lia, by simp only [vD1], by simp only [vD0], by simp only [vM], by simp only [vY], by simp only [vW], by simp only [vg], by simp only [vK], by simp only [vS], by simp only [vE]⟩

/-! ### Constants -/

def constsA : Stmt := code [.const 10 0, .const 11 1, .const 12 0, .const 13 0]
def constsB : List RI :=
  [.const 40 (2 ^ 39), .mul 40 40 12, .mul 40 40 13, .mul 40 40 13, .mul 40 40 13,
    .mul 40 40 13, .mul 40 40 13, .mul 40 40 13, .load 41 ⟨17, 0, 0, 0⟩, .div 14 40 41,
    .const 15 1]

def kloop : Stmt :=
  .loop (.rlt 15 14) (.seq (code [.add 15 15 15]) (.op (.nadd 4 4 1)))

def constsC : Stmt :=
  .seq (code [.const 40 16, .mul 40 40 13, .div 16 11 40, .const 17 256])
    (.seq (RAM.block [.nconst 33 128]) (.seq (mulN 34 33 3 46) (mulN 10 34 4 46)))

def consts : Stmt :=
  .seq constsA (.seq (forN 50 2 (code [.add 12 12 11])) (.seq (forN 50 3 (code [.add 13 13 11]))
    (.seq (code constsB) (.seq (.op (.nconst 4 0)) (.seq kloop constsC)))))

lemma H_op (o : Op) (m : Mem) (Q : Mem → Prop) (r : ℕ) (h : o.cost ≤ r) (hq : Q (o.eff m)) :
    H (.op o) m Q r :=
  ⟨_, _, _, Exec.op o m, h, hq⟩

/-- A loop which adds one `m.N bnd` times to register `d`. -/
lemma countUp (c bnd d K : ℕ) (hc : 1 < c) (hb : bnd < c) (hc100 : c < 100) (hd : d ≠ 11)
    (m0 : Mem) (h0 : m0.N 0 = 0) (h1 : m0.N 1 = 1) (hK : m0.N bnd = K) (g11 : m0.R 11 = 1)
    (g0 : m0.R d = 0) :
    H (forN c bnd (code [.add d d 11])) m0 (fun m' => m'.R d = K ∧
      (∀ a, a ≠ d → m'.R a = m0.R a) ∧ ∀ x < c, m'.N x = m0.N x) K := by
  have L := H.forR (c := c) (bnd := bnd) (K := K) (r := 1) (body := code [.add d d 11])
    (fun j R => R d = j ∧ ∀ a, a ≠ d → R a = m0.R a) hc hb m0 h0 h1 hK
    ⟨by simpa using g0, fun _ _ => rfl⟩ (fun j hj m1 hJ hcj hN => by
      obtain ⟨J1, J2⟩ := hJ
      refine H.codeK (c := 0) (by simp [RI.ok]) (by rw [hN 0 (by omega), h0])
        (by rw [hN 1 hc, h1]) (by simp [cost, RI.cost]) (by decide)
        (fun m2 hR hN2 => ⟨⟨?_, fun a ha => ?_⟩, fun x hx => hN2 x (by (clear * - hc hc100 hx; omega))⟩)
      · rw [hR]
        simp only [run_cons, run_nil, RI.sem, Function.update_self]
        rw [J1, J2 11 (Ne.symm hd), g11]; push_cast; ring
      · rw [hR]
        simp only [run_cons, run_nil, RI.sem, Function.update_of_ne ha, J2 a ha])
  refine L.mono (fun m' h => ⟨h.1.1, h.1.2, h.2⟩) (by lia)

lemma consts_spec (ε : ℝ) (m0 : Mem) (hP : Par m n m0.N) (hI : Inp A st m0.R)
    (hε : m0.R (veps m n) = ε) (hε0 : 0 < ε) :
    ∃ k : ℕ, 2 ^ 39 * (m : ℝ) * (n : ℝ) ^ 6 / ε ≤ 2 ^ k ∧
      (k = 0 ∨ (2 : ℝ) ^ (k - 1) < 2 ^ 39 * (m : ℝ) * (n : ℝ) ^ 6 / ε) ∧
      H consts m0 (fun m' => Par m n m'.N ∧ m'.N 4 = k ∧ m'.N 10 = 128 * n * k ∧
        Base A st k m'.R) (m + n + 2 * k + 20) := by
  set Q := 2 ^ 39 * (m : ℝ) * (n : ℝ) ^ 6 / ε with hQ
  have hex : ∃ k : ℕ, Q ≤ 2 ^ k := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt Q (one_lt_two (α := ℝ))
    exact ⟨k, hk.le⟩
  set kk := Nat.find hex with hkk
  have hkk1 : Q ≤ 2 ^ kk := Nat.find_spec hex
  have hkk2 : kk = 0 ∨ (2 : ℝ) ^ (kk - 1) < Q := by
    rcases Nat.eq_zero_or_pos kk with h | h
    · exact Or.inl h
    · exact Or.inr (not_le.1 (Nat.find_min hex (show kk - 1 < kk by omega)))
  refine ⟨kk, hkk1, hkk2, ?_⟩
  have hvB := vB_ge m n
  -- A
  have SA : H constsA m0 (fun m' => m'.R 10 = 0 ∧ m'.R 11 = 1 ∧ m'.R 12 = 0 ∧ m'.R 13 = 0 ∧
      (∀ a, ¬(10 ≤ a ∧ a < 20) → m'.R a = m0.R a) ∧ ∀ y < 100, m'.N y = m0.N y) 0 := by
    refine H.codeK (c := 0) (by simp [RI.ok]) hP.i0 hP.i1 (by simp [cost, RI.cost]) (by decide)
      (fun m' hR hN => ⟨?_, ?_, ?_, ?_, fun a ha => ?_, hN⟩)
    · rw [hR]; simp [run_cons, run_nil, RI.sem, Function.update_apply]
    · rw [hR]; simp [run_cons, run_nil, RI.sem, Function.update_apply]
    · rw [hR]; simp [run_cons, run_nil, RI.sem, Function.update_apply]
    · rw [hR]; simp [run_cons, run_nil, RI.sem, Function.update_apply]
    · rw [hR]
      refine run_frame _ _ _ _ (fun x hx => ?_)
      simp at hx
      rcases hx with rfl | rfl | rfl | rfl <;> simp only [RI.dst] <;> omega
  refine (H.seq (r2 := m + n + 2 * kk + 20) SA (fun m1 h1 => ?_)).mono (fun _ h => h) (by (clear * - hex; omega))
  obtain ⟨a10, a11, a12, a13, fr1, N1⟩ := h1
  have hP1 : Par m n m1.N := hP.congr (fun x hx _ _ => N1 x (by omega))
  have SM := countUp 50 2 12 m (by decide) (by decide) (by decide) (by decide) m1 hP1.i0 hP1.i1
    hP1.i2 a11 a12
  refine (H.seq (r2 := n + 2 * kk + 20) SM (fun m2 h2 => ?_)).mono (fun _ h => h) (by (clear * - hex; omega))
  obtain ⟨b12, fr2, N2⟩ := h2
  have hP2 : Par m n m2.N := hP1.congr (fun x hx _ _ => N2 x (by omega))
  have SN := countUp 50 3 13 n (by decide) (by decide) (by decide) (by decide) m2 hP2.i0 hP2.i1
    hP2.i3 (by rw [fr2 11 (by decide), a11]) (by rw [fr2 13 (by decide), a13])
  refine (H.seq (r2 := 2 * kk + 20) SN (fun m3 h3 => ?_)).mono (fun _ h => h) (by omega)
  obtain ⟨c13, fr3, N3⟩ := h3
  have hP3 : Par m n m3.N := hP2.congr (fun x hx _ _ => N3 x (by omega))
  have c12 : m3.R 12 = m := by rw [fr3 12 (by decide), b12]
  have low3 : ∀ a, a ≠ 12 → a ≠ 13 → m3.R a = m1.R a := fun a h1 h2 => by
    rw [fr3 a h2, fr2 a h1]
  have SB : H (code constsB) m3 (fun m' => m'.R 14 = Q ∧ m'.R 15 = 1 ∧
      (∀ a, ¬(a = 14 ∨ a = 15 ∨ a = 40 ∨ a = 41) → m'.R a = m3.R a) ∧
      ∀ y < 100, m'.N y = m3.N y) 8 := by
    refine H.codeK (c := 0) (by simp [constsB, RI.ok, Ad.ok]) hP3.i0 hP3.i1
      (by simp [constsB, cost, RI.cost]) (by decide) (fun m' hR hN => ⟨?_, ?_, fun a ha => ?_, hN⟩)
    · have e1 : (Ad.val ⟨17, 0, 0, 0⟩ m3.N) = veps m n := by simp [Ad.val, hP3.i0, hP3.i17]
      have n1 : veps m n ≠ 40 := by unfold veps vr vc vT vV vx vA; omega
      have hε3 : m3.R (veps m n) = ε := by
        rw [low3 _ (by unfold veps vr vc vT vV vx vA; omega)
          (by unfold veps vr vc vT vV vx vA; omega),
          fr1 _ (by unfold veps vr vc vT vV vx vA; omega), hε]
      rw [hR]
      unfold constsB
      simp only [run_cons, run_nil, RI.sem, e1, Function.update_self, Function.update_of_ne n1,
        Function.update_apply, if_true, c12, c13, hε3]
      simp only [show (12 : ℕ) ≠ 40 by decide, show (13 : ℕ) ≠ 40 by decide,
        show (14 : ℕ) ≠ 15 by decide, show (40 : ℕ) ≠ 41 by decide, if_false, c12, c13, hε3, n1]
      rw [hQ]; push_cast; ring
    · rw [hR]; unfold constsB; simp [run_cons, run_nil, RI.sem, Function.update_apply]
    · rw [hR]
      refine run_frame _ _ _ _ (fun x hx => ?_)
      simp [constsB] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [RI.dst] <;> omega
  refine (H.seq (r2 := 2 * kk + 12) SB (fun m4 h4 => ?_)).mono (fun _ h => h) (by omega)
  obtain ⟨d14, d15, fr4, N4⟩ := h4
  have hP4 : Par m n m4.N := hP3.congr (fun x hx _ _ => N4 x (by omega))
  have S4 : H (.op (.nconst 4 0)) m4 (fun m' => m' = m4.setN 4 0) 0 :=
    H_op _ _ _ _ le_rfl rfl
  refine (H.seq (r2 := 2 * kk + 12) S4 (fun m5 h5 => ?_)).mono (fun _ h => h) (by omega)
  have N5 : ∀ x, x ≠ 4 → m5.N x = m4.N x := fun x hx => by
    rw [h5]; simp [Mem.setN, Function.update_of_ne hx]
  have e54 : m5.N 4 = 0 := by rw [h5]; simp [Mem.setN]
  have R5 : m5.R = m4.R := by rw [h5]; rfl
  -- the loop
  set I : Mem → Prop := fun s => (∀ x, x ≠ 4 → x < 100 → s.N x = m4.N x) ∧ s.N 4 ≤ kk ∧
    s.R 15 = 2 ^ s.N 4 ∧ (∀ a, a ≠ 15 → s.R a = m4.R a) with hIdef
  have L := H.loop (c := .rlt 15 14) (body := .seq (code [.add 15 15 15]) (.op (.nadd 4 4 1)))
    (I := I) (μ := fun s => kk - s.N 4) (r := 1)
    (fun s hs => by
      rw [hs.1 0 (by decide) (by decide), hs.1 1 (by decide) (by decide), hP4.i0, hP4.i1]
      exact Nat.one_pos)
    (fun s hs hc => by
      obtain ⟨hN, hle, h15, hfr⟩ := hs
      have h14 : s.R 14 = Q := by rw [hfr 14 (by decide), d14]
      simp only [Cond.holds, h15, h14] at hc
      have hlt : s.N 4 < kk := by
        refine lt_of_le_of_ne hle (fun h => ?_)
        rw [h] at hc
        exact absurd hkk1 (not_le.2 hc)
      have S1 : H (code [.add 15 15 15]) s (fun s1 => s1.R 15 = 2 ^ (s.N 4 + 1) ∧
          (∀ a, a ≠ 15 → s1.R a = s.R a) ∧ ∀ y < 100, s1.N y = s.N y) 1 := by
        refine H.codeK (c := 0) (by simp [RI.ok])
          (by rw [hN 0 (by decide) (by decide), hP4.i0])
          (by rw [hN 1 (by decide) (by decide), hP4.i1]) (by simp [cost, RI.cost]) (by decide)
          (fun s1 hR hN1 => ⟨?_, fun a ha => ?_, hN1⟩)
        · rw [hR]
          simp only [run_cons, run_nil, RI.sem, Function.update_self]
          rw [h15, pow_succ]; ring
        · rw [hR]; simp only [run_cons, run_nil, RI.sem, Function.update_of_ne ha]
      refine (H.seq (r2 := 0) S1 (fun s1 hs1 => ?_)).mono (fun _ h => h) (by decide)
      obtain ⟨e15, efr, eN⟩ := hs1
      refine H_op _ _ _ _ le_rfl ?_
      have e4 : ((Op.nadd 4 4 1).eff s1).N 4 = s.N 4 + 1 := by
        simp only [Op.eff, Mem.setN, Function.update_self]
        rw [eN 4 (by decide), eN 1 (by decide), hN 1 (by decide) (by decide), hP4.i1]
      have eo : ∀ x, x ≠ 4 → ((Op.nadd 4 4 1).eff s1).N x = s1.N x := fun x hx => by
        simp only [Op.eff, Mem.setN, Function.update_of_ne hx]
      have eR : ((Op.nadd 4 4 1).eff s1).R = s1.R := rfl
      refine ⟨⟨fun x hx hx' => by rw [eo x hx, eN x hx', hN x hx hx'], by rw [e4]; omega,
        by rw [eR, e4, e15], fun a ha => by rw [eR, efr a ha, hfr a ha]⟩, by rw [e4]; omega⟩)
    m5 ⟨fun x hx _ => N5 x hx, by rw [e54]; omega, by rw [R5, d15, e54, pow_zero],
      fun a _ => by rw [R5]⟩
  refine (H.seq (r2 := 11) L (fun m6 h6 => ?_)).mono (fun _ h => h)
    (by simp only [Cond.cost, e54]; omega)
  obtain ⟨⟨N6, hle, h15, fr6⟩, hstop⟩ := h6
  have h14 : m6.R 14 = Q := by rw [fr6 14 (by decide), d14]
  simp only [Cond.holds, h15, h14, not_lt] at hstop
  have hk : m6.N 4 = kk := le_antisymm hle (Nat.find_min' hex hstop)
  rw [hk] at h15
  have a0 : m6.N 0 = 0 := by rw [N6 0 (by decide) (by decide), hP4.i0]
  have a1 : m6.N 1 = 1 := by rw [N6 1 (by decide) (by decide), hP4.i1]
  have low6 : ∀ a, ¬(a = 12 ∨ a = 13 ∨ a = 14 ∨ a = 15 ∨ a = 40 ∨ a = 41) → m6.R a = m1.R a :=
    fun a ha => by
      rw [fr6 a (by lia), fr4 a (by lia), low3 a (by lia) (by lia)]
  have e13 : m6.R 13 = n := by rw [fr6 13 (by decide), fr4 13 (by decide), c13]
  -- C
  have SC1 : H (code [.const 40 16, .mul 40 40 13, .div 16 11 40, .const 17 256]) m6
      (fun m' => m'.R 16 = eta n ∧ m'.R 17 = 256 ∧
        (∀ a, ¬(a = 16 ∨ a = 17 ∨ a = 40) → m'.R a = m6.R a) ∧ ∀ y < 100, m'.N y = m6.N y) 2 := by
    refine H.codeK (c := 0) (by simp [RI.ok]) a0 a1 (by simp [cost, RI.cost]) (by decide)
      (fun m' hR hN => ⟨?_, ?_, fun a ha => ?_, hN⟩)
    · have f11 : m6.R 11 = 1 := by rw [low6 11 (by decide), a11]
      rw [hR]
      simp [run_cons, run_nil, RI.sem, Function.update_apply, f11, e13, eta, VecBalPoly.K]
    · rw [hR]; simp [run_cons, run_nil, RI.sem, Function.update_apply]
    · rw [hR]
      refine run_frame _ _ _ _ (fun x hx => ?_)
      simp at hx
      rcases hx with rfl | rfl | rfl | rfl <;> simp only [RI.dst] <;> omega
  unfold constsC
  refine (H.seq (r2 := 0) SC1 (fun m7 h7 => ?_)).mono (fun _ h => h) (by decide)
  obtain ⟨g16, g17, fr7, N7⟩ := h7
  have S33 : H (RAM.block [.nconst 33 128]) m7 (fun m' => m' = m7.setN 33 128) 0 := by
    refine H.block (l := [.nconst 33 128]) ?_
    rfl
  refine (H.seq (r2 := 0) S33 (fun m8 h8 => ?_)).mono (fun _ h => h) (by decide)
  have N8 : ∀ x, x ≠ 33 → m8.N x = m7.N x := fun x hx => by
    rw [h8]; simp [Mem.setN, Function.update_of_ne hx]
  have e833 : m8.N 33 = 128 := by rw [h8]; simp [Mem.setN]
  have M1 := H_mulN 34 33 3 46 m8 (by rw [N8 0 (by decide), N7 0 (by decide), a0])
    (by rw [N8 1 (by decide), N7 1 (by decide), a1]) (by decide) (by decide)
  refine (H.seq (r2 := 0) M1 (fun m9 h9 => ?_)).mono (fun _ h => h) (by decide)
  obtain ⟨R9, e934, N9⟩ := h9
  have e83 : m8.N 3 = n := by
    rw [N8 3 (by decide), N7 3 (by decide), N6 3 (by decide) (by decide), hP4.i3]
  rw [e833, e83] at e934
  have M2 := H_mulN 10 34 4 46 m9
    (by rw [N9 0 (by decide) (by decide), N8 0 (by decide), N7 0 (by decide), a0])
    (by rw [N9 1 (by decide) (by decide), N8 1 (by decide), N7 1 (by decide), a1]) (by decide)
    (by decide)
  refine M2.mono (fun m10 h10 => ?_) le_rfl
  obtain ⟨R10, e1010, N10⟩ := h10
  have e94 : m9.N 4 = kk := by
    rw [N9 4 (by decide) (by decide), N8 4 (by decide), N7 4 (by decide), hk]
  rw [e934, e94] at e1010
  have chain : ∀ x, x ≠ 4 → x ≠ 10 → x < 33 → m10.N x = m4.N x := fun x h4 h10 hx => by
    rw [N10 x h10 (by omega), N9 x (by omega) (by omega), N8 x (by omega), N7 x (by omega),
      N6 x h4 (by omega)]
  refine ⟨hP4.congr (fun x hx h4 h10 => chain x h4 h10 (by omega)), ?_, e1010, ?_⟩
  · rw [N10 4 (by decide) (by decide), e94]
  have RR : m10.R = m7.R := by rw [R10, R9, h8]; rfl
  have hi6 : ∀ a, 20 ≤ a → ¬(a = 40 ∨ a = 41) → m10.R a = m0.R a := fun a ha ha' => by
    rw [RR, fr7 a (by lia), low6 a (by lia), fr1 a (by lia)]
  have keep7 : ∀ a, a < 16 → m10.R a = m6.R a := fun a ha => by
    rw [RR, fr7 a (by omega)]
  refine ⟨?_, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · obtain ⟨ha, hx, hV, hT, hc, hr⟩ := hI
    have hh : ∀ a, vA m n ≤ a → m10.R a = m0.R a := fun a ha => by
      unfold vA at ha
      exact hi6 a (by omega) (by omega)
    exact ⟨fun i j => by rw [hh _ (by omega), ha],
      fun j => by rw [hh _ (by unfold vx; omega), hx],
      fun j => by rw [hh _ (by unfold vV vx; omega), hV],
      fun i j => by rw [hh _ (by unfold vT vV vx; omega), hT],
      fun i => by rw [hh _ (by unfold vc vT vV vx; omega), hc],
      fun i => by rw [hh _ (by unfold vr vc vT vV vx; omega), hr]⟩
  · rw [keep7 10 (by decide), low6 10 (by decide), a10]
  · rw [keep7 11 (by decide), low6 11 (by decide), a11]
  · rw [keep7 15 (by decide), h15]
  · rw [RR, g16]
  · rw [RR, g17]

/-! ### First pass: accumulate the matrix -/

def zeroM : Stmt := forN 50 3 (forN 52 3 (code [.store ⟨21, 50, 3, 52⟩ 10]))

def accBody : List RI :=
  [.load 40 ⟨18, 0, 0, 52⟩, .load 41 ⟨18, 0, 0, 54⟩, .mul 42 40 41, .mul 43 36 42,
    .load 44 ⟨21, 52, 3, 54⟩, .add 45 44 43, .store ⟨21, 52, 3, 54⟩ 45]

def diagBody : List RI :=
  [.load 40 ⟨18, 0, 0, 52⟩, .div 41 40 46, .load 44 ⟨21, 52, 3, 52⟩, .add 45 44 41,
    .store ⟨21, 52, 3, 52⟩ 45]

def diagAdd : Stmt := .seq (code [.const 46 16]) (forN 52 3 (code diagBody))

def pass1Body : Stmt :=
  .seq rowPrep (.seq (code [.add 36 33 34]) (.seq (forN 52 3 (forN 54 3 (code accBody)))
    (.ite (.rlt 17 22) diagAdd .skip)))

def pass1 : Stmt := forN 50 2 pass1Body

noncomputable def wterm (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (k : ℕ) (i : Fin m)
    (a c : Fin n) : ℝ :=
  (aR A st k i true + aR A st k i false) * (p A st i a * p A st i c)
    + (if 256 < q A st i ∧ a = c then p A st i a / 16 else 0)

lemma zeroM_spec (m0 : Mem) (hP : Par m n m0.N) (hk : m0.N 4 = k) (hB : Base A st k m0.R) :
    H zeroM m0 (fun m' => (∀ a c : Fin n, m'.R (vM m n + a * n + c) = 0) ∧ Base A st k m'.R ∧
      ∀ x < 50, m'.N x = m0.N x) 0 := by
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10⟩ := order m n
  have L := H.map2 (ci := 50) (cj := 52) (bi := 3) (bj := 3) (K := n) (L := n) (r := 0)
    (body := code [.store ⟨21, 50, 3, 52⟩ 10]) (fun i j => vM m n + i * n + j) (fun _ _ => 0)
    (fun _ => False) (by decide) (by decide) (by decide) (by decide) m0 hP.i0 hP.i1 hP.i3 hP.i3
    (fun i _ j hj i' _ j' hj' e => cell_inj hj hj' (by lia)) (fun _ _ _ _ h => h)
    (fun i hi j hj m1 h50 h52 hN fr => by
      have e1 : (Ad.val ⟨21, 50, 3, 52⟩ m1.N) = vM m n + i * n + j := by
        simp [Ad.val, hN 21 (by decide), hN 3 (by decide), hP.i21, hP.i3, h50, h52]
      have g10 : m1.R 10 = 0 := by
        rw [fr 10 (fun h => h) (fun i' _ j' _ _ => by lia), hB.glob.zero]
      refine H.codeK (c := 0) (by simp [RI.ok, Ad.ok]) (by rw [hN 0 (by decide), hP.i0])
        (by rw [hN 1 (by decide), hP.i1]) (by simp [cost, RI.cost]) (by decide)
        (fun m2 hR hN2 => ⟨?_, fun a _ ha => ?_, fun x hx => hN2 x (by (clear * - hx; omega))⟩)
      · rw [hR]; simp only [run_cons, run_nil, RI.sem, e1, Function.update_self, g10]
      · rw [hR]; simp only [run_cons, run_nil, RI.sem, e1, Function.update_of_ne ha])
  refine L.mono (fun m' h => ⟨fun a c => h.1 a a.isLt c c.isLt, ?_, h.2.2⟩) (by simp)
  refine hB.keep (fun a ha _ => h.2.1 a (fun h => h) (fun i _ j _ => by lia))

lemma pass1Body_spec (i : Fin m) (m0 : Mem) (hP : Par m n m0.N) (hk : m0.N 4 = k)
    (hB : Base A st k m0.R) (h50 : m0.N 50 = i) (f : Fin n → Fin n → ℝ)
    (hM : ∀ a c : Fin n, m0.R (vM m n + a * n + c) = f a c) :
    H pass1Body m0 (fun m' =>
      (∀ a c : Fin n, m'.R (vM m n + a * n + c) = f a c + wterm A st k i a c) ∧
      Base A st k m'.R ∧ ∀ x ≤ 50, m'.N x = m0.N x) (3 * (n * n) + 25 * n + 2 * k + 70) := by
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10⟩ := order m n
  have S1 := rowPrep_spec i m0 hP hk hB h50
  refine (H.seq (r2 := 3 * (n * n) + 5 * n + 10) S1 (fun m1 h1 => ?_)).mono (fun _ h => h)
    (by lia)
  obtain ⟨row, fr1, N1⟩ := h1
  have hP1 : Par m n m1.N := hP.congr (fun x hx _ _ => N1 x (by (clear * - hx; omega)))
  have hM1 : ∀ a c : Fin n, m1.R (vM m n + a * n + c) = f a c := fun a c => by
    rw [fr1 _ (by unfold rowW; omega), hM]
  have hB1 : Base A st k m1.R := hB.keep (fun a ha h => fr1 a (by unfold rowW; lia))
  set s := aR A st k i true + aR A st k i false with hs
  have S2 : H (code [.add 36 33 34]) m1 (fun m' => m'.R 36 = s ∧
      (∀ a, a ≠ 36 → m'.R a = m1.R a) ∧ ∀ y < 100, m'.N y = m1.N y) 1 := by
    refine H.codeK (c := 0) (by simp [RI.ok]) hP1.i0 hP1.i1 (by simp [cost, RI.cost]) (by decide)
      (fun m' hR hN => ⟨?_, fun a ha => ?_, hN⟩)
    · rw [hR]; simp only [run_cons, run_nil, RI.sem, Function.update_self, row.a1, row.a0, hs]
    · rw [hR]; simp only [run_cons, run_nil, RI.sem, Function.update_of_ne ha]
  refine (H.seq (r2 := 3 * (n * n) + 5 * n + 9) S2 (fun m2 h2 => ?_)).mono (fun _ h => h)
    (by lia)
  obtain ⟨e36, fr2, N2⟩ := h2
  have hP2 : Par m n m2.N := hP1.congr (fun x hx _ _ => N2 x (by (clear * - hx; omega)))
  have P2 : ∀ a : Fin n, m2.R (vP m n + a) = p A st i a := fun a => by
    rw [fr2 _ (by lia), row.P]
  have hM2 : ∀ a c : Fin n, m2.R (vM m n + a * n + c) = f a c := fun a c => by
    rw [fr2 _ (by (clear * - o0 o1 o2 o3 o4 o5 o6 o7 o8 o9 o10; omega)), hM1]
  set val : ℕ → ℕ → ℝ := fun a c => m2.R (vM m n + a * n + c)
    + s * (m2.R (vP m n + a) * m2.R (vP m n + c)) with hval
  have L := H.map2 (ci := 52) (cj := 54) (bi := 3) (bj := 3) (K := n) (L := n) (r := 3)
    (body := code accBody) (fun a c => vM m n + a * n + c) val (fun x => 40 ≤ x ∧ x < 46)
    (by decide) (by decide) (by decide) (by decide) m2 hP2.i0 hP2.i1 hP2.i3 hP2.i3
    (fun a _ c hc a' _ c' hc' e => cell_inj hc hc' (by (clear * - e; omega))) (fun _ _ _ _ => by lia)
    (fun a ha c hc m3 h52 h54 hN fr => by
      have hac := cell_lt ha hc
      have e1 : (Ad.val ⟨18, 0, 0, 52⟩ m3.N) = vP m n + a := by
        simp [Ad.val, hN 0 (by decide), hN 18 (by decide), hP2.i0, hP2.i18, h52]
      have e2 : (Ad.val ⟨18, 0, 0, 54⟩ m3.N) = vP m n + c := by
        simp [Ad.val, hN 0 (by decide), hN 18 (by decide), hP2.i0, hP2.i18, h54]
      have e3 : (Ad.val ⟨21, 52, 3, 54⟩ m3.N) = vM m n + a * n + c := by
        simp [Ad.val, hN 21 (by decide), hN 3 (by decide), hP2.i21, hP2.i3, h52, h54]
      have va : m3.R (vP m n + a) = m2.R (vP m n + a) :=
        fr _ (by lia) (fun a' _ c' _ _ => by lia)
      have vc' : m3.R (vP m n + c) = m2.R (vP m n + c) :=
        fr _ (by lia) (fun a' _ c' _ _ => by lia)
      have v36 : m3.R 36 = s := by
        rw [fr 36 (by decide) (fun a' _ c' _ _ => by lia), e36]
      have vm : m3.R (vM m n + a * n + c) = m2.R (vM m n + a * n + c) :=
        fr _ (by lia) (fun a' _ c' hc' h e => by
          obtain ⟨x, y⟩ := cell_inj (i := a) (i' := a') hc hc' (by lia)
          lia)
      refine H.codeK (c := 0) (by simp [accBody, RI.ok, Ad.ok]) (by rw [hN 0 (by decide), hP2.i0])
        (by rw [hN 1 (by decide), hP2.i1]) (by simp [accBody, cost, RI.cost]) (by decide)
        (fun m4 hR hN4 => ⟨?_, fun x hx hne => ?_, fun x hx => hN4 x (by omega)⟩)
      · obtain ⟨aP, haP⟩ : ∃ x, x = vP m n + a := ⟨_, rfl⟩
        obtain ⟨aQ, haQ⟩ : ∃ x, x = vP m n + c := ⟨_, rfl⟩
        obtain ⟨aM, haM⟩ : ∃ x, x = vM m n + a * n + c := ⟨_, rfl⟩
        have q1 : 100 ≤ aP := by lia
        have q2 : 100 ≤ aQ := by lia
        have q3 : 100 ≤ aM := by lia
        rw [← haP] at e1 va
        rw [← haQ] at e2 vc'
        rw [← haM] at e3 vm
        rw [hR]
        simp only [hval]
        rw [← haM, ← haP, ← haQ]
        unfold accBody
        repeat
          rw [run_cons]
          try simp (disch := omega) only [RI.sem, e1, e2, e3, Function.update_self,
            Function.update_of_ne, va, vc', vm, v36]
        rw [run_nil]
        try simp (disch := omega) only [Function.update_self, Function.update_of_ne]
      · rw [hR]
        refine run_frame _ _ _ _ (fun y hy => ?_)
        simp [accBody] at hy
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [RI.dst, e3] <;>
          lia)
  refine (H.seq (r2 := 5 * n + 9) L (fun m3 h3 => ?_)).mono (fun _ h => h) (by
    have : n * (n * 3) = 3 * (n * n) := by ring
    (clear * - o9 o10 this; omega))
  obtain ⟨v3, fr3, N3⟩ := h3
  have hP3 : Par m n m3.N := hP2.congr (fun x hx _ _ => N3 x (by omega))
  have hM3 : ∀ a c : Fin n, m3.R (vM m n + a * n + c)
      = f a c + s * (p A st i a * p A st i c) := fun a c => by
    rw [v3 a a.isLt c c.isLt]
    simp only [hval, hM2, P2]
  have low3 : ∀ x, x < vM m n → ¬(40 ≤ x ∧ x < 46) → m3.R x = m2.R x := fun x hx h =>
    fr3 x h (fun a _ c _ => by lia)
  have hB3 : Base A st k m3.R := by
    refine hB1.keep (fun a ha h => ?_)
    rw [low3 a (by lia) (by (clear * - h; omega)), fr2 a (by (clear * - h; omega))]
  have e17 : m3.R 17 = 256 := hB3.glob.c256
  have e22 : m3.R 22 = q A st i := by
    rw [low3 22 (by lia) (by decide), fr2 22 (by decide), row.qr]
  have P3 : ∀ a : Fin n, m3.R (vP m n + a) = p A st i a := fun a => by
    rw [low3 _ (by lia) (by lia), P2]
  have NN : ∀ x ≤ 50, m3.N x = m0.N x := fun x hx => by
    rw [N3 x (by omega), N2 x (by omega), N1 x hx]
  refine (H.ite (r := 5 * n + 8) ?_ ?_).mono (fun _ h => h) (by simp [Cond.cost])
  · intro hlarge
    simp only [Cond.holds, e17, e22] at hlarge
    have S4 : H (code [.const 46 16]) m3 (fun m' => m'.R 46 = 16 ∧
        (∀ a, a ≠ 46 → m'.R a = m3.R a) ∧ ∀ y < 100, m'.N y = m3.N y) 0 := by
      refine H.codeK (c := 0) (by simp [RI.ok]) hP3.i0 hP3.i1 (by simp [cost, RI.cost]) (by decide)
        (fun m' hR hN => ⟨?_, fun a ha => ?_, hN⟩)
      · rw [hR]; simp [run_cons, run_nil, RI.sem]
      · rw [hR]; simp only [run_cons, run_nil, RI.sem, Function.update_of_ne ha]
    unfold diagAdd
    refine (H.seq (r2 := 2 * n) S4 (fun m4 h4 => ?_)).mono (fun _ h => h) (by lia)
    obtain ⟨e46, fr4, N4⟩ := h4
    have hP4 : Par m n m4.N := hP3.congr (fun x hx _ _ => N4 x (by omega))
    set dval : ℕ → ℝ := fun a => m4.R (vM m n + a * n + a) + m4.R (vP m n + a) / 16 with hdval
    have D := H.map1 (c := 52) (bnd := 3) (K := n) (r := 2) (body := code diagBody)
      (fun a => vM m n + a * n + a) dval (fun x => 40 ≤ x ∧ x < 46) (by decide) (by decide) m4
      hP4.i0 hP4.i1 hP4.i3 (fun a ha c hc e => (cell_inj ha hc (by (clear * - e; omega))).1)
      (fun _ _ => by lia)
      (fun a ha m5 h52 hN fr => by
        have haa := cell_lt ha ha
        have e1 : (Ad.val ⟨18, 0, 0, 52⟩ m5.N) = vP m n + a := by
          simp [Ad.val, hN 0 (by decide), hN 18 (by decide), hP4.i0, hP4.i18, h52]
        have e3 : (Ad.val ⟨21, 52, 3, 52⟩ m5.N) = vM m n + a * n + a := by
          simp [Ad.val, hN 21 (by decide), hN 3 (by decide), hP4.i21, hP4.i3, h52]
        have va : m5.R (vP m n + a) = m4.R (vP m n + a) :=
          fr _ (by lia) (fun a' _ => by lia)
        have v46 : m5.R 46 = 16 := by
          rw [fr 46 (by decide) (fun a' _ => by lia), e46]
        have vm : m5.R (vM m n + a * n + a) = m4.R (vM m n + a * n + a) :=
          fr _ (by lia) (fun a' h e => by
            have := (cell_inj (i := a) (i' := a') ha (h.trans ha) (by lia)).1
            lia)
        refine H.codeK (c := 0) (by simp [diagBody, RI.ok, Ad.ok])
          (by rw [hN 0 (by decide), hP4.i0]) (by rw [hN 1 (by decide), hP4.i1])
          (by simp [diagBody, cost, RI.cost]) (by decide)
          (fun m6 hR hN6 => ⟨?_, fun x hx hne => ?_, fun x hx => hN6 x (by omega)⟩)
        · obtain ⟨aP, haP⟩ : ∃ x, x = vP m n + a := ⟨_, rfl⟩
          obtain ⟨aM, haM⟩ : ∃ x, x = vM m n + a * n + a := ⟨_, rfl⟩
          have q1 : 100 ≤ aP := by lia
          have q3 : 100 ≤ aM := by lia
          rw [← haP] at e1 va
          rw [← haM] at e3 vm
          rw [hR]
          simp only [hdval]
          rw [← haM, ← haP]
          unfold diagBody
          repeat
            rw [run_cons]
            try simp (disch := omega) only [RI.sem, e1, e3, Function.update_self,
              Function.update_of_ne, va, vm, v46]
          rw [run_nil]
          try simp (disch := omega) only [Function.update_self, Function.update_of_ne]
        · rw [hR]
          refine run_frame _ _ _ _ (fun y hy => ?_)
          simp [diagBody] at hy
          rcases hy with rfl | rfl | rfl | rfl | rfl <;> simp only [RI.dst, e3] <;> lia)
    refine D.mono (fun m5 h5 => ?_) (by omega)
    obtain ⟨v5, fr5, N5⟩ := h5
    refine ⟨fun a c => ?_, ?_, fun x hx => by rw [N5 x (by omega), N4 x (by omega), NN x hx]⟩
    · have hac := cell_lt a.isLt c.isLt
      unfold wterm
      rw [← add_assoc]
      by_cases h : a = c
      · subst h
        rw [v5 a a.isLt, if_pos ⟨hlarge, rfl⟩]
        simp only [hdval]
        rw [fr4 _ (by (clear * - o0 o1 o2 o3 o4 o5 o6 o7 o8 o9 o10; omega)), fr4 _ (by (clear * - o0 o2 o3 o4 o5 o6 o7 o8 o9 o10; omega)), hM3, P3]
      · rw [if_neg (fun hh => h hh.2), add_zero, fr5 _ (by omega) (fun a' ha' e => ?_),
          fr4 _ (by (clear * - o0 o1 o2 o3 o4 o5 o6 o7 o8 o9 o10; omega)), hM3]
        obtain ⟨x, y⟩ := cell_inj (i := a) (i' := a') c.isLt ha' (by lia)
        exact h (Fin.ext (by lia))
    · refine hB3.keep (fun a ha h => ?_)
      rw [fr5 a (by omega) (fun a' _ => by lia), fr4 a (by omega)]
  · intro hsmall
    simp only [Cond.holds, e17, e22] at hsmall
    apply H.skip
    refine ⟨⟨fun a c => ?_, hB3, NN⟩, ?_⟩
    · unfold wterm
      rw [if_neg (fun hh => hsmall hh.1), add_zero, hM3]
    · rw [NN 0 (by decide), NN 1 (by decide), hP.i0, hP.i1]; exact Nat.one_pos

lemma pass1_spec (m0 : Mem) (hP : Par m n m0.N) (hk : m0.N 4 = k) (hB : Base A st k m0.R)
    (hM : ∀ a c : Fin n, m0.R (vM m n + a * n + c) = 0) :
    H pass1 m0 (fun m' => (∀ a c : Fin n, m'.R (vM m n + a * n + c)
        = ∑ i, wterm A st k i a c) ∧ Base A st k m'.R ∧ ∀ x < 50, m'.N x = m0.N x)
      (m * (3 * (n * n) + 25 * n + 2 * k + 70)) := by
  have L := H.forR (c := 50) (bnd := 2) (K := m) (r := 3 * (n * n) + 25 * n + 2 * k + 70)
    (body := pass1Body)
    (fun K R => (∀ a c : Fin n, R (vM m n + a * n + c) = psum (fun i => wterm A st k i a c) K) ∧
      Base A st k R) (by decide) (by decide) m0 hP.i0 hP.i1 hP.i2
    ⟨fun a c => by rw [hM, psum_zero], hB⟩
    (fun i hi m1 hJ h50 hN => by
      have hP1 : Par m n m1.N := hP.congr (fun x hx _ _ => hN x (by (clear * - hx; omega)))
      refine (pass1Body_spec ⟨i, hi⟩ m1 hP1 (by rw [hN 4 (by decide), hk]) hJ.2 h50 _ hJ.1).mono
        (fun m2 h => ⟨⟨fun a c => ?_, h.2.1⟩, h.2.2⟩) le_rfl
      rw [h.1, psum_succ _ i hi])
  refine L.mono (fun m' h => ⟨fun a c => ?_, h.1.2, h.2⟩) le_rfl
  rw [h.1.1, psum_all]

/-! ### Adding the rank-one term -/

def addVBody : List RI :=
  [.load 40 ⟨13, 0, 0, 50⟩, .load 41 ⟨13, 0, 0, 52⟩, .mul 42 40 41, .mul 43 16 42,
    .load 44 ⟨21, 50, 3, 52⟩, .add 45 44 43, .store ⟨21, 50, 3, 52⟩ 45]

def addV : Stmt := forN 50 3 (forN 52 3 (code addVBody))

lemma sum_wterm (a c : Fin n) :
    (∑ i, wterm A st k i a c) + eta n * (oneV st a * oneV st c) = Mn A st k a c := by
  unfold Mn base
  rw [← add_assoc]
  congr 1
  unfold wterm
  rw [sum_add_distrib]
  congr 1
  · unfold Wf med
    rw [sum_filter]
    refine sum_congr rfl (fun i _ => ?_)
    unfold aR
    split_ifs with h
    · rw [Fintype.sum_bool]; ring
    · ring
  · unfold VecBalPoly.B
    have e : ∀ i : Fin m, IsLarge A st i ↔ 256 < q A st i := fun i => by
      unfold IsLarge
      rw [show (VecBalPoly.K : ℝ) ^ 2 = 256 by unfold VecBalPoly.K; norm_num]
    rw [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, mul_sum, sum_filter]
    refine sum_congr rfl (fun i _ => ?_)
    simp only [e, Matrix.diagonal_apply]
    by_cases h1 : 256 < q A st i
    · by_cases h2 : a = c
      · rw [if_pos ⟨h1, h2⟩, if_pos h1, if_pos h2]
        unfold VecBalPoly.K; ring
      · rw [if_neg (fun h => h2 h.2), if_pos h1, if_neg h2, mul_zero]
    · rw [if_neg (fun h => h1 h.1), if_neg h1]

lemma addV_spec (m0 : Mem) (hP : Par m n m0.N) (hk : m0.N 4 = k) (hB : Base A st k m0.R)
    (hM : ∀ a c : Fin n, m0.R (vM m n + a * n + c) = ∑ i, wterm A st k i a c) :
    H addV m0 (fun m' => (∀ a c : Fin n, m'.R (vM m n + a * n + c) = Mn A st k a c) ∧
      Base A st k m'.R ∧ ∀ x < 50, m'.N x = m0.N x) (3 * (n * n)) := by
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10⟩ := order m n
  set val : ℕ → ℕ → ℝ := fun a c => m0.R (vM m n + a * n + c)
    + eta n * (m0.R (vV m n + a) * m0.R (vV m n + c)) with hval
  have hV : vV m n + n ≤ vP m n := by unfold vP vV vx vA vL; lia
  have hV0 : 100 ≤ vV m n := by have := vB_ge m n; unfold vV vx vA; lia
  have L := H.map2 (ci := 50) (cj := 52) (bi := 3) (bj := 3) (K := n) (L := n) (r := 3)
    (body := code addVBody) (fun a c => vM m n + a * n + c) val (fun x => 40 ≤ x ∧ x < 46)
    (by decide) (by decide) (by decide) (by decide) m0 hP.i0 hP.i1 hP.i3 hP.i3
    (fun a _ c hc a' _ c' hc' e => cell_inj hc hc' (by omega)) (fun _ _ _ _ => by lia)
    (fun a ha c hc m3 h50 h52 hN fr => by
      have e1 : (Ad.val ⟨13, 0, 0, 50⟩ m3.N) = vV m n + a := by
        simp [Ad.val, hN 0 (by decide), hN 13 (by decide), hP.i0, hP.i13, h50]
      have e2 : (Ad.val ⟨13, 0, 0, 52⟩ m3.N) = vV m n + c := by
        simp [Ad.val, hN 0 (by decide), hN 13 (by decide), hP.i0, hP.i13, h52]
      have e3 : (Ad.val ⟨21, 50, 3, 52⟩ m3.N) = vM m n + a * n + c := by
        simp [Ad.val, hN 21 (by decide), hN 3 (by decide), hP.i21, hP.i3, h50, h52]
      have va : m3.R (vV m n + a) = m0.R (vV m n + a) :=
        fr _ (by (clear * - hV0 h50 h52 e1 e2; omega)) (fun a' _ c' _ _ => by lia)
      have vc' : m3.R (vV m n + c) = m0.R (vV m n + c) :=
        fr _ (by (clear * - hV0 h50 h52 e1 e2; omega)) (fun a' _ c' _ _ => by lia)
      have v16 : m3.R 16 = eta n := by
        rw [fr 16 (by decide) (fun a' _ c' _ _ => by lia), hB.glob.eta]
      have vm : m3.R (vM m n + a * n + c) = m0.R (vM m n + a * n + c) :=
        fr _ (by lia) (fun a' _ c' hc' h e => by
          obtain ⟨x, y⟩ := cell_inj (i := a) (i' := a') hc hc' (by (clear * - h52 e; omega))
          lia)
      refine H.codeK (c := 0) (by simp [addVBody, RI.ok, Ad.ok]) (by rw [hN 0 (by decide), hP.i0])
        (by rw [hN 1 (by decide), hP.i1]) (by simp [addVBody, cost, RI.cost]) (by decide)
        (fun m4 hR hN4 => ⟨?_, fun x hx hne => ?_, fun x hx => hN4 x (by omega)⟩)
      · obtain ⟨aP, haP⟩ : ∃ x, x = vV m n + a := ⟨_, rfl⟩
        obtain ⟨aQ, haQ⟩ : ∃ x, x = vV m n + c := ⟨_, rfl⟩
        obtain ⟨aM, haM⟩ : ∃ x, x = vM m n + a * n + c := ⟨_, rfl⟩
        have q1 : 100 ≤ aP := by (clear * - hV0 h50 h52 e1 e2 haP haQ; omega)
        have q2 : 100 ≤ aQ := by (clear * - hV0 h50 h52 e1 e2 haQ; omega)
        have q3 : 100 ≤ aM := by lia
        rw [← haP] at e1 va
        rw [← haQ] at e2 vc'
        rw [← haM] at e3 vm
        rw [hR]
        simp only [hval]
        rw [← haM, ← haP, ← haQ]
        unfold addVBody
        repeat
          rw [run_cons]
          try simp (disch := omega) only [RI.sem, e1, e2, e3, Function.update_self,
            Function.update_of_ne, va, vc', vm, v16]
        rw [run_nil]
        try simp (disch := omega) only [Function.update_self, Function.update_of_ne]
      · rw [hR]
        refine run_frame _ _ _ _ (fun y hy => ?_)
        simp [addVBody] at hy
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [RI.dst, e3] <;>
          lia)
  refine L.mono (fun m' h => ⟨fun a c => ?_, ?_, h.2.2⟩) (le_of_eq (by ring))
  · rw [h.1 a a.isLt c c.isLt]
    simp only [hval]
    rw [hM, hB.inp.V, hB.inp.V, ← sum_wterm]
    rfl
  · exact hB.keep (fun a ha hh => h.2.1 a (by (clear * - hh; omega)) (fun i _ j _ => by lia))

end VecBalPoly.Dev.D1P
end

section
set_option autoImplicit false
set_option linter.all false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace VecBalPoly.Dev.D1P

open VecBalPoly.Dev.RAM VecBalPoly.Dev.D1 VecBalPoly.Dev.Static VecBalPoly.Dev.C1 MatMulTimeLP Finset Matrix
open Classical

variable {m n : ℕ}

attribute [local irreducible] Ad.val

variable {A : Matrix (Fin m) (Fin n) ℝ} {st : St m n} {k : ℕ}

/-! ### Power iteration -/

def mvInner : List RI :=
  [.load 41 ⟨21, 52, 3, 54⟩, .load 42 ⟨22, 0, 0, 54⟩, .mul 43 41 42, .add 40 40 43]

def mvRow : Stmt :=
  .seq (code [.const 40 0]) (.seq (forN 54 3 (code mvInner)) (code [.store ⟨23, 0, 0, 52⟩ 40]))

def matvec : Stmt := forN 52 3 mvRow

lemma matvec_spec (m0 : Mem) (hP : Par m n m0.N) (X : Fin n → Fin n → ℝ) (y : Fin n → ℝ)
    (hX : ∀ a c : Fin n, m0.R (vM m n + a * n + c) = X a c)
    (hy : ∀ a : Fin n, m0.R (vY m n + a) = y a) :
    H matvec m0 (fun m' => (∀ a : Fin n, m'.R (vW m n + a) = app X y a) ∧
      (∀ x, ¬(40 ≤ x ∧ x < 44) → ¬(vW m n ≤ x ∧ x < vW m n + n) → m'.R x = m0.R x) ∧
      ∀ x < 52, m'.N x = m0.N x) (n * (2 * n)) := by
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10⟩ := order m n
  set val : ℕ → ℝ := fun a => if h : a < n then app X y ⟨a, h⟩ else 0 with hval
  have L := H.map1 (c := 52) (bnd := 3) (K := n) (r := 2 * n) (body := mvRow)
    (fun a => vW m n + a) val (fun x => 40 ≤ x ∧ x < 44) (by decide) (by decide) m0
    hP.i0 hP.i1 hP.i3 (fun a _ c _ e => by (clear * - e; omega)) (fun _ _ => by lia)
    (fun a ha m1 h52 hN fr => by
      have hP1 : Par m n m1.N := hP.congr (fun x hx _ _ => hN x (by (clear * - hx; omega)))
      have low : ∀ x, 100 ≤ x → x < vW m n → m1.R x = m0.R x := fun x h1 h2 =>
        fr x (by (clear * - h1; omega)) (fun a' _ => by (clear * - o4 o5 o6 o7 o8 o9 o10 h2; omega))
      have S0 : H (code [.const 40 0]) m1 (fun m2 => m2.R 40 = 0 ∧
          (∀ x, x ≠ 40 → m2.R x = m1.R x) ∧ ∀ y < 100, m2.N y = m1.N y) 0 := by
        refine H.codeK (c := 0) (by simp [RI.ok]) hP1.i0 hP1.i1 (by simp [cost, RI.cost])
          (by decide) (fun m' hR hN' => ⟨?_, fun x hx => ?_, hN'⟩)
        · rw [hR]; simp [run_cons, run_nil, RI.sem]
        · rw [hR]; simp only [run_cons, run_nil, RI.sem, Function.update_of_ne hx]
      unfold mvRow
      refine (H.seq (r2 := 2 * n) S0 (fun m2 h2 => ?_)).mono (fun _ h => h) (by omega)
      obtain ⟨z, fr2, N2⟩ := h2
      have hP2 : Par m n m2.N := hP1.congr (fun x hx _ _ => N2 x (by (clear * - hx; omega)))
      set f : Fin n → ℝ := fun c => X ⟨a, ha⟩ c * y c with hf
      have I := H.forR (c := 54) (bnd := 3) (K := n) (r := 2) (body := code mvInner)
        (fun K R => R 40 = psum f K ∧ ∀ x, ¬(40 ≤ x ∧ x < 44) → R x = m2.R x)
        (by decide) (by decide) m2 hP2.i0 hP2.i1 hP2.i3
        ⟨by rw [psum_zero, z], fun _ _ => rfl⟩
        (fun c hc m3 hJ h54 hN3 => by
          obtain ⟨J1, J2⟩ := hJ
          have hac := cell_lt ha hc
          have e1 : (Ad.val ⟨21, 52, 3, 54⟩ m3.N) = vM m n + a * n + c := by
            simp [Ad.val, hN3 21 (by decide), hN3 3 (by decide), hN3 52 (by decide),
              N2 52 (by decide), hP2.i21, hP2.i3, h52, h54]
          have e2 : (Ad.val ⟨22, 0, 0, 54⟩ m3.N) = vY m n + c := by
            simp [Ad.val, hN3 0 (by decide), hN3 22 (by decide), hP2.i0, hP2.i22, h54]
          have va : m3.R (vM m n + a * n + c) = X ⟨a, ha⟩ ⟨c, hc⟩ := by
            rw [J2 _ (by lia), fr2 _ (by lia), low _ (by lia) (by lia),
              hX ⟨a, ha⟩ ⟨c, hc⟩]
          have vy : m3.R (vY m n + c) = y ⟨c, hc⟩ := by
            rw [J2 _ (by lia), fr2 _ (by lia), low _ (by lia) (by lia), hy ⟨c, hc⟩]
          refine H.codeK (c := 0) (by simp [mvInner, RI.ok, Ad.ok])
            (by rw [hN3 0 (by decide), hP2.i0]) (by rw [hN3 1 (by decide), hP2.i1])
            (by simp [mvInner, cost, RI.cost]) (by decide)
            (fun m4 hR hN4 => ⟨⟨?_, fun x hx => ?_⟩, fun x hx => hN4 x (by (clear * - hx; omega))⟩)
          · obtain ⟨aM, haM⟩ : ∃ x, x = vM m n + a * n + c := ⟨_, rfl⟩
            obtain ⟨aY, haY⟩ : ∃ x, x = vY m n + c := ⟨_, rfl⟩
            have q1 : 100 ≤ aM := by lia
            have q2 : 100 ≤ aY := by lia
            rw [← haM] at e1 va
            rw [← haY] at e2 vy
            rw [hR, psum_succ _ c hc, ← J1]
            unfold mvInner
            repeat
              rw [run_cons]
              try simp (disch := omega) only [RI.sem, e1, e2, Function.update_self,
                Function.update_of_ne, va, vy]
            rw [run_nil]
            try simp (disch := omega) only [Function.update_self, Function.update_of_ne]
            try rfl
          · rw [hR, run_frame _ _ _ _ (fun y hy => ?_), J2 x hx]
            simp [mvInner] at hy
            rcases hy with rfl | rfl | rfl | rfl <;> simp only [RI.dst] <;> (clear * - hx; omega))
      refine (H.seq (r2 := 0) I (fun m3 h3 => ?_)).mono (fun _ h => h) (by omega)
      obtain ⟨⟨e40, fr3⟩, N3⟩ := h3
      have e1 : (Ad.val ⟨23, 0, 0, 52⟩ m3.N) = vW m n + a := by
        simp [Ad.val, N3 0 (by decide), N3 23 (by decide), N3 52 (by decide), N2 52 (by decide),
          hP2.i0, hP2.i23, h52]
      refine H.codeK (c := 0) (by simp [RI.ok, Ad.ok]) (by rw [N3 0 (by decide), hP2.i0])
        (by rw [N3 1 (by decide), hP2.i1]) (by simp [cost, RI.cost]) (by decide)
        (fun m4 hR hN4 => ⟨?_, fun x hx hne => ?_, fun x hx => ?_⟩)
      · rw [hR]
        simp only [run_cons, run_nil, RI.sem, e1, Function.update_self, e40, psum_all, hval,
          dif_pos ha]
        rfl
      · rw [hR]
        simp only [run_cons, run_nil, RI.sem, e1, Function.update_of_ne hne]
        rw [fr3 x hx, fr2 x (by lia)]
      · rw [hN4 x (by (clear * - hx; omega)), N3 x (by (clear * - hx; omega)), N2 x (by omega)])
  refine L.mono (fun m' h => ⟨fun a => ?_, fun x h1 h2 => h.2.1 x h1 (fun i hi => by lia),
    h.2.2⟩) le_rfl
  rw [h.1 a a.isLt]
  simp only [hval, dif_pos a.isLt, Fin.eta]

def initBody : List RI := [.load 40 ⟨13, 0, 0, 50⟩, .store ⟨22, 0, 0, 50⟩ 40]
def copyBody : List RI := [.load 40 ⟨23, 0, 0, 52⟩, .store ⟨22, 0, 0, 52⟩ 40]
def rqBody : List RI :=
  [.load 42 ⟨22, 0, 0, 50⟩, .load 43 ⟨23, 0, 0, 50⟩, .mul 44 42 42, .add 25 25 44,
    .mul 45 42 43, .add 41 41 45]

def power : Stmt :=
  .seq (forN 50 3 (code initBody))
    (.seq (forN 50 10 (.seq matvec (forN 52 3 (code copyBody))))
      (.seq matvec (.seq (code [.const 25 0, .const 41 0])
        (.seq (forN 50 3 (code rqBody)) (code [.div 26 41 25])))))

/-- The data left by the power iteration. -/
structure Pow (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (k : ℕ) (R : ℕ → ℝ) : Prop where
  M : ∀ a c : Fin n, R (vM m n + a * n + c) = Mn A st k a c
  y : ∀ a : Fin n, R (vY m n + a) = yn A st k a
  N : R 25 = Nn A st k
  l : R 26 = ln A st k

set_option maxHeartbeats 1000000 in
lemma power_spec (m0 : Mem) (hP : Par m n m0.N) (hk : m0.N 4 = k) (hT : m0.N 10 = 128 * n * k)
    (hB : Base A st k m0.R) (hM : ∀ a c : Fin n, m0.R (vM m n + a * n + c) = Mn A st k a c) :
    H power m0 (fun m' => Pow A st k m'.R ∧ Base A st k m'.R ∧ ∀ x < 50, m'.N x = m0.N x)
      ((128 * n * k) * (n * (2 * n)) + n * (2 * n) + 4 * n + 1) := by
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10⟩ := order m n
  have hV : vV m n + n ≤ vP m n := by unfold vP vV vx vA vL; lia
  have hV0 : 100 ≤ vV m n := by have := vB_ge m n; unfold vV vx vA; lia
  -- initial vector
  have I := H.map1 (c := 50) (bnd := 3) (K := n) (r := 0) (body := code initBody)
    (fun a => vY m n + a) (fun a => m0.R (vV m n + a)) (fun x => 40 ≤ x ∧ x < 41)
    (by decide) (by decide) m0 hP.i0 hP.i1 hP.i3 (fun a _ c _ e => by (clear * - e; omega))
    (fun _ _ => by lia)
    (fun a ha m1 h50 hN fr => by
      have e1 : (Ad.val ⟨13, 0, 0, 50⟩ m1.N) = vV m n + a := by
        simp [Ad.val, hN 0 (by decide), hN 13 (by decide), hP.i0, hP.i13, h50]
      have e2 : (Ad.val ⟨22, 0, 0, 50⟩ m1.N) = vY m n + a := by
        simp [Ad.val, hN 0 (by decide), hN 22 (by decide), hP.i0, hP.i22, h50]
      have va : m1.R (vV m n + a) = m0.R (vV m n + a) :=
        fr _ (by lia) (fun a' _ => by lia)
      refine H.codeK (c := 0) (by simp [initBody, RI.ok, Ad.ok]) (by rw [hN 0 (by decide), hP.i0])
        (by rw [hN 1 (by decide), hP.i1]) (by simp [initBody, cost, RI.cost]) (by decide)
        (fun m2 hR hN2 => ⟨?_, fun x hx hne => ?_, fun x hx => hN2 x (by (clear * - hx; omega))⟩)
      · obtain ⟨aV, haV⟩ : ∃ x, x = vV m n + a := ⟨_, rfl⟩
        obtain ⟨aY, haY⟩ : ∃ x, x = vY m n + a := ⟨_, rfl⟩
        have q1 : 100 ≤ aV := by lia
        have q2 : 100 ≤ aY := by lia
        rw [← haV] at e1 va
        rw [← haY] at e2
        rw [hR]
        simp only [← haV, ← haY]
        unfold initBody
        simp (disch := omega) only [run_cons, run_nil, RI.sem, e1, e2, Function.update_self,
          Function.update_of_ne, va]
      · rw [hR]
        refine run_frame _ _ _ _ (fun y hy => ?_)
        simp [initBody] at hy
        rcases hy with rfl | rfl <;> simp only [RI.dst, e2] <;> lia)
  unfold power
  refine (H.seq (r2 := (128 * n * k) * (n * (2 * n)) + n * (2 * n) + 4 * n + 1) I
    (fun m1 h1 => ?_)).mono (fun _ h => h) (by simp)
  obtain ⟨v1, fr1, N1⟩ := h1
  have hP1 : Par m n m1.N := hP.congr (fun x hx _ _ => N1 x (by (clear * - hx; omega)))
  have keep1 : ∀ x, x < vY m n → ¬(40 ≤ x ∧ x < 41) → m1.R x = m0.R x := fun x h1 h2 =>
    fr1 x h2 (fun i _ => by (clear * - o4 o5 o6 o7 o8 o9 o10 h1; omega))
  have y1 : ∀ a : Fin n, m1.R (vY m n + a) = oneV st a := fun a => by
    rw [v1 a a.isLt, hB.inp.V]; rfl
  have M1 : ∀ a c : Fin n, m1.R (vM m n + a * n + c) = Mn A st k a c := fun a c => by
    have := cell_lt a.isLt c.isLt
    rw [keep1 _ (by (clear * - o5 o9 o10 this; omega)) (by (clear * - o2 o3 o4 o5 o6 o7 o8 o9 o10 hV hV0; omega)), hM]
  -- the iteration
  have L := H.forR (c := 50) (bnd := 10) (K := 128 * n * k) (r := n * (2 * n))
    (body := .seq matvec (forN 52 3 (code copyBody)))
    (fun t R => (∀ a : Fin n, R (vY m n + a) = (app (Mn A st k))^[t] (oneV st) a) ∧
      (∀ x, ¬(40 ≤ x ∧ x < 44) → x < vY m n → R x = m1.R x))
    (by decide) (by decide) m1 hP1.i0 hP1.i1 (by rw [N1 10 (by decide), hT])
    ⟨y1, fun _ _ _ => rfl⟩
    (fun t ht m2 hJ h50 hN => by
      obtain ⟨J1, J2⟩ := hJ
      have hP2 : Par m n m2.N := hP1.congr (fun x hx _ _ => hN x (by (clear * - hx; omega)))
      have V := matvec_spec m2 hP2 (Mn A st k) ((app (Mn A st k))^[t] (oneV st))
        (fun a c => by
          have := cell_lt a.isLt c.isLt
          rw [J2 _ (by omega) (by (clear * - o5 o9 o10 this; omega)), M1]) J1
      refine (H.seq (r2 := 0) V (fun m3 h3 => ?_)).mono (fun _ h => h) (by (clear * - ; omega))
      obtain ⟨w3, fr3, N3⟩ := h3
      have hP3 : Par m n m3.N := hP2.congr (fun x hx _ _ => N3 x (by (clear * - hx; omega)))
      have C := H.map1 (c := 52) (bnd := 3) (K := n) (r := 0) (body := code copyBody)
        (fun a => vY m n + a) (fun a => m3.R (vW m n + a)) (fun x => 40 ≤ x ∧ x < 41)
        (by decide) (by decide) m3 hP3.i0 hP3.i1 hP3.i3 (fun a _ c _ e => by (clear * - e; omega))
        (fun _ _ => by lia)
        (fun a ha m4 h52 hN4 fr => by
          have e1 : (Ad.val ⟨23, 0, 0, 52⟩ m4.N) = vW m n + a := by
            simp [Ad.val, hN4 0 (by decide), hN4 23 (by decide), hP3.i0, hP3.i23, h52]
          have e2 : (Ad.val ⟨22, 0, 0, 52⟩ m4.N) = vY m n + a := by
            simp [Ad.val, hN4 0 (by decide), hN4 22 (by decide), hP3.i0, hP3.i22, h52]
          have va : m4.R (vW m n + a) = m3.R (vW m n + a) :=
            fr _ (by lia) (fun a' _ => by lia)
          refine H.codeK (c := 0) (by simp [copyBody, RI.ok, Ad.ok])
            (by rw [hN4 0 (by decide), hP3.i0]) (by rw [hN4 1 (by decide), hP3.i1])
            (by simp [copyBody, cost, RI.cost]) (by decide)
            (fun m5 hR hN5 => ⟨?_, fun x hx hne => ?_, fun x hx => hN5 x (by omega)⟩)
          · obtain ⟨aV, haV⟩ : ∃ x, x = vW m n + a := ⟨_, rfl⟩
            obtain ⟨aY, haY⟩ : ∃ x, x = vY m n + a := ⟨_, rfl⟩
            have q1 : 100 ≤ aV := by lia
            have q2 : 100 ≤ aY := by lia
            rw [← haV] at e1 va
            rw [← haY] at e2
            rw [hR]
            simp only [← haV, ← haY]
            unfold copyBody
            simp (disch := omega) only [run_cons, run_nil, RI.sem, e1, e2, Function.update_self,
              Function.update_of_ne, va]
          · rw [hR]
            refine run_frame _ _ _ _ (fun y hy => ?_)
            simp [copyBody] at hy
            rcases hy with rfl | rfl <;> simp only [RI.dst, e2] <;> lia)
      refine C.mono (fun m4 h4 => ?_) (by simp)
      obtain ⟨v4, fr4, N4⟩ := h4
      refine ⟨⟨fun a => ?_, fun x h1 h2 => ?_⟩, fun x hx => by
        rw [N4 x (by omega), N3 x (by omega)]⟩
      · rw [v4 a a.isLt, w3, Function.iterate_succ_apply']
      · rw [fr4 x (by lia) (fun i _ => by lia), fr3 x h1 (by lia), J2 x h1 h2])
  refine (H.seq (r2 := n * (2 * n) + 4 * n + 1) L (fun m2 h2 => ?_)).mono (fun _ h => h)
    (by (clear * - ; omega))
  obtain ⟨⟨y2, fr2⟩, N2⟩ := h2
  have hP2 : Par m n m2.N := hP1.congr (fun x hx _ _ => N2 x (by omega))
  have V := matvec_spec m2 hP2 (Mn A st k) (yn A st k)
    (fun a c => by
      have := cell_lt a.isLt c.isLt
      rw [fr2 _ (by omega) (by omega), M1]) y2
  refine (H.seq (r2 := 4 * n + 1) V (fun m3 h3 => ?_)).mono (fun _ h => h) (by (clear * - ; omega))
  obtain ⟨w3, fr3, N3⟩ := h3
  have hP3 : Par m n m3.N := hP2.congr (fun x hx _ _ => N3 x (by omega))
  have y3 : ∀ a : Fin n, m3.R (vY m n + a) = yn A st k a := fun a => by
    rw [fr3 _ (by lia) (by (clear * - o4 o5 o6 o7 o8 o9 o10; omega)), y2]; rfl
  have S0 : H (code [.const 25 0, .const 41 0]) m3 (fun m' => m'.R 25 = 0 ∧ m'.R 41 = 0 ∧
      (∀ x, x ≠ 25 → x ≠ 41 → m'.R x = m3.R x) ∧ ∀ y < 100, m'.N y = m3.N y) 0 := by
    refine H.codeK (c := 0) (by simp [RI.ok]) hP3.i0 hP3.i1 (by simp [cost, RI.cost]) (by decide)
      (fun m' hR hN => ⟨?_, ?_, fun x h1 h2 => ?_, hN⟩)
    · rw [hR]; simp [run_cons, run_nil, RI.sem, Function.update_apply]
    · rw [hR]; simp [run_cons, run_nil, RI.sem, Function.update_apply]
    · rw [hR]; simp [run_cons, run_nil, RI.sem, Function.update_apply, h1, h2]
  refine (H.seq (r2 := 4 * n + 1) S0 (fun m4 h4 => ?_)).mono (fun _ h => h) (by omega)
  obtain ⟨z25, z41, fr4, N4⟩ := h4
  have hP4 : Par m n m4.N := hP3.congr (fun x hx _ _ => N4 x (by omega))
  set f1 : Fin n → ℝ := fun a => yn A st k a * yn A st k a with hf1
  set f2 : Fin n → ℝ := fun a => yn A st k a * app (Mn A st k) (yn A st k) a with hf2
  have Q := H.forR (c := 50) (bnd := 3) (K := n) (r := 4) (body := code rqBody)
    (fun K R => R 25 = psum f1 K ∧ R 41 = psum f2 K ∧
      ∀ x, ¬(x = 25 ∨ (40 ≤ x ∧ x < 46)) → R x = m4.R x)
    (by decide) (by decide) m4 hP4.i0 hP4.i1 hP4.i3
    ⟨by rw [psum_zero, z25], by rw [psum_zero, z41], fun _ _ => rfl⟩
    (fun a ha m5 hJ h50 hN => by
      obtain ⟨J1, J2, J3⟩ := hJ
      have e1 : (Ad.val ⟨22, 0, 0, 50⟩ m5.N) = vY m n + a := by
        simp [Ad.val, hN 0 (by decide), hN 22 (by decide), hP4.i0, hP4.i22, h50]
      have e2 : (Ad.val ⟨23, 0, 0, 50⟩ m5.N) = vW m n + a := by
        simp [Ad.val, hN 0 (by decide), hN 23 (by decide), hP4.i0, hP4.i23, h50]
      have vy : m5.R (vY m n + a) = yn A st k ⟨a, ha⟩ := by
        rw [J3 _ (by lia), fr4 _ (by lia) (by lia), y3 ⟨a, ha⟩]
      have vw : m5.R (vW m n + a) = app (Mn A st k) (yn A st k) ⟨a, ha⟩ := by
        rw [J3 _ (by lia), fr4 _ (by lia) (by lia), w3 ⟨a, ha⟩]
      refine H.codeK (c := 0) (by simp [rqBody, RI.ok, Ad.ok]) (by rw [hN 0 (by decide), hP4.i0])
        (by rw [hN 1 (by decide), hP4.i1]) (by simp [rqBody, cost, RI.cost]) (by decide)
        (fun m6 hR hN6 => ⟨⟨?_, ?_, fun x hx => ?_⟩, fun x hx => hN6 x (by omega)⟩)
      · obtain ⟨aY, haY⟩ : ∃ x, x = vY m n + a := ⟨_, rfl⟩
        obtain ⟨aW, haW⟩ : ∃ x, x = vW m n + a := ⟨_, rfl⟩
        have q1 : 100 ≤ aY := by lia
        have q2 : 100 ≤ aW := by lia
        rw [← haY] at e1 vy
        rw [← haW] at e2 vw
        rw [hR, psum_succ _ a ha, ← J1]
        unfold rqBody
        repeat
          rw [run_cons]
          try simp (disch := omega) only [RI.sem, e1, e2, Function.update_self,
            Function.update_of_ne, vy, vw]
        rw [run_nil]
        try simp (disch := omega) only [Function.update_self, Function.update_of_ne]
        try rfl
      · obtain ⟨aY, haY⟩ : ∃ x, x = vY m n + a := ⟨_, rfl⟩
        obtain ⟨aW, haW⟩ : ∃ x, x = vW m n + a := ⟨_, rfl⟩
        have q1 : 100 ≤ aY := by lia
        have q2 : 100 ≤ aW := by lia
        rw [← haY] at e1 vy
        rw [← haW] at e2 vw
        rw [hR, psum_succ _ a ha, ← J2]
        unfold rqBody
        repeat
          rw [run_cons]
          try simp (disch := omega) only [RI.sem, e1, e2, Function.update_self,
            Function.update_of_ne, vy, vw]
        rw [run_nil]
        try simp (disch := omega) only [Function.update_self, Function.update_of_ne]
        try rfl
      · rw [hR, run_frame _ _ _ _ (fun y hy => ?_), J3 x hx]
        simp [rqBody] at hy
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [RI.dst] <;> (clear * - hx; omega))
  refine (H.seq (r2 := 1) Q (fun m5 h5 => ?_)).mono (fun _ h => h) (by omega)
  obtain ⟨⟨q25, q41, fr5⟩, N5⟩ := h5
  have hP5 : Par m n m5.N := hP4.congr (fun x hx _ _ => N5 x (by omega))
  have h25 : m5.R 25 = Nn A st k := by
    rw [q25, psum_all]; unfold Nn; exact sum_congr rfl (fun a _ => by simp only [hf1]; ring)
  have h41 : m5.R 41 = form (Mn A st k) (yn A st k) (yn A st k) := by
    rw [q41, psum_all, form_app]; rfl
  refine H.codeK (c := 0) (by simp [RI.ok]) hP5.i0 hP5.i1 (by simp [cost, RI.cost]) (by decide)
    (fun m6 hR hN6 => ?_)
  have h6 : ∀ x, x ≠ 26 → m6.R x = m5.R x := fun x hx => by
    rw [hR]; simp only [run_cons, run_nil, RI.sem, Function.update_of_ne hx]
  have chain : ∀ x, ¬(x = 25 ∨ x = 26 ∨ (40 ≤ x ∧ x < 46)) → x < vY m n → m6.R x = m0.R x := by
    intro x hx hlt
    rw [h6 x (by lia), fr5 x (by lia), fr4 x (by lia) (by lia),
      fr3 x (by lia) (by lia), fr2 x (by lia) hlt, keep1 x hlt (by lia)]
  refine ⟨⟨fun a c => ?_, fun a => ?_, ?_, ?_⟩, ?_, fun x hx => ?_⟩
  · have := cell_lt a.isLt c.isLt
    rw [chain _ (by omega) (by omega), hM]
  · rw [h6 _ (by lia), fr5 _ (by lia), fr4 _ (by lia) (by lia), y3]
  · rw [h6 25 (by decide), h25]
  · rw [hR]
    simp only [run_cons, run_nil, RI.sem, Function.update_self, h41, h25]
    rfl
  · refine hB.keep (fun a ha hh => chain a (by (clear * - hh; omega)) (by lia))
  · rw [hN6 x (by omega), N5 x hx, N4 x (by omega), N3 x (by omega), N2 x hx, N1 x hx]

end VecBalPoly.Dev.D1P
end

section
set_option autoImplicit false
set_option linter.all false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace VecBalPoly.Dev.D1P

open VecBalPoly.Dev.RAM VecBalPoly.Dev.D1 VecBalPoly.Dev.Static VecBalPoly.Dev.C1 MatMulTimeLP Finset Matrix
open Classical

variable {m n : ℕ}

attribute [local irreducible] Ad.val

variable {A : Matrix (Fin m) (Fin n) ℝ} {st : St m n} {k : ℕ}

/-! ### Second pass: gradient and Hessian pieces -/

def nuBody : List RI :=
  [.load 40 ⟨18, 0, 0, 52⟩, .load 41 ⟨22, 0, 0, 52⟩, .mul 42 40 41, .add 27 27 42]

def gBody : List RI :=
  [.load 40 ⟨19, 0, 0, 52⟩, .mul 41 33 40, .load 42 ⟨20, 0, 0, 52⟩, .mul 43 34 42, .add 44 41 43,
    .const 45 32, .div 46 44 45, .mul 47 46 37, .load 48 ⟨24, 0, 0, 52⟩, .add 49 48 47,
    .store ⟨24, 0, 0, 52⟩ 49, .mul 50 46 27]

def yBody : List RI :=
  [.load 51 ⟨18, 0, 0, 54⟩, .mul 52 50 51, .load 53 ⟨25, 54, 3, 52⟩, .add 54 53 52,
    .store ⟨25, 54, 3, 52⟩ 54]

def sBody : List RI :=
  [.load 40 ⟨19, 0, 0, 52⟩, .load 41 ⟨19, 0, 0, 54⟩, .mul 42 40 41, .const 43 1024, .div 44 42 43,
    .load 45 ⟨20, 0, 0, 52⟩, .load 46 ⟨20, 0, 0, 54⟩, .mul 47 45 46, .div 48 47 43, .mul 49 33 44,
    .mul 50 34 48, .add 51 49 50, .mul 52 51 37, .load 53 ⟨26, 52, 3, 54⟩, .add 54 53 52,
    .store ⟨26, 52, 3, 54⟩ 54]

def dBody : List RI :=
  [.load 40 ⟨18, 0, 0, 52⟩, .mul 41 40 32, .const 42 32, .div 43 41 42, .add 44 33 34,
    .mul 45 44 43, .mul 46 45 37, .load 47 ⟨26, 52, 3, 52⟩, .sub 48 47 46,
    .store ⟨26, 52, 3, 52⟩ 48]

def gyLoop : Stmt := forN 52 3 (.seq (code gBody) (forN 54 3 (code yBody)))

def pass2Body : Stmt :=
  .seq rowPrep (.seq (code [.const 27 0]) (.seq (forN 52 3 (code nuBody))
    (.seq (code [.mul 37 27 27]) (.seq gyLoop
      (.seq (forN 52 3 (forN 54 3 (code sBody))) (forN 52 3 (code dBody)))))))

/-- Zero the `K × W` grid at `N[b]`. -/
def zeroGrid (b bk bw : ℕ) : Stmt := forN 50 bk (forN 52 bw (code [.store ⟨b, 50, bw, 52⟩ 10]))

def zero2 : Stmt :=
  .seq (forN 50 3 (code [.store ⟨24, 0, 0, 50⟩ 10]))
    (.seq (zeroGrid 25 3 3) (zeroGrid 26 3 3))

lemma zeroGrid_spec (b bk bw K W off : ℕ) (hb : b < 50) (hbk : bk < 50) (hbw : bw < 50)
    (m0 : Mem) (h0 : m0.N 0 = 0) (h1 : m0.N 1 = 1) (hK : m0.N bk = K) (hW : m0.N bw = W)
    (hoff : m0.N b = off) (hbig : 100 ≤ off) (g10 : m0.R 10 = 0) :
    H (zeroGrid b bk bw) m0 (fun m' => (∀ i < K, ∀ j < W, m'.R (off + i * W + j) = 0) ∧
      (∀ x, (∀ i < K, ∀ j < W, x ≠ off + i * W + j) → m'.R x = m0.R x) ∧
      ∀ x < 50, m'.N x = m0.N x) 0 := by
  have L := H.map2 (ci := 50) (cj := 52) (bi := bk) (bj := bw) (K := K) (L := W) (r := 0)
    (body := code [.store ⟨b, 50, bw, 52⟩ 10]) (fun i j => off + i * W + j) (fun _ _ => 0)
    (fun _ => False) (by decide) (by decide) (by (clear * - hbk; omega)) (by (clear * - hbw; omega)) m0 h0 h1 hK hW
    (fun i _ j hj i' _ j' hj' e => cell_inj hj hj' (by lia)) (fun _ _ _ _ h => h)
    (fun i hi j hj m1 h50 h52 hN fr => by
      have e1 : (Ad.val ⟨b, 50, bw, 52⟩ m1.N) = off + i * W + j := by
        simp [Ad.val, hN b hb, hN bw hbw, hoff, hW, h50, h52]
      have g : m1.R 10 = 0 := by
        rw [fr 10 (fun h => h) (fun i' _ j' _ _ => by (clear * - hbig h52 e1; omega)), g10]
      refine H.codeK (c := 0) (by simp [RI.ok, Ad.ok]; omega) (by rw [hN 0 (by decide), h0])
        (by rw [hN 1 (by decide), h1]) (by simp [cost, RI.cost]) (by decide)
        (fun m2 hR hN2 => ⟨?_, fun a _ ha => ?_, fun x hx => hN2 x (by (clear * - hx; omega))⟩)
      · rw [hR]; simp only [run_cons, run_nil, RI.sem, e1, Function.update_self, g]
      · rw [hR]; simp only [run_cons, run_nil, RI.sem, e1, Function.update_of_ne ha])
  exact L.mono (fun m' h => ⟨h.1, fun x hx => h.2.1 x (fun h => h) hx, h.2.2⟩) (by simp)

def pass2 : Stmt := .seq zero2 (forN 50 2 pass2Body)

noncomputable def g1 (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (k : ℕ) (i : Fin m)
    (j : Fin n) : ℝ :=
  (aR A st k i true * du A st st.x i true j + aR A st k i false * du A st st.x i false j) / 32

noncomputable def nu (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (k : ℕ) (i : Fin m) : ℝ :=
  ∑ j, p A st i j * yn A st k j

noncomputable def gterm (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (k : ℕ) (i : Fin m)
    (j : Fin n) : ℝ :=
  g1 A st k i j * nu A st k i ^ 2

noncomputable def yterm (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (k : ℕ) (i : Fin m)
    (c j : Fin n) : ℝ :=
  g1 A st k i j * nu A st k i * p A st i c

noncomputable def sterm (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (k : ℕ) (i : Fin m)
    (j l : Fin n) : ℝ :=
  (aR A st k i true * (du A st st.x i true j / 32 * (du A st st.x i true l / 32))
      + aR A st k i false * (du A st st.x i false j / 32 * (du A st st.x i false l / 32))
      - (if j = l then
          (aR A st k i true + aR A st k i false) * (p A st i j * (st.r i ^ 2)⁻¹ / 32) else 0))
    * nu A st k i ^ 2

/-- The accumulators of the second pass. -/
structure Acc (m n : ℕ) (g : Fin n → ℝ) (Y S : Fin n → Fin n → ℝ) (R : ℕ → ℝ) : Prop where
  g : ∀ j : Fin n, R (vg m n + j) = g j
  Y : ∀ c j : Fin n, R (vK m n + c * n + j) = Y c j
  S : ∀ j l : Fin n, R (vS m n + j * n + l) = S j l

/-! #### The straight-line blocks -/

lemma run_gBody (N : ℕ → ℕ) (R : ℕ → ℝ) (a1 a2 a3 : ℕ) (e1 : Ad.val ⟨19, 0, 0, 52⟩ N = a1)
    (e2 : Ad.val ⟨20, 0, 0, 52⟩ N = a2) (e3 : Ad.val ⟨24, 0, 0, 52⟩ N = a3)
    (q1 : 100 ≤ a1) (q2 : 100 ≤ a2) (q3 : 100 ≤ a3) :
    run N gBody R a3 = R a3 + (R 33 * R a1 + R 34 * R a2) / 32 * R 37 ∧
    run N gBody R 50 = (R 33 * R a1 + R 34 * R a2) / 32 * R 37 * 0 +
      (R 33 * R a1 + R 34 * R a2) / 32 * R 27 := by
  constructor
  all_goals
    unfold gBody
    repeat
      rw [run_cons]
      try simp (disch := omega) only [RI.sem, e1, e2, e3, Function.update_self,
        Function.update_of_ne]
    rw [run_nil]
    try simp (disch := omega) only [Function.update_self, Function.update_of_ne]
    try push_cast
    try ring

lemma frame_gBody (N : ℕ → ℕ) (R : ℕ → ℝ) (a3 x : ℕ) (e3 : Ad.val ⟨24, 0, 0, 52⟩ N = a3)
    (h : ¬(40 ≤ x ∧ x < 51)) (hne : x ≠ a3) : run N gBody R x = R x := by
  refine run_frame _ _ _ _ (fun y hy => ?_)
  simp [gBody] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [RI.dst, e3] <;> lia

lemma run_yBody (N : ℕ → ℕ) (R : ℕ → ℝ) (a1 a2 : ℕ) (e1 : Ad.val ⟨18, 0, 0, 54⟩ N = a1)
    (e2 : Ad.val ⟨25, 54, 3, 52⟩ N = a2) (q1 : 100 ≤ a1) (q2 : 100 ≤ a2) :
    run N yBody R a2 = R a2 + R 50 * R a1 := by
  unfold yBody
  repeat
    rw [run_cons]
    try simp (disch := omega) only [RI.sem, e1, e2, Function.update_self, Function.update_of_ne]
  rw [run_nil]
  try simp (disch := omega) only [Function.update_self, Function.update_of_ne]

lemma frame_yBody (N : ℕ → ℕ) (R : ℕ → ℝ) (a2 x : ℕ) (e2 : Ad.val ⟨25, 54, 3, 52⟩ N = a2)
    (h : ¬(51 ≤ x ∧ x < 55)) (hne : x ≠ a2) : run N yBody R x = R x := by
  refine run_frame _ _ _ _ (fun y hy => ?_)
  simp [yBody] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl <;> simp only [RI.dst, e2] <;> lia

lemma run_sBody (N : ℕ → ℕ) (R : ℕ → ℝ) (a1 a2 a3 a4 a5 : ℕ)
    (e1 : Ad.val ⟨19, 0, 0, 52⟩ N = a1) (e2 : Ad.val ⟨19, 0, 0, 54⟩ N = a2)
    (e3 : Ad.val ⟨20, 0, 0, 52⟩ N = a3) (e4 : Ad.val ⟨20, 0, 0, 54⟩ N = a4)
    (e5 : Ad.val ⟨26, 52, 3, 54⟩ N = a5) (q1 : 100 ≤ a1) (q2 : 100 ≤ a2) (q3 : 100 ≤ a3)
    (q4 : 100 ≤ a4) (q5 : 100 ≤ a5) :
    run N sBody R a5 = R a5 + (R 33 * (R a1 * R a2 / 1024) + R 34 * (R a3 * R a4 / 1024)) * R 37 := by
  unfold sBody
  repeat
    rw [run_cons]
    try simp (disch := omega) only [RI.sem, e1, e2, e3, e4, e5, Function.update_self,
      Function.update_of_ne]
  rw [run_nil]
  try simp (disch := omega) only [Function.update_self, Function.update_of_ne]
  try push_cast
  try rfl

lemma frame_sBody (N : ℕ → ℕ) (R : ℕ → ℝ) (a5 x : ℕ) (e5 : Ad.val ⟨26, 52, 3, 54⟩ N = a5)
    (h : ¬(40 ≤ x ∧ x < 55)) (hne : x ≠ a5) : run N sBody R x = R x := by
  refine run_frame _ _ _ _ (fun y hy => ?_)
  simp [sBody] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl <;> simp only [RI.dst, e5] <;> lia

lemma run_dBody (N : ℕ → ℕ) (R : ℕ → ℝ) (a1 a5 : ℕ) (e1 : Ad.val ⟨18, 0, 0, 52⟩ N = a1)
    (e5 : Ad.val ⟨26, 52, 3, 52⟩ N = a5) (q1 : 100 ≤ a1) (q5 : 100 ≤ a5) :
    run N dBody R a5 = R a5 - (R 33 + R 34) * (R a1 * R 32 / 32) * R 37 := by
  unfold dBody
  repeat
    rw [run_cons]
    try simp (disch := omega) only [RI.sem, e1, e5, Function.update_self, Function.update_of_ne]
  rw [run_nil]
  try simp (disch := omega) only [Function.update_self, Function.update_of_ne]
  try push_cast
  try rfl

lemma frame_dBody (N : ℕ → ℕ) (R : ℕ → ℝ) (a5 x : ℕ) (e5 : Ad.val ⟨26, 52, 3, 52⟩ N = a5)
    (h : ¬(40 ≤ x ∧ x < 55)) (hne : x ≠ a5) : run N dBody R x = R x := by
  refine run_frame _ _ _ _ (fun y hy => ?_)
  simp [dBody] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [RI.dst, e5] <;> omega

set_option maxHeartbeats 1000000 in
lemma gStep_spec (m5 : Mem) (hP : Par m n m5.N) (j : ℕ) (hj : j < n) (h52 : m5.N 52 = j) :
    H (.seq (code gBody) (forN 54 3 (code yBody))) m5 (fun m7 =>
      m7.R (vg m n + j) = m5.R (vg m n + j)
        + (m5.R 33 * m5.R (vD1 m n + j) + m5.R 34 * m5.R (vD0 m n + j)) / 32 * m5.R 37 ∧
      (∀ c < n, m7.R (vK m n + c * n + j) = m5.R (vK m n + c * n + j)
        + (m5.R 33 * m5.R (vD1 m n + j) + m5.R 34 * m5.R (vD0 m n + j)) / 32 * m5.R 27
          * m5.R (vP m n + c)) ∧
      (∀ x, ¬(40 ≤ x ∧ x < 55) → x ≠ vg m n + j → (∀ c < n, x ≠ vK m n + c * n + j) →
        m7.R x = m5.R x) ∧
      ∀ x ≤ 52, m7.N x = m5.N x) (7 + n * 2) := by
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10⟩ := order m n
  have e1 : (Ad.val ⟨19, 0, 0, 52⟩ m5.N) = vD1 m n + j := by
    simp [Ad.val, hP.i0, hP.i19, h52]
  have e2 : (Ad.val ⟨20, 0, 0, 52⟩ m5.N) = vD0 m n + j := by
    simp [Ad.val, hP.i0, hP.i20, h52]
  have e3 : (Ad.val ⟨24, 0, 0, 52⟩ m5.N) = vg m n + j := by
    simp [Ad.val, hP.i0, hP.i24, h52]
  have G : H (code gBody) m5 (fun m6 => m6.R = run m5.N gBody m5.R ∧
      ∀ y < 100, m6.N y = m5.N y) 7 :=
    H.codeK (c := 0) (by simp [gBody, RI.ok, Ad.ok]) hP.i0 hP.i1 (by simp [gBody, cost, RI.cost])
      (by decide) (fun m6 hR hN => ⟨hR, hN⟩)
  refine (H.seq (r2 := n * 2) G (fun m6 h6 => ?_)).mono (fun _ h => h) le_rfl
  obtain ⟨R6, N6⟩ := h6
  have g := run_gBody m5.N m5.R _ _ _ e1 e2 e3 (by lia) (by lia) (by lia)
  rw [← R6] at g
  obtain ⟨g6, r50⟩ := g
  have fr6 : ∀ x, ¬(40 ≤ x ∧ x < 51) → x ≠ vg m n + j → m6.R x = m5.R x := fun x h1 h2 => by
    rw [R6, frame_gBody _ _ _ _ e3 h1 h2]
  have hP6 : Par m n m6.N := hP.congr (fun x hx _ _ => N6 x (by (clear * - hx; omega)))
  set val : ℕ → ℝ := fun c => m6.R (vK m n + c * n + j) + m6.R 50 * m6.R (vP m n + c) with hval
  have I := H.map1 (c := 54) (bnd := 3) (K := n) (r := 2) (body := code yBody)
    (fun c => vK m n + c * n + j) val (fun x => 51 ≤ x ∧ x < 55) (by decide) (by decide) m6
    hP6.i0 hP6.i1 hP6.i3 (fun a _ c _ e => (cell_inj hj hj (by (clear * - e; omega))).1)
    (fun _ _ => by lia)
    (fun c hc m7 h54 hN7 fr => by
      have hcj := cell_lt hc hj
      have f1 : (Ad.val ⟨18, 0, 0, 54⟩ m7.N) = vP m n + c := by
        simp [Ad.val, hN7 0 (by decide), hN7 18 (by decide), hP6.i0, hP6.i18, h54]
      have f2 : (Ad.val ⟨25, 54, 3, 52⟩ m7.N) = vK m n + c * n + j := by
        simp [Ad.val, hN7 25 (by decide), hN7 3 (by decide), hN7 52 (by decide),
          N6 52 (by decide), hP6.i25, hP6.i3, h52, h54]
      have u1 : m7.R (vP m n + c) = m6.R (vP m n + c) :=
        fr _ (by lia) (fun a' _ => by lia)
      have u2 : m7.R 50 = m6.R 50 := fr _ (by decide) (fun a' _ => by lia)
      have u3 : m7.R (vK m n + c * n + j) = m6.R (vK m n + c * n + j) :=
        fr _ (by lia) (fun a' h e => by
          have := (cell_inj (i := c) (i' := a') hj hj (by (clear * - e; omega))).1
          (clear * - h54 h this; omega))
      refine H.codeK (c := 0) (by simp [yBody, RI.ok, Ad.ok])
        (by rw [hN7 0 (by decide), hP6.i0]) (by rw [hN7 1 (by decide), hP6.i1])
        (by simp [yBody, cost, RI.cost]) (by decide)
        (fun m8 hR hN8 => ⟨?_, fun x hx hne => ?_, fun x hx => hN8 x (by (clear * - hx; omega))⟩)
      · rw [hR, run_yBody _ _ _ _ f1 f2 (by lia) (by lia), u1, u2, u3]
      · rw [hR, frame_yBody _ _ _ _ f2 hx hne])
  refine I.mono (fun m7 h7 => ?_) le_rfl
  obtain ⟨v7, fr7, N7⟩ := h7
  have h50 : m6.R 50 = (m5.R 33 * m5.R (vD1 m n + j) + m5.R 34 * m5.R (vD0 m n + j)) / 32
      * m5.R 27 := by rw [r50, mul_zero, zero_add]
  refine ⟨?_, fun c hc => ?_, fun x h1 h2 h3 => ?_, fun x hx => ?_⟩
  · rw [fr7 _ (by lia) (fun c _ => by lia), g6]
  · have hcj := cell_lt hc hj
    rw [v7 c hc]
    simp only [hval]
    rw [h50, fr6 _ (by lia) (by lia), fr6 _ (by lia) (by lia)]
  · rw [fr7 x (by lia) h3, fr6 x (by lia) h2]
  · rw [N7 x (by (clear * - hx; omega)), N6 x (by (clear * - hx; omega))]

set_option maxHeartbeats 1000000 in
lemma gy_spec (m4 : Mem) (hP : Par m n m4.N) (a1 a0 nuv nu2 : ℝ) (Pv d1 d0 g : Fin n → ℝ)
    (Y : Fin n → Fin n → ℝ) (r33 : m4.R 33 = a1) (r34 : m4.R 34 = a0) (r27 : m4.R 27 = nuv)
    (r37 : m4.R 37 = nu2) (P4 : ∀ j : Fin n, m4.R (vP m n + j) = Pv j)
    (D14 : ∀ j : Fin n, m4.R (vD1 m n + j) = d1 j) (D04 : ∀ j : Fin n, m4.R (vD0 m n + j) = d0 j)
    (Ag : ∀ j : Fin n, m4.R (vg m n + j) = g j)
    (AY : ∀ c j : Fin n, m4.R (vK m n + c * n + j) = Y c j) :
    H gyLoop m4 (fun m5 =>
      (∀ j : Fin n, m5.R (vg m n + j) = g j + (a1 * d1 j + a0 * d0 j) / 32 * nu2) ∧
      (∀ c j : Fin n, m5.R (vK m n + c * n + j)
        = Y c j + (a1 * d1 j + a0 * d0 j) / 32 * nuv * Pv c) ∧
      (∀ x, ¬(40 ≤ x ∧ x < 55) → ¬(vg m n ≤ x ∧ x < vS m n) → m5.R x = m4.R x) ∧
      ∀ x < 52, m5.N x = m4.N x) (n * (7 + n * 2)) := by
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10⟩ := order m n
  have L2 := H.forR (c := 52) (bnd := 3) (K := n) (r := 7 + n * 2)
    (body := .seq (code gBody) (forN 54 3 (code yBody)))
    (fun K R =>
      (∀ j : Fin n, R (vg m n + j)
        = g j + if (j : ℕ) < K then (a1 * d1 j + a0 * d0 j) / 32 * nu2 else 0) ∧
      (∀ c j : Fin n, R (vK m n + c * n + j)
        = Y c j + if (j : ℕ) < K then (a1 * d1 j + a0 * d0 j) / 32 * nuv * Pv c else 0) ∧
      (∀ x, ¬(40 ≤ x ∧ x < 55) → ¬(vg m n ≤ x ∧ x < vS m n) → R x = m4.R x))
    (by decide) (by decide) m4 hP.i0 hP.i1 hP.i3
    ⟨fun j => by simp [Ag], fun c j => by simp [AY], fun _ _ _ => rfl⟩
    (fun j hj m5 hJ h52 hN => by
      obtain ⟨Jg, JY, Jfr⟩ := hJ
      have hP5 : Par m n m5.N := hP.congr (fun x hx _ _ => hN x (by (clear * - hx; omega)))
      obtain ⟨jf, hjf⟩ : ∃ jf : Fin n, (jf : ℕ) = j := ⟨⟨j, hj⟩, rfl⟩
      refine (gStep_spec m5 hP5 j hj h52).mono (fun m7 h7 => ?_) le_rfl
      obtain ⟨S1, S2, S3, S4⟩ := h7
      have w33 : m5.R 33 = a1 := by rw [Jfr _ (by decide) (by lia), r33]
      have w34 : m5.R 34 = a0 := by rw [Jfr _ (by decide) (by lia), r34]
      have w27 : m5.R 27 = nuv := by rw [Jfr _ (by decide) (by lia), r27]
      have w37 : m5.R 37 = nu2 := by rw [Jfr _ (by decide) (by lia), r37]
      have v1 : m5.R (vD1 m n + j) = d1 jf := by
        rw [← hjf]
        rw [Jfr _ (by lia) (by lia), D14]
      have v2 : m5.R (vD0 m n + j) = d0 jf := by
        rw [← hjf]
        rw [Jfr _ (by lia) (by lia), D04]
      refine ⟨⟨fun j' => ?_, fun c j' => ?_, fun x h1 h2 => ?_⟩, S4⟩
      · have hj' := j'.isLt
        by_cases h : j' = jf
        · subst h
          rw [if_pos (by (clear * - h52 hjf; omega)), hjf, S1, v1, v2, w33, w34, w37, ← hjf, Jg,
            if_neg (by (clear * - h52 hjf; omega)), add_zero]
        · have hne : (j' : ℕ) ≠ j := fun e => h (Fin.ext (by (clear * - h52 hjf e; omega)))
          rw [S3 _ (by lia) (by lia) (fun c _ => by lia), Jg]
          have : ((j' : ℕ) < j + 1) = ((j' : ℕ) < j) := propext (by (clear * - h52 hjf hne; omega))
          simp only [this]
      · have hcj := cell_lt c.isLt j'.isLt
        by_cases h : j' = jf
        · subst h
          have vp : m5.R (vP m n + c) = Pv c := by rw [Jfr _ (by lia) (by lia), P4]
          rw [if_pos (by (clear * - h52 hjf; omega)), hjf, S2 c c.isLt, v1, v2, w33, w34, w27, vp, ← hjf, JY,
            if_neg (by (clear * - h52 hjf; omega)), add_zero]
        · have hne : (j' : ℕ) ≠ j := fun e => h (Fin.ext (by (clear * - h52 hjf e; omega)))
          rw [S3 _ (by omega) (by (clear * - o4 o5 o6 o7 o8 o9 o10 hj h52 hjf; omega)) (fun c' _ e => by
            exact hne (cell_inj (i := c) (i' := c') j'.isLt hj (by (clear * - h52 hjf e; omega))).2), JY]
          have : ((j' : ℕ) < j + 1) = ((j' : ℕ) < j) := propext (by (clear * - h52 hjf hne; omega))
          simp only [this]
      · rw [S3 x h1 (by lia) (fun c hc => by
          have := cell_lt hc hj
          lia), Jfr x h1 h2])
  refine L2.mono (fun m5 h => ?_) le_rfl
  obtain ⟨⟨Jg, JY, fr5⟩, N5⟩ := h
  exact ⟨fun j => by rw [Jg, if_pos j.isLt], fun c j => by rw [JY, if_pos j.isLt], fr5, N5⟩

set_option maxHeartbeats 1000000 in
lemma sLoop_spec (m5 : Mem) (hP : Par m n m5.N) :
    H (forN 52 3 (forN 54 3 (code sBody))) m5 (fun m6 =>
      (∀ j < n, ∀ l < n, m6.R (vS m n + j * n + l) = m5.R (vS m n + j * n + l)
        + (m5.R 33 * (m5.R (vD1 m n + j) * m5.R (vD1 m n + l) / 1024)
          + m5.R 34 * (m5.R (vD0 m n + j) * m5.R (vD0 m n + l) / 1024)) * m5.R 37) ∧
      (∀ x, ¬(40 ≤ x ∧ x < 55) → (∀ j < n, ∀ l < n, x ≠ vS m n + j * n + l) → m6.R x = m5.R x) ∧
      ∀ x < 52, m6.N x = m5.N x) (n * (n * 9)) := by
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10⟩ := order m n
  set sval : ℕ → ℕ → ℝ := fun j l => m5.R (vS m n + j * n + l)
    + (m5.R 33 * (m5.R (vD1 m n + j) * m5.R (vD1 m n + l) / 1024)
      + m5.R 34 * (m5.R (vD0 m n + j) * m5.R (vD0 m n + l) / 1024)) * m5.R 37 with hsval
  have L3 := H.map2 (ci := 52) (cj := 54) (bi := 3) (bj := 3) (K := n) (L := n) (r := 9)
    (body := code sBody) (fun j l => vS m n + j * n + l) sval (fun x => 40 ≤ x ∧ x < 55)
    (by decide) (by decide) (by decide) (by decide) m5 hP.i0 hP.i1 hP.i3 hP.i3
    (fun a _ c hc a' _ c' hc' e => cell_inj hc hc' (by (clear * - e; omega))) (fun _ _ _ _ => by lia)
    (fun j hj l hl m6 h52 h54 hN fr => by
      have hjl := cell_lt hj hl
      have e1 : (Ad.val ⟨19, 0, 0, 52⟩ m6.N) = vD1 m n + j := by
        simp [Ad.val, hN 0 (by decide), hN 19 (by decide), hP.i0, hP.i19, h52]
      have e2 : (Ad.val ⟨19, 0, 0, 54⟩ m6.N) = vD1 m n + l := by
        simp [Ad.val, hN 0 (by decide), hN 19 (by decide), hP.i0, hP.i19, h54]
      have e3 : (Ad.val ⟨20, 0, 0, 52⟩ m6.N) = vD0 m n + j := by
        simp [Ad.val, hN 0 (by decide), hN 20 (by decide), hP.i0, hP.i20, h52]
      have e4 : (Ad.val ⟨20, 0, 0, 54⟩ m6.N) = vD0 m n + l := by
        simp [Ad.val, hN 0 (by decide), hN 20 (by decide), hP.i0, hP.i20, h54]
      have e5 : (Ad.val ⟨26, 52, 3, 54⟩ m6.N) = vS m n + j * n + l := by
        simp [Ad.val, hN 26 (by decide), hN 3 (by decide), hP.i26, hP.i3, h52, h54]
      have keep : ∀ x, ¬(40 ≤ x ∧ x < 55) → x < vS m n → m6.R x = m5.R x := fun x h1 h2 =>
        fr x h1 (fun a' _ c' _ _ => by (clear * - h2; omega))
      have u5 : m6.R (vS m n + j * n + l) = m5.R (vS m n + j * n + l) :=
        fr _ (by lia) (fun a' _ c' hc' h e => by
          obtain ⟨x, y⟩ := cell_inj (i := j) (i' := a') hl hc' (by lia)
          lia)
      refine H.codeK (c := 0) (by simp [sBody, RI.ok, Ad.ok]) (by rw [hN 0 (by decide), hP.i0])
        (by rw [hN 1 (by decide), hP.i1]) (by simp [sBody, cost, RI.cost]) (by decide)
        (fun m7 hR hN7 => ⟨?_, fun x hx hne => ?_, fun x hx => hN7 x (by (clear * - hx; omega))⟩)
      · rw [hR, run_sBody _ _ _ _ _ _ _ e1 e2 e3 e4 e5 (by lia) (by lia) (by lia)
          (by lia) (by lia), u5]
        simp only [hsval]
        rw [keep (vD1 m n + j) (by lia) (by lia), keep (vD1 m n + l) (by lia) (by lia),
          keep (vD0 m n + j) (by lia) (by lia), keep (vD0 m n + l) (by lia) (by lia),
          keep 33 (by decide) (by lia), keep 34 (by decide) (by lia),
          keep 37 (by decide) (by lia)]
      · rw [hR, frame_sBody _ _ _ _ e5 hx hne])
  refine L3.mono (fun m6 h => ?_) le_rfl
  exact ⟨h.1, h.2.1, h.2.2⟩

lemma dLoop_spec (m6 : Mem) (hP : Par m n m6.N) :
    H (forN 52 3 (code dBody)) m6 (fun m7 =>
      (∀ j < n, m7.R (vS m n + j * n + j) = m6.R (vS m n + j * n + j)
        - (m6.R 33 + m6.R 34) * (m6.R (vP m n + j) * m6.R 32 / 32) * m6.R 37) ∧
      (∀ x, ¬(40 ≤ x ∧ x < 55) → (∀ j < n, x ≠ vS m n + j * n + j) → m7.R x = m6.R x) ∧
      ∀ x < 52, m7.N x = m6.N x) (n * 6) := by
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10⟩ := order m n
  set dval : ℕ → ℝ := fun j => m6.R (vS m n + j * n + j)
    - (m6.R 33 + m6.R 34) * (m6.R (vP m n + j) * m6.R 32 / 32) * m6.R 37 with hdval
  have L4 := H.map1 (c := 52) (bnd := 3) (K := n) (r := 6) (body := code dBody)
    (fun j => vS m n + j * n + j) dval (fun x => 40 ≤ x ∧ x < 55)
    (by decide) (by decide) m6 hP.i0 hP.i1 hP.i3
    (fun a ha c hc e => (cell_inj ha hc (by (clear * - e; omega))).1)
    (fun a ha => by lia)
    (fun j hj m7 h52 hN fr => by
      have hjj := cell_lt hj hj
      have e1 : (Ad.val ⟨18, 0, 0, 52⟩ m7.N) = vP m n + j := by
        simp [Ad.val, hN 0 (by decide), hN 18 (by decide), hP.i0, hP.i18, h52]
      have e5 : (Ad.val ⟨26, 52, 3, 52⟩ m7.N) = vS m n + j * n + j := by
        simp [Ad.val, hN 26 (by decide), hN 3 (by decide), hP.i26, hP.i3, h52]
      have keep : ∀ x, ¬(40 ≤ x ∧ x < 55) → x < vS m n → m7.R x = m6.R x := fun x h1 h2 =>
        fr x h1 (fun a' _ => by (clear * - h2; omega))
      have u5 : m7.R (vS m n + j * n + j) = m6.R (vS m n + j * n + j) :=
        fr _ (by lia) (fun a' h e => by
          have := (cell_inj (i := j) (i' := a') hj (h.trans hj) (by lia)).1
          lia)
      refine H.codeK (c := 0) (by simp [dBody, RI.ok, Ad.ok]) (by rw [hN 0 (by decide), hP.i0])
        (by rw [hN 1 (by decide), hP.i1]) (by simp [dBody, cost, RI.cost]) (by decide)
        (fun m8 hR hN8 => ⟨?_, fun x hx hne => ?_, fun x hx => hN8 x (by (clear * - hx; omega))⟩)
      · rw [hR, run_dBody _ _ _ _ e1 e5 (by lia) (by lia), u5]
        simp only [hdval]
        rw [keep (vP m n + j) (by lia) (by lia), keep 32 (by decide) (by lia),
          keep 33 (by decide) (by lia), keep 34 (by decide) (by lia),
          keep 37 (by decide) (by lia)]
      · rw [hR, frame_dBody _ _ _ _ e5 hx hne])
  refine L4.mono (fun m7 h => ?_) le_rfl
  exact ⟨h.1, h.2.1, h.2.2⟩

set_option maxHeartbeats 2000000 in
lemma pass2Body_spec (i : Fin m) (m0 : Mem) (hP : Par m n m0.N) (hk : m0.N 4 = k)
    (hB : Base A st k m0.R) (hW : Pow A st k m0.R) (h50 : m0.N 50 = i)
    (g : Fin n → ℝ) (Y S : Fin n → Fin n → ℝ) (hA : Acc m n g Y S m0.R) :
    H pass2Body m0 (fun m' => Acc m n (fun j => g j + gterm A st k i j)
        (fun c j => Y c j + yterm A st k i c j) (fun j l => S j l + sterm A st k i j l) m'.R ∧
      Base A st k m'.R ∧ Pow A st k m'.R ∧ ∀ x ≤ 50, m'.N x = m0.N x)
      (11 * (n * n) + 40 * n + 2 * k + 70) := by
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10⟩ := order m n
  have S1 := rowPrep_spec i m0 hP hk hB h50
  refine (H.seq (r2 := 11 * (n * n) + 20 * n + 10) S1 (fun m1 h1 => ?_)).mono (fun _ h => h)
    (by lia)
  obtain ⟨row, fr1, N1⟩ := h1
  have hP1 : Par m n m1.N := hP.congr (fun x hx _ _ => N1 x (by (clear * - hx; omega)))
  have far1 : ∀ x, vM m n ≤ x → m1.R x = m0.R x := fun x hx => fr1 x (by unfold rowW; lia)
  have S2 : H (code [.const 27 0]) m1 (fun m' => m'.R 27 = 0 ∧
      (∀ x, x ≠ 27 → m'.R x = m1.R x) ∧ ∀ y < 100, m'.N y = m1.N y) 0 := by
    refine H.codeK (c := 0) (by simp [RI.ok]) hP1.i0 hP1.i1 (by simp [cost, RI.cost]) (by decide)
      (fun m' hR hN => ⟨?_, fun x hx => ?_, hN⟩)
    · rw [hR]; simp [run_cons, run_nil, RI.sem]
    · rw [hR]; simp only [run_cons, run_nil, RI.sem, Function.update_of_ne hx]
  refine (H.seq (r2 := 11 * (n * n) + 20 * n + 10) S2 (fun m2 h2 => ?_)).mono (fun _ h => h)
    (by lia)
  obtain ⟨z27, fr2, N2⟩ := h2
  have hP2 : Par m n m2.N := hP1.congr (fun x hx _ _ => N2 x (by (clear * - hx; omega)))
  set fnu : Fin n → ℝ := fun j => p A st i j * yn A st k j with hfnu
  have L1 := H.forR (c := 52) (bnd := 3) (K := n) (r := 2) (body := code nuBody)
    (fun K R => R 27 = psum fnu K ∧ ∀ x, ¬(x = 27 ∨ (40 ≤ x ∧ x < 43)) → R x = m2.R x)
    (by decide) (by decide) m2 hP2.i0 hP2.i1 hP2.i3
    ⟨by rw [psum_zero, z27], fun _ _ => rfl⟩
    (fun j hj m3 hJ h52 hN => by
      obtain ⟨J1, J2⟩ := hJ
      have e1 : (Ad.val ⟨18, 0, 0, 52⟩ m3.N) = vP m n + j := by
        simp [Ad.val, hN 0 (by decide), hN 18 (by decide), hP2.i0, hP2.i18, h52]
      have e2 : (Ad.val ⟨22, 0, 0, 52⟩ m3.N) = vY m n + j := by
        simp [Ad.val, hN 0 (by decide), hN 22 (by decide), hP2.i0, hP2.i22, h52]
      have vp : m3.R (vP m n + j) = p A st i ⟨j, hj⟩ := by
        rw [J2 _ (by lia), fr2 _ (by lia), row.P ⟨j, hj⟩]
      have vy : m3.R (vY m n + j) = yn A st k ⟨j, hj⟩ := by
        rw [J2 _ (by lia), fr2 _ (by lia), far1 _ (by lia), hW.y ⟨j, hj⟩]
      refine H.codeK (c := 0) (by simp [nuBody, RI.ok, Ad.ok]) (by rw [hN 0 (by decide), hP2.i0])
        (by rw [hN 1 (by decide), hP2.i1]) (by simp [nuBody, cost, RI.cost]) (by decide)
        (fun m4 hR hN4 => ⟨⟨?_, fun x hx => ?_⟩, fun x hx => hN4 x (by (clear * - hx; omega))⟩)
      · obtain ⟨aP, haP⟩ : ∃ x, x = vP m n + j := ⟨_, rfl⟩
        obtain ⟨aY, haY⟩ : ∃ x, x = vY m n + j := ⟨_, rfl⟩
        have q1 : 100 ≤ aP := by lia
        have q2 : 100 ≤ aY := by lia
        rw [← haP] at e1 vp
        rw [← haY] at e2 vy
        rw [hR, psum_succ _ j hj, ← J1]
        unfold nuBody
        repeat
          rw [run_cons]
          try simp (disch := omega) only [RI.sem, e1, e2, Function.update_self,
            Function.update_of_ne, vp, vy]
        rw [run_nil]
        try simp (disch := omega) only [Function.update_self, Function.update_of_ne]
        try rfl
      · rw [hR, run_frame _ _ _ _ (fun y hy => ?_), J2 x hx]
        simp [nuBody] at hy
        rcases hy with rfl | rfl | rfl | rfl <;> simp only [RI.dst] <;> (clear * - hx; omega))
  refine (H.seq (r2 := 11 * (n * n) + 18 * n + 10) L1 (fun m3 h3 => ?_)).mono (fun _ h => h)
    (by lia)
  obtain ⟨⟨e27, fr3⟩, N3⟩ := h3
  have hP3 : Par m n m3.N := hP2.congr (fun x hx _ _ => N3 x (by (clear * - hx; omega)))
  have h27 : m3.R 27 = nu A st k i := by rw [e27, psum_all]; rfl
  have S4 : H (code [.mul 37 27 27]) m3 (fun m' => m'.R 37 = nu A st k i ^ 2 ∧
      (∀ x, x ≠ 37 → m'.R x = m3.R x) ∧ ∀ y < 100, m'.N y = m3.N y) 1 := by
    refine H.codeK (c := 0) (by simp [RI.ok]) hP3.i0 hP3.i1 (by simp [cost, RI.cost]) (by decide)
      (fun m' hR hN => ⟨?_, fun x hx => ?_, hN⟩)
    · rw [hR]; simp only [run_cons, run_nil, RI.sem, Function.update_self, h27, sq]
    · rw [hR]; simp only [run_cons, run_nil, RI.sem, Function.update_of_ne hx]
  refine (H.seq (r2 := 11 * (n * n) + 18 * n + 9) S4 (fun m4 h4 => ?_)).mono (fun _ h => h)
    (by omega)
  obtain ⟨e37, fr4, N4⟩ := h4
  have hP4 : Par m n m4.N := hP3.congr (fun x hx _ _ => N4 x (by omega))
  have far4 : ∀ x, 100 ≤ x → m4.R x = m1.R x := fun x hx => by
    rw [fr4 x (by omega), fr3 x (by (clear * - hx; omega)), fr2 x (by omega)]
  have reg4 : ∀ x, x = 27 ∨ x = 32 ∨ x = 33 ∨ x = 34 ∨ x = 37 →
      (x = 27 → m4.R x = nu A st k i) ∧ (x = 32 → m4.R x = (st.r i ^ 2)⁻¹) ∧
      (x = 33 → m4.R x = aR A st k i true) ∧ (x = 34 → m4.R x = aR A st k i false) ∧
      (x = 37 → m4.R x = nu A st k i ^ 2) := by
    intro x _
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> subst h
    · rw [fr4 27 (by decide), h27]
    · rw [fr4 32 (by decide), fr3 32 (by decide), fr2 32 (by decide), row.r2]
    · rw [fr4 33 (by decide), fr3 33 (by decide), fr2 33 (by decide), row.a1]
    · rw [fr4 34 (by decide), fr3 34 (by decide), fr2 34 (by decide), row.a0]
    · exact e37
  have r27 : m4.R 27 = nu A st k i := (reg4 27 (by decide)).1 rfl
  have r32 : m4.R 32 = (st.r i ^ 2)⁻¹ := (reg4 32 (by decide)).2.1 rfl
  have r33 : m4.R 33 = aR A st k i true := (reg4 33 (by decide)).2.2.1 rfl
  have r34 : m4.R 34 = aR A st k i false := (reg4 34 (by decide)).2.2.2.1 rfl
  have r37 : m4.R 37 = nu A st k i ^ 2 := e37
  have P4 : ∀ j : Fin n, m4.R (vP m n + j) = p A st i j := fun j => by
    rw [far4 _ (by lia), row.P]
  have D14 : ∀ j : Fin n, m4.R (vD1 m n + j) = du A st st.x i true j := fun j => by
    rw [far4 _ (by lia), row.D1]
  have D04 : ∀ j : Fin n, m4.R (vD0 m n + j) = du A st st.x i false j := fun j => by
    rw [far4 _ (by lia), row.D0]
  have A4 : Acc m n g Y S m4.R := by
    refine ⟨fun j => ?_, fun c j => ?_, fun j l => ?_⟩
    · rw [far4 _ (by lia), far1 _ (by (clear * - o4 o5 o6 o7 o8 o9 o10; omega)), hA.g]
    · have := cell_lt c.isLt j.isLt
      rw [far4 _ (by omega), far1 _ (by (clear * - o1 o2 o4 o5 o6 o7 o8 o9 o10 this; omega)), hA.Y]
    · have := cell_lt j.isLt l.isLt
      rw [far4 _ (by (clear * - o0 o2 o3 o4 o5 o6 o7 o8 o9 o10 this; omega)), far1 _ (by (clear * - o1 o2 o4 o5 o6 o7 o8 o9 o10 this; omega)), hA.S]
  have L2 := gy_spec m4 hP4 _ _ _ _ (fun j => p A st i j) (fun j => du A st st.x i true j)
    (fun j => du A st st.x i false j) g Y r33 r34 r27 r37 P4 D14 D04 A4.g A4.Y
  refine (H.seq (r2 := 9 * (n * n) + 6 * n) L2 (fun m5 h5 => ?_)).mono (fun _ h => h) (by
    have : n * (7 + n * 2) = 2 * (n * n) + 7 * n := by ring
    lia)
  obtain ⟨g5, Y5, fr5, N5⟩ := h5
  have hP5 : Par m n m5.N := hP4.congr (fun x hx _ _ => N5 x (by omega))
  have low5 : ∀ x, ¬(40 ≤ x ∧ x < 55) → x < vg m n → m5.R x = m4.R x := fun x h1 h2 =>
    fr5 x h1 (by omega)
  have S5 : ∀ j l : Fin n, m5.R (vS m n + j * n + l) = S j l := fun j l => by
    have := cell_lt j.isLt l.isLt
    rw [fr5 _ (by (clear * - o0 o2 o3 o4 o5 o6 o7 o8 o9 o10 this; omega)) (by (clear * - ; omega)), A4.S]
  refine (H.seq (r2 := 6 * n) (sLoop_spec m5 hP5) (fun m6 h6 => ?_)).mono (fun _ h => h) (by
    have : n * (n * 9) = 9 * (n * n) := by ring
    (clear * - o9 o10 this; omega))
  obtain ⟨v6, fr6, N6⟩ := h6
  have hP6 : Par m n m6.N := hP5.congr (fun x hx _ _ => N6 x (by omega))
  have low6 : ∀ x, ¬(40 ≤ x ∧ x < 55) → x < vS m n → m6.R x = m5.R x := fun x h1 h2 =>
    fr6 x h1 (fun a' _ c' _ => by (clear * - h2; omega))
  refine (dLoop_spec m6 hP6).mono (fun m7 h7 => ?_) (by omega)
  obtain ⟨v7, fr7, N7⟩ := h7
  have low7 : ∀ x, ¬(40 ≤ x ∧ x < 55) → x < vS m n → m7.R x = m5.R x := fun x h1 h2 => by
    rw [fr7 x h1 (fun a' _ => by (clear * - h2; omega)), low6 x h1 h2]
  have NN : ∀ x ≤ 50, m7.N x = m0.N x := fun x hx => by
    rw [N7 x (by omega), N6 x (by omega), N5 x (by omega), N4 x (by omega), N3 x (by omega),
      N2 x (by omega), N1 x hx]
  have low0 : ∀ x, x < vP m n → ¬(20 ≤ x ∧ x < 64) → m7.R x = m0.R x := fun x h1 h2 => by
    rw [low7 x (by omega) (by omega), low5 x (by omega) (by omega), fr4 x (by omega),
      fr3 x (by omega), fr2 x (by omega), fr1 x (by unfold rowW; omega)]
  have mid0 : ∀ x, vM m n ≤ x → x < vg m n → m7.R x = m0.R x := fun x h1 h2 => by
    rw [low7 x (by lia) (by lia), low5 x (by lia) (by lia), far4 x (by lia),
      far1 x h1]
  have reg0 : ∀ x, x = 25 ∨ x = 26 → m7.R x = m0.R x := fun x hx => by
    rw [low7 x (by lia) (by lia), low5 x (by lia) (by lia), fr4 x (by lia),
      fr3 x (by lia), fr2 x (by lia), fr1 x (by unfold rowW; lia)]
  refine ⟨⟨fun j => ?_, fun c j => ?_, fun j l => ?_⟩, hB.keep low0, ⟨fun a c => ?_, fun a => ?_,
    by rw [reg0 25 (by decide), hW.N], by rw [reg0 26 (by decide), hW.l]⟩, NN⟩
  · rw [low7 _ (by lia) (by (clear * - o4 o5 o6 o7 o8 o9 o10; omega)), g5]; rfl
  · have := cell_lt c.isLt j.isLt
    rw [low7 _ (by omega) (by (clear * - o9 o10 this; omega)), Y5]; rfl
  · have hjl := cell_lt j.isLt l.isLt
    have w33 : m5.R 33 = aR A st k i true := by rw [low5 _ (by decide) (by lia), r33]
    have w34 : m5.R 34 = aR A st k i false := by rw [low5 _ (by decide) (by lia), r34]
    have w37 : m5.R 37 = nu A st k i ^ 2 := by rw [low5 _ (by decide) (by lia), r37]
    have w32 : m5.R 32 = (st.r i ^ 2)⁻¹ := by rw [low5 _ (by decide) (by lia), r32]
    have wD1 : ∀ j : Fin n, m5.R (vD1 m n + j) = du A st st.x i true j := fun j => by
      rw [low5 _ (by lia) (by lia), D14]
    have wD0 : ∀ j : Fin n, m5.R (vD0 m n + j) = du A st st.x i false j := fun j => by
      rw [low5 _ (by lia) (by lia), D04]
    have wP : m6.R (vP m n + j) = p A st i j := by
      rw [low6 _ (by lia) (by lia), low5 _ (by lia) (by lia), P4]
    have step7 : m7.R (vS m n + j * n + l)
        = m6.R (vS m n + j * n + l) - (if j = l then
          (aR A st k i true + aR A st k i false) * (p A st i j * (st.r i ^ 2)⁻¹ / 32)
            * nu A st k i ^ 2 else 0) := by
      by_cases h : j = l
      · subst h
        rw [v7 j j.isLt, if_pos rfl, low6 33 (by decide) (by lia), low6 34 (by decide) (by lia),
          low6 32 (by decide) (by lia), low6 37 (by decide) (by lia), w33, w34, w32, w37, wP]
      · rw [if_neg h, sub_zero, fr7 _ (by omega) (fun a' ha' e => ?_)]
        obtain ⟨x, y⟩ := cell_inj (i := j) (i' := a') l.isLt ha' (by lia)
        exact h (Fin.ext (by lia))
    rw [step7, v6 j j.isLt l l.isLt]
    unfold sterm
    rw [S5, w33, w34, w37, wD1, wD1, wD0, wD0]
    split_ifs <;> ring
  · have := cell_lt a.isLt c.isLt
    rw [mid0 _ (by lia) (by lia), hW.M]
  · rw [mid0 _ (by lia) (by lia), hW.y]

lemma zero2_spec (m0 : Mem) (hP : Par m n m0.N) (hB : Base A st k m0.R)
    (hW : Pow A st k m0.R) :
    H zero2 m0 (fun m' => Acc m n 0 0 0 m'.R ∧ Base A st k m'.R ∧ Pow A st k m'.R ∧
      ∀ x < 50, m'.N x = m0.N x) 0 := by
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10⟩ := order m n
  have L := H.map1 (c := 50) (bnd := 3) (K := n) (r := 0) (body := code [.store ⟨24, 0, 0, 50⟩ 10])
    (fun j => vg m n + j) (fun _ => 0) (fun _ => False) (by decide) (by decide) m0 hP.i0 hP.i1
    hP.i3 (fun a _ c _ e => by (clear * - e; omega)) (fun _ _ h => h)
    (fun j hj m1 h50 hN fr => by
      have e1 : (Ad.val ⟨24, 0, 0, 50⟩ m1.N) = vg m n + j := by
        simp [Ad.val, hN 0 (by decide), hN 24 (by decide), hP.i0, hP.i24, h50]
      have g : m1.R 10 = 0 := by
        rw [fr 10 (fun h => h) (fun i' _ => by lia), hB.glob.zero]
      refine H.codeK (c := 0) (by simp [RI.ok, Ad.ok]) (by rw [hN 0 (by decide), hP.i0])
        (by rw [hN 1 (by decide), hP.i1]) (by simp [cost, RI.cost]) (by decide)
        (fun m2 hR hN2 => ⟨?_, fun a _ ha => ?_, fun x hx => hN2 x (by (clear * - hx; omega))⟩)
      · rw [hR]; simp only [run_cons, run_nil, RI.sem, e1, Function.update_self, g]
      · rw [hR]; simp only [run_cons, run_nil, RI.sem, e1, Function.update_of_ne ha])
  unfold zero2
  refine (H.seq (r1 := 0) (r2 := 0) (L.mono (fun _ h => h) (by simp))
    (fun m1 h1 => ?_)).mono (fun _ h => h) le_rfl
  obtain ⟨v1, fr1, N1⟩ := h1
  have hP1 : Par m n m1.N := hP.congr (fun x hx _ _ => N1 x (by (clear * - hx; omega)))
  have keep1 : ∀ x, x < vg m n → m1.R x = m0.R x := fun x hx =>
    fr1 x (fun h => h) (fun i _ => by (clear * - hx; omega))
  have Z1 := zeroGrid_spec 25 3 3 n n (vK m n) (by decide) (by decide) (by decide) m1 hP1.i0
    hP1.i1 hP1.i3 hP1.i3 hP1.i25 (by lia) (by rw [keep1 10 (by lia), hB.glob.zero])
  refine (H.seq (r1 := 0) (r2 := 0) Z1 (fun m2 h2 => ?_)).mono (fun _ h => h) le_rfl
  obtain ⟨v2, fr2, N2⟩ := h2
  have hP2 : Par m n m2.N := hP1.congr (fun x hx _ _ => N2 x (by omega))
  have keep2 : ∀ x, x < vK m n → m2.R x = m1.R x := fun x hx =>
    fr2 x (fun i _ j _ => by (clear * - o9 o10 hx; omega))
  have Z2 := zeroGrid_spec 26 3 3 n n (vS m n) (by decide) (by decide) (by decide) m2 hP2.i0
    hP2.i1 hP2.i3 hP2.i3 hP2.i26 (by lia)
    (by rw [keep2 10 (by lia), keep1 10 (by lia), hB.glob.zero])
  refine Z2.mono (fun m3 h3 => ?_) le_rfl
  obtain ⟨v3, fr3, N3⟩ := h3
  have keep3 : ∀ x, x < vS m n → m3.R x = m2.R x := fun x hx =>
    fr3 x (fun i _ j _ => by (clear * - hx; omega))
  have low : ∀ x, x < vg m n → m3.R x = m0.R x := fun x hx => by
    rw [keep3 x (by lia), keep2 x (by lia), keep1 x hx]
  refine ⟨⟨fun j => ?_, fun j l => ?_, fun j l => ?_⟩, hB.keep (fun x hx _ => low x (by lia)),
    ⟨fun a c => ?_, fun a => ?_, by rw [low 25 (by lia), hW.N],
      by rw [low 26 (by lia), hW.l]⟩, fun x hx => by rw [N3 x hx, N2 x hx, N1 x hx]⟩
  · have := j.isLt
    rw [keep3 _ (by lia), keep2 _ (by lia), v1 j j.isLt]; rfl
  · have := cell_lt j.isLt l.isLt
    rw [keep3 _ (by (clear * - o9 o10 this; omega)), v2 j j.isLt l l.isLt]; rfl
  · rw [v3 j j.isLt l l.isLt]; rfl
  · have := cell_lt a.isLt c.isLt
    rw [low _ (by lia), hW.M]
  · rw [low _ (by lia), hW.y]

lemma pass2_spec (m0 : Mem) (hP : Par m n m0.N) (hk : m0.N 4 = k) (hB : Base A st k m0.R)
    (hW : Pow A st k m0.R) :
    H pass2 m0 (fun m' => Acc m n (fun j => ∑ i, gterm A st k i j)
        (fun c j => ∑ i, yterm A st k i c j) (fun j l => ∑ i, sterm A st k i j l) m'.R ∧
      Base A st k m'.R ∧ Pow A st k m'.R ∧ ∀ x < 50, m'.N x = m0.N x)
      (m * (11 * (n * n) + 40 * n + 2 * k + 70)) := by
  unfold pass2
  refine (H.seq (r1 := 0) (zero2_spec m0 hP hB hW) (fun m1 h1 => ?_)).mono (fun _ h => h)
    (le_of_eq (Nat.zero_add _))
  obtain ⟨A1, B1, W1, N1⟩ := h1
  have hP1 : Par m n m1.N := hP.congr (fun x hx _ _ => N1 x (by omega))
  have L := H.forR (c := 50) (bnd := 2) (K := m) (r := 11 * (n * n) + 40 * n + 2 * k + 70)
    (body := pass2Body)
    (fun K R => Acc m n (fun j => psum (fun i => gterm A st k i j) K)
      (fun c j => psum (fun i => yterm A st k i c j) K)
      (fun j l => psum (fun i => sterm A st k i j l) K) R ∧ Base A st k R ∧ Pow A st k R)
    (by decide) (by decide) m1 hP1.i0 hP1.i1 hP1.i2
    ⟨⟨fun j => by rw [A1.g, psum_zero]; rfl, fun c j => by rw [A1.Y, psum_zero]; rfl,
      fun j l => by rw [A1.S, psum_zero]; rfl⟩, B1, W1⟩
    (fun i hi m2 hJ h50 hN => by
      obtain ⟨JA, JB, JW⟩ := hJ
      have hP2 : Par m n m2.N := hP1.congr (fun x hx _ _ => hN x (by omega))
      refine (pass2Body_spec ⟨i, hi⟩ m2 hP2 (by rw [hN 4 (by decide), N1 4 (by decide), hk]) JB JW
        h50 _ _ _ JA).mono (fun m3 h => ⟨⟨⟨fun j => ?_, fun c j => ?_, fun j l => ?_⟩, h.2.1,
          h.2.2.1⟩, h.2.2.2⟩) le_rfl
      · rw [h.1.g, psum_succ _ i hi]
      · rw [h.1.Y, psum_succ _ i hi]
      · rw [h.1.S, psum_succ _ i hi])
  refine L.mono (fun m' h => ⟨⟨fun j => ?_, fun c j => ?_, fun j l => ?_⟩, h.1.2.1, h.1.2.2,
    fun x hx => by rw [h.2 x hx, N1 x hx]⟩) le_rfl
  · rw [h.1.1.g, psum_all]
  · rw [h.1.1.Y, psum_all]
  · rw [h.1.1.S, psum_all]

/-! ### The sums over rows are the quantities of `D1Err` -/

lemma sum_med (f : Fin m → Bool → ℝ) (hf : ∀ i σ, ¬ IsMedium A st i → f i σ = 0) :
    ∑ i, (f i true + f i false) = ∑ i ∈ med A st, ∑ σ, f i σ := by
  unfold med
  rw [sum_filter]
  refine sum_congr rfl (fun i _ => ?_)
  split_ifs with h
  · rw [Fintype.sum_bool]
  · rw [hf i _ h, hf i _ h, add_zero]

lemma sum_row (w : Fin m → Bool → ℝ) (a c : Fin n → ℝ) :
    form (Wf A st (fun i σ => alpha A st k i σ * w i σ)) a c
      = ∑ i, (aR A st k i true * w i true * ((p A st i ⬝ᵥ a) * (p A st i ⬝ᵥ c))
          + aR A st k i false * w i false * ((p A st i ⬝ᵥ a) * (p A st i ⬝ᵥ c))) := by
  rw [form_Wf, Finset.sum_product]
  rw [sum_med (A := A) (st := st) (fun i σ => aR A st k i σ * w i σ * ((p A st i ⬝ᵥ a) * (p A st i ⬝ᵥ c)))
    (fun i σ h => by simp [aR, h])]
  refine sum_congr rfl (fun i hi => sum_congr rfl (fun σ _ => ?_))
  have h : IsMedium A st i := by
    unfold med at hi; exact (mem_filter.1 hi).2
  simp only [aR, if_pos h]

lemma sum_gterm (j : Fin n) :
    ∑ i, gterm A st k i j = form (X1n A st k j) (yn A st k) (yn A st k) := by
  unfold X1n
  rw [sum_row]
  refine sum_congr rfl (fun i _ => ?_)
  have : p A st i ⬝ᵥ yn A st k = nu A st k i := rfl
  rw [this]
  unfold gterm g1; ring

lemma sum_yterm (c j : Fin n) : ∑ i, yterm A st k i c j = Yn A st k c j := by
  unfold Yn
  have e : app (X1n A st k j) (yn A st k) c
      = form (X1n A st k j) (Pi.single c 1) (yn A st k) := by
    rw [form_app, single_one_dotProduct]
  rw [e]
  unfold X1n
  rw [sum_row]
  refine sum_congr rfl (fun i _ => ?_)
  have : p A st i ⬝ᵥ yn A st k = nu A st k i := rfl
  rw [this, dotProduct_single_one]
  unfold yterm g1; ring

lemma sum_sterm (j l : Fin n) :
    ∑ i, sterm A st k i j l = form (X2n A st k j l) (yn A st k) (yn A st k) := by
  unfold X2n
  rw [sum_row]
  refine sum_congr rfl (fun i _ => ?_)
  have : p A st i ⬝ᵥ yn A st k = nu A st k i := rfl
  rw [this]
  unfold sterm D1.c2
  split_ifs <;> ring

end VecBalPoly.Dev.D1P
end

section
set_option autoImplicit false
set_option linter.all false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace VecBalPoly.Dev.D1P

open VecBalPoly.Dev.RAM VecBalPoly.Dev.D1 VecBalPoly.Dev.Static VecBalPoly.Dev.C1 MatMulTimeLP
open Finset Matrix
open Classical

variable {m n : ℕ}

attribute [local irreducible] Ad.val

variable {A : Matrix (Fin m) (Fin n) ℝ} {st : St m n} {k : ℕ}

/-! ### The block matrix -/

lemma vE_cells (m n : ℕ) : vEr m n = vE m n + n ∧ vEb m n = vE m n + n * (n + n) ∧
    vEbr m n = vE m n + n * (n + n) + n :=
  ⟨by simp only [vEr], by simp only [vEb], by simp only [vEbr, vEb]⟩

def eZBody : List RI :=
  [.load 40 ⟨21, 50, 3, 52⟩, .load 41 ⟨22, 0, 0, 50⟩, .load 42 ⟨22, 0, 0, 52⟩, .mul 43 41 42,
    .div 44 43 25, .sub 45 44 40, .store ⟨27, 50, 9, 52⟩ 45]

def eDBody : List RI := [.load 40 ⟨27, 50, 9, 50⟩, .add 41 40 26, .store ⟨27, 50, 9, 50⟩ 41]

def eRBody : List RI := [.load 46 ⟨25, 50, 3, 52⟩, .store ⟨28, 50, 9, 52⟩ 46]

def eBBody : List RI := [.load 46 ⟨25, 52, 3, 50⟩, .store ⟨29, 50, 9, 52⟩ 46]

def esetup : Stmt :=
  .seq (zeroGrid 27 9 9) (.seq (forN 50 3 (forN 52 3 (code eZBody)))
    (.seq (forN 50 3 (code eDBody)) (.seq (forN 50 3 (forN 52 3 (code eRBody)))
      (forN 50 3 (forN 52 3 (code eBBody))))))

lemma cellE (n e : ℕ) (i j i' j' : ℕ) (hj : j < n) (hj' : j' < n)
    (h : e + i * (n + n) + j = e + i' * (n + n) + j') : i = i' ∧ j = j' :=
  cell_inj (w := n + n) (by lia) (by (clear * - hj'; omega)) (by lia)

lemma eZ_spec (m1 : Mem) (hP : Par m n m1.N) :
    H (forN 50 3 (forN 52 3 (code eZBody))) m1 (fun m2 =>
      (∀ i < n, ∀ j < n, m2.R (vE m n + i * (n + n) + j)
        = m1.R (vY m n + i) * m1.R (vY m n + j) / m1.R 25 - m1.R (vM m n + i * n + j)) ∧
      (∀ x, ¬(40 ≤ x ∧ x < 47) → (∀ i < n, ∀ j < n, x ≠ vE m n + i * (n + n) + j) →
        m2.R x = m1.R x) ∧ ∀ x < 50, m2.N x = m1.N x) (n * (n * 3)) := by
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10⟩ := order m n
  have L2 := H.map2 (ci := 50) (cj := 52) (bi := 3) (bj := 3) (K := n) (L := n) (r := 3)
    (body := code eZBody) (fun i j => vE m n + i * (n + n) + j)
    (fun i j => m1.R (vY m n + i) * m1.R (vY m n + j) / m1.R 25 - m1.R (vM m n + i * n + j))
    (fun x => 40 ≤ x ∧ x < 47)
    (by decide) (by decide) (by decide) (by decide) m1 hP.i0 hP.i1 hP.i3 hP.i3
    (fun i _ j hj i' _ j' hj' e => cellE n (vE m n) i j i' j' hj hj' e)
    (fun _ _ _ _ => by lia)
    (fun i hi j hj m2 h50 h52 hN' fr => by
      have hij := cell_lt hi hj
      have e1 : (Ad.val ⟨21, 50, 3, 52⟩ m2.N) = vM m n + i * n + j := by
        simp [Ad.val, hN' 21 (by decide), hN' 3 (by decide), hP.i21, hP.i3, h50, h52]
      have e2 : (Ad.val ⟨22, 0, 0, 50⟩ m2.N) = vY m n + i := by
        simp [Ad.val, hN' 0 (by decide), hN' 22 (by decide), hP.i0, hP.i22, h50]
      have e3 : (Ad.val ⟨22, 0, 0, 52⟩ m2.N) = vY m n + j := by
        simp [Ad.val, hN' 0 (by decide), hN' 22 (by decide), hP.i0, hP.i22, h52]
      have e4 : (Ad.val ⟨27, 50, 9, 52⟩ m2.N) = vE m n + i * (n + n) + j := by
        simp [Ad.val, hN' 27 (by decide), hN' 9 (by decide), hP.i27, hP.i9, h50, h52]
      have keep : ∀ x, ¬(40 ≤ x ∧ x < 47) → x < vE m n → m2.R x = m1.R x := fun x u v =>
        fr x u (fun a' _ c' _ _ => by lia)
      refine H.codeK (c := 0) (by simp [eZBody, RI.ok, Ad.ok]) (by rw [hN' 0 (by decide), hP.i0])
        (by rw [hN' 1 (by decide), hP.i1]) (by simp [eZBody, cost, RI.cost]) (by decide)
        (fun m3 hR hN3 => ⟨?_, fun x hx hne => ?_, fun x hx => hN3 x (by (clear * - hx; omega))⟩)
      · rw [← keep (vY m n + i) (by lia) (by lia), ← keep (vY m n + j) (by lia) (by lia),
          ← keep 25 (by decide) (by lia), ← keep (vM m n + i * n + j) (by lia) (by lia)]
        obtain ⟨a1, h1⟩ : ∃ x, x = vM m n + i * n + j := ⟨_, rfl⟩
        obtain ⟨a2, h2⟩ : ∃ x, x = vY m n + i := ⟨_, rfl⟩
        obtain ⟨a3, h3⟩ : ∃ x, x = vY m n + j := ⟨_, rfl⟩
        obtain ⟨a4, h4⟩ : ∃ x, x = vE m n + i * (n + n) + j := ⟨_, rfl⟩
        have q1 : 100 ≤ a1 := by lia
        have q2 : 100 ≤ a2 := by lia
        have q3 : 100 ≤ a3 := by lia
        have q4 : 100 ≤ a4 := by lia
        rw [← h1] at e1
        rw [← h2] at e2
        rw [← h3] at e3
        rw [← h4] at e4
        rw [hR, ← h4, ← h1, ← h2, ← h3]
        unfold eZBody
        repeat
          rw [run_cons]
          try simp (disch := omega) only [RI.sem, e1, e2, e3, e4, Function.update_self,
            Function.update_of_ne]
        rw [run_nil]
        try simp (disch := omega) only [Function.update_self, Function.update_of_ne]
      · rw [hR]
        refine run_frame _ _ _ _ (fun z hz => ?_)
        simp [eZBody] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [RI.dst, e4] <;>
          lia)
  exact L2

lemma eD_spec (m2 : Mem) (hP : Par m n m2.N) :
    H (forN 50 3 (code eDBody)) m2 (fun m3 =>
      (∀ i < n, m3.R (vE m n + i * (n + n) + i) = m2.R (vE m n + i * (n + n) + i) + m2.R 26) ∧
      (∀ x, ¬(40 ≤ x ∧ x < 47) → (∀ i < n, x ≠ vE m n + i * (n + n) + i) → m3.R x = m2.R x) ∧
      ∀ x < 50, m3.N x = m2.N x) (n * 1) := by
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10⟩ := order m n
  have L3 := H.map1 (c := 50) (bnd := 3) (K := n) (r := 1) (body := code eDBody)
    (fun i => vE m n + i * (n + n) + i) (fun i => m2.R (vE m n + i * (n + n) + i) + m2.R 26)
    (fun x => 40 ≤ x ∧ x < 47) (by decide) (by decide)
    m2 hP.i0 hP.i1 hP.i3 (fun a ha c hc e => (cellE n (vE m n) a a c c ha hc e).1)
    (fun _ _ => by lia)
    (fun i hi m3 h50 hN' fr => by
      have e4 : (Ad.val ⟨27, 50, 9, 50⟩ m3.N) = vE m n + i * (n + n) + i := by
        simp [Ad.val, hN' 27 (by decide), hN' 9 (by decide), hP.i27, hP.i9, h50]
      have u26 : m3.R 26 = m2.R 26 := fr 26 (by decide) (fun a' _ => by lia)
      have u4 : m3.R (vE m n + i * (n + n) + i) = m2.R (vE m n + i * (n + n) + i) :=
        fr _ (by lia) (fun a' h e => by
          have := (cellE n (vE m n) i i a' a' hi (h.trans hi) e).1
          (clear * - h50 h e this; omega))
      refine H.codeK (c := 0) (by simp [eDBody, RI.ok, Ad.ok]) (by rw [hN' 0 (by decide), hP.i0])
        (by rw [hN' 1 (by decide), hP.i1]) (by simp [eDBody, cost, RI.cost]) (by decide)
        (fun m4 hR hN4 => ⟨?_, fun x hx hne => ?_, fun x hx => hN4 x (by (clear * - hx; omega))⟩)
      · rw [← u4, ← u26]
        obtain ⟨a4, h4⟩ : ∃ x, x = vE m n + i * (n + n) + i := ⟨_, rfl⟩
        have q4 : 100 ≤ a4 := by lia
        rw [← h4] at e4
        rw [hR, ← h4]
        unfold eDBody
        repeat
          rw [run_cons]
          try simp (disch := omega) only [RI.sem, e4, Function.update_self,
            Function.update_of_ne]
        rw [run_nil]
        try simp (disch := omega) only [Function.update_self, Function.update_of_ne]
      · rw [hR]
        refine run_frame _ _ _ _ (fun z hz => ?_)
        simp [eDBody] at hz
        rcases hz with rfl | rfl | rfl <;> simp only [RI.dst, e4] <;> lia)
  exact L3

/-- Copy a grid of cells: `b`/`bd` name the source base and destination base. -/
lemma gridCopy_spec (bs bd : ℕ) (hbs : bs < 50) (hbd : bd < 50) (swap : Bool) (m3 : Mem)
    (hP : Par m n m3.N) (off : ℕ) (hoff : m3.N bd = off) (hoffbig : vE m n ≤ off)
    (hsrc : m3.N bs = vK m n) :
    H (forN 50 3 (forN 52 3 (code
        [.load 46 (cond swap ⟨bs, 52, 3, 50⟩ ⟨bs, 50, 3, 52⟩), .store ⟨bd, 50, 9, 52⟩ 46]))) m3
      (fun m4 =>
      (∀ i < n, ∀ j < n, m4.R (off + i * (n + n) + j)
        = m3.R (cond swap (vK m n + j * n + i) (vK m n + i * n + j))) ∧
      (∀ x, ¬(40 ≤ x ∧ x < 47) → (∀ i < n, ∀ j < n, x ≠ off + i * (n + n) + j) →
        m4.R x = m3.R x) ∧ ∀ x < 50, m4.N x = m3.N x) 0 := by
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10⟩ := order m n
  have L4 := H.map2 (ci := 50) (cj := 52) (bi := 3) (bj := 3) (K := n) (L := n) (r := 0)
    (body := code [.load 46 (cond swap ⟨bs, 52, 3, 50⟩ ⟨bs, 50, 3, 52⟩), .store ⟨bd, 50, 9, 52⟩ 46])
    (fun i j => off + i * (n + n) + j)
    (fun i j => m3.R (cond swap (vK m n + j * n + i) (vK m n + i * n + j)))
    (fun x => 40 ≤ x ∧ x < 47) (by decide) (by decide) (by decide) (by decide) m3 hP.i0 hP.i1
    hP.i3 hP.i3 (fun i _ j hj i' _ j' hj' e => cellE n off i j i' j' hj hj' e)
    (fun _ _ _ _ => by lia)
    (fun i hi j hj m4 h50 h52 hN' fr => by
      have hij := cell_lt hi hj
      have hji := cell_lt hj hi
      set src := cond swap (vK m n + j * n + i) (vK m n + i * n + j) with hsrcdef
      have hsl : 100 ≤ src ∧ src < vE m n := by
        cases swap <;> simp only [hsrcdef, cond] <;> lia
      have e1 : (Ad.val (cond swap ⟨bs, 52, 3, 50⟩ ⟨bs, 50, 3, 52⟩) m4.N) = src := by
        cases swap <;>
          simp [hsrcdef, Ad.val, hN' bs hbs, hN' 3 (by decide), hsrc, hP.i3, h50, h52]
      have e4 : (Ad.val ⟨bd, 50, 9, 52⟩ m4.N) = off + i * (n + n) + j := by
        simp [Ad.val, hN' bd hbd, hN' 9 (by decide), hoff, hP.i9, h50, h52]
      have u1 : m4.R src = m3.R src := fr _ (by (clear * - hsl e1; omega)) (fun a' _ c' _ _ => by lia)
      have hok : (cond swap (⟨bs, 52, 3, 50⟩ : Ad) ⟨bs, 50, 3, 52⟩).ok := by
        cases swap <;> simp [Ad.ok] <;> omega
      refine H.codeK (c := 0)
        (by
          intro x hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact hok
          · simp [RI.ok, Ad.ok]; (clear * - hbd; omega))
        (by rw [hN' 0 (by decide), hP.i0])
        (by rw [hN' 1 (by decide), hP.i1]) (by simp [cost, RI.cost]) (by decide)
        (fun m5 hR hN5 => ⟨?_, fun x hx hne => ?_, fun x hx => hN5 x (by (clear * - hx; omega))⟩)
      · rw [← u1]
        obtain ⟨a4, h4⟩ : ∃ x, x = off + i * (n + n) + j := ⟨_, rfl⟩
        have q4 : 100 ≤ a4 := by lia
        rw [← h4] at e4
        rw [hR, ← h4]
        simp (disch := omega) only [run_cons, run_nil, RI.sem, e1, e4, Function.update_self,
          Function.update_of_ne]
      · rw [hR]
        refine run_frame _ _ _ _ (fun z hz => ?_)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl <;> simp only [RI.dst, e4] <;> lia)
  exact L4.mono (fun _ h => h) (by simp)

lemma cellE_wide (n e a b a' b' : ℕ) (h : b < n + n) (h' : b' < n + n)
    (heq : e + a * (n + n) + b = e + a' * (n + n) + b') : a = a' ∧ b = b' :=
  cell_inj h h' (by omega)

lemma block_quadrants (E : ℕ → ℕ → ℝ) (Z Y : Fin n → Fin n → ℝ)
    (h1 : ∀ i (hi : i < n) j (hj : j < n), E i j = Z ⟨i, hi⟩ ⟨j, hj⟩)
    (h2 : ∀ i (hi : i < n) j (hj : j < n), E i (n + j) = Y ⟨i, hi⟩ ⟨j, hj⟩)
    (h3 : ∀ i (hi : i < n) j (hj : j < n), E (n + i) j = Y ⟨j, hj⟩ ⟨i, hi⟩)
    (h4 : ∀ i < n, ∀ j < n, E (n + i) (n + j) = 0) :
    ∀ a < n + n, ∀ b < n + n, E a b = D1.block Z Y a b := by
  intro a ha b hb
  have split : ∀ z < n + n, z < n ∨ ∃ z' < n, z = n + z' := fun z hz => by
    by_cases h : z < n
    · exact Or.inl h
    · exact Or.inr ⟨z - n, by omega, by omega⟩
  unfold D1.block
  rcases split a ha with ha' | ⟨i, hi, rfl⟩
  · rw [dif_pos ha']
    rcases split b hb with hb' | ⟨j, hj, rfl⟩
    · rw [dif_pos hb', h1 a ha' b hb']
    · rw [dif_neg (show ¬ n + j < n by omega), dif_pos (show n + j - n < n by omega),
        h2 a ha' j hj]
      congr 1
      exact Fin.ext (show j = n + j - n by omega)
  · rw [dif_neg (show ¬ n + i < n by omega), dif_pos (show n + i - n < n by omega)]
    rcases split b hb with hb' | ⟨j, hj, rfl⟩
    · rw [dif_pos hb', h3 i hi b hb']
      congr 1
      exact Fin.ext (show i = n + i - n by omega)
    · rw [dif_neg (show ¬ n + j < n by omega), h4 i hi j hj]

set_option maxHeartbeats 1000000 in
lemma esetup_spec (m0 : Mem) (hP : Par m n m0.N) (g10 : m0.R 10 = 0) (M Y : Fin n → Fin n → ℝ)
    (y : Fin n → ℝ) (Nv lv : ℝ) (hM : ∀ a c : Fin n, m0.R (vM m n + a * n + c) = M a c)
    (hy : ∀ a : Fin n, m0.R (vY m n + a) = y a)
    (hY : ∀ a c : Fin n, m0.R (vK m n + a * n + c) = Y a c)
    (hN : m0.R 25 = Nv) (hl : m0.R 26 = lv) :
    H esetup m0 (fun m' =>
      (∀ a < n + n, ∀ b < n + n, m'.R (vE m n + a * (n + n) + b)
        = D1.block (fun a c => (if a = c then lv else 0) - M a c + y a * y c / Nv) Y a b) ∧
      (∀ x, ¬(40 ≤ x ∧ x < 47) → x < vE m n → m'.R x = m0.R x) ∧
      ∀ x < 50, m'.N x = m0.N x) (n * (n * 3) + n) := by
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10⟩ := order m n
  obtain ⟨c1, c2, c3⟩ := vE_cells m n
  have Z0 := zeroGrid_spec 27 9 9 (n + n) (n + n) (vE m n) (by decide) (by decide) (by decide) m0
    hP.i0 hP.i1 hP.i9 hP.i9 hP.i27 (by lia) g10
  unfold esetup
  refine (H.seq (r1 := 0) (r2 := n * (n * 3) + n) Z0 (fun m1 h1 => ?_)).mono (fun _ h => h)
    (by (clear * - ; omega))
  obtain ⟨v1, fr1, N1⟩ := h1
  have hP1 : Par m n m1.N := hP.congr (fun x hx _ _ => N1 x (by (clear * - hx; omega)))
  have keep1 : ∀ x, x < vE m n → m1.R x = m0.R x := fun x hx =>
    fr1 x (fun i _ j _ => by (clear * - c2 hx; omega))
  refine (H.seq (r2 := n) (eZ_spec m1 hP1) (fun m2 h2 => ?_)).mono (fun _ h => h) le_rfl
  obtain ⟨v2, fr2, N2⟩ := h2
  have hP2 : Par m n m2.N := hP1.congr (fun x hx _ _ => N2 x (by omega))
  refine (H.seq (r2 := 0) (eD_spec m2 hP2) (fun m3 h3 => ?_)).mono (fun _ h => h) (by omega)
  obtain ⟨v3, fr3, N3⟩ := h3
  have hP3 : Par m n m3.N := hP2.congr (fun x hx _ _ => N3 x (by omega))
  have R1 : H (forN 50 3 (forN 52 3 (code eRBody))) m3 (fun m4 =>
      (∀ i < n, ∀ j < n, m4.R (vE m n + n + i * (n + n) + j) = m3.R (vK m n + i * n + j)) ∧
      (∀ x, ¬(40 ≤ x ∧ x < 47) → (∀ i < n, ∀ j < n, x ≠ vE m n + n + i * (n + n) + j) →
        m4.R x = m3.R x) ∧ ∀ x < 50, m4.N x = m3.N x) 0 :=
    gridCopy_spec 25 28 (by decide) (by decide) false m3 hP3 (vE m n + n)
      (by rw [hP3.i28, c1]) (by lia) hP3.i25
  refine (H.seq (r2 := 0) R1 (fun m4 h4 => ?_)).mono (fun _ h => h) le_rfl
  obtain ⟨v4, fr4, N4⟩ := h4
  have hP4 : Par m n m4.N := hP3.congr (fun x hx _ _ => N4 x (by omega))
  have B1 : H (forN 50 3 (forN 52 3 (code eBBody))) m4 (fun m5 =>
      (∀ i < n, ∀ j < n, m5.R (vE m n + n * (n + n) + i * (n + n) + j)
        = m4.R (vK m n + j * n + i)) ∧
      (∀ x, ¬(40 ≤ x ∧ x < 47) →
        (∀ i < n, ∀ j < n, x ≠ vE m n + n * (n + n) + i * (n + n) + j) →
        m5.R x = m4.R x) ∧ ∀ x < 50, m5.N x = m4.N x) 0 :=
    gridCopy_spec 25 29 (by decide) (by decide) true m4 hP4 (vE m n + n * (n + n))
      (by rw [hP4.i29, c2]) (by omega) hP4.i25
  refine B1.mono (fun m5 h5 => ?_) le_rfl
  obtain ⟨v5, fr5, N5⟩ := h5
  have keep2 : ∀ x, ¬(40 ≤ x ∧ x < 47) → x < vE m n → m2.R x = m1.R x := fun x u v =>
    fr2 x u (fun a' _ c' _ => by omega)
  have keep3 : ∀ x, ¬(40 ≤ x ∧ x < 47) → x < vE m n → m3.R x = m1.R x := fun x u v => by
    rw [fr3 x u (fun i _ => by (clear * - c2 v; omega)), keep2 x u v]
  have keep4 : ∀ x, ¬(40 ≤ x ∧ x < 47) → x < vE m n → m4.R x = m1.R x := fun x u v => by
    rw [fr4 x u (fun i _ j _ => by lia), keep3 x u v]
  refine ⟨?_, fun x u v => by rw [fr5 x u (fun i _ j _ => by (clear * - c2 v; omega)), keep4 x u v, keep1 x v],
    fun x hx => by rw [N5 x hx, N4 x hx, N3 x hx, N2 x hx, N1 x hx]⟩
  have M1 : ∀ a c : Fin n, m1.R (vM m n + a * n + c) = M a c := fun a c => by
    have := cell_lt a.isLt c.isLt
    rw [keep1 _ (by lia), hM]
  have y1 : ∀ a : Fin n, m1.R (vY m n + a) = y a := fun a => by
    rw [keep1 _ (by lia), hy]
  have Y1 : ∀ a c : Fin n, m1.R (vK m n + a * n + c) = Y a c := fun a c => by
    have := cell_lt a.isLt c.isLt
    rw [keep1 _ (by (clear * - o9 o10 c2 this; omega)), hY]
  have N25 : m1.R 25 = Nv := by rw [keep1 25 (by lia), hN]
  have l26 : m2.R 26 = lv := by rw [keep2 26 (by decide) (by lia), keep1 26 (by lia), hl]
  have srcK : ∀ i < n, ∀ j < n, vK m n + i * n + j < vE m n := fun i hi j hj => by
    have := cell_lt hi hj
    (clear * - o9 o10 c2 this; omega)
  have y3 : ∀ i (hi : i < n) j (hj : j < n),
      m3.R (vK m n + i * n + j) = Y ⟨i, hi⟩ ⟨j, hj⟩ := fun i hi j hj => by
    have := srcK i hi j hj
    rw [keep3 _ (by lia) this]
    exact Y1 ⟨i, hi⟩ ⟨j, hj⟩
  have y4 : ∀ i (hi : i < n) j (hj : j < n),
      m4.R (vK m n + i * n + j) = Y ⟨i, hi⟩ ⟨j, hj⟩ := fun i hi j hj => by
    have := srcK i hi j hj
    rw [keep4 _ (by lia) this]
    exact Y1 ⟨i, hi⟩ ⟨j, hj⟩
  -- addresses in the grid
  obtain ⟨ad, had⟩ : ∃ ad : ℕ → ℕ → ℕ, ∀ a b, ad a b = vE m n + a * (n + n) + b :=
    ⟨_, fun _ _ => rfl⟩
  have inj : ∀ a b a' b', b < n + n → b' < n + n → ad a b = ad a' b' → a = a' ∧ b = b' :=
    fun a b a' b' h h' e => cellE_wide n (vE m n) a b a' b' h h' (by rw [← had, ← had, e])
  have big : ∀ a b, ¬(40 ≤ ad a b ∧ ad a b < 47) := fun a b => by rw [had]; lia
  have eTR : ∀ i j, vE m n + n + i * (n + n) + j = ad i (n + j) := fun i j => by
    rw [had]; omega
  have eBL : ∀ i j, vE m n + n * (n + n) + i * (n + n) + j = ad (n + i) j := fun i j => by
    rw [had, Nat.add_mul]; omega
  simp only [eTR] at v4 fr4
  simp only [eBL] at v5 fr5
  simp only [← had] at v1 v2 v3 fr2 fr3 ⊢
  clear fr1 keep1 keep2 keep3 keep4 hM hy hY hN hl hP hP1 hP2 hP3 hP4 N1 N2 N3 N4 N5 eTR eBL
    R1 B1 Z0 srcK g10
  have low : ∀ i j, i < n → j < n + n → m5.R (ad i j) = m4.R (ad i j) := fun i j hi hj =>
    fr5 _ (big _ _) (fun i' _ j' hj' e => by
      have := (inj _ _ _ _ hj (by lia) e).1
      lia)
  have left : ∀ i j, i < n + n → j < n → m4.R (ad i j) = m3.R (ad i j) := fun i j hi hj =>
    fr4 _ (big _ _) (fun i' _ j' hj' e => by
      have := (inj _ _ _ _ (by lia) (by lia) e).2
      lia)
  refine block_quadrants (fun a b => m5.R (ad a b)) _ _ ?_ ?_ ?_ ?_
  · intro i hi j hj
    beta_reduce
    rw [low i j hi (by lia), left i j (by lia) hj]
    have base2 := v2 i hi j hj
    rw [N25, y1 ⟨i, hi⟩, y1 ⟨j, hj⟩, M1 ⟨i, hi⟩ ⟨j, hj⟩] at base2
    by_cases hab : i = j
    · subst hab
      rw [v3 i hi, base2, l26, if_pos rfl]
      ring
    · rw [fr3 _ (big _ _) (fun i' hi' e => by
        obtain ⟨u, v⟩ := inj _ _ _ _ (by lia) (by lia) e
        (clear * - hab u v; omega)), base2, if_neg (fun e => hab (Fin.mk.inj e))]
      ring
  · intro i hi j hj
    beta_reduce
    rw [low i (n + j) hi (by lia), v4 i hi j hj, y3 i hi j hj]
  · intro i hi j hj
    beta_reduce
    rw [v5 i hi j hj, y4 j hj i hi]
  · intro i hi j hj
    beta_reduce
    rw [fr5 _ (big _ _) (fun i' hi' j' hj' e => by
        have := (inj _ _ _ _ (by lia) (by lia) e).2
        lia),
      fr4 _ (big _ _) (fun i' hi' j' hj' e => by
        have := (inj _ _ _ _ (by lia) (by lia) e).1
        lia),
      fr3 _ (big _ _) (fun i' hi' e => by
        have := (inj _ _ _ _ (by lia) (by lia) e).1
        lia),
      fr2 _ (big _ _) (fun i' hi' j' hj' e => by
        have := (inj _ _ _ _ (by lia) (by lia) e).1
        lia)]
    exact v1 (n + i) (by lia) (n + j) (by lia)

/-! ### Elimination -/

def elBody : List RI :=
  [.load 42 ⟨27, 50, 9, 54⟩, .mul 43 41 42, .div 44 43 40, .load 45 ⟨27, 52, 9, 54⟩,
    .sub 46 45 44, .store ⟨27, 52, 9, 54⟩ 46]

def elRow : Stmt :=
  .ite (.nlt 50 52) (.seq (code [.load 41 ⟨27, 52, 9, 50⟩])
    (forN 54 9 (.ite (.nlt 50 54) (code elBody) .skip))) .skip

def elimP : Stmt :=
  forN 50 3 (.seq (code [.load 40 ⟨27, 50, 9, 50⟩]) (forN 52 9 elRow))

lemma run_elBody (N : ℕ → ℕ) (R : ℕ → ℝ) (a1 a2 : ℕ) (e1 : Ad.val ⟨27, 50, 9, 54⟩ N = a1)
    (e2 : Ad.val ⟨27, 52, 9, 54⟩ N = a2) (q1 : 100 ≤ a1) (q2 : 100 ≤ a2) :
    run N elBody R a2 = R a2 - R 41 * R a1 / R 40 := by
  unfold elBody
  repeat
    rw [run_cons]
    try simp (disch := omega) only [RI.sem, e1, e2, Function.update_self, Function.update_of_ne]
  rw [run_nil]
  try simp (disch := omega) only [Function.update_self, Function.update_of_ne]

lemma frame_elBody (N : ℕ → ℕ) (R : ℕ → ℝ) (a2 x : ℕ) (e2 : Ad.val ⟨27, 52, 9, 54⟩ N = a2)
    (h : ¬(40 ≤ x ∧ x < 47)) (hne : x ≠ a2) : run N elBody R x = R x := by
  refine run_frame _ _ _ _ (fun y hy => ?_)
  simp [elBody] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [RI.dst, e2] <;> lia

lemma frame_elBody41 (N : ℕ → ℕ) (R : ℕ → ℝ) (a2 x : ℕ) (e2 : Ad.val ⟨27, 52, 9, 54⟩ N = a2)
    (h : x = 40 ∨ x = 41) (q : 100 ≤ a2) : run N elBody R x = R x := by
  refine run_frame _ _ _ _ (fun y hy => ?_)
  simp [elBody] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [RI.dst, e2] <;> lia

set_option maxHeartbeats 1000000 in
lemma elRow_spec (m0 : Mem) (hP : Par m n m0.N) (kk i : ℕ) (hkk : kk < n) (hi : i < n + n)
    (h50 : m0.N 50 = kk) (h52 : m0.N 52 = i) (E : ℕ → ℕ → ℝ)
    (h40 : m0.R 40 = E kk kk)
    (hrow : ∀ b < n + n, m0.R (vE m n + i * (n + n) + b) = E i b)
    (hpiv : ∀ b < n + n, m0.R (vE m n + kk * (n + n) + b) = E kk b)
    (h01 : m0.N 0 < m0.N 1) :
    H elRow m0 (fun m' =>
      (∀ b < n + n, m'.R (vE m n + i * (n + n) + b) = elimStep kk E i b) ∧
      (∀ x, ¬(41 ≤ x ∧ x < 47) → (∀ b < n + n, x ≠ vE m n + i * (n + n) + b) →
        m'.R x = m0.R x) ∧
      ∀ x ≤ 52, m'.N x = m0.N x) ((n + n) * 3) := by
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10⟩ := order m n
  have hkk2 : kk < n + n := by lia
  unfold elRow
  refine (H.ite (r := (n + n) * 3) ?_ ?_).mono (fun _ h => h) (by simp [Cond.cost])
  swap
  · intro hno
    simp only [Cond.holds, h50, h52, not_lt] at hno
    apply H.skip
    refine ⟨⟨fun b hb => ?_, fun _ _ _ => rfl, fun _ _ => rfl⟩, h01⟩
    rw [hrow b hb]
    unfold elimStep
    rw [if_neg (by (clear * - h50 h52 hno; omega))]
  intro hyes
  simp only [Cond.holds, h50, h52] at hyes
  have e0 : (Ad.val ⟨27, 52, 9, 50⟩ m0.N) = vE m n + i * (n + n) + kk := by
    simp [Ad.val, hP.i27, hP.i9, h50, h52]
  have S : H (code [.load 41 ⟨27, 52, 9, 50⟩]) m0 (fun m1 => m1.R 41 = E i kk ∧
      (∀ x, x ≠ 41 → m1.R x = m0.R x) ∧ ∀ y < 100, m1.N y = m0.N y) 0 := by
    refine H.codeK (c := 0) (by simp [RI.ok, Ad.ok]) hP.i0 hP.i1 (by simp [cost, RI.cost])
      (by decide) (fun m' hR hN => ⟨?_, fun x hx => ?_, hN⟩)
    · rw [hR]
      simp only [run_cons, run_nil, RI.sem, e0, Function.update_self]
      exact hrow kk hkk2
    · rw [hR]; simp only [run_cons, run_nil, RI.sem, Function.update_of_ne hx]
  refine (H.seq (r2 := (n + n) * 3) S (fun m1 h1 => ?_)).mono (fun _ h => h) (by omega)
  obtain ⟨e41, fr1, N1⟩ := h1
  have hP1 : Par m n m1.N := hP.congr (fun x hx _ _ => N1 x (by (clear * - hx; omega)))
  have L := H.forR (c := 54) (bnd := 9) (K := n + n) (r := 3)
    (body := .ite (.nlt 50 54) (code elBody) .skip)
    (fun J R => (∀ b < n + n, R (vE m n + i * (n + n) + b)
        = if b < J then elimStep kk E i b else E i b) ∧
      R 40 = E kk kk ∧ R 41 = E i kk ∧
      (∀ x, ¬(41 ≤ x ∧ x < 47) → (∀ b < n + n, x ≠ vE m n + i * (n + n) + b) → R x = m1.R x))
    (by decide) (by decide) m1 hP1.i0 hP1.i1 hP1.i9
    ⟨fun b hb => by rw [if_neg (by (clear * - ; omega)), fr1 _ (by lia), hrow b hb],
      by rw [fr1 40 (by decide), h40], e41, fun _ _ _ => rfl⟩
    (fun j hj m2 hJ h54 hN => by
      obtain ⟨J1, J40, J41, Jfr⟩ := hJ
      have hP2 : Par m n m2.N := hP1.congr (fun x hx _ _ => hN x (by (clear * - hx; omega)))
      have h502 : m2.N 50 = kk := by rw [hN 50 (by decide), N1 50 (by decide), h50]
      have h522 : m2.N 52 = i := by rw [hN 52 (by decide), N1 52 (by decide), h52]
      have h012 : m2.N 0 < m2.N 1 := by rw [hP2.i0, hP2.i1]; exact Nat.one_pos
      refine (H.ite (r := 3) ?_ ?_).mono (fun _ h => h) (by simp [Cond.cost])
      swap
      · intro hno
        simp only [Cond.holds, h502, h54, not_lt] at hno
        apply H.skip
        refine ⟨⟨⟨fun b hb => ?_, J40, J41, Jfr⟩, fun _ _ => rfl⟩, h012⟩
        rw [J1 b hb]
        by_cases h : b = j
        · subst h
          rw [if_neg (lt_irrefl b), if_pos (Nat.lt_succ_self b)]
          unfold elimStep
          rw [if_neg (by (clear * - h50 e0 h502 h54 hno; omega))]
        · have : (b < j + 1) = (b < j) := propext (by (clear * - h54 h; omega))
          simp only [this]
      intro hy
      simp only [Cond.holds, h502, h54] at hy
      have f1 : (Ad.val ⟨27, 50, 9, 54⟩ m2.N) = vE m n + kk * (n + n) + j := by
        simp [Ad.val, hP2.i27, hP2.i9, h502, h54]
      have f2 : (Ad.val ⟨27, 52, 9, 54⟩ m2.N) = vE m n + i * (n + n) + j := by
        simp [Ad.val, hP2.i27, hP2.i9, h522, h54]
      have piv : m2.R (vE m n + kk * (n + n) + j) = E kk j := by
        have ne : ∀ b < n + n, vE m n + kk * (n + n) + j ≠ vE m n + i * (n + n) + b :=
          fun b hb e => by
            have := (cell_inj (i := kk) (i' := i) hj hb (by lia)).1
            (clear * - h50 h52 hyes e0 h502 h522 this; omega)
        rw [Jfr _ (by lia) ne, fr1 _ (by lia), hpiv j hj]
      have cur : m2.R (vE m n + i * (n + n) + j) = E i j := by
        rw [J1 j hj, if_neg (lt_irrefl j)]
      refine H.codeK (c := 0) (by simp [elBody, RI.ok, Ad.ok]) hP2.i0 hP2.i1
        (by simp [elBody, cost, RI.cost]) (by decide)
        (fun m3 hR hN3 => ⟨⟨fun b hb => ?_, ?_, ?_, fun x x1 x2 => ?_⟩, fun x hx =>
          hN3 x (by (clear * - hx; omega))⟩)
      · by_cases h : b = j
        · subst h
          rw [hR, run_elBody _ _ _ _ f1 f2 (by lia) (by lia), cur, piv, J41, J40,
            if_pos (Nat.lt_succ_self b)]
          unfold elimStep
          rw [if_pos ⟨hyes, hy⟩]
        · rw [hR, frame_elBody _ _ _ _ f2 (by lia) (by (clear * - h54 h; omega)), J1 b hb]
          have : (b < j + 1) = (b < j) := propext (by (clear * - h54 h; omega))
          simp only [this]
      · rw [hR, frame_elBody41 _ _ _ _ f2 (Or.inl rfl) (by lia), J40]
      · rw [hR, frame_elBody41 _ _ _ _ f2 (Or.inr rfl) (by lia), J41]
      · have := x2 j hj
        by_cases h : 40 ≤ x ∧ x < 47
        · have hx : x = 40 := by lia
          rw [hR, frame_elBody41 _ _ _ _ f2 (Or.inl hx) (by lia), Jfr x x1 x2]
        · rw [hR, frame_elBody _ _ _ _ f2 h this, Jfr x x1 x2])
  refine L.mono (fun m2 h => ?_) le_rfl
  obtain ⟨⟨J1, J40, J41, Jfr⟩, N2⟩ := h
  exact ⟨fun b hb => by rw [J1 b hb, if_pos hb], fun x x1 x2 => by
    rw [Jfr x x1 x2, fr1 x (by (clear * - x1; omega))], fun x hx => by rw [N2 x (by (clear * - hx; omega)), N1 x (by (clear * - hx; omega))]⟩

lemma elimStep_row (E : ℕ → ℕ → ℝ) (kk b : ℕ) : elimStep kk E kk b = E kk b := by
  unfold elimStep
  rw [if_neg (by lia)]

set_option maxHeartbeats 1000000 in
lemma elimP_spec (m0 : Mem) (hP : Par m n m0.N) (E0 : ℕ → ℕ → ℝ)
    (hE : ∀ a < n + n, ∀ b < n + n, m0.R (vE m n + a * (n + n) + b) = E0 a b) :
    H elimP m0 (fun m' =>
      (∀ a < n + n, ∀ b < n + n, m'.R (vE m n + a * (n + n) + b) = elim E0 n a b) ∧
      (∀ x, ¬(40 ≤ x ∧ x < 47) → x < vE m n → m'.R x = m0.R x) ∧
      ∀ x < 50, m'.N x = m0.N x) (n * ((n + n) * ((n + n) * 3))) := by
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10⟩ := order m n
  have L := H.forR (c := 50) (bnd := 3) (K := n) (r := (n + n) * ((n + n) * 3))
    (body := .seq (code [.load 40 ⟨27, 50, 9, 50⟩]) (forN 52 9 elRow))
    (fun K R => (∀ a < n + n, ∀ b < n + n, R (vE m n + a * (n + n) + b) = elim E0 K a b) ∧
      (∀ x, ¬(40 ≤ x ∧ x < 47) → x < vE m n → R x = m0.R x))
    (by decide) (by decide) m0 hP.i0 hP.i1 hP.i3 ⟨hE, fun _ _ _ => rfl⟩
    (fun kk hkk m1 hJ h50 hN => by
      obtain ⟨J1, Jfr⟩ := hJ
      have hP1 : Par m n m1.N := hP.congr (fun x hx _ _ => hN x (by (clear * - hx; omega)))
      have hkk2 : kk < n + n := by lia
      set E := elim E0 kk with hEdef
      have e0 : (Ad.val ⟨27, 50, 9, 50⟩ m1.N) = vE m n + kk * (n + n) + kk := by
        simp [Ad.val, hP1.i27, hP1.i9, h50]
      have S : H (code [.load 40 ⟨27, 50, 9, 50⟩]) m1 (fun m2 => m2.R 40 = E kk kk ∧
          (∀ x, x ≠ 40 → m2.R x = m1.R x) ∧ ∀ y < 100, m2.N y = m1.N y) 0 := by
        refine H.codeK (c := 0) (by simp [RI.ok, Ad.ok]) hP1.i0 hP1.i1 (by simp [cost, RI.cost])
          (by decide) (fun m' hR hN' => ⟨?_, fun x hx => ?_, hN'⟩)
        · rw [hR]
          simp only [run_cons, run_nil, RI.sem, e0, Function.update_self]
          exact J1 kk hkk2 kk hkk2
        · rw [hR]; simp only [run_cons, run_nil, RI.sem, Function.update_of_ne hx]
      refine (H.seq (r2 := (n + n) * ((n + n) * 3)) S (fun m2 h2 => ?_)).mono (fun _ h => h)
        (by (clear * - ; omega))
      obtain ⟨e40, fr2, N2⟩ := h2
      have hP2 : Par m n m2.N := hP1.congr (fun x hx _ _ => N2 x (by (clear * - hx; omega)))
      have R := H.forR (c := 52) (bnd := 9) (K := n + n) (r := (n + n) * 3) (body := elRow)
        (fun I R => (∀ a < n + n, ∀ b < n + n, R (vE m n + a * (n + n) + b)
            = if a < I then elimStep kk E a b else E a b) ∧
          R 40 = E kk kk ∧ (∀ x, ¬(40 ≤ x ∧ x < 47) → x < vE m n → R x = m2.R x))
        (by decide) (by decide) m2 hP2.i0 hP2.i1 hP2.i9
        ⟨fun a ha b hb => by rw [if_neg (by (clear * - ; omega)), fr2 _ (by lia), J1 a ha b hb], e40,
          fun _ _ _ => rfl⟩
        (fun i hi m3 hI h52 hN3 => by
          obtain ⟨I1, I40, Ifr⟩ := hI
          have hP3 : Par m n m3.N := hP2.congr (fun x hx _ _ => hN3 x (by (clear * - hx; omega)))
          have Q := elRow_spec m3 hP3 kk i hkk hi
            (by rw [hN3 50 (by decide), N2 50 (by decide), h50]) h52 E I40
            (fun b hb => by rw [I1 i hi b hb, if_neg (lt_irrefl i)])
            (fun b hb => by
              rw [I1 kk hkk2 b hb, elimStep_row, ite_self])
            (by rw [hP3.i0, hP3.i1]; exact Nat.one_pos)
          refine Q.mono (fun m4 h4 => ?_) le_rfl
          obtain ⟨Q1, Q2, Q3⟩ := h4
          refine ⟨⟨fun a ha b hb => ?_, ?_, fun x x1 x2 => ?_⟩, Q3⟩
          · by_cases h : a = i
            · subst h
              rw [Q1 b hb, if_pos (Nat.lt_succ_self a)]
            · rw [Q2 _ (by lia) (fun b' hb' e => by
                exact h (cell_inj (i := a) (i' := i) hb hb' (by (clear * - e; omega))).1), I1 a ha b hb]
              have : (a < i + 1) = (a < i) := propext (by (clear * - h52 h; omega))
              simp only [this]
          · rw [Q2 40 (by decide) (fun b _ => by lia), I40]
          · rw [Q2 x (by (clear * - x1; omega)) (fun b _ => by (clear * - h50 e0 x2; omega)), Ifr x x1 x2])
      refine R.mono (fun m3 h => ?_) le_rfl
      obtain ⟨⟨I1, I40, Ifr⟩, N3⟩ := h
      refine ⟨⟨fun a ha b hb => ?_, fun x x1 x2 => ?_⟩, fun x hx => by
        rw [N3 x (by (clear * - hx; omega)), N2 x (by omega)]⟩
      · rw [I1 a ha b hb, if_pos ha]; rfl
      · rw [Ifr x x1 x2, fr2 x (by (clear * - x1; omega)), Jfr x x1 x2])
  refine L.mono (fun m' h => ⟨h.1.1, h.1.2, h.2⟩) le_rfl

end VecBalPoly.Dev.D1P
end

section
set_option autoImplicit false
set_option linter.all false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace VecBalPoly.Dev.D1P

open VecBalPoly.Dev.RAM VecBalPoly.Dev.D1 VecBalPoly.Dev.Static VecBalPoly.Dev.C1 MatMulTimeLP
open Finset Matrix
open Classical

variable {m n : ℕ}

attribute [local irreducible] Ad.val

lemma outOrder (m n : ℕ) : 3 ≤ vL m n ∧ 100 ≤ vL m n + n + n * n + 0 + 100 ∧
    vB m n = vL m n + n + n * n + 100 ∧ vA m n = vB m n + 2 ∧ vx m n = vA m n + m * n ∧
    vx m n + n ≤ vP m n := by
  refine ⟨by unfold vL; lia, by lia, by simp only [vB], by simp only [vA], by simp only [vx], ?_⟩
  unfold vP vx vA vL; lia

/-! ### Output -/

def oHead : Stmt := code [.sub 40 26 11]

def oBranch : Stmt := .ite (.rlt 40 10) (code [.const 28 0]) (code [.add 28 40 10])

def oConst : List RI :=
  [.mul 41 28 28, .const 42 3, .mul 29 42 41, .add 35 16 16, .const 42 6, .mul 38 42 28]

def ogBody : List RI :=
  [.load 40 ⟨24, 0, 0, 50⟩, .div 41 40 25, .store ⟨24, 0, 0, 50⟩ 41, .mul 42 29 41,
    .load 43 ⟨12, 0, 0, 50⟩, .mul 44 35 43, .sub 45 42 44, .store ⟨31, 0, 0, 50⟩ 45]

def ohBody : List RI :=
  [.load 40 ⟨26, 50, 3, 52⟩, .div 41 40 25, .load 42 ⟨30, 50, 9, 52⟩, .sub 43 10 42,
    .div 44 43 25, .load 45 ⟨24, 0, 0, 50⟩, .load 46 ⟨24, 0, 0, 52⟩, .mul 47 45 46,
    .sub 48 44 47, .add 49 48 48, .add 50 41 49, .mul 51 29 50, .mul 52 38 45, .mul 53 52 46,
    .add 54 51 53, .store ⟨32, 50, 3, 52⟩ 54]

def odBody : List RI := [.load 55 ⟨32, 50, 3, 50⟩, .sub 56 55 35, .store ⟨32, 50, 3, 50⟩ 56]

def output : Stmt :=
  .seq oHead (.seq oBranch (.seq (code oConst) (.seq (forN 50 3 (code ogBody))
    (.seq (forN 50 3 (forN 52 3 (code ohBody))) (forN 50 3 (code odBody))))))

lemma run_ogBody (N : ℕ → ℕ) (R : ℕ → ℝ) (a1 a2 a3 : ℕ) (e1 : Ad.val ⟨24, 0, 0, 50⟩ N = a1)
    (e2 : Ad.val ⟨12, 0, 0, 50⟩ N = a2) (e3 : Ad.val ⟨31, 0, 0, 50⟩ N = a3)
    (q1 : 100 ≤ a1) (q2 : 100 ≤ a2) (q3 : 64 ≤ a3) (d1 : a1 ≠ a2) (d2 : a1 ≠ a3) :
    run N ogBody R a1 = R a1 / R 25 ∧
    run N ogBody R a3 = R 29 * (R a1 / R 25) - R 35 * R a2 := by
  constructor
  all_goals
    unfold ogBody
    repeat
      rw [run_cons]
      try simp (disch := omega) only [RI.sem, e1, e2, e3, Function.update_self,
        Function.update_of_ne]
    rw [run_nil]
    try simp (disch := omega) only [Function.update_self, Function.update_of_ne]

lemma frame_ogBody (N : ℕ → ℕ) (R : ℕ → ℝ) (a1 a3 x : ℕ) (e1 : Ad.val ⟨24, 0, 0, 50⟩ N = a1)
    (e3 : Ad.val ⟨31, 0, 0, 50⟩ N = a3)
    (h : ¬(40 ≤ x ∧ x < 57)) (h1 : x ≠ a1) (h3 : x ≠ a3) : run N ogBody R x = R x := by
  refine run_frame _ _ _ _ (fun y hy => ?_)
  simp [ogBody] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [RI.dst, e1, e3] <;> lia

lemma run_ohBody (N : ℕ → ℕ) (R : ℕ → ℝ) (a1 a2 a3 a4 a5 : ℕ)
    (e1 : Ad.val ⟨26, 50, 3, 52⟩ N = a1) (e2 : Ad.val ⟨30, 50, 9, 52⟩ N = a2)
    (e3 : Ad.val ⟨24, 0, 0, 50⟩ N = a3) (e4 : Ad.val ⟨24, 0, 0, 52⟩ N = a4)
    (e5 : Ad.val ⟨32, 50, 3, 52⟩ N = a5) (q1 : 100 ≤ a1) (q2 : 100 ≤ a2) (q3 : 100 ≤ a3)
    (q4 : 100 ≤ a4) (q5 : 64 ≤ a5) :
    run N ohBody R a5
      = R 29 * (R a1 / R 25 + (((R 10 - R a2) / R 25 - R a3 * R a4)
          + ((R 10 - R a2) / R 25 - R a3 * R a4))) + R 38 * R a3 * R a4 := by
  unfold ohBody
  repeat
    rw [run_cons]
    try simp (disch := omega) only [RI.sem, e1, e2, e3, e4, e5, Function.update_self,
      Function.update_of_ne]
  rw [run_nil]
  try simp (disch := omega) only [Function.update_self, Function.update_of_ne]

lemma frame_ohBody (N : ℕ → ℕ) (R : ℕ → ℝ) (a5 x : ℕ) (e5 : Ad.val ⟨32, 50, 3, 52⟩ N = a5)
    (h : ¬(40 ≤ x ∧ x < 57)) (hne : x ≠ a5) : run N ohBody R x = R x := by
  refine run_frame _ _ _ _ (fun y hy => ?_)
  simp [ohBody] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl <;> simp only [RI.dst, e5] <;> lia

lemma run_odBody (N : ℕ → ℕ) (R : ℕ → ℝ) (a : ℕ) (e : Ad.val ⟨32, 50, 3, 50⟩ N = a)
    (q : 64 ≤ a) : run N odBody R a = R a - R 35 := by
  unfold odBody
  repeat
    rw [run_cons]
    try simp (disch := omega) only [RI.sem, e, Function.update_self, Function.update_of_ne]
  rw [run_nil]
  try simp (disch := omega) only [Function.update_self, Function.update_of_ne]

lemma frame_odBody (N : ℕ → ℕ) (R : ℕ → ℝ) (a x : ℕ) (e : Ad.val ⟨32, 50, 3, 50⟩ N = a)
    (h : ¬(40 ≤ x ∧ x < 57)) (hne : x ≠ a) : run N odBody R x = R x := by
  refine run_frame _ _ _ _ (fun y hy => ?_)
  simp [odBody] at hy
  rcases hy with rfl | rfl | rfl <;> simp only [RI.dst, e] <;> lia

/-- The output formulas. -/
noncomputable def gO (eta lv Nv : ℝ) (g x : Fin n → ℝ) (j : Fin n) : ℝ :=
  3 * max (lv - 1) 0 ^ 2 * (g j / Nv) - 2 * eta * x j

noncomputable def hO (eta lv Nv : ℝ) (g : Fin n → ℝ) (S : Fin n → Fin n → ℝ) (E : ℕ → ℕ → ℝ)
    (j l : Fin n) : ℝ :=
  3 * max (lv - 1) 0 ^ 2 * (S j l / Nv
      + 2 * ((-E (n + j) (n + l)) / Nv - (g j / Nv) * (g l / Nv)))
    + 6 * max (lv - 1) 0 * (g j / Nv) * (g l / Nv) - (if j = l then 2 * eta else 0)

set_option maxHeartbeats 2000000 in
lemma output_spec (m0 : Mem) (hP : Par m n m0.N) (g10 : m0.R 10 = 0) (g11 : m0.R 11 = 1)
    (etav lv Nv : ℝ) (h16 : m0.R 16 = etav) (h25 : m0.R 25 = Nv) (h26 : m0.R 26 = lv)
    (g x : Fin n → ℝ) (S : Fin n → Fin n → ℝ) (E : ℕ → ℕ → ℝ)
    (hg : ∀ j : Fin n, m0.R (vg m n + j) = g j) (hx : ∀ j : Fin n, m0.R (vx m n + j) = x j)
    (hS : ∀ j l : Fin n, m0.R (vS m n + j * n + l) = S j l)
    (hE : ∀ a < n + n, ∀ b < n + n, m0.R (vE m n + a * (n + n) + b) = E a b)
    (h64 : 64 ≤ vL m n) :
    H output m0 (fun m' => (∀ j : Fin n, m'.R (vL m n + j) = gO etav lv Nv g x j) ∧
      (∀ j l : Fin n, m'.R (vL m n + n + j * n + l) = hO etav lv Nv g S E j l))
      (11 * (n * n) + 5 * n + 12) := by
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10⟩ := order m n
  obtain ⟨p1, _, p3, p4, p5, p6⟩ := outOrder m n
  obtain ⟨c1, c2, c3⟩ := vE_cells m n
  have hvL : 100 ≤ vB m n := vB_ge m n
  set mm := max (lv - 1) 0 with hmm
  have A1 : H oHead m0 (fun m1 => m1.R 40 = lv - 1 ∧ (∀ y, y ≠ 40 → m1.R y = m0.R y) ∧
      ∀ y < 100, m1.N y = m0.N y) 1 := by
    refine H.codeK (c := 0) (by simp [RI.ok]) hP.i0 hP.i1 (by simp [cost, RI.cost]) (by decide)
      (fun m' hR hN => ⟨?_, fun y hy => ?_, hN⟩)
    · rw [hR]; simp only [run_cons, run_nil, RI.sem, Function.update_self, h26, g11]
    · rw [hR]; simp only [run_cons, run_nil, RI.sem, Function.update_of_ne hy]
  unfold output
  refine (H.seq (r2 := 11 * (n * n) + 5 * n + 11) A1 (fun m1 h1 => ?_)).mono (fun _ h => h)
    (by (clear * - ; omega))
  obtain ⟨e40, fr1, N1⟩ := h1
  have hP1 : Par m n m1.N := hP.congr (fun x hx _ _ => N1 x (by (clear * - hx; omega)))
  have A2 : H oBranch m1 (fun m2 => m2.R 28 = mm ∧ (∀ y, y ≠ 28 → m2.R y = m1.R y) ∧
      ∀ y < 100, m2.N y = m1.N y) 2 := by
    unfold oBranch
    refine (H.ite (r := 1) ?_ ?_).mono (fun _ h => h) (by simp [Cond.cost])
    · intro hc
      simp only [Cond.holds, e40, fr1 10 (by decide), g10] at hc
      refine H.codeK (c := 0) (by simp [RI.ok]) hP1.i0 hP1.i1 (by simp [cost, RI.cost]) (by decide)
        (fun m' hR hN => ⟨?_, fun y hy => ?_, hN⟩)
      · rw [hR]
        simp only [run_cons, run_nil, RI.sem, Function.update_self]
        rw [hmm, max_eq_right hc.le]; simp
      · rw [hR]; simp only [run_cons, run_nil, RI.sem, Function.update_of_ne hy]
    · intro hc
      simp only [Cond.holds, e40, fr1 10 (by decide), g10, not_lt] at hc
      refine H.codeK (c := 0) (by simp [RI.ok]) hP1.i0 hP1.i1 (by simp [cost, RI.cost]) (by decide)
        (fun m' hR hN => ⟨⟨?_, fun y hy => ?_, hN⟩, by
          rw [hN 0 (by decide), hN 1 (by decide), hP1.i0, hP1.i1]; exact Nat.one_pos⟩)
      · rw [hR]
        simp only [run_cons, run_nil, RI.sem, Function.update_self, e40, fr1 10 (by decide), g10,
          add_zero]
        rw [hmm, max_eq_left hc]
      · rw [hR]; simp only [run_cons, run_nil, RI.sem, Function.update_of_ne hy]
  refine (H.seq (r2 := 11 * (n * n) + 5 * n + 9) A2 (fun m2 h2 => ?_)).mono (fun _ h => h)
    (by (clear * - ; omega))
  obtain ⟨e28, fr2, N2⟩ := h2
  have hP2 : Par m n m2.N := hP1.congr (fun x hx _ _ => N2 x (by omega))
  have f16 : m2.R 16 = etav := by rw [fr2 16 (by decide), fr1 16 (by decide), h16]
  have A3 : H (code oConst) m2 (fun m3 => m3.R 29 = 3 * mm ^ 2 ∧ m3.R 35 = 2 * etav ∧
      m3.R 38 = 6 * mm ∧ (∀ y, ¬(y = 29 ∨ y = 35 ∨ y = 38 ∨ y = 41 ∨ y = 42) → m3.R y = m2.R y) ∧
      ∀ y < 100, m3.N y = m2.N y) 4 := by
    refine H.codeK (c := 0) (by simp [oConst, RI.ok]) hP2.i0 hP2.i1
      (by simp [oConst, cost, RI.cost]) (by decide)
      (fun m' hR hN => ⟨?_, ?_, ?_, fun y hy => ?_, hN⟩)
    · rw [hR]; simp [oConst, run_cons, run_nil, RI.sem, Function.update_apply, e28, f16]; ring
    · rw [hR]; simp [oConst, run_cons, run_nil, RI.sem, Function.update_apply, e28, f16]; ring
    · rw [hR]; simp [oConst, run_cons, run_nil, RI.sem, Function.update_apply, e28, f16]
    · rw [hR]
      refine run_frame _ _ _ _ (fun z hz => ?_)
      simp [oConst] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [RI.dst] <;> (clear * - hy; omega)
  refine (H.seq (r2 := 11 * (n * n) + 5 * n + 5) A3 (fun m3 h3 => ?_)).mono (fun _ h => h)
    (by (clear * - ; omega))
  obtain ⟨e29, e35, e38, fr3, N3⟩ := h3
  have hP3 : Par m n m3.N := hP2.congr (fun x hx _ _ => N3 x (by omega))
  have low3 : ∀ y, 100 ≤ y ∨ y = 10 ∨ y = 25 → m3.R y = m0.R y := fun y hy => by
    rw [fr3 y (by (clear * - hy; omega)), fr2 y (by (clear * - hy; omega)), fr1 y (by (clear * - hy; omega))]
  -- the gradient
  have hL : vL m n + n + n * n + 100 ≤ vA m n := by lia
  have L1 := H.forR (c := 50) (bnd := 3) (K := n) (r := 4) (body := code ogBody)
    (fun K R => (∀ j : Fin n, R (vg m n + j) = if (j : ℕ) < K then g j / Nv else g j) ∧
      (∀ j : Fin n, (j : ℕ) < K → R (vL m n + j) = gO etav lv Nv g x j) ∧
      (∀ y, ¬(40 ≤ y ∧ y < 57) → ¬(vg m n ≤ y ∧ y < vg m n + n) → ¬(vL m n ≤ y ∧ y < vL m n + n) →
        R y = m3.R y))
    (by decide) (by decide) m3 hP3.i0 hP3.i1 hP3.i3
    ⟨fun j => by rw [if_neg (by (clear * - ; omega)), low3 _ (by lia), hg],
      fun j hj => absurd hj (Nat.not_lt_zero _), fun _ _ _ _ => rfl⟩
    (fun j hj m4 hJ h50 hN => by
      obtain ⟨J1, J2, J3⟩ := hJ
      have hP4 : Par m n m4.N := hP3.congr (fun x hx _ _ => hN x (by omega))
      obtain ⟨jf, hjf⟩ : ∃ jf : Fin n, (jf : ℕ) = j := ⟨⟨j, hj⟩, rfl⟩
      have e1 : (Ad.val ⟨24, 0, 0, 50⟩ m4.N) = vg m n + j := by
        simp [Ad.val, hP4.i0, hP4.i24, h50]
      have e2 : (Ad.val ⟨12, 0, 0, 50⟩ m4.N) = vx m n + j := by
        simp [Ad.val, hP4.i0, hP4.i12, h50]
      have e3 : (Ad.val ⟨31, 0, 0, 50⟩ m4.N) = vL m n + j := by
        simp [Ad.val, hP4.i0, hP4.i31, h50]
      have v1 : m4.R (vg m n + j) = g jf := by
        rw [← hjf]; rw [J1 jf, if_neg (by (clear * - h50 hjf; omega))]
      have v2 : m4.R (vx m n + j) = x jf := by
        rw [J3 _ (by lia) (by lia) (by lia), low3 _ (by lia), ← hjf, hx]
      have v25 : m4.R 25 = Nv := by
        rw [J3 _ (by decide) (by lia) (by lia), low3 _ (by decide), h25]
      have v29 : m4.R 29 = 3 * mm ^ 2 := by
        rw [J3 _ (by decide) (by lia) (by lia), e29]
      have v35 : m4.R 35 = 2 * etav := by
        rw [J3 _ (by decide) (by lia) (by lia), e35]
      refine H.codeK (c := 0) (by simp [ogBody, RI.ok, Ad.ok]) hP4.i0 hP4.i1
        (by simp [ogBody, cost, RI.cost]) (by decide)
        (fun m5 hR hN5 => ⟨⟨fun j' => ?_, fun j' hj' => ?_, fun y y1 y2 y3 => ?_⟩,
          fun x hx => hN5 x (by omega)⟩)
      all_goals
        have G := run_ogBody m4.N m4.R _ _ _ e1 e2 e3 (by lia) (by lia) (by lia)
          (by lia) (by lia)
        rw [← hR] at G
      · have hj' := j'.isLt
        by_cases h : j' = jf
        · subst h
          rw [if_pos (by (clear * - h50 hjf; omega)), hjf, G.1, v1, v25]
        · have hne : (j' : ℕ) ≠ j := fun e => h (Fin.ext (by (clear * - h50 hjf e; omega)))
          rw [hR, frame_ogBody _ _ _ _ _ e1 e3 (by lia) (by (clear * - h50 hjf hne; omega)) (by lia), J1]
          have : ((j' : ℕ) < j + 1) = ((j' : ℕ) < j) := propext (by (clear * - h50 hjf hne; omega))
          simp only [this]
      · have hjn := j'.isLt
        by_cases h : j' = jf
        · subst h
          rw [hjf, G.2, v1, v2, v25, v29, v35]
          rfl
        · have hne : (j' : ℕ) ≠ j := fun e => h (Fin.ext (by lia))
          rw [hR, frame_ogBody _ _ _ _ _ e1 e3 (by lia) (by lia) (by lia),
            J2 j' (by lia)]
      · rw [hR, frame_ogBody _ _ _ _ _ e1 e3 y1 (by lia) (by lia), J3 y y1 y2 y3])
  refine (H.seq (r2 := 11 * (n * n) + n) L1 (fun m4 h4 => ?_)).mono (fun _ h => h) (by omega)
  obtain ⟨⟨J1, J2, J3⟩, N4⟩ := h4
  have hP4 : Par m n m4.N := hP3.congr (fun x hx _ _ => N4 x (by omega))
  have gv4 : ∀ j : Fin n, m4.R (vg m n + j) = g j / Nv := fun j => by rw [J1, if_pos j.isLt]
  have far4 : ∀ y, vK m n ≤ y → m4.R y = m0.R y := fun y hy => by
    rw [J3 _ (by lia) (by (clear * - o4 o5 o6 o7 o8 o9 o10 c2 hy; omega)) (by lia), low3 _ (by lia)]
  have reg4 : ∀ y, y = 10 ∨ y = 25 → m4.R y = m0.R y := fun y hy => by
    rw [J3 _ (by omega) (by lia) (by lia), low3 _ (by (clear * - hy; omega))]
  have f29 : m4.R 29 = 3 * mm ^ 2 := by rw [J3 _ (by decide) (by lia) (by lia), e29]
  have f35 : m4.R 35 = 2 * etav := by rw [J3 _ (by decide) (by lia) (by lia), e35]
  have f38 : m4.R 38 = 6 * mm := by rw [J3 _ (by decide) (by lia) (by lia), e38]
  -- the Hessian
  set hval : ℕ → ℕ → ℝ := fun j l => m4.R 29 * (m4.R (vS m n + j * n + l) / m4.R 25
      + (((m4.R 10 - m4.R (vE m n + n * (n + n) + n + j * (n + n) + l)) / m4.R 25
            - m4.R (vg m n + j) * m4.R (vg m n + l))
          + ((m4.R 10 - m4.R (vE m n + n * (n + n) + n + j * (n + n) + l)) / m4.R 25
            - m4.R (vg m n + j) * m4.R (vg m n + l))))
      + m4.R 38 * m4.R (vg m n + j) * m4.R (vg m n + l) with hhval
  have Ecell : ∀ j < n, ∀ l < n, vE m n + n * (n + n) + n + j * (n + n) + l
      = vE m n + (n + j) * (n + n) + (n + l) := fun j _ l _ => by
    rw [Nat.add_mul]; (clear * - ; omega)
  have L2 := H.map2 (ci := 50) (cj := 52) (bi := 3) (bj := 3) (K := n) (L := n) (r := 11)
    (body := code ohBody) (fun j l => vL m n + n + j * n + l) hval (fun y => 40 ≤ y ∧ y < 57)
    (by decide) (by decide) (by decide) (by decide) m4 hP4.i0 hP4.i1 hP4.i3 hP4.i3
    (fun a _ c hc a' _ c' hc' e => cell_inj hc hc' (by (clear * - e; omega))) (fun _ _ _ _ => by lia)
    (fun j hj l hl m5 h50 h52 hN fr => by
      have hjl := cell_lt hj hl
      have e1 : (Ad.val ⟨26, 50, 3, 52⟩ m5.N) = vS m n + j * n + l := by
        simp [Ad.val, hN 26 (by decide), hN 3 (by decide), hP4.i26, hP4.i3, h50, h52]
      have e2 : (Ad.val ⟨30, 50, 9, 52⟩ m5.N)
          = vE m n + n * (n + n) + n + j * (n + n) + l := by
        simp [Ad.val, hN 30 (by decide), hN 9 (by decide), hP4.i30, hP4.i9, h50, h52, c3]
      have e3 : (Ad.val ⟨24, 0, 0, 50⟩ m5.N) = vg m n + j := by
        simp [Ad.val, hN 0 (by decide), hN 24 (by decide), hP4.i0, hP4.i24, h50]
      have e4 : (Ad.val ⟨24, 0, 0, 52⟩ m5.N) = vg m n + l := by
        simp [Ad.val, hN 0 (by decide), hN 24 (by decide), hP4.i0, hP4.i24, h52]
      have e5 : (Ad.val ⟨32, 50, 3, 52⟩ m5.N) = vL m n + n + j * n + l := by
        simp [Ad.val, hN 32 (by decide), hN 3 (by decide), hP4.i32, hP4.i3, h50, h52]
      have keep : ∀ y, ¬(40 ≤ y ∧ y < 57) → ¬(vL m n + n ≤ y ∧ y < vL m n + n + n * n) →
          m5.R y = m4.R y := fun y u v => fr y u (fun a' ha' c' hc' _ => by
        have := cell_lt ha' hc'
        lia)
      refine H.codeK (c := 0) (by simp [ohBody, RI.ok, Ad.ok]) (by rw [hN 0 (by decide), hP4.i0])
        (by rw [hN 1 (by decide), hP4.i1]) (by simp [ohBody, cost, RI.cost]) (by decide)
        (fun m6 hR hN6 => ⟨?_, fun y hy hne => ?_, fun x hx => hN6 x (by omega)⟩)
      · rw [hR, run_ohBody _ _ _ _ _ _ _ e1 e2 e3 e4 e5 (by lia) (by lia) (by lia)
          (by lia) (by lia)]
        simp only [hhval]
        rw [keep 29 (by decide) (by lia), keep (vS m n + j * n + l) (by lia) (by lia),
          keep 25 (by decide) (by lia), keep 10 (by decide) (by lia),
          keep (vE m n + n * (n + n) + n + j * (n + n) + l) (by lia) (by lia),
          keep (vg m n + j) (by lia) (by lia), keep (vg m n + l) (by lia) (by lia),
          keep 38 (by decide) (by lia)]
      · rw [hR, frame_ohBody _ _ _ _ e5 hy hne])
  refine (H.seq (r2 := n) L2 (fun m5 h5 => ?_)).mono (fun _ h => h) (by
    have : n * (n * 11) = 11 * (n * n) := by ring
    (clear * - o9 o10 c2 this; omega))
  obtain ⟨v5, fr5, N5⟩ := h5
  have hP5 : Par m n m5.N := hP4.congr (fun x hx _ _ => N5 x (by omega))
  have keep5 : ∀ y, ¬(40 ≤ y ∧ y < 57) → ¬(vL m n + n ≤ y ∧ y < vL m n + n + n * n) →
      m5.R y = m4.R y := fun y u v => fr5 y u (fun a' ha' c' hc' => by
    have := cell_lt ha' hc'
    lia)
  have L3 := H.map1 (c := 50) (bnd := 3) (K := n) (r := 1) (body := code odBody)
    (fun j => vL m n + n + j * n + j) (fun j => m5.R (vL m n + n + j * n + j) - m5.R 35)
    (fun y => 40 ≤ y ∧ y < 57) (by decide) (by decide) m5 hP5.i0 hP5.i1 hP5.i3
    (fun a ha c hc e => (cell_inj ha hc (by omega)).1) (fun _ _ => by lia)
    (fun j hj m6 h50 hN fr => by
      have hjj := cell_lt hj hj
      have e5 : (Ad.val ⟨32, 50, 3, 50⟩ m6.N) = vL m n + n + j * n + j := by
        simp [Ad.val, hN 32 (by decide), hN 3 (by decide), hP5.i32, hP5.i3, h50]
      have u35 : m6.R 35 = m5.R 35 := fr 35 (by decide) (fun a' _ => by lia)
      have u : m6.R (vL m n + n + j * n + j) = m5.R (vL m n + n + j * n + j) :=
        fr _ (by lia) (fun a' h e => by
          have := (cell_inj (i := j) (i' := a') hj (h.trans hj) (by (clear * - h50 e; omega))).1
          lia)
      refine H.codeK (c := 0) (by simp [odBody, RI.ok, Ad.ok]) (by rw [hN 0 (by decide), hP5.i0])
        (by rw [hN 1 (by decide), hP5.i1]) (by simp [odBody, cost, RI.cost]) (by decide)
        (fun m7 hR hN7 => ⟨?_, fun y hy hne => ?_, fun x hx => hN7 x (by omega)⟩)
      · rw [hR, run_odBody _ _ _ e5 (by lia), u, u35]
      · rw [hR, frame_odBody _ _ _ _ e5 hy hne])
  refine L3.mono (fun m6 h6 => ?_) (by omega)
  obtain ⟨v6, fr6, N6⟩ := h6
  refine ⟨fun j => ?_, fun j l => ?_⟩
  · have := j.isLt
    rw [fr6 _ (by lia) (fun a' ha' => by lia), keep5 _ (by lia) (by lia),
      J2 j j.isLt]
  · have hjl := cell_lt j.isLt l.isLt
    have w35 : m5.R 35 = 2 * etav := by rw [keep5 35 (by decide) (by lia), f35]
    have base : m5.R (vL m n + n + j * n + l) = hval j l := v5 j j.isLt l l.isLt
    have hh : hval j l = 3 * mm ^ 2 * (S j l / Nv
        + 2 * ((-E (n + j) (n + l)) / Nv - (g j / Nv) * (g l / Nv)))
        + 6 * mm * (g j / Nv) * (g l / Nv) := by
      have a1 : m4.R (vS m n + j * n + l) = S j l := by
        rw [far4 _ (by (clear * - o9 o10 c2 hjl; omega)), hS]
      have a2 : m4.R (vE m n + n * (n + n) + n + j * (n + n) + l) = E (n + j) (n + l) := by
        have hj := j.isLt
        have hl := l.isLt
        rw [far4 _ (by (clear * - o4 o5 o6 o7 o8 o9 o10 c1 c2 c3 hjl; omega)), Ecell j hj l hl]
        exact hE (n + j) (by lia) (n + l) (by lia)
      simp only [hhval]
      rw [a1, a2, f29, f38, reg4 25 (by decide), reg4 10 (by decide), h25, g10, gv4, gv4]
      ring
    unfold hO
    rw [← hmm]
    by_cases h : j = l
    · subst h
      rw [v6 j j.isLt, base, w35, hh, if_pos rfl]
    · rw [if_neg h, sub_zero, fr6 _ (by (clear * - h64 o4 o5 o6 o7 o8 o9 o10 p3 p4 p5 c1 c2 c3; omega)) (fun a' ha' e => ?_), base, hh]
      obtain ⟨u, v⟩ := cell_inj (i := j) (i' := a') l.isLt ha' (by lia)
      exact h (Fin.ext (by lia))

end VecBalPoly.Dev.D1P
end

section
set_option autoImplicit false
set_option linter.all false

namespace VecBalPoly.Dev.D1P

open VecBalPoly.Dev.RAM VecBalPoly.Dev.D1 VecBalPoly.Dev.Static VecBalPoly.Dev.C1 MatMulTimeLP
open Finset Matrix
open Classical

variable {m n : ℕ}

/-! ### The input list -/

lemma length_vecToList (v : Fin n → ℝ) : (vecToList v).length = n := by simp [vecToList]

lemma matToList_succ {a b : ℕ} (M : Matrix (Fin (a + 1)) (Fin b) ℝ) :
    matToList M = vecToList (M 0) ++ matToList (fun i => M i.succ) := by
  unfold matToList
  rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]

lemma length_matToList {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) :
    (matToList M).length = a * b := by
  induction a with
  | zero => simp [matToList]
  | succ a ih =>
      rw [matToList_succ, List.length_append, length_vecToList, ih (fun i => M i.succ)]
      ring

lemma get_vec (v : Fin n → ℝ) (j : Fin n) : (vecToList v).getD j 0 = v j := by
  rw [List.getD_eq_getElem _ _ (by rw [length_vecToList]; exact j.isLt)]
  simp [vecToList]

lemma get_mat {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) (i : Fin a) (j : Fin b) :
    (matToList M).getD (i * b + j) 0 = M i j := by
  induction a with
  | zero => exact i.elim0
  | succ a ih =>
      rw [matToList_succ]
      refine Fin.cases ?_ (fun i' => ?_) i
      · rw [Fin.val_zero, Nat.zero_mul, Nat.zero_add,
          List.getD_append _ _ _ _ (by rw [length_vecToList]; exact j.isLt), get_vec]
      · rw [List.getD_append_right _ _ _ _ (by
          rw [length_vecToList, Fin.val_succ, Nat.succ_mul]; lia), length_vecToList,
          show (i'.succ : ℕ) * b + j - b = i' * b + j by
            rw [Fin.val_succ, Nat.succ_mul]; omega]
        exact ih (fun i => M i.succ) i'

/-- Read a block which follows `pre`. -/
lemma get_mid (pre blk suf : List ℝ) (o a : ℕ) (ho : pre.length = o) (ha : a < blk.length) :
    (pre ++ blk ++ suf).getD (o + a) 0 = blk.getD a 0 := by
  rw [List.getD_append _ _ _ _ (by rw [List.length_append]; lia),
    List.getD_append_right _ _ _ _ (by lia), show o + a - pre.length = a by lia]

noncomputable def inputL (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (ε : ℝ) : List ℝ :=
  stateLayout A st ++ [ε]

section Input

variable (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (ε : ℝ)

lemma in_split : inputL A st ε
    = [(m : ℝ), (n : ℝ)] ++ matToList A ++ vecToList st.x
      ++ vecToList (fun j => if j ∈ st.V then (1 : ℝ) else 0)
      ++ matToList (Matrix.of fun i j => if j ∈ st.T i then (1 : ℝ) else 0) ++ vecToList st.c
      ++ vecToList st.r ++ [ε] := rfl

lemma length_inputL : (inputL A st ε).length = vL m n := by
  rw [in_split]
  simp only [List.length_append, length_matToList, length_vecToList, List.length_cons,
    List.length_nil, vL]
  ring

lemma in_m : (inputL A st ε).getD 0 0 = (m : ℝ) := by simp [inputL, stateLayout, layout]

lemma in_n : (inputL A st ε).getD 1 0 = (n : ℝ) := by simp [inputL, stateLayout, layout]

lemma in_A (i : Fin m) (j : Fin n) :
    (inputL A st ε).getD (2 + (i * n + j)) 0 = A i j := by
  have h := cell_lt i.isLt j.isLt
  rw [in_split]
  simp only [List.append_assoc]
  rw [← List.append_assoc [(m : ℝ), (n : ℝ)],
    get_mid _ (matToList A) _ 2 _ rfl (by rw [length_matToList]; exact h), get_mat]

lemma in_x (j : Fin n) : (inputL A st ε).getD (2 + m * n + j) 0 = st.x j := by
  rw [in_split]
  simp only [List.append_assoc]
  rw [← List.append_assoc [(m : ℝ), (n : ℝ)], ← List.append_assoc (_ ++ matToList A),
    get_mid _ (vecToList st.x) _ (2 + m * n) _ (by
      simp only [List.length_append, length_matToList, List.length_cons, List.length_nil])
      (by rw [length_vecToList]; exact j.isLt), get_vec]

lemma in_V (j : Fin n) :
    (inputL A st ε).getD (2 + m * n + n + j) 0 = if j ∈ st.V then 1 else 0 := by
  rw [in_split]
  simp only [List.append_assoc]
  rw [← List.append_assoc [(m : ℝ), (n : ℝ)], ← List.append_assoc (_ ++ matToList A),
    ← List.append_assoc (_ ++ matToList A ++ vecToList st.x),
    get_mid _ (vecToList (fun j => if j ∈ st.V then (1 : ℝ) else 0)) _ (2 + m * n + n) _ (by
      simp only [List.length_append, length_matToList, length_vecToList, List.length_cons,
        List.length_nil])
      (by rw [length_vecToList]; exact j.isLt), get_vec]

lemma in_T (i : Fin m) (j : Fin n) :
    (inputL A st ε).getD (2 + m * n + n + n + (i * n + j)) 0
      = if j ∈ st.T i then 1 else 0 := by
  have h := cell_lt i.isLt j.isLt
  rw [in_split]
  simp only [List.append_assoc]
  rw [← List.append_assoc [(m : ℝ), (n : ℝ)], ← List.append_assoc (_ ++ matToList A),
    ← List.append_assoc (_ ++ matToList A ++ vecToList st.x),
    ← List.append_assoc (_ ++ matToList A ++ vecToList st.x ++ _),
    get_mid _ (matToList (Matrix.of fun i j => if j ∈ st.T i then (1 : ℝ) else 0)) _
      (2 + m * n + n + n) _
      (by simp only [List.length_append, length_matToList, length_vecToList, List.length_cons,
        List.length_nil])
      (by rw [length_matToList]; exact h), get_mat, Matrix.of_apply]

lemma in_c (i : Fin m) :
    (inputL A st ε).getD (2 + m * n + n + n + m * n + i) 0 = st.c i := by
  rw [in_split]
  simp only [List.append_assoc]
  rw [← List.append_assoc [(m : ℝ), (n : ℝ)], ← List.append_assoc (_ ++ matToList A),
    ← List.append_assoc (_ ++ matToList A ++ vecToList st.x),
    ← List.append_assoc (_ ++ matToList A ++ vecToList st.x ++ _),
    ← List.append_assoc (_ ++ matToList A ++ vecToList st.x ++ _ ++ _),
    get_mid _ (vecToList st.c) _ (2 + m * n + n + n + m * n) _
      (by simp only [List.length_append, length_matToList, length_vecToList, List.length_cons,
        List.length_nil])
      (by rw [length_vecToList]; exact i.isLt), get_vec]

lemma in_r (i : Fin m) :
    (inputL A st ε).getD (2 + m * n + n + n + m * n + m + i) 0 = st.r i := by
  rw [in_split]
  simp only [List.append_assoc]
  rw [← List.append_assoc [(m : ℝ), (n : ℝ)], ← List.append_assoc (_ ++ matToList A),
    ← List.append_assoc (_ ++ matToList A ++ vecToList st.x),
    ← List.append_assoc (_ ++ matToList A ++ vecToList st.x ++ _),
    ← List.append_assoc (_ ++ matToList A ++ vecToList st.x ++ _ ++ _),
    ← List.append_assoc (_ ++ matToList A ++ vecToList st.x ++ _ ++ _ ++ _),
    get_mid _ (vecToList st.r) _ (2 + m * n + n + n + m * n + m) _
      (by simp only [List.length_append, length_matToList, length_vecToList, List.length_cons,
        List.length_nil])
      (by rw [length_vecToList]; exact i.isLt), get_vec]

lemma in_eps : (inputL A st ε).getD (2 + m * n + n + n + m * n + m + m) 0 = ε := by
  rw [in_split, List.getD_append_right _ _ _ _ (by
    simp only [List.length_append, length_matToList, length_vecToList, List.length_cons,
      List.length_nil]
    lia)]
  have : ∀ x, x = 0 → ([ε] : List ℝ).getD x 0 = ε := fun x hx => by rw [hx]; rfl
  apply this
  simp only [List.length_append, length_matToList, length_vecToList, List.length_cons,
    List.length_nil]
  lia

end Input

/-! ### The program -/

def prog1 : Stmt :=
  .seq decode (.seq setup (.seq consts (.seq zeroM (.seq pass1 (.seq addV (.seq power
    (.seq pass2 (.seq esetup (.seq elimP output)))))))))

noncomputable def total (m n k : ℕ) : ℕ :=
  (10 * (m + n) + 30) + (m + n + 2 * k + 20) + m * (3 * (n * n) + 25 * n + 2 * k + 70)
    + 3 * (n * n) + ((128 * n * k) * (n * (2 * n)) + n * (2 * n) + 4 * n + 1)
    + m * (11 * (n * n) + 40 * n + 2 * k + 70) + (n * (n * 3) + n)
    + n * ((n + n) * ((n + n) * 3)) + (11 * (n * n) + 5 * n + 12)

set_option maxHeartbeats 2000000 in
/-- The program computes `gout` and `Hout` of `D1Err`. -/
lemma prog1_spec (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (ε : ℝ) (hm : 1 ≤ m) (hn : 17 ≤ n)
    (hε : 0 < ε) :
    ∃ k : ℕ, 2 ^ 39 * (m : ℝ) * (n : ℝ) ^ 6 / ε ≤ 2 ^ k ∧
      (k = 0 ∨ (2 : ℝ) ^ (k - 1) < 2 ^ 39 * (m : ℝ) * (n : ℝ) ^ 6 / ε) ∧
      H prog1 ⟨fun i => (inputL A st ε).getD i 0, fun _ => 0⟩ (fun m' =>
        (∀ j : Fin n, m'.R (vL m n + j) = gout A st k j) ∧
        ∀ sol : Fin n → Fin n → ℝ, (∀ j a, ∑ c, Zn A st k a c * sol j c = Yn A st k a j) →
          (∀ a : Fin n → ℝ, a ≠ 0 → 0 < ∑ i, a i * ∑ j, Zn A st k i j * a j) →
          ∀ j l : Fin n, m'.R (vL m n + n + j * n + l)
            = Hout A st k (∑ a, Yn A st k a j * sol l a) j l) (total m n k) := by
  set m0 : Mem := ⟨fun i => (inputL A st ε).getD i 0, fun _ => 0⟩ with hm0
  have hvB := vB_ge m n
  have h64 : 64 ≤ vL m n := by
    unfold vL
    have : 17 ≤ m * n := le_trans hn (Nat.le_mul_of_pos_left n (by lia))
    lia
  have D := decode_spec m n hm (by lia) m0 (in_m A st ε) (in_n A st ε)
  obtain ⟨md, td, kd, hed, hkd, d0, d1, d2, d3, dR⟩ := D
  have S := setup_spec m n md d0 d1 d2 d3
  obtain ⟨ms, ts, ks, hes, hks, sP, sR⟩ := S
  have inR : ∀ j, 2 ≤ j → j < vL m n → ms.R (vB m n + j) = (inputL A st ε).getD j 0 :=
    fun j h1 h2 => by
      rw [sR j h1 h2, dR j (by (clear * - h1; omega)) (by (clear * - h1; omega))]
  have eL : vL m n = 2 + m * n + n + n + m * n + m + m + 1 := by unfold vL; ring
  have rd : ∀ (c j : ℕ), c = vB m n + j → 2 ≤ j → j < vL m n →
      ms.R c = (inputL A st ε).getD j 0 := fun c j e h1 h2 => by rw [e, inR j h1 h2]
  have hI : Inp A st ms.R := by
    refine ⟨fun i j => ?_, fun j => ?_, fun j => ?_, fun i j => ?_, fun i => ?_, fun i => ?_⟩
    · have := cell_lt i.isLt j.isLt
      rw [rd _ (2 + (i * n + j)) (by unfold vA; (clear * - ; omega)) (by (clear * - ; omega)) (by (clear * - h64 d2 d3 eL this; omega)), in_A]
    · have := j.isLt
      rw [rd _ (2 + m * n + j) (by unfold vx vA; (clear * - ; omega)) (by (clear * - ; omega)) (by omega), in_x]
    · have := j.isLt
      rw [rd _ (2 + m * n + n + j) (by unfold vV vx vA; (clear * - ; omega)) (by (clear * - hn d3; omega)) (by (clear * - hm d2 d3 eL this; omega)), in_V]
    · have := cell_lt i.isLt j.isLt
      rw [rd _ (2 + m * n + n + n + (i * n + j)) (by unfold vT vV vx vA; (clear * - ; omega)) (by (clear * - d3 this; omega))
        (by (clear * - hm d2 d3 eL this; omega)), in_T]
    · have := i.isLt
      rw [rd _ (2 + m * n + n + n + m * n + i) (by unfold vc vT vV vx vA; (clear * - ; omega)) (by (clear * - hn d3; omega))
        (by omega), in_c]
    · have := i.isLt
      rw [rd _ (2 + m * n + n + n + m * n + m + i) (by unfold vr vc vT vV vx vA; (clear * - ; omega))
        (by lia) (by (clear * - d2 d3 eL this; omega)), in_r]
  have hEps : ms.R (veps m n) = ε := by
    rw [rd _ (2 + m * n + n + n + m * n + m + m) (by unfold veps vr vc vT vV vx vA; (clear * - ; omega))
      (by (clear * - h64 d2 d3 eL; omega)) (by (clear * - d2 d3 eL; omega)), in_eps]
  obtain ⟨k, hk1, hk2, C⟩ := consts_spec (A := A) (st := st) ε ms sP hI hEps hε
  refine ⟨k, hk1, hk2, ?_⟩
  -- the rest, from the constants on
  have rest : H (.seq consts (.seq zeroM (.seq pass1 (.seq addV (.seq power
      (.seq pass2 (.seq esetup (.seq elimP output)))))))) ms (fun m' =>
        (∀ j : Fin n, m'.R (vL m n + j) = gout A st k j) ∧
        ∀ sol : Fin n → Fin n → ℝ, (∀ j a, ∑ c, Zn A st k a c * sol j c = Yn A st k a j) →
          (∀ a : Fin n → ℝ, a ≠ 0 → 0 < ∑ i, a i * ∑ j, Zn A st k i j * a j) →
          ∀ j l : Fin n, m'.R (vL m n + n + j * n + l)
            = Hout A st k (∑ a, Yn A st k a j * sol l a) j l)
      ((m + n + 2 * k + 20) + (0 + (m * (3 * (n * n) + 25 * n + 2 * k + 70)
        + (3 * (n * n) + (((128 * n * k) * (n * (2 * n)) + n * (2 * n) + 4 * n + 1)
        + (m * (11 * (n * n) + 40 * n + 2 * k + 70) + ((n * (n * 3) + n)
        + (n * ((n + n) * ((n + n) * 3)) + (11 * (n * n) + 5 * n + 12))))))))) := by
    refine H.seq C (fun m1 h1 => ?_)
    obtain ⟨P1, k1, T1, B1⟩ := h1
    refine H.seq (zeroM_spec m1 P1 k1 B1) (fun m2 h2 => ?_)
    obtain ⟨Z2, B2, N2⟩ := h2
    have P2 : Par m n m2.N := P1.congr (fun x hx _ _ => N2 x (by omega))
    have k2 : m2.N 4 = k := by rw [N2 4 (by decide), k1]
    refine H.seq (pass1_spec m2 P2 k2 B2 Z2) (fun m3 h3 => ?_)
    obtain ⟨M3, B3, N3⟩ := h3
    have P3 : Par m n m3.N := P2.congr (fun x hx _ _ => N3 x (by omega))
    have k3 : m3.N 4 = k := by rw [N3 4 (by decide), k2]
    refine H.seq (addV_spec m3 P3 k3 B3 M3) (fun m4 h4 => ?_)
    obtain ⟨M4, B4, N4⟩ := h4
    have P4 : Par m n m4.N := P3.congr (fun x hx _ _ => N4 x (by omega))
    have k4 : m4.N 4 = k := by rw [N4 4 (by decide), k3]
    have T4 : m4.N 10 = 128 * n * k := by
      rw [N4 10 (by decide), N3 10 (by decide), N2 10 (by decide), T1]
    refine H.seq (power_spec m4 P4 k4 T4 B4 M4) (fun m5 h5 => ?_)
    obtain ⟨W5, B5, N5⟩ := h5
    have P5 : Par m n m5.N := P4.congr (fun x hx _ _ => N5 x (by omega))
    have k5 : m5.N 4 = k := by rw [N5 4 (by decide), k4]
    refine H.seq (pass2_spec m5 P5 k5 B5 W5) (fun m6 h6 => ?_)
    obtain ⟨A6, B6, W6, N6⟩ := h6
    have P6 : Par m n m6.N := P5.congr (fun x hx _ _ => N6 x (by omega))
    have Y6 : ∀ a c : Fin n, m6.R (vK m n + a * n + c) = Yn A st k a c := fun a c => by
      rw [A6.Y, sum_yterm]
    refine H.seq (esetup_spec m6 P6 B6.glob.zero (Mn A st k) (Yn A st k) (yn A st k)
      (Nn A st k) (ln A st k) W6.M W6.y Y6 W6.N W6.l) (fun m7 h7 => ?_)
    obtain ⟨E7, fr7, N7⟩ := h7
    have P7 : Par m n m7.N := P6.congr (fun x hx _ _ => N7 x (by omega))
    refine H.seq (elimP_spec m7 P7 _ E7) (fun m8 h8 => ?_)
    obtain ⟨E8, fr8, N8⟩ := h8
    have P8 : Par m n m8.N := P7.congr (fun x hx _ _ => N8 x (by omega))
    obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10⟩ := order m n
    have keep : ∀ x, ¬(40 ≤ x ∧ x < 47) → x < vE m n → m8.R x = m6.R x := fun x u v => by
      rw [fr8 x u v, fr7 x u v]
    have low : ∀ x, x = 10 ∨ x = 11 ∨ x = 16 ∨ x = 25 ∨ x = 26 → m8.R x = m6.R x :=
      fun x hx => keep x (by (clear * - hx; omega)) (by lia)
    have hg : ∀ j : Fin n, m8.R (vg m n + j) = ∑ i, gterm A st k i j := fun j => by
      have := j.isLt
      rw [keep _ (by lia) (by lia), A6.g]
    have hx : ∀ j : Fin n, m8.R (vx m n + j) = st.x j := fun j => by
      have hj := j.isLt
      have h1 := (outOrder m n).2.2.2.2.2
      have h2 : 100 ≤ vx m n := by unfold vx vA; omega
      rw [keep _ (by (clear * - h2; omega)) (by lia), B6.inp.x]
    have hS : ∀ j l : Fin n, m8.R (vS m n + j * n + l) = ∑ i, sterm A st k i j l := fun j l => by
      have := cell_lt j.isLt l.isLt
      rw [keep _ (by (clear * - hn d3 o2 o3 o4 o5 o6 o7 o8 o9 o10 this; omega)) (by (clear * - o9 o10 this; omega)), A6.S]
    refine (output_spec m8 P8 (by rw [low 10 (by decide), B6.glob.zero])
      (by rw [low 11 (by decide), B6.glob.one]) (eta n) (ln A st k) (Nn A st k)
      (by rw [low 16 (by decide), B6.glob.eta]) (by rw [low 25 (by decide), W6.N])
      (by rw [low 26 (by decide), W6.l]) _ st.x _ _ hg hx hS E8 h64).mono (fun m9 h9 => ?_) le_rfl
    obtain ⟨og, oh⟩ := h9
    refine ⟨fun j => ?_, fun sol hsol hpd j l => ?_⟩
    · rw [og j]
      unfold gO gout mm gv
      beta_reduce
      rw [sum_gterm]
    · rw [oh j l]
      have e := elim_result (Zn A st k) (Yn A st k) hpd sol l (fun i => hsol l i) j
      have eZ : (fun a c : Fin n => (if a = c then ln A st k else 0) - Mn A st k a c
          + yn A st k a * yn A st k c / Nn A st k) = Zn A st k := rfl
      unfold hO Hout mm gv Sn
      rw [eZ, e, neg_neg]
      beta_reduce
      rw [sum_gterm, sum_gterm, sum_sterm]
  obtain ⟨mf, tf, kf, hef, hkf, hq⟩ := rest
  refine ⟨mf, _, _, Exec.seq hed (Exec.seq hes hef), ?_, hq⟩
  unfold total
  lia

/-! ### The operation count -/

lemma total_le (m n k : ℕ) (hm : 1 ≤ m) (hn : 17 ≤ n) (lg : ℝ) (hlg : 1 ≤ lg)
    (hk : (k : ℝ) ≤ 49 * lg) :
    (total m n k : ℝ) ≤ 100000 * ((m : ℝ) * (n : ℝ) ^ 2 + ((n : ℝ) ^ 3 + m) * lg) := by
  have hM : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hN : (17 : ℝ) ≤ n := by exact_mod_cast hn
  have hN1 : (1 : ℝ) ≤ n := by linarith
  have hK : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hM0 : (0 : ℝ) ≤ m := by linarith
  have e : (total m n k : ℝ)
      = 11 * m + 11 * n + 63 + 2 * k + 14 * (m * (n : ℝ) ^ 2) + 65 * (m * n) + 4 * (m * k)
        + 140 * m + 19 * (n : ℝ) ^ 2 + 256 * ((n : ℝ) ^ 3 * k) + 10 * n
        + 12 * (n : ℝ) ^ 3 := by
    unfold total
    push_cast
    ring
  rw [e]
  have n2 : (n : ℝ) ≤ n ^ 2 := le_self_pow₀ hN1 two_ne_zero
  have n3 : (n : ℝ) ^ 2 ≤ n ^ 3 := pow_le_pow_right₀ hN1 (by norm_num)
  have hn3 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ hN1
  have mn2 : (m : ℝ) ≤ m * n ^ 2 := le_mul_of_one_le_right hM0 (one_le_pow₀ hN1)
  have mn : (m : ℝ) * n ≤ m * n ^ 2 := mul_le_mul_of_nonneg_left n2 hM0
  set X := (m : ℝ) * (n : ℝ) ^ 2 with hX
  set Y := (n : ℝ) ^ 3 with hY
  have hY0 : 0 ≤ Y := by positivity
  have Ylg : Y ≤ Y * lg := le_mul_of_one_le_right hY0 hlg
  have mlg : (m : ℝ) ≤ m * lg := le_mul_of_one_le_right hM0 hlg
  have mk : (m : ℝ) * k ≤ m * (49 * lg) := mul_le_mul_of_nonneg_left hk hM0
  have nk : Y * k ≤ Y * (49 * lg) := mul_le_mul_of_nonneg_left hk hY0
  have kk : (k : ℝ) ≤ 49 * (Y * lg) := by
    have : lg ≤ Y * lg := le_mul_of_one_le_left (by linarith) hn3
    linarith
  have hYlg : 1 ≤ Y * lg := le_trans hn3 Ylg
  have hX0 : 0 ≤ X := by positivity
  have hmlg : 0 ≤ (m : ℝ) * lg := mul_nonneg hM0 (by linarith)
  nlinarith only [n2, n3, mn2, mn, Ylg, mlg, mk, nk, kk, hYlg, hX0, hmlg]

lemma k_le (m n k : ℕ) (hm : 1 ≤ m) (hn : 17 ≤ n) (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1)
    (hk : k = 0 ∨ (2 : ℝ) ^ (k - 1) < 2 ^ 39 * (m : ℝ) * (n : ℝ) ^ 6 / ε) :
    1 ≤ Real.log (2 * m * n / ε) ∧ (k : ℝ) ≤ 49 * Real.log (2 * m * n / ε) := by
  have hM : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hN : (17 : ℝ) ≤ n := by exact_mod_cast hn
  set X := 2 * (m : ℝ) * n / ε with hX
  have hmn : 34 ≤ 2 * (m : ℝ) * n := by
    have := mul_le_mul hM hN (by norm_num) (by linarith)
    nlinarith only [this]
  have hX34 : 34 ≤ X := by
    rw [hX, le_div_iff₀ hε]
    nlinarith only [hmn, hε1, hε]
  have hX0 : 0 < X := by linarith
  have hlg : 1 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le hX0]
    have := Real.exp_one_lt_d9
    linarith
  refine ⟨hlg, ?_⟩
  rcases hk with h | h
  · rw [h, Nat.cast_zero]; linarith
  rcases Nat.eq_zero_or_pos k with h0 | h0
  · rw [h0, Nat.cast_zero]; linarith
  have hQ : 2 ^ 39 * (m : ℝ) * (n : ℝ) ^ 6 / ε ≤ 2 ^ 39 * X ^ 6 := by
    have h1 : (m : ℝ) * (n : ℝ) ^ 6 / ε ≤ X ^ 6 := by
      have e : X ^ 6 = 64 * (m : ℝ) ^ 6 * (n : ℝ) ^ 6 / ε ^ 6 := by rw [hX]; ring
      rw [e]
      have a : (m : ℝ) ≤ 64 * (m : ℝ) ^ 6 := by
        have := le_self_pow₀ hM (show 6 ≠ 0 by norm_num)
        nlinarith only [this, hM]
      have b : ε ^ 6 ≤ ε := by
        have := pow_le_of_le_one hε.le hε1.le (show 6 ≠ 0 by norm_num)
        exact this
      exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right a (by positivity))
        (by positivity) b
    have e : 2 ^ 39 * (m : ℝ) * (n : ℝ) ^ 6 / ε = 2 ^ 39 * ((m : ℝ) * (n : ℝ) ^ 6 / ε) := by
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have h2 := lt_of_lt_of_le h hQ
  have h3 := Real.log_lt_log (by positivity) h2
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_pow] at h3
  have l2 := Real.log_two_gt_d9
  have e : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub h0]; norm_num
  rw [e] at h3
  push_cast at h3
  have h4 : ((k : ℝ) - 40) * Real.log 2 < 6 * Real.log X := by linarith
  by_contra hc
  push Not at hc
  have h5 : 9 * Real.log X ≤ (k : ℝ) - 40 := by linarith
  have h6 : 9 * Real.log X * Real.log 2 ≤ ((k : ℝ) - 40) * Real.log 2 :=
    mul_le_mul_of_nonneg_right h5 (by linarith)
  have h7 : 9 * Real.log X * 0.69 ≤ 9 * Real.log X * Real.log 2 :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  linarith

/-! ### Solving the linear systems -/

lemma exists_sol (Z : Fin n → Fin n → ℝ)
    (hpd : ∀ a : Fin n → ℝ, a ≠ 0 → 0 < ∑ i, a i * ∑ j, Z i j * a j) (Y : Fin n → Fin n → ℝ) :
    ∃ sol : Fin n → Fin n → ℝ, ∀ j a, ∑ c, Z a c * sol j c = Y a j := by
  have inj : Function.Injective (Matrix.of Z).mulVec := by
    intro x y h
    by_contra hne
    have h1 := hpd (x - y) (sub_ne_zero.2 hne)
    have h2 : ∀ i, ∑ j, Z i j * (x - y) j = 0 := fun i => by
      have := congrFun h i
      simp only [mulVec, dotProduct, Matrix.of_apply] at this
      simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, this, sub_self]
    simp only [h2, mul_zero, Finset.sum_const_zero, lt_irrefl] at h1
  have surj := Matrix.mulVec_surjective_iff_isUnit.2 (Matrix.mulVec_injective_iff_isUnit.1 inj)
  choose sol hsol using fun j : Fin n => surj (fun a => Y a j)
  refine ⟨sol, fun j a => ?_⟩
  have := congrFun (hsol j) a
  simpa only [mulVec, dotProduct, Matrix.of_apply] using this

end VecBalPoly.Dev.D1P

namespace VecBalPoly

open Matrix

theorem chk_lemma_D_1 :
    ∃ P : MatMulTimeLP.Program, Admissible P ∧ ∃ C : ℝ,
      ∀ (m n : ℕ), 1 ≤ m → ∀ (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (ϵ : ℝ),
        IsClean A st → K < (st.V.card : ℝ) → L A st ≤ 2 →
        (∀ i σ, IsMedium A st i → u A st i σ ≤ 0) → 0 < ϵ → ϵ < 1 →
        ∀ ω : MatMulTimeLP.Tape, ∃ t : ℕ,
          MatMulTimeLP.HaltsAt P (stateLayout A st ++ [ϵ]) ω t ∧
          (realOps P (stateLayout A st ++ [ϵ]) ω t : ℝ) ≤
            C * ((m : ℝ) * (n : ℝ) ^ 2 + ((n : ℝ) ^ 3 + m) * Real.log (2 * m * n / ϵ)) ∧
          (∀ j ∈ st.V, ∀ k ∈ st.V,
            MatMulTimeLP.outputMatAt P (stateLayout A st ++ [ϵ]) ω t n n n j k =
              MatMulTimeLP.outputMatAt P (stateLayout A st ++ [ϵ]) ω t n n n k j) ∧
          Real.sqrt (∑ j ∈ st.V,
            (MatMulTimeLP.outputAt P (stateLayout A st ++ [ϵ]) ω t n j - gradPhi A st j) ^ 2)
            ≤ ϵ ∧
          ∀ h : Fin n → ℝ, (∀ j, j ∉ st.V → h j = 0) →
            Real.sqrt (∑ j ∈ st.V,
              ((MatMulTimeLP.outputMatAt P (stateLayout A st ++ [ϵ]) ω t n n n - hessPhi A st)
                *ᵥ h) j ^ 2) ≤ ϵ * Real.sqrt (∑ j, h j ^ 2) := by
  refine ⟨VecBalPoly.Dev.RAM.prog VecBalPoly.Dev.D1P.prog1,
    VecBalPoly.Dev.RAM.prog_admissible _, 100000,
    fun m n hm A st ε hcl hcard hlam hmed hε hε1 ω => ?_⟩
  have hV : 16 < st.V.card := by
    have : (16 : ℝ) < st.V.card := by
      unfold K at hcard; exact hcard
    exact_mod_cast this
  have hn : 17 ≤ n := by
    have := Finset.card_le_univ st.V
    rw [Fintype.card_fin] at this
    lia
  obtain ⟨k, hk1, hk2, mf, tf, kf, hex, hkf, hg, hH⟩ :=
    VecBalPoly.Dev.D1P.prog1_spec A st ε hm hn hε
  have concl := VecBalPoly.Dev.D1.num_correct A st k ε
    ⟨hcl, hV, hlam, hmed, hε, hε1, hm, hk1⟩
  obtain ⟨sol, hsol⟩ := VecBalPoly.Dev.D1P.exists_sol _ concl.pd
    (VecBalPoly.Dev.D1.Yn A st k)
  have hoare : VecBalPoly.Dev.RAM.Hoare VecBalPoly.Dev.D1P.prog1
      ⟨fun i => (VecBalPoly.Dev.D1P.inputL A st ε).getD i 0, fun _ => 0⟩ (fun m' => m' = mf)
      tf (VecBalPoly.Dev.D1P.total m n k) := ⟨mf, tf, kf, hex, le_rfl, hkf, rfl⟩
  obtain ⟨t, m', hhalt, _, hops, hR, _, hm'⟩ := VecBalPoly.Dev.RAM.run_program hoare ω
  rw [hm'] at hR
  have e : stateLayout A st ++ [ε] = VecBalPoly.Dev.D1P.inputL A st ε := rfl
  rw [e]
  have hlen := VecBalPoly.Dev.D1P.length_inputL A st ε
  have out_g : ∀ j : Fin n, MatMulTimeLP.outputAt (VecBalPoly.Dev.RAM.prog
      VecBalPoly.Dev.D1P.prog1) (VecBalPoly.Dev.D1P.inputL A st ε) ω t n j
      = VecBalPoly.Dev.D1.gout A st k j := fun j => by
    unfold MatMulTimeLP.outputAt
    rw [hR, hlen, hg j]
  have out_H : ∀ j l : Fin n, MatMulTimeLP.outputMatAt (VecBalPoly.Dev.RAM.prog
      VecBalPoly.Dev.D1P.prog1) (VecBalPoly.Dev.D1P.inputL A st ε) ω t n n n j l
      = VecBalPoly.Dev.D1.Hout A st k (∑ a, VecBalPoly.Dev.D1.Yn A st k a j * sol l a) j l :=
    fun j l => by
      unfold MatMulTimeLP.outputMatAt
      rw [hR, hlen, hH sol hsol concl.pd j l]
  have herr := concl.out sol hsol
  have hnR : (17 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hcardn : (st.V.card : ℝ) ≤ n := by
    have := Finset.card_le_univ st.V
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  refine ⟨t, hhalt, ?_, ?_, ?_, ?_⟩
  · obtain ⟨hlg, hkl⟩ := VecBalPoly.Dev.D1P.k_le m n k hm hn ε hε hε1 hk2
    refine le_trans ?_ (VecBalPoly.Dev.D1P.total_le m n k hm hn _ hlg hkl)
    exact_mod_cast hops
  · intro j _ l _
    rw [out_H, out_H, concl.sym sol hsol]
  · rw [Real.sqrt_le_left hε.le]
    have h1 : ∀ j ∈ st.V, (MatMulTimeLP.outputAt (VecBalPoly.Dev.RAM.prog
        VecBalPoly.Dev.D1P.prog1) (VecBalPoly.Dev.D1P.inputL A st ε) ω t n j
          - gradPhi A st j) ^ 2 ≤ (ε / (n : ℝ) ^ 2) ^ 2 := fun j hj => by
      rw [out_g]
      have := (herr j hj j hj).1
      exact sq_le_sq' (abs_le.1 this).1 (abs_le.1 this).2
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have h2 : (st.V.card : ℝ) * (ε / (n : ℝ) ^ 2) ^ 2 ≤ n * (ε / (n : ℝ) ^ 2) ^ 2 :=
      mul_le_mul_of_nonneg_right hcardn (sq_nonneg _)
    have h3 : (n : ℝ) * (ε / (n : ℝ) ^ 2) ^ 2 = ε ^ 2 / (n : ℝ) ^ 3 := by
      field_simp
    have h4 : ε ^ 2 / (n : ℝ) ^ 3 ≤ ε ^ 2 :=
      div_le_self (sq_nonneg _) (one_le_pow₀ (by linarith))
    linarith only [h2, h3, h4]
  · intro h hh
    set S := ∑ j, h j ^ 2 with hS
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [Real.sqrt_le_left (mul_nonneg hε.le (Real.sqrt_nonneg _)), mul_pow, Real.sq_sqrt hS0]
    have hh1 : ∀ l : Fin n, |h l| ≤ Real.sqrt S := fun l => by
      refine Real.le_sqrt_of_sq_le ?_
      rw [sq_abs]
      exact Finset.single_le_sum (f := fun j => h j ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ l)
    have h1 : ∀ j ∈ st.V, ((MatMulTimeLP.outputMatAt (VecBalPoly.Dev.RAM.prog
        VecBalPoly.Dev.D1P.prog1) (VecBalPoly.Dev.D1P.inputL A st ε) ω t n n n - hessPhi A st)
          *ᵥ h) j ^ 2 ≤ (ε / n * Real.sqrt S) ^ 2 := fun j hj => by
      have hb : |((MatMulTimeLP.outputMatAt (VecBalPoly.Dev.RAM.prog
          VecBalPoly.Dev.D1P.prog1) (VecBalPoly.Dev.D1P.inputL A st ε) ω t n n n - hessPhi A st)
            *ᵥ h) j| ≤ ε / n * Real.sqrt S := by
        unfold Matrix.mulVec dotProduct
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have h2 : ∀ l ∈ (Finset.univ : Finset (Fin n)),
            |(MatMulTimeLP.outputMatAt (VecBalPoly.Dev.RAM.prog
              VecBalPoly.Dev.D1P.prog1) (VecBalPoly.Dev.D1P.inputL A st ε) ω t n n n
                - hessPhi A st) j l * h l| ≤ ε / (n : ℝ) ^ 2 * Real.sqrt S := fun l _ => by
          by_cases hl : l ∈ st.V
          · rw [abs_mul, Matrix.sub_apply, out_H]
            exact mul_le_mul (herr j hj l hl).2 (hh1 l) (abs_nonneg _)
              (div_nonneg hε.le (sq_nonneg _))
          · rw [hh l hl, mul_zero, abs_zero]
            exact mul_nonneg (div_nonneg hε.le (sq_nonneg _)) (Real.sqrt_nonneg _)
        refine (Finset.sum_le_sum h2).trans (le_of_eq ?_)
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
      have := abs_le.1 hb
      exact sq_le_sq' this.1 this.2
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have h2 : (st.V.card : ℝ) * (ε / n * Real.sqrt S) ^ 2 ≤ n * (ε / n * Real.sqrt S) ^ 2 :=
      mul_le_mul_of_nonneg_right hcardn (sq_nonneg _)
    have h3 : (n : ℝ) * (ε / n * Real.sqrt S) ^ 2 = ε ^ 2 * S / n := by
      rw [mul_pow, Real.sq_sqrt hS0]
      field_simp
    have h4 : ε ^ 2 * S / n ≤ ε ^ 2 * S :=
      div_le_self (mul_nonneg (sq_nonneg _) hS0) (by linarith)
    linarith only [h2, h3, h4]

end VecBalPoly
end

theorem solution : type_of% @VecBalPoly.chk_lemma_D_1 := @VecBalPoly.chk_lemma_D_1
