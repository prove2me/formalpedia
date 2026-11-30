-- Prove2me | Definitions.hex_a8.hex_aa.Def_CCT_HLCore
-- name    : CCT_HLCore
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T21:45:08.82112+00:00
-- url     : https://prove2.me/theorems/a8aacf3a-f831-528c-8ba1-81c131a4d6a6
-- title:
--   Structured bounded-word programs: compiler and big-step semantics
-- statement:
--   A small structured language (skip, scalar operation, flow call, sequencing, branch on a negative cell, while-negative loop) together with its compiler to the word-program instruction set of the mission and a big-step execution relation with exact step counts. The main result states that executing a compiled statement reproduces, step for step, the big-step semantics:
--
--   $$\mathrm{Exec}(s, m, t, \tau, m') \implies \mathrm{WordRun}(\mathrm{prog}(s), O, 0, m, t+1, \tau, m').$$
--
--   This is reusable infrastructure for proving that concrete word programs realize their specifications.
--
--   **Formalization Note** Part of a support library proving `global_candidate_machine_realization`: running the rooted reduction twice (on $G$ and on $G^{\mathrm{rev}}$) inside one bounded-word program requires relocating the given program's memory.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (STOC 2027 submission 665), bounded-word implementation of the two-orientation global reduction (Section 1, global minimum cut via rooted runs in G and G^rev).

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HL

open ChenCapacityTerminals.Exact TrulySubcubicAPSP

/-- Partial runs: from `pc`,`m` reach `pc'`,`m'` with charged time and calls. -/
inductive Steps (P : WordProgram) (O : IntegerQuery → IntegerAnswer) {W : ℕ} :
    ℕ → (ℤ → BitVec W) → ℕ → (ℤ → BitVec W) → ℕ → List IntegerQuery → Prop where
  | refl (pc m) : Steps P O pc m pc m 0 []
  | scalar (pc pc' pc'' m m' m'' time trace i)
      (h : P[pc]? = some (.scalar i)) (step : scalarNext i pc m = some (pc', m'))
      (rest : Steps P O pc' m' pc'' m'' time trace) :
      Steps P O pc m pc'' m'' (time + 1) trace
  | flow (pc pc'' m m'' time trace request response)
      (h : P[pc]? = some (.flow request response))
      (valid : (readQuery m request).Valid)
      (rest : Steps P O (pc + 1)
        (writeAnswer m (m response).toInt (readQuery m request) (O (readQuery m request)))
        pc'' m'' time trace) :
      Steps P O pc m pc'' m'' (time + 4 + 4 * (readQuery m request).graph.arcs.length +
        2 * (readQuery m request).graph.n) (readQuery m request :: trace)

theorem Steps.trans {P : WordProgram} {O : IntegerQuery → IntegerAnswer} {W : ℕ}
    {pc1 pc2 pc3 : ℕ} {m1 m2 m3 : ℤ → BitVec W} {t1 t2 : ℕ} {tr1 tr2 : List IntegerQuery}
    (h1 : Steps P O pc1 m1 pc2 m2 t1 tr1) (h2 : Steps P O pc2 m2 pc3 m3 t2 tr2) :
    Steps P O pc1 m1 pc3 m3 (t1 + t2) (tr1 ++ tr2) := by
  induction h1 with
  | refl => simpa using h2
  | scalar pc pc' pc'' m m' m'' time trace i h step rest ih =>
    have := Steps.scalar pc pc' pc3 m m' m3 (time + t2) (trace ++ tr2) i h step (ih h2)
    convert this using 1 <;> first | omega | simp
  | flow pc pc'' m m'' time trace request response h valid rest ih =>
    have := Steps.flow pc pc3 m m3 (time + t2) (trace ++ tr2) request response h valid (ih h2)
    convert this using 1 <;> first | omega | simp

theorem Steps.run {P : WordProgram} {O : IntegerQuery → IntegerAnswer} {W : ℕ}
    {pc1 pc2 : ℕ} {m1 m2 out : ℤ → BitVec W} {t1 t2 : ℕ} {tr1 tr2 : List IntegerQuery}
    (h1 : Steps P O pc1 m1 pc2 m2 t1 tr1) (h2 : WordRun P O pc2 m2 t2 tr2 out) :
    WordRun P O pc1 m1 (t1 + t2) (tr1 ++ tr2) out := by
  induction h1 with
  | refl => simpa using h2
  | scalar pc pc' pc'' m m' m'' time trace i h step rest ih =>
    have := WordRun.scalar pc pc' m m' out (time + t2) (trace ++ tr2) i h step (ih h2)
    convert this using 1 <;> first | omega | simp
  | flow pc pc'' m m'' time trace request response h valid rest ih =>
    have := WordRun.flow pc m out (time + t2) (trace ++ tr2) request response h valid (ih h2)
    convert this using 1 <;> first | omega | simp

/-- Non-control scalar operations. -/
inductive Op where
  | one (i : ℤ)
  | add (i j k : ℤ)
  | sub (i j k : ℤ)
  | mul (i j k : ℤ)
  | load (i j : ℤ)
  | store (i j : ℤ)

def Op.toInstr : Op → Instr
  | .one i => .one i
  | .add i j k => .add i j k
  | .sub i j k => .sub i j k
  | .mul i j k => .mul i j k
  | .load i j => .load i j
  | .store i j => .store i j

def upd {W : ℕ} (m : ℤ → BitVec W) (a : ℤ) (v : BitVec W) : ℤ → BitVec W :=
  fun x => if x = a then v else m x

def Op.eval {W : ℕ} (o : Op) (m : ℤ → BitVec W) : ℤ → BitVec W :=
  match o with
  | .one a => upd m a 1
  | .add a b c => upd m a (m b + m c)
  | .sub a b c => upd m a (m b - m c)
  | .mul a b c => upd m a (m b * m c)
  | .load a b => upd m a (m (m b).toInt)
  | .store a b => upd m (m a).toInt (m b)

theorem Op.next {W : ℕ} (o : Op) (pc : ℕ) (m : ℤ → BitVec W) :
    scalarNext o.toInstr pc m = some (pc + 1, o.eval m) := by
  cases o <;> rfl

/-- Two reserved scratch cells used by unconditional jumps. -/
structure Cfg where
  j1 : ℤ
  j2 : ℤ
  hne : j1 ≠ j2

def setJ {W : ℕ} (c : Cfg) (m : ℤ → BitVec W) : ℤ → BitVec W :=
  (Op.sub c.j2 c.j2 c.j1).eval ((Op.sub c.j2 c.j1 c.j1).eval ((Op.one c.j1).eval m))

inductive Stmt where
  | skip
  | op (o : Op)
  | flow (req resp : ℤ)
  | seq (a b : Stmt)
  | ite (c : ℤ) (a b : Stmt)      -- if [c] < 0 then a else b
  | loop (c : ℤ) (body : Stmt)    -- while [c] < 0 do body

def jumpCode (c : Cfg) (target : ℕ) : List WordInstruction :=
  [.scalar (.one c.j1), .scalar (.sub c.j2 c.j1 c.j1), .scalar (.sub c.j2 c.j2 c.j1),
   .scalar (.bltz c.j2 target)]

def Stmt.size : Stmt → ℕ
  | .skip => 0
  | .op _ => 1
  | .flow _ _ => 1
  | .seq a b => a.size + b.size
  | .ite _ a b => 1 + b.size + 4 + a.size
  | .loop _ body => 1 + 4 + body.size + 4

/-- Code at absolute position `base`. -/
def Stmt.code (cfg : Cfg) : Stmt → ℕ → List WordInstruction
  | .skip, _ => []
  | .op o, _ => [.scalar o.toInstr]
  | .flow q r, _ => [.flow q r]
  | .seq a b, base => a.code cfg base ++ b.code cfg (base + a.size)
  | .ite c a b, base =>
      [.scalar (.bltz c (base + 1 + b.size + 4))] ++ b.code cfg (base + 1) ++
        jumpCode cfg (base + 1 + b.size + 4 + a.size) ++ a.code cfg (base + 1 + b.size + 4)
  | .loop c body, base =>
      [.scalar (.bltz c (base + 5))] ++ jumpCode cfg (base + 5 + body.size + 4) ++
        body.code cfg (base + 5) ++ jumpCode cfg base

theorem Stmt.code_length (cfg : Cfg) (s : Stmt) (base : ℕ) : (s.code cfg base).length = s.size := by
  induction s generalizing base with
  | skip => rfl
  | op => rfl
  | flow => rfl
  | seq a b iha ihb => simp [Stmt.code, Stmt.size, iha, ihb]
  | ite c a b iha ihb => simp [Stmt.code, Stmt.size, iha, ihb, jumpCode]; omega
  | loop c body ih => simp [Stmt.code, Stmt.size, ih, jumpCode]; omega

/-- Big-step semantics with exact time and calls. -/
inductive Exec (cfg : Cfg) (O : IntegerQuery → IntegerAnswer) {W : ℕ} :
    Stmt → (ℤ → BitVec W) → ℕ → List IntegerQuery → (ℤ → BitVec W) → Prop where
  | skip (m) : Exec cfg O .skip m 0 [] m
  | op (o m) : Exec cfg O (.op o) m 1 [] (o.eval m)
  | flow (q r m) (valid : (readQuery m q).Valid) :
      Exec cfg O (.flow q r) m (4 + 4 * (readQuery m q).graph.arcs.length + 2 * (readQuery m q).graph.n)
        [readQuery m q] (writeAnswer m (m r).toInt (readQuery m q) (O (readQuery m q)))
  | seq (a b m m1 m2 t1 t2 tr1 tr2) (ha : Exec cfg O a m t1 tr1 m1) (hb : Exec cfg O b m1 t2 tr2 m2) :
      Exec cfg O (.seq a b) m (t1 + t2) (tr1 ++ tr2) m2
  | iteT (c a b m m' t tr) (hc : (m c).toInt < 0) (ha : Exec cfg O a m t tr m') :
      Exec cfg O (.ite c a b) m (t + 1) tr m'
  | iteF (c a b m m' t tr) (hc : ¬ (m c).toInt < 0) (hb : Exec cfg O b m t tr m') :
      Exec cfg O (.ite c a b) m (t + 5) tr (setJ cfg m')
  | loopF (c body m) (hc : ¬ (m c).toInt < 0) : Exec cfg O (.loop c body) m 5 [] (setJ cfg m)
  | loopT (c body m m1 m2 t1 t2 tr1 tr2) (hc : (m c).toInt < 0)
      (hb : Exec cfg O body m t1 tr1 m1)
      (hrest : Exec cfg O (.loop c body) (setJ cfg m1) t2 tr2 m2) :
      Exec cfg O (.loop c body) m (t1 + 5 + t2) (tr1 ++ tr2) m2

/-- `code` occurs in `P` at `base`. -/
def Contains (P : WordProgram) (base : ℕ) (code : List WordInstruction) : Prop :=
  ∀ i < code.length, P[base + i]? = code[i]?

theorem Contains.left {P : WordProgram} {base : ℕ} {a b : List WordInstruction}
    (h : Contains P base (a ++ b)) : Contains P base a := by
  intro i hi
  have := h i (by simp; omega)
  rw [this, List.getElem?_append_left hi]

theorem Contains.right {P : WordProgram} {base : ℕ} {a b : List WordInstruction}
    (h : Contains P base (a ++ b)) : Contains P (base + a.length) b := by
  intro i hi
  have := h (a.length + i) (by simp; omega)
  rw [← Nat.add_assoc] at this
  rw [this, List.getElem?_append_right (by omega)]
  simp

theorem Contains.at {P : WordProgram} {base : ℕ} {a : List WordInstruction}
    (h : Contains P base a) (i : ℕ) (hi : i < a.length) : P[base + i]? = some a[i] := by
  rw [h i hi]; simp [hi]

theorem bv_zero_sub_one_toInt (W : ℕ) (hW : 0 < W) : ((0 : BitVec W) - 1).toInt < 0 := by
  have : (0 : BitVec W) - 1 = BitVec.allOnes W := by
    rw [← BitVec.neg_one_eq_allOnes]; simp
  rw [this, BitVec.toInt_allOnes, if_pos hW]; norm_num

theorem jump_steps (cfg : Cfg) (P : WordProgram) (O : IntegerQuery → IntegerAnswer) {W : ℕ}
    (base target : ℕ) (h : Contains P base (jumpCode cfg target)) (m : ℤ → BitVec W)
    (hW : 0 < W) :
    Steps P O base m target (setJ cfg m) 4 [] := by
  have hl : (jumpCode cfg target).length = 4 := rfl
  have e0 := h.at 0 (by omega)
  have e1 := h.at 1 (by omega)
  have e2 := h.at 2 (by omega)
  have e3 := h.at 3 (by omega)
  simp only [jumpCode, List.getElem_cons_zero, List.getElem_cons_succ] at e0 e1 e2 e3
  refine Steps.scalar _ _ _ _ _ _ _ _ _ e0 ((Op.one cfg.j1).next base m) ?_
  refine Steps.scalar _ _ _ _ _ _ _ _ _ e1 ((Op.sub cfg.j2 cfg.j1 cfg.j1).next _ _) ?_
  refine Steps.scalar _ _ _ _ _ _ _ _ _ e2 ((Op.sub cfg.j2 cfg.j2 cfg.j1).next _ _) ?_
  have hneg : ((setJ cfg m) cfg.j2).toInt < 0 := by
    have h1 := cfg.hne
    simp only [setJ, Op.eval, upd, if_pos rfl, if_neg h1, if_neg (Ne.symm h1), if_true, sub_self]
    exact bv_zero_sub_one_toInt W hW
  have := Steps.scalar (P := P) (O := O) (base + 3) target target (setJ cfg m) (setJ cfg m) (setJ cfg m) 0 []
    (.bltz cfg.j2 target) e3 (by simp [scalarNext, hneg]) (Steps.refl _ _)
  simpa [setJ] using this

theorem Contains.congr {P : WordProgram} {b b' : ℕ} {c : List WordInstruction}
    (h : Contains P b c) (e : b = b') : Contains P b' c := e ▸ h

theorem Steps.congr {P : WordProgram} {O : IntegerQuery → IntegerAnswer} {W : ℕ}
    {pc pc' pc'' : ℕ} {m m' : ℤ → BitVec W} {t t' : ℕ} {tr : List IntegerQuery}
    (h : Steps P O pc m pc' m' t tr) (e1 : pc' = pc'') (e2 : t = t') :
    Steps P O pc m pc'' m' t' tr := e1 ▸ e2 ▸ h

theorem bltz_taken {P : WordProgram} {O : IntegerQuery → IntegerAnswer} {W : ℕ}
    {pc : ℕ} {c : ℤ} {l : ℕ} {m : ℤ → BitVec W} (h : P[pc]? = some (.scalar (.bltz c l)))
    (hc : (m c).toInt < 0) : Steps P O pc m l m 1 [] := by
  have := Steps.scalar (P := P) (O := O) pc l l m m m 0 [] (.bltz c l) h
    (by simp [scalarNext, hc]) (Steps.refl _ _)
  simpa using this

theorem bltz_not {P : WordProgram} {O : IntegerQuery → IntegerAnswer} {W : ℕ}
    {pc : ℕ} {c : ℤ} {l : ℕ} {m : ℤ → BitVec W} (h : P[pc]? = some (.scalar (.bltz c l)))
    (hc : ¬ (m c).toInt < 0) : Steps P O pc m (pc + 1) m 1 [] := by
  have := Steps.scalar (P := P) (O := O) pc (pc + 1) (pc + 1) m m m 0 [] (.bltz c l) h
    (by simp [scalarNext, hc]) (Steps.refl _ _)
  simpa using this

theorem Stmt.steps (cfg : Cfg) {O : IntegerQuery → IntegerAnswer} {W : ℕ} (hW : 0 < W)
    {s : Stmt} {m m' : ℤ → BitVec W} {t : ℕ} {tr : List IntegerQuery}
    (hex : Exec cfg O s m t tr m') :
    ∀ (P : WordProgram) (base : ℕ), Contains P base (s.code cfg base) →
      Steps P O base m (base + s.size) m' t tr := by
  induction hex with
  | skip m => intro P base _; simpa [Stmt.size] using Steps.refl (P := P) (O := O) base m
  | op o m =>
    intro P base hP
    have e := hP.at 0 (by simp [Stmt.code])
    simp only [Stmt.code, List.getElem_cons_zero, Nat.add_zero] at e
    have := Steps.scalar (P := P) (O := O) base (base + 1) (base + 1) m (o.eval m) (o.eval m) 0 []
      o.toInstr e (o.next base m) (Steps.refl _ _)
    simpa [Stmt.size] using this
  | flow q r m valid =>
    intro P base hP
    have e := hP.at 0 (by simp [Stmt.code])
    simp only [Stmt.code, List.getElem_cons_zero, Nat.add_zero] at e
    have := Steps.flow (P := P) (O := O) base (base + 1) m _ 0 [] q r e valid (Steps.refl _ _)
    simpa [Stmt.size] using this
  | seq a b m m1 m2 t1 t2 tr1 tr2 ha hb iha ihb =>
    intro P base hP
    simp only [Stmt.code] at hP
    have h1 := iha P base hP.left
    have h2 := ihb P (base + a.size) (by
      have := hP.right; rwa [Stmt.code_length] at this)
    have := h1.trans h2
    simpa [Stmt.size, Nat.add_assoc] using this
  | iteT c a b m m' t tr hc ha iha =>
    intro P base hP
    simp only [Stmt.code] at hP
    have e := hP.left.left.left.at 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.add_zero] at e
    have h1 := bltz_taken (O := O) e hc
    have hA := hP.right.congr (b' := base + 1 + b.size + 4) (by simp [Stmt.code_length, jumpCode]; omega)
    have h2 := iha P (base + 1 + b.size + 4) hA
    have := h1.trans h2
    simp only [List.nil_append, List.append_nil] at this
    refine Steps.congr this ?_ ?_
    · simp [Stmt.size]; omega
    · omega
  | iteF c a b m m' t tr hc hb ihb =>
    intro P base hP
    simp only [Stmt.code] at hP
    have e := hP.left.left.left.at 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.add_zero] at e
    have h1 := bltz_not (O := O) e hc
    have hB := hP.left.left.right.congr (b' := base + 1) (by simp)
    have h2 := ihb P (base + 1) hB
    have hJ := hP.left.right.congr (b' := base + 1 + b.size) (by simp [Stmt.code_length]; omega)
    have h3 := jump_steps cfg P O _ _ hJ m' hW
    have := (h1.trans h2).trans h3
    simp only [List.nil_append, List.append_nil] at this
    refine Steps.congr this ?_ ?_
    · simp [Stmt.size]; omega
    · omega
  | loopF c body m hc =>
    intro P base hP
    simp only [Stmt.code] at hP
    have e := hP.left.left.left.at 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.add_zero] at e
    have h1 := bltz_not (O := O) e hc
    have hJ := hP.left.left.right.congr (b' := base + 1) (by simp)
    have h3 := jump_steps cfg P O _ _ hJ m hW
    have := h1.trans h3
    simp only [List.nil_append, List.append_nil] at this
    refine Steps.congr this ?_ ?_
    · simp [Stmt.size]; omega
    · omega
  | loopT c body m m1 m2 t1 t2 tr1 tr2 hc hb hrest ihb ihrest =>
    intro P base hP
    have hP0 := hP
    simp only [Stmt.code] at hP
    have e := hP.left.left.left.at 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.add_zero] at e
    have h1 := bltz_taken (O := O) e hc
    have hBd := hP.left.right.congr (b' := base + 5) (by simp [jumpCode])
    have h2 := ihb P (base + 5) hBd
    have hJ := hP.right.congr (b' := base + 5 + body.size)
      (by simp [jumpCode, Stmt.code_length]; omega)
    have h3 := jump_steps cfg P O _ base hJ m1 hW
    have h4 := ihrest P base hP0
    have := ((h1.trans h2).trans h3).trans h4
    simp only [List.nil_append, List.append_nil] at this
    refine Steps.congr this rfl ?_
    omega

/-- The whole program: the statement followed by `accept`. -/
def Stmt.prog (cfg : Cfg) (s : Stmt) : WordProgram := s.code cfg 0 ++ [.scalar .accept]

theorem Stmt.prog_run (cfg : Cfg) {O : IntegerQuery → IntegerAnswer} {W : ℕ} (hW : 0 < W)
    {s : Stmt} {m m' : ℤ → BitVec W} {t : ℕ} {tr : List IntegerQuery}
    (hex : Exec cfg O s m t tr m') : WordRun (s.prog cfg) O 0 m (t + 1) tr m' := by
  have hC : Contains (s.prog cfg) 0 (s.code cfg 0) := by
    intro i hi; simp only [Stmt.prog, Nat.zero_add]; rw [List.getElem?_append_left hi]
  have h1 := Stmt.steps cfg hW hex (s.prog cfg) 0 hC
  have h2 : WordRun (s.prog cfg) O (0 + s.size) m' 1 [] m' := by
    apply WordRun.halt
    simp only [Stmt.prog, Nat.zero_add]
    rw [List.getElem?_append_right (by rw [Stmt.code_length])]
    simp [Stmt.code_length]
  simpa using h1.run h2

end ChenCapacityTerminals.Exact.HL


