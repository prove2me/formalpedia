-- Prove2me | solution 1 for RecoveryStorage3SUM.FN.fn_query
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T05:40:40.56517+00:00
-- url     : https://prove2.me/submissions/ad62c747-67f5-449f-8d93-e45e3c99b48f

import Mathlib
import Definitions.hex_b6.hex_51.Def_RecoveryStorage3SUM_Adaptive_OracleMachine
import Definitions.hex_07.hex_36.Def_RecoveryStorage3SUM_FNLayout
import Definitions.hex_f6.hex_e2.Def_RecoveryStorage3SUM_Adaptive_Protocol
import Definitions.hex_e6.hex_93.Def_MatroidSensOracle_WordRAM
import Theorems.hex_0a.hex_1d.Thm_RecoveryStorage3SUM_FN_fn_param_bounds

-- Bundle of RR_Core + RR_HV + RR_Lib (generated; paste into submissions)

/-!
# RR_Core: a structured language compiled to oracle word-RAM code

`Stmt` (primitive ops incl. coin and oracle evaluation, sequencing, if-negative, while-negative),
a compiler `Stmt.code cfg s base : List OInstr` with absolute jump targets, a big-step semantics
`Exec` on (memory, coin index) with exact step counts, and the simulation theorem
`Stmt.reach` : a run of `s` from `(m, c)` to `(m', c')` in `t` steps gives
`oexec N f P ω (t + fuel) base c m = oexec N f P ω fuel (base + s.size) c' m'`.
Also `exec_eq_oexec` relating `MatroidSensOracle.exec` and `oexec`.
-/

set_option autoImplicit false

namespace RS3_RR

open MatroidSensOracle RecoveryStorage3SUM.Adaptive

/-- The oracle environment of a run: domain size, function, coins. -/
structure Env where
  N : ℕ
  f : ℕ → ℕ
  ω : Coins

/-- Shorthand for `oexec` in an environment. -/
noncomputable abbrev Env.run (E : Env) {w : ℕ} (P : List OInstr) (t pc c : ℕ)
    (m : ℤ → BitVec w) : Option (ℤ → BitVec w) := oexec E.N E.f P E.ω t pc c m

def upd {w : ℕ} (m : ℤ → BitVec w) (a : ℤ) (v : BitVec w) : ℤ → BitVec w :=
  fun x => if x = a then v else m x

theorem upd_eq {w : ℕ} (m : ℤ → BitVec w) (a : ℤ) (v : BitVec w) (x : ℤ) :
    upd m a v x = if x = a then v else m x := rfl

@[simp] theorem upd_same {w : ℕ} (m : ℤ → BitVec w) (a : ℤ) (v : BitVec w) : upd m a v a = v := by
  simp [upd_eq]

theorem upd_ne {w : ℕ} (m : ℤ → BitVec w) (a : ℤ) (v : BitVec w) (x : ℤ) (h : x ≠ a) :
    upd m a v x = m x := by simp [upd_eq, h]

theorem upd_upd {w : ℕ} (m : ℤ → BitVec w) (a : ℤ) (v v' : BitVec w) :
    upd (upd m a v) a v' = upd m a v' := by
  funext x; simp only [upd_eq]; split_ifs <;> rfl

/-- The value returned by an oracle evaluation on the word `v`. -/
def oval (E : Env) {w : ℕ} (v : BitVec w) : BitVec w :=
  BitVec.ofNat w (if 0 ≤ v.toInt ∧ v.toInt < E.N then E.f v.toInt.toNat else 0)

/-- The value returned by the coin instruction with bound word `v` at coin index `c`. -/
noncomputable def cval (E : Env) {w : ℕ} (c : ℕ) (v : BitVec w) : BitVec w :=
  BitVec.ofNat w (draw (E.ω c) v.toNat)

/-- Non-control operations. -/
inductive Op where
  | one (i : ℤ)
  | add (i j k : ℤ)
  | sub (i j k : ℤ)
  | mul (i j k : ℤ)
  | udiv (i j k : ℤ)
  | umod (i j k : ℤ)
  | load (i j : ℤ)
  | store (i j : ℤ)
  | coin (i j : ℤ)
  | orc (i j : ℤ)

def Op.toO : Op → OInstr
  | .one i => .base (.one i)
  | .add i j k => .base (.add i j k)
  | .sub i j k => .base (.sub i j k)
  | .mul i j k => .base (.mul i j k)
  | .udiv i j k => .base (.udiv i j k)
  | .umod i j k => .base (.umod i j k)
  | .load i j => .base (.load i j)
  | .store i j => .base (.store i j)
  | .coin i j => .base (.coin i j)
  | .orc i j => .eval i j

/-- Coin increment of an operation. -/
def Op.dc : Op → ℕ
  | .coin _ _ => 1
  | _ => 0

/-- Effect of an operation on memory, with current coin index `c`. -/
noncomputable def Op.run (E : Env) {w : ℕ} (o : Op) (c : ℕ) (m : ℤ → BitVec w) : ℤ → BitVec w :=
  match o with
  | .one a => upd m a 1
  | .add a b d => upd m a (m b + m d)
  | .sub a b d => upd m a (m b - m d)
  | .mul a b d => upd m a (m b * m d)
  | .udiv a b d => upd m a (m b / m d)
  | .umod a b d => upd m a (m b % m d)
  | .load a b => upd m a (m (m b).toInt)
  | .store a b => upd m (m a).toInt (m b)
  | .coin a b => upd m a (cval E c (m b))
  | .orc a b => upd m a (oval E (m b))

/-! ## One-step lemmas for `oexec` -/

theorem oexec_op (E : Env) {w : ℕ} (P : List OInstr) (o : Op) (t pc c : ℕ) (m : ℤ → BitVec w)
    (h : P.getD pc (.base .halt) = o.toO) :
    E.run P (t + 1) pc c m = E.run P t (pc + 1) (c + o.dc) (o.run E c m) := by
  cases o <;> simp only [Env.run, oexec, h, Op.toO, Op.run, Op.dc, oval, cval] <;> rfl

theorem oexec_bltz (E : Env) {w : ℕ} (P : List OInstr) (i : ℤ) (l t pc c : ℕ)
    (m : ℤ → BitVec w) (h : P.getD pc (.base .halt) = .base (.bltz i l)) :
    E.run P (t + 1) pc c m = E.run P t (if (m i).toInt < 0 then l else pc + 1) c m := by
  simp only [Env.run, oexec, h]

theorem oexec_halt (E : Env) {w : ℕ} (P : List OInstr) (t pc c : ℕ)
    (m : ℤ → BitVec w) (h : P.getD pc (.base .halt) = .base .halt) :
    E.run P (t + 1) pc c m = some m := by
  simp only [Env.run, oexec, h]

theorem oexec_past_end (E : Env) {w : ℕ} (P : List OInstr) (t pc c : ℕ)
    (m : ℤ → BitVec w) (h : P.length ≤ pc) :
    E.run P (t + 1) pc c m = some m :=
  oexec_halt E P t pc c m (List.getD_eq_default _ _ h)

/-- Once halted, more fuel gives the same result. -/
theorem oexec_mono (E : Env) {w : ℕ} (P : List OInstr) :
    ∀ (t pc c : ℕ) (m out : ℤ → BitVec w), E.run P t pc c m = some out →
      ∀ t', t ≤ t' → E.run P t' pc c m = some out := by
  intro t
  induction t with
  | zero => intro pc c m out h; simp [Env.run, oexec] at h
  | succ t ih =>
    intro pc c m out h t' ht'
    obtain ⟨t'', rfl⟩ : ∃ t'', t' = t'' + 1 := ⟨t' - 1, by omega⟩
    simp only [Env.run, oexec] at h ⊢
    rcases hP : P.getD pc (.base .halt) with I | ⟨i, j⟩
    · cases I <;> simp only [hP] at h ⊢ <;> first
        | exact h
        | exact ih _ _ _ _ h _ (by omega)
    · simp only [hP] at h ⊢; exact ih _ _ _ _ h _ (by omega)

/-! ## Exact multi-step reachability -/

/-- From `(pc, c, m)` the machine reaches `(pc', c', m')` in exactly `k` steps without halting. -/
def Reach (E : Env) {w : ℕ} (P : List OInstr) (pc c : ℕ) (m : ℤ → BitVec w) (pc' c' : ℕ)
    (m' : ℤ → BitVec w) (k : ℕ) : Prop :=
  ∀ fuel, E.run P (k + fuel) pc c m = E.run P fuel pc' c' m'

theorem Reach.refl (E : Env) {w : ℕ} (P : List OInstr) (pc c : ℕ) (m : ℤ → BitVec w) :
    Reach E P pc c m pc c m 0 := fun fuel => by rw [Nat.zero_add]

theorem Reach.trans {E : Env} {w : ℕ} {P : List OInstr} {pc1 c1 pc2 c2 pc3 c3 : ℕ}
    {m1 m2 m3 : ℤ → BitVec w} {k1 k2 : ℕ} (h1 : Reach E P pc1 c1 m1 pc2 c2 m2 k1)
    (h2 : Reach E P pc2 c2 m2 pc3 c3 m3 k2) : Reach E P pc1 c1 m1 pc3 c3 m3 (k1 + k2) :=
  fun fuel => by rw [Nat.add_assoc, h1, h2]

theorem Reach.congr {E : Env} {w : ℕ} {P : List OInstr} {pc c pc' c' pc'' c'' : ℕ}
    {m m' : ℤ → BitVec w} {k k' : ℕ} (h : Reach E P pc c m pc' c' m' k) (e1 : pc' = pc'')
    (e2 : c' = c'') (e3 : k = k') : Reach E P pc c m pc'' c'' m' k' := e1 ▸ e2 ▸ e3 ▸ h

theorem Reach.op {E : Env} {w : ℕ} {P : List OInstr} {o : Op} {pc c : ℕ} (m : ℤ → BitVec w)
    (h : P.getD pc (.base .halt) = o.toO) :
    Reach E P pc c m (pc + 1) (c + o.dc) (o.run E c m) 1 := fun fuel => by
  rw [Nat.add_comm 1 fuel]; exact oexec_op E P o fuel pc c m h

theorem Reach.bltzT {E : Env} {w : ℕ} {P : List OInstr} {i : ℤ} {l pc c : ℕ}
    {m : ℤ → BitVec w} (h : P.getD pc (.base .halt) = .base (.bltz i l)) (hc : (m i).toInt < 0) :
    Reach E P pc c m l c m 1 := fun fuel => by
  rw [Nat.add_comm 1 fuel, oexec_bltz E P i l fuel pc c m h, if_pos hc]

theorem Reach.bltzF {E : Env} {w : ℕ} {P : List OInstr} {i : ℤ} {l pc c : ℕ}
    {m : ℤ → BitVec w} (h : P.getD pc (.base .halt) = .base (.bltz i l)) (hc : ¬ (m i).toInt < 0) :
    Reach E P pc c m (pc + 1) c m 1 := fun fuel => by
  rw [Nat.add_comm 1 fuel, oexec_bltz E P i l fuel pc c m h, if_neg hc]

/-- Reaching a halt gives the final memory. -/
theorem Reach.halts {E : Env} {w : ℕ} {P : List OInstr} {pc c pc' c' : ℕ}
    {m m' : ℤ → BitVec w} {k : ℕ} (h : Reach E P pc c m pc' c' m' k)
    (hh : P.getD pc' (.base .halt) = .base .halt) :
    ∀ T, k + 1 ≤ T → E.run P T pc c m = some m' := by
  intro T hT
  obtain ⟨j, rfl⟩ : ∃ j, T = k + (j + 1) := ⟨T - k - 1, by omega⟩
  rw [h]; exact oexec_halt E P j pc' c' m' hh

/-! ## Code containment -/

/-- `code` occurs in `P` at position `base`. -/
def Contains (P : List OInstr) (base : ℕ) (code : List OInstr) : Prop :=
  ∀ i < code.length, P[base + i]? = code[i]?

theorem Contains.left {P : List OInstr} {base : ℕ} {a b : List OInstr}
    (h : Contains P base (a ++ b)) : Contains P base a := by
  intro i hi
  have := h i (by simp; omega)
  rw [this, List.getElem?_append_left hi]

theorem Contains.right {P : List OInstr} {base : ℕ} {a b : List OInstr}
    (h : Contains P base (a ++ b)) : Contains P (base + a.length) b := by
  intro i hi
  have := h (a.length + i) (by simp; omega)
  rw [← Nat.add_assoc] at this
  rw [this, List.getElem?_append_right (by omega)]
  simp

theorem Contains.congr {P : List OInstr} {b b' : ℕ} {c : List OInstr}
    (h : Contains P b c) (e : b = b') : Contains P b' c := e ▸ h

theorem Contains.getD {P : List OInstr} {base : ℕ} {a : List OInstr}
    (h : Contains P base a) (i : ℕ) (hi : i < a.length) :
    P.getD (base + i) (.base .halt) = a[i] := by
  rw [List.getD_eq_getElem?_getD, h i hi]; simp [hi]

theorem Contains.self (code rest : List OInstr) : Contains (code ++ rest) 0 code := by
  intro i hi; rw [Nat.zero_add, List.getElem?_append_left hi]

/-! ## Statements -/

/-- Two reserved scratch cells used by unconditional jumps. -/
structure Cfg where
  j1 : ℤ
  j2 : ℤ
  hne : j1 ≠ j2

/-- Effect of a jump on the scratch cells: `[j1] := 1`, `[j2] := -1`. -/
noncomputable def setJ (E : Env) {w : ℕ} (cfg : Cfg) (m : ℤ → BitVec w) : ℤ → BitVec w :=
  (Op.sub cfg.j2 cfg.j2 cfg.j1).run E 0 ((Op.sub cfg.j2 cfg.j1 cfg.j1).run E 0
    ((Op.one cfg.j1).run E 0 m))

/-- `setJ` does not depend on the environment. -/
theorem setJ_env (E E' : Env) {w : ℕ} (cfg : Cfg) (m : ℤ → BitVec w) : setJ E cfg m = setJ E' cfg m :=
  rfl

theorem setJ_ne (E : Env) {w : ℕ} (cfg : Cfg) (m : ℤ → BitVec w) (x : ℤ) (h1 : x ≠ cfg.j1)
    (h2 : x ≠ cfg.j2) : setJ E cfg m x = m x := by
  simp [setJ, Op.run, upd_eq, h1, h2]

inductive Stmt where
  | skip
  | op (o : Op)
  | seq (a b : Stmt)
  | ite (c : ℤ) (a b : Stmt)      -- if [c] < 0 then a else b
  | loop (c : ℤ) (body : Stmt)    -- while [c] < 0 do body

def jumpCode (cfg : Cfg) (target : ℕ) : List OInstr :=
  [.base (.one cfg.j1), .base (.sub cfg.j2 cfg.j1 cfg.j1), .base (.sub cfg.j2 cfg.j2 cfg.j1),
   .base (.bltz cfg.j2 target)]

def Stmt.size : Stmt → ℕ
  | .skip => 0
  | .op _ => 1
  | .seq a b => a.size + b.size
  | .ite _ a b => 1 + b.size + 4 + a.size
  | .loop _ body => 1 + 4 + body.size + 4

/-- Code of a statement placed at absolute position `base`. -/
def Stmt.code (cfg : Cfg) : Stmt → ℕ → List OInstr
  | .skip, _ => []
  | .op o, _ => [o.toO]
  | .seq a b, base => a.code cfg base ++ b.code cfg (base + a.size)
  | .ite c a b, base =>
      [.base (.bltz c (base + 1 + b.size + 4))] ++ b.code cfg (base + 1) ++
        jumpCode cfg (base + 1 + b.size + 4 + a.size) ++ a.code cfg (base + 1 + b.size + 4)
  | .loop c body, base =>
      [.base (.bltz c (base + 5))] ++ jumpCode cfg (base + 5 + body.size + 4) ++
        body.code cfg (base + 5) ++ jumpCode cfg base

theorem Stmt.code_length (cfg : Cfg) (s : Stmt) (base : ℕ) :
    (s.code cfg base).length = s.size := by
  induction s generalizing base with
  | skip => rfl
  | op => rfl
  | seq a b iha ihb => simp [Stmt.code, Stmt.size, iha, ihb]
  | ite c a b iha ihb => simp [Stmt.code, Stmt.size, iha, ihb, jumpCode]; omega
  | loop c body ih => simp [Stmt.code, Stmt.size, ih, jumpCode]; omega

/-- Big-step semantics: `Exec cfg E s m c t m' c'` — from memory `m` and coin index `c`,
statement `s` terminates with memory `m'` and coin index `c'` after exactly `t` steps. -/
inductive Exec (cfg : Cfg) (E : Env) {w : ℕ} :
    Stmt → (ℤ → BitVec w) → ℕ → ℕ → (ℤ → BitVec w) → ℕ → Prop where
  | skip (m c) : Exec cfg E .skip m c 0 m c
  | op (o m c) : Exec cfg E (.op o) m c 1 (o.run E c m) (c + o.dc)
  | seq (a b m c m1 c1 m2 c2 t1 t2) (ha : Exec cfg E a m c t1 m1 c1)
      (hb : Exec cfg E b m1 c1 t2 m2 c2) : Exec cfg E (.seq a b) m c (t1 + t2) m2 c2
  | iteT (x a b m c m' c' t) (hc : (m x).toInt < 0) (ha : Exec cfg E a m c t m' c') :
      Exec cfg E (.ite x a b) m c (t + 1) m' c'
  | iteF (x a b m c m' c' t) (hc : ¬ (m x).toInt < 0) (hb : Exec cfg E b m c t m' c') :
      Exec cfg E (.ite x a b) m c (t + 5) (setJ E cfg m') c'
  | loopF (x body m c) (hc : ¬ (m x).toInt < 0) :
      Exec cfg E (.loop x body) m c 5 (setJ E cfg m) c
  | loopT (x body m c m1 c1 m2 c2 t1 t2) (hc : (m x).toInt < 0)
      (hb : Exec cfg E body m c t1 m1 c1)
      (hrest : Exec cfg E (.loop x body) (setJ E cfg m1) c1 t2 m2 c2) :
      Exec cfg E (.loop x body) m c (t1 + 5 + t2) m2 c2

theorem bv_zero_sub_one_toInt (w : ℕ) (hw : 0 < w) : ((0 : BitVec w) - 1).toInt < 0 := by
  have : (0 : BitVec w) - 1 = BitVec.allOnes w := by
    rw [← BitVec.neg_one_eq_allOnes]; simp
  rw [this, BitVec.toInt_allOnes, if_pos hw]; norm_num

theorem jump_reach (E : Env) (cfg : Cfg) (P : List OInstr) {w : ℕ} (hw : 0 < w)
    (base target c : ℕ) (h : Contains P base (jumpCode cfg target)) (m : ℤ → BitVec w) :
    Reach E P base c m target c (setJ E cfg m) 4 := by
  have e0 := h.getD 0 (by simp [jumpCode])
  have e1 := h.getD 1 (by simp [jumpCode])
  have e2 := h.getD 2 (by simp [jumpCode])
  have e3 := h.getD 3 (by simp [jumpCode])
  simp only [jumpCode, List.getElem_cons_zero, List.getElem_cons_succ, Nat.add_zero] at e0 e1 e2 e3
  have r0 := Reach.op (E := E) (o := .one cfg.j1) (c := c) m e0
  have r1 := Reach.op (E := E) (o := .sub cfg.j2 cfg.j1 cfg.j1) (c := c + 0)
    ((Op.one cfg.j1).run E c m) e1
  have r2 := Reach.op (E := E) (o := .sub cfg.j2 cfg.j2 cfg.j1) (c := c + 0 + 0)
    ((Op.sub cfg.j2 cfg.j1 cfg.j1).run E (c + 0) ((Op.one cfg.j1).run E c m)) e2
  have hneg : ((setJ E cfg m) cfg.j2).toInt < 0 := by
    have h1 := cfg.hne
    simp only [setJ, Op.run, upd_eq, if_neg h1, if_neg (Ne.symm h1), if_true, sub_self]
    exact bv_zero_sub_one_toInt w hw
  have r3 := Reach.bltzT (E := E) (c := c) (m := setJ E cfg m) e3 hneg
  have := ((r0.trans r1).trans r2)
  simp only [Op.dc, Nat.add_zero] at this
  have := this.trans (Reach.congr r3 rfl rfl rfl)
  refine Reach.congr ?_ rfl rfl rfl
  convert this using 2

/-- **Simulation theorem.** A big-step run of `s` is an exact multi-step run of its code. -/
theorem Stmt.reach (cfg : Cfg) {E : Env} {w : ℕ} (hw : 0 < w)
    {s : Stmt} {m m' : ℤ → BitVec w} {c c' t : ℕ}
    (hex : Exec cfg E s m c t m' c') :
    ∀ (P : List OInstr) (base : ℕ), Contains P base (s.code cfg base) →
      Reach E P base c m (base + s.size) c' m' t := by
  induction hex with
  | skip m c => intro P base _; simpa [Stmt.size] using Reach.refl E P base c m
  | op o m c =>
    intro P base hP
    have e := hP.getD 0 (by simp [Stmt.code])
    simp only [Stmt.code, List.getElem_cons_zero, Nat.add_zero] at e
    simpa [Stmt.size] using Reach.op (E := E) (c := c) m e
  | seq a b m c m1 c1 m2 c2 t1 t2 ha hb iha ihb =>
    intro P base hP
    simp only [Stmt.code] at hP
    have h1 := iha P base hP.left
    have h2 := ihb P (base + a.size) (by
      have := hP.right; rwa [Stmt.code_length] at this)
    have := h1.trans h2
    simpa [Stmt.size, Nat.add_assoc] using this
  | iteT x a b m c m' c' t hc ha iha =>
    intro P base hP
    simp only [Stmt.code] at hP
    have e := hP.left.left.left.getD 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.add_zero] at e
    have h1 := Reach.bltzT (E := E) (c := c) e hc
    have hA := hP.right.congr (b' := base + 1 + b.size + 4)
      (by simp [Stmt.code_length, jumpCode]; omega)
    have h2 := iha P (base + 1 + b.size + 4) hA
    refine Reach.congr (h1.trans h2) ?_ rfl ?_
    · simp [Stmt.size]; omega
    · omega
  | iteF x a b m c m' c' t hc hb ihb =>
    intro P base hP
    simp only [Stmt.code] at hP
    have e := hP.left.left.left.getD 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.add_zero] at e
    have h1 := Reach.bltzF (E := E) (c := c) e hc
    have hB := hP.left.left.right.congr (b' := base + 1) (by simp)
    have h2 := ihb P (base + 1) hB
    have hJ := hP.left.right.congr (b' := base + 1 + b.size) (by simp [Stmt.code_length]; omega)
    have h3 := jump_reach E cfg P hw _ _ c' hJ m'
    refine Reach.congr ((h1.trans h2).trans h3) ?_ rfl ?_
    · simp [Stmt.size]; omega
    · omega
  | loopF x body m c hc =>
    intro P base hP
    simp only [Stmt.code] at hP
    have e := hP.left.left.left.getD 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.add_zero] at e
    have h1 := Reach.bltzF (E := E) (c := c) e hc
    have hJ := hP.left.left.right.congr (b' := base + 1) (by simp)
    have h3 := jump_reach E cfg P hw _ _ c hJ m
    refine Reach.congr (h1.trans h3) ?_ rfl ?_
    · simp [Stmt.size]; omega
    · omega
  | loopT x body m c m1 c1 m2 c2 t1 t2 hc hb hrest ihb ihrest =>
    intro P base hP
    have hP0 := hP
    simp only [Stmt.code] at hP
    have e := hP.left.left.left.getD 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.add_zero] at e
    have h1 := Reach.bltzT (E := E) (c := c) e hc
    have hBd := hP.left.right.congr (b' := base + 5) (by simp [jumpCode])
    have h2 := ihb P (base + 5) hBd
    have hJ := hP.right.congr (b' := base + 5 + body.size)
      (by simp [jumpCode, Stmt.code_length]; omega)
    have h3 := jump_reach E cfg P hw _ base c1 hJ m1
    have h4 := ihrest P base hP0
    refine Reach.congr (((h1.trans h2).trans h3).trans h4) rfl rfl ?_
    omega

/-- The required form: `oexec (t + fuel) base c m = oexec fuel (base + len) c' m'`. -/
theorem Stmt.sim (cfg : Cfg) {E : Env} {w : ℕ} (hw : 0 < w)
    {s : Stmt} {m m' : ℤ → BitVec w} {c c' t : ℕ}
    (hex : Exec cfg E s m c t m' c') (P : List OInstr) (base : ℕ)
    (hP : Contains P base (s.code cfg base)) (fuel : ℕ) :
    oexec E.N E.f P E.ω (t + fuel) base c m =
      oexec E.N E.f P E.ω fuel (base + (s.code cfg base).length) c' m' := by
  rw [Stmt.code_length]; exact Stmt.reach cfg hw hex P base hP fuel

/-- The whole program: the statement followed by `halt`. -/
def Stmt.prog (cfg : Cfg) (s : Stmt) : List OInstr := s.code cfg 0 ++ [.base .halt]

theorem Stmt.prog_run (cfg : Cfg) {E : Env} {w : ℕ} (hw : 0 < w)
    {s : Stmt} {m m' : ℤ → BitVec w} {c c' t : ℕ}
    (hex : Exec cfg E s m c t m' c') :
    ∀ T, t + 1 ≤ T → oexec E.N E.f (s.prog cfg) E.ω T 0 c m = some m' := by
  have h1 := Stmt.reach cfg hw hex (s.prog cfg) 0 (Contains.self _ _)
  refine h1.halts ?_
  simp only [Stmt.prog, Nat.zero_add]
  rw [List.getD_append_right _ _ _ _ (by rw [Stmt.code_length])]
  simp [Stmt.code_length]

/-! ## Relation with the coin RAM `exec` (programs without `eval`) -/

theorem exec_eq_oexec {w : ℕ} (N : ℕ) (f : ℕ → ℕ) (P : List Instr) (ω : Coins) :
    ∀ (t pc c : ℕ) (m : ℤ → BitVec w),
      exec P ω t pc c m = oexec N f (P.map OInstr.base) ω t pc c m := by
  intro t
  induction t with
  | zero => intro pc c m; simp [exec, oexec]
  | succ t ih =>
    intro pc c m
    have hg : (P.map OInstr.base).getD pc (.base .halt) = .base (P.getD pc .halt) :=
      List.getD_map P Instr.halt OInstr.base
    rw [exec, oexec, hg]
    cases P.getD pc .halt <;> simp only [ih]

/-- Erase the `eval` instructions (into `halt`). -/
def unbase : OInstr → Instr
  | .base I => I
  | .eval _ _ => .halt

def Op.EvalFree : Op → Prop
  | .orc _ _ => False
  | _ => True

def Op.CoinFree : Op → Prop
  | .coin _ _ => False
  | _ => True

def Stmt.EvalFree : Stmt → Prop
  | .skip => True
  | .op o => o.EvalFree
  | .seq a b => a.EvalFree ∧ b.EvalFree
  | .ite _ a b => a.EvalFree ∧ b.EvalFree
  | .loop _ b => b.EvalFree

def Stmt.CoinFree : Stmt → Prop
  | .skip => True
  | .op o => o.CoinFree
  | .seq a b => a.CoinFree ∧ b.CoinFree
  | .ite _ a b => a.CoinFree ∧ b.CoinFree
  | .loop _ b => b.CoinFree

theorem Stmt.code_evalFree (cfg : Cfg) (s : Stmt) (hs : s.EvalFree) (base : ℕ) :
    (s.code cfg base).map (OInstr.base ∘ unbase) = s.code cfg base := by
  induction s generalizing base with
  | skip => rfl
  | op o => cases o <;> simp_all [Stmt.code, Stmt.EvalFree, Op.EvalFree, Op.toO, unbase]
  | seq a b iha ihb =>
    simp only [Stmt.EvalFree] at hs; simp [Stmt.code, List.map_append, iha hs.1, ihb hs.2]
  | ite x a b iha ihb =>
    simp only [Stmt.EvalFree] at hs
    simp [Stmt.code, List.map_append, iha hs.1, ihb hs.2, jumpCode, unbase]
  | loop x b ih =>
    simp only [Stmt.EvalFree] at hs
    simp [Stmt.code, List.map_append, ih hs, jumpCode, unbase]

/-- An eval-free program, read as a coin-RAM program, runs exactly like the oracle program. -/
theorem Stmt.exec_prog (cfg : Cfg) (s : Stmt) (hs : s.EvalFree) {w : ℕ} (N : ℕ) (f : ℕ → ℕ)
    (ω : Coins) (t pc c : ℕ) (m : ℤ → BitVec w) :
    exec ((s.prog cfg).map unbase) ω t pc c m = oexec N f (s.prog cfg) ω t pc c m := by
  rw [exec_eq_oexec N f, List.map_map]
  congr 1
  simp only [Stmt.prog, List.map_append, Stmt.code_evalFree cfg s hs]
  rfl

theorem Stmt.code_coinFree (cfg : Cfg) (s : Stmt) (hs : s.CoinFree) (base : ℕ) (i j : ℤ) :
    OInstr.base (.coin i j) ∉ s.code cfg base := by
  induction s generalizing base with
  | skip => simp [Stmt.code]
  | op o => cases o <;> simp_all [Stmt.code, Stmt.CoinFree, Op.CoinFree, Op.toO]
  | seq a b iha ihb =>
    simp only [Stmt.CoinFree] at hs; simp [Stmt.code, iha hs.1, ihb hs.2]
  | ite x a b iha ihb =>
    simp only [Stmt.CoinFree] at hs; simp [Stmt.code, iha hs.1, ihb hs.2, jumpCode]
  | loop x b ih =>
    simp only [Stmt.CoinFree] at hs; simp [Stmt.code, ih hs, jumpCode]

theorem Stmt.prog_coinFree (cfg : Cfg) (s : Stmt) (hs : s.CoinFree) :
    OCoinFree (s.prog cfg) := by
  intro i j h
  simp only [Stmt.prog, List.mem_append, List.mem_singleton] at h
  rcases h with h | h
  · exact s.code_coinFree cfg hs 0 i j h
  · cases h

/-- In a coin-free statement the coin index never changes and coins are irrelevant. -/
theorem Exec.coin_const {cfg : Cfg} {E : Env} {w : ℕ} {s : Stmt} {m m' : ℤ → BitVec w}
    {c c' t : ℕ} (h : Exec cfg E s m c t m' c') (hs : s.CoinFree) : c' = c := by
  induction h with
  | skip => rfl
  | op o m c => cases o <;> simp_all [Stmt.CoinFree, Op.CoinFree, Op.dc]
  | seq a b m c m1 c1 m2 c2 t1 t2 _ _ iha ihb =>
    simp only [Stmt.CoinFree] at hs; rw [ihb hs.2, iha hs.1]
  | iteT x a b m c m' c' t _ _ ih => exact ih (by simp only [Stmt.CoinFree] at hs; exact hs.1)
  | iteF x a b m c m' c' t _ _ ih => exact ih (by simp only [Stmt.CoinFree] at hs; exact hs.2)
  | loopF => rfl
  | loopT x body m c m1 c1 m2 c2 t1 t2 _ _ _ ihb ihr =>
    rw [ihr hs, ihb (by simpa [Stmt.CoinFree] using hs)]

end RS3_RR

/-!
# RR_HV: a no-aliasing layer over `Stmt` (oracle word RAM)

Variables `Fin NV` live at cells `-(16+x)`, arrays `Fin NA` are interleaved at
`-(100 + 32 k + t)`, and the nonnegative cells form the external memory `e`
(input, stored string, output). Cells `-1 .. -15` are compiler temporaries.
Big-step semantics `HExec E s A c t A' c'` on the abstract state, with exact step counts and the
coin index, and a compiler-correctness theorem `HExec.sim` (covers coins and oracle evaluation).
-/

set_option autoImplicit false

namespace RS3_RR

open MatroidSensOracle RecoveryStorage3SUM.Adaptive

abbrev NV : ℕ := 64
abbrev NA : ℕ := 32

def hcfg : Cfg := ⟨-1, -2, by decide⟩

def TONE : ℤ := -3
def TA : ℤ := -4
def TB : ℤ := -5
def TN : ℤ := -6

def vaddr (x : Fin NV) : ℤ := -(16 + (x : ℤ))
def aaddr (t : Fin NA) (k : ℕ) : ℤ := -(100 + 32 * (k : ℤ) + (t : ℤ))

def Tmp (a : ℤ) : Prop := -15 ≤ a ∧ a ≤ -1

/-! ## Constants -/

def bnatF (dst : ℤ) : ℕ → ℕ → Stmt
  | 0, _ => .op (.sub dst dst dst)
  | f + 1, n =>
    if n = 0 then .op (.sub dst dst dst)
    else if n % 2 = 0 then .seq (bnatF dst f (n / 2)) (.op (.add dst dst dst))
    else .seq (bnatF dst f (n / 2)) (.seq (.op (.add dst dst dst)) (.op (.add dst dst TONE)))

/-- Build the natural number `n` in `dst` (binary method; needs `[TONE] = 1`). -/
def bnat (dst : ℤ) (n : ℕ) : Stmt := bnatF dst n n

theorem bnatF_fuel (dst : ℤ) : ∀ f g n : ℕ, n ≤ f → n ≤ g → bnatF dst f n = bnatF dst g n := by
  intro f
  induction f with
  | zero =>
    intro g n hf _
    have : n = 0 := by omega
    subst this; cases g <;> simp [bnatF]
  | succ f ih =>
    intro g n hf hg
    by_cases hn : n = 0
    · subst hn; cases g <;> simp [bnatF]
    · obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
      simp only [bnatF, if_neg hn]
      rw [ih g' (n / 2) (by omega) (by omega)]

theorem bnat_zero (dst : ℤ) : bnat dst 0 = .op (.sub dst dst dst) := rfl

theorem bnat_succ (dst : ℤ) (k : ℕ) : bnat dst (k + 1) =
    if (k + 1) % 2 = 0 then .seq (bnat dst ((k + 1) / 2)) (.op (.add dst dst dst))
    else .seq (bnat dst ((k + 1) / 2)) (.seq (.op (.add dst dst dst)) (.op (.add dst dst TONE))) := by
  unfold bnat
  rw [bnatF, if_neg (Nat.succ_ne_zero k), bnatF_fuel dst k ((k + 1) / 2) ((k + 1) / 2) (by omega) le_rfl]

theorem bnat_exec {w : ℕ} (E : Env) (dst : ℤ) (hd : dst ≠ TONE) (n : ℕ) :
    ∀ (m : ℤ → BitVec w) (c : ℕ), m TONE = 1 →
      Exec hcfg E (bnat dst n) m c (bnat dst n).size (upd m dst (BitVec.ofNat w n)) c := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro m c hone
    match n with
    | 0 =>
      rw [bnat_zero]
      have := Exec.op (cfg := hcfg) (E := E) (.sub dst dst dst) m c
      simp only [Op.run, Op.dc, BitVec.sub_self, Nat.add_zero] at this
      simpa [Stmt.size] using this
    | k + 1 =>
      have hlt : (k + 1) / 2 < k + 1 := by omega
      have E1 := ih _ hlt m c hone
      by_cases hev : (k + 1) % 2 = 0
      · rw [bnat_succ, if_pos hev]
        have E2 := Exec.op (cfg := hcfg) (E := E) (.add dst dst dst)
          (upd m dst (BitVec.ofNat w ((k + 1) / 2))) c
        have E3 := Exec.seq _ _ _ _ _ _ _ _ _ _ E1 E2
        simp only [Op.run, Op.dc, upd_upd, Nat.add_zero] at E3
        have hv : (upd m dst (BitVec.ofNat w ((k + 1) / 2)) dst +
            upd m dst (BitVec.ofNat w ((k + 1) / 2)) dst) = BitVec.ofNat w (k + 1) := by
          rw [upd_same, ← BitVec.ofNat_add]; congr 1; omega
        rw [hv] at E3
        simpa [Stmt.size] using E3
      · rw [bnat_succ, if_neg hev]
        have E2 := Exec.op (cfg := hcfg) (E := E) (.add dst dst dst)
          (upd m dst (BitVec.ofNat w ((k + 1) / 2))) c
        simp only [Op.run, Op.dc, upd_upd, Nat.add_zero] at E2
        have E3 := Exec.op (cfg := hcfg) (E := E) (.add dst dst TONE)
          (upd m dst (upd m dst (BitVec.ofNat w ((k + 1) / 2)) dst +
            upd m dst (BitVec.ofNat w ((k + 1) / 2)) dst)) c
        simp only [Op.run, Op.dc, upd_upd, Nat.add_zero] at E3
        have E4 := Exec.seq _ _ _ _ _ _ _ _ _ _ E1 (Exec.seq _ _ _ _ _ _ _ _ _ _ E2 E3)
        have hv : (upd m dst (upd m dst (BitVec.ofNat w ((k + 1) / 2)) dst +
            upd m dst (BitVec.ofNat w ((k + 1) / 2)) dst) dst +
            upd m dst (upd m dst (BitVec.ofNat w ((k + 1) / 2)) dst +
            upd m dst (BitVec.ofNat w ((k + 1) / 2)) dst) TONE) = BitVec.ofNat w (k + 1) := by
          simp only [upd_same, upd_ne _ _ _ _ (Ne.symm hd), hone]
          rw [show (1 : BitVec w) = BitVec.ofNat w 1 from rfl]
          simp only [← BitVec.ofNat_add]; congr 1; omega
        rw [hv] at E4
        simpa [Stmt.size, Nat.add_assoc] using E4

def bconst (dst : ℤ) (c : ℤ) : Stmt :=
  if 0 ≤ c then .seq (.op (.one TONE)) (bnat dst c.toNat)
  else .seq (.op (.one TONE)) (.seq (bnat dst (-c).toNat)
    (.seq (.op (.sub TN TN TN)) (.op (.sub dst TN dst))))

theorem bconst_exec {w : ℕ} (E : Env) (dst : ℤ) (hd : dst ≠ TONE)
    (hdn : dst ≠ TN) (k : ℤ) (m : ℤ → BitVec w) (c : ℕ) :
    ∃ m', Exec hcfg E (bconst dst k) m c (bconst dst k).size m' c ∧ m' dst = BitVec.ofInt w k ∧
      ∀ x, x ≠ dst → x ≠ TONE → x ≠ TN → m' x = m x := by
  have E1 := Exec.op (cfg := hcfg) (E := E) (.one TONE) m c
  simp only [Op.dc, Nat.add_zero] at E1
  have h1 : (Op.one TONE).run E c m TONE = 1 := by simp [Op.run]
  by_cases hc : 0 ≤ k
  · simp only [bconst, if_pos hc]
    have E2 := bnat_exec E dst hd k.toNat _ c h1
    refine ⟨_, by simpa [Stmt.size] using Exec.seq _ _ _ _ _ _ _ _ _ _ E1 E2, ?_, ?_⟩
    · rw [upd_same, ← BitVec.ofInt_natCast]; congr 1; omega
    · intro x h1 h2 _; simp [upd_eq, Op.run, h1, h2]
  · simp only [bconst, if_neg hc]
    have E2 := bnat_exec E dst hd (-k).toNat _ c h1
    set m2 := upd ((Op.one TONE).run E c m) dst (BitVec.ofNat w (-k).toNat)
    have E3 := Exec.op (cfg := hcfg) (E := E) (.sub TN TN TN) m2 c
    simp only [Op.dc, Nat.add_zero] at E3
    have E4 := Exec.op (cfg := hcfg) (E := E) (.sub dst TN dst) ((Op.sub TN TN TN).run E c m2) c
    simp only [Op.dc, Nat.add_zero] at E4
    have E5 := Exec.seq _ _ _ _ _ _ _ _ _ _ E1 (Exec.seq _ _ _ _ _ _ _ _ _ _ E2
      (Exec.seq _ _ _ _ _ _ _ _ _ _ E3 E4))
    refine ⟨_, by simpa [Stmt.size] using E5, ?_, ?_⟩
    · simp only [Op.run, upd_same, upd_ne _ _ _ _ hdn, BitVec.sub_self, BitVec.zero_sub, m2]
      rw [← BitVec.ofInt_natCast, ← BitVec.ofInt_neg]; congr 1; omega
    · intro x h1 h2 h3
      simp [Op.run, upd_eq, h1, h2, h3, m2]

/-! ## Abstract state -/

structure St (w : ℕ) where
  v : Fin NV → BitVec w
  a : Fin NA → ℕ → BitVec w
  e : ℕ → BitVec w

def St.setv {w : ℕ} (A : St w) (x : Fin NV) (u : BitVec w) : St w :=
  ⟨Function.update A.v x u, A.a, A.e⟩
def St.seta {w : ℕ} (A : St w) (t : Fin NA) (k : ℕ) (u : BitVec w) : St w :=
  ⟨A.v, Function.update A.a t (Function.update (A.a t) k u), A.e⟩
def St.sete {w : ℕ} (A : St w) (n : ℕ) (u : BitVec w) : St w :=
  ⟨A.v, A.a, Function.update A.e n u⟩

/-- Natural-number reading of a variable (nonnegative values). -/
def St.nat {w : ℕ} (A : St w) (x : Fin NV) : ℕ := (A.v x).toInt.toNat

/-- `m` represents `A`. -/
def Rep {w : ℕ} (m : ℤ → BitVec w) (A : St w) : Prop :=
  (∀ x, m (vaddr x) = A.v x) ∧ (∀ t k, m (aaddr t k) = A.a t k) ∧ (∀ n : ℕ, m n = A.e n)

theorem vaddr_ne_aaddr (x : Fin NV) (t : Fin NA) (k : ℕ) : vaddr x ≠ aaddr t k := by
  unfold vaddr aaddr; have : (x : ℕ) < 64 := x.isLt; omega
theorem vaddr_ne_nat (x : Fin NV) (n : ℕ) : vaddr x ≠ (n : ℤ) := by unfold vaddr; omega
theorem aaddr_ne_nat (t : Fin NA) (k n : ℕ) : aaddr t k ≠ (n : ℤ) := by unfold aaddr; omega
theorem vaddr_inj {x y : Fin NV} (h : vaddr x = vaddr y) : x = y := by
  unfold vaddr at h; ext; omega
theorem aaddr_inj {t s : Fin NA} {k l : ℕ} (h : aaddr t k = aaddr s l) : t = s ∧ k = l := by
  unfold aaddr at h; have : (t : ℕ) < 32 := t.isLt; have : (s : ℕ) < 32 := s.isLt
  constructor
  · ext; omega
  · omega
theorem tmp_ne_vaddr {a : ℤ} (h : Tmp a) (x : Fin NV) : a ≠ vaddr x := by
  unfold Tmp at h; unfold vaddr; omega
theorem tmp_ne_aaddr {a : ℤ} (h : Tmp a) (t : Fin NA) (k : ℕ) : a ≠ aaddr t k := by
  unfold Tmp at h; unfold aaddr; omega
theorem tmp_ne_nat {a : ℤ} (h : Tmp a) (n : ℕ) : a ≠ (n : ℤ) := by unfold Tmp at h; omega

theorem Rep.of_eq {w : ℕ} {m m' : ℤ → BitVec w} {A : St w} (h : Rep m A)
    (hm : ∀ x, ¬ Tmp x → m' x = m x) : Rep m' A := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun x => ?_, fun t k => ?_, fun n => ?_⟩
  · rw [hm _ (fun h => tmp_ne_vaddr h x rfl), h1]
  · rw [hm _ (fun h => tmp_ne_aaddr h t k rfl), h2]
  · rw [hm _ (fun h => tmp_ne_nat h n rfl), h3]

theorem Rep.tmp {w : ℕ} {m : ℤ → BitVec w} {A : St w} (h : Rep m A) {a : ℤ} (ha : Tmp a)
    (u : BitVec w) : Rep (upd m a u) A :=
  h.of_eq (fun x hx => by simp only [upd_eq]; rw [if_neg]; rintro rfl; exact hx ha)

theorem Rep.jump {w : ℕ} (E : Env) {m : ℤ → BitVec w} {A : St w} (h : Rep m A) :
    Rep (setJ E hcfg m) A := by
  unfold setJ
  simp only [Op.run]
  exact ((h.tmp (by unfold Tmp hcfg; decide) _).tmp (by unfold Tmp hcfg; decide) _).tmp
    (by unfold Tmp hcfg; decide) _

theorem Rep.setv {w : ℕ} {m : ℤ → BitVec w} {A : St w} (h : Rep m A) (x : Fin NV) (u : BitVec w) :
    Rep (upd m (vaddr x) u) (A.setv x u) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun y => ?_, fun t k => ?_, fun n => ?_⟩
  · simp only [upd_eq, St.setv, Function.update_apply]
    by_cases hy : y = x
    · subst hy; simp
    · rw [if_neg (fun e => hy (vaddr_inj e)), if_neg hy, h1]
  · simp only [upd_eq, St.setv]; rw [if_neg (fun e => vaddr_ne_aaddr x t k e.symm), h2]
  · simp only [upd_eq, St.setv]; rw [if_neg (fun e => vaddr_ne_nat x n e.symm), h3]

theorem Rep.seta {w : ℕ} {m : ℤ → BitVec w} {A : St w} (h : Rep m A) (t : Fin NA) (k : ℕ)
    (u : BitVec w) : Rep (upd m (aaddr t k) u) (A.seta t k u) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun y => ?_, fun s l => ?_, fun n => ?_⟩
  · simp only [upd_eq, St.seta]; rw [if_neg (vaddr_ne_aaddr y t k), h1]
  · simp only [upd_eq, St.seta, Function.update_apply]
    by_cases hs : s = t
    · subst hs
      by_cases hl : l = k
      · subst hl; simp
      · rw [if_neg (fun e => hl (aaddr_inj e).2), h2]; simp [hl]
    · rw [if_neg (fun e => hs (aaddr_inj e).1), if_neg hs, h2]
  · simp only [upd_eq, St.seta]; rw [if_neg (fun e => aaddr_ne_nat t k n e.symm), h3]

theorem Rep.sete {w : ℕ} {m : ℤ → BitVec w} {A : St w} (h : Rep m A) (n : ℕ)
    (u : BitVec w) : Rep (upd m (n : ℤ) u) (A.sete n u) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun y => ?_, fun s l => ?_, fun p => ?_⟩
  · simp only [upd_eq, St.sete]; rw [if_neg (vaddr_ne_nat y n), h1]
  · simp only [upd_eq, St.sete]; rw [if_neg (aaddr_ne_nat s l n), h2]
  · simp only [upd_eq, St.sete, Function.update_apply]
    by_cases hp : p = n
    · subst hp; simp
    · rw [if_neg (fun e => hp (by exact_mod_cast e)), if_neg hp, h3]

/-- The initial state of a memory that is `0` on all negative cells. -/
def St.init {w : ℕ} (m : ℤ → BitVec w) : St w := ⟨fun _ => 0, fun _ _ => 0, fun n => m n⟩

theorem Rep.init {w : ℕ} (m : ℤ → BitVec w) (h : ∀ x : ℤ, x < 0 → m x = 0) : Rep m (St.init m) := by
  refine ⟨fun x => h _ (by unfold vaddr; omega), fun t k => h _ (by unfold aaddr; omega),
    fun n => rfl⟩

theorem loadWords_neg (w : ℕ) (ws : List ℤ) (x : ℤ) (hx : x < 0) : loadWords w ws x = 0 := by
  simp [loadWords, hx]

theorem queryMemory_neg (w : ℕ) (mP : ℤ → BitVec w) (q : List ℤ) (x : ℤ) (hx : x < 0) :
    queryMemory w mP q x = 0 := by
  simp [queryMemory, hx]

theorem Rep.loadWords (w : ℕ) (ws : List ℤ) :
    Rep (MatroidSensOracle.loadWords w ws) (St.init (MatroidSensOracle.loadWords w ws)) :=
  Rep.init _ (loadWords_neg w ws)

theorem Rep.queryMemory (w : ℕ) (mP : ℤ → BitVec w) (q : List ℤ) :
    Rep (MatroidSensOracle.queryMemory w mP q) (St.init (MatroidSensOracle.queryMemory w mP q)) :=
  Rep.init _ (queryMemory_neg w mP q)

/-! ## Syntax and semantics -/

inductive HS where
  | skip
  | setc (x : Fin NV) (c : ℤ)
  | mov (x y : Fin NV)
  | add (x y z : Fin NV)
  | sub (x y z : Fin NV)
  | mul (x y z : Fin NV)
  | udiv (x y z : Fin NV)
  | umod (x y z : Fin NV)
  | aget (x : Fin NV) (t : Fin NA) (i : Fin NV)
  | aset (t : Fin NA) (i y : Fin NV)
  | eget (x p : Fin NV)
  | eset (p y : Fin NV)
  | coin (x y : Fin NV)     -- x := uniform below [y]
  | orc (x y : Fin NV)      -- x := f([y])
  | seq (a b : HS)
  | ite (c : Fin NV) (a b : HS)
  | loop (c : Fin NV) (body : HS)

def addrCode (t : Fin NA) (i : Fin NV) : Stmt :=
  .seq (bconst TA 32) (.seq (.op (.mul TA TA (vaddr i)))
    (.seq (bconst TB (-(100 + (t : ℤ)))) (.op (.sub TB TB TA))))

def HS.compile : HS → Stmt
  | .skip => .skip
  | .setc x c => bconst (vaddr x) c
  | .mov x y => .seq (.op (.sub TA TA TA)) (.op (.add (vaddr x) (vaddr y) TA))
  | .add x y z => .op (.add (vaddr x) (vaddr y) (vaddr z))
  | .sub x y z => .op (.sub (vaddr x) (vaddr y) (vaddr z))
  | .mul x y z => .op (.mul (vaddr x) (vaddr y) (vaddr z))
  | .udiv x y z => .op (.udiv (vaddr x) (vaddr y) (vaddr z))
  | .umod x y z => .op (.umod (vaddr x) (vaddr y) (vaddr z))
  | .aget x t i => .seq (addrCode t i) (.op (.load (vaddr x) TB))
  | .aset t i y => .seq (addrCode t i) (.op (.store TB (vaddr y)))
  | .eget x p => .op (.load (vaddr x) (vaddr p))
  | .eset p y => .op (.store (vaddr p) (vaddr y))
  | .coin x y => .op (.coin (vaddr x) (vaddr y))
  | .orc x y => .op (.orc (vaddr x) (vaddr y))
  | .seq a b => .seq a.compile b.compile
  | .ite c a b => .ite (vaddr c) a.compile b.compile
  | .loop c b => .loop (vaddr c) b.compile

/-- Array window: the physical address of entry `k` is a representable word. -/
def Win (w k : ℕ) : Prop := 100 + 32 * k + 32 ≤ 2 ^ (w - 1)

/-- Cost of an array access. -/
def cA (t : Fin NA) : ℕ := (addrCode t 0).size + 1

/-- Cost of setting a constant. -/
def cC (c : ℤ) : ℕ := (bconst 0 c).size

inductive HExec {w : ℕ} (E : Env) : HS → St w → ℕ → ℕ → St w → ℕ → Prop where
  | skip (A c) : HExec E .skip A c 0 A c
  | setc (x k A c) : HExec E (.setc x k) A c (cC k) (A.setv x (BitVec.ofInt w k)) c
  | mov (x y A c) : HExec E (.mov x y) A c 2 (A.setv x (A.v y)) c
  | add (x y z A c) : HExec E (.add x y z) A c 1 (A.setv x (A.v y + A.v z)) c
  | sub (x y z A c) : HExec E (.sub x y z) A c 1 (A.setv x (A.v y - A.v z)) c
  | mul (x y z A c) : HExec E (.mul x y z) A c 1 (A.setv x (A.v y * A.v z)) c
  | udiv (x y z A c) : HExec E (.udiv x y z) A c 1 (A.setv x (A.v y / A.v z)) c
  | umod (x y z A c) : HExec E (.umod x y z) A c 1 (A.setv x (A.v y % A.v z)) c
  | aget (x t i A c) (h0 : 0 ≤ (A.v i).toInt) (hw : Win w (A.nat i)) :
      HExec E (.aget x t i) A c (cA t) (A.setv x (A.a t (A.nat i))) c
  | aset (t i y A c) (h0 : 0 ≤ (A.v i).toInt) (hw : Win w (A.nat i)) :
      HExec E (.aset t i y) A c (cA t) (A.seta t (A.nat i) (A.v y)) c
  | eget (x p A c) (h0 : 0 ≤ (A.v p).toInt) :
      HExec E (.eget x p) A c 1 (A.setv x (A.e (A.nat p))) c
  | eset (p y A c) (h0 : 0 ≤ (A.v p).toInt) :
      HExec E (.eset p y) A c 1 (A.sete (A.nat p) (A.v y)) c
  | coin (x y A c) : HExec E (.coin x y) A c 1 (A.setv x (cval E c (A.v y))) (c + 1)
  | orc (x y A c) : HExec E (.orc x y) A c 1 (A.setv x (oval E (A.v y))) c
  | seq (a b A c A1 c1 A2 c2 t1 t2) (ha : HExec E a A c t1 A1 c1)
      (hb : HExec E b A1 c1 t2 A2 c2) : HExec E (.seq a b) A c (t1 + t2) A2 c2
  | iteT (x a b A c A' c' t) (hc : (A.v x).toInt < 0) (ha : HExec E a A c t A' c') :
      HExec E (.ite x a b) A c (t + 1) A' c'
  | iteF (x a b A c A' c' t) (hc : ¬ (A.v x).toInt < 0) (hb : HExec E b A c t A' c') :
      HExec E (.ite x a b) A c (t + 5) A' c'
  | loopF (x body A c) (hc : ¬ (A.v x).toInt < 0) : HExec E (.loop x body) A c 5 A c
  | loopT (x body A c A1 c1 A2 c2 t1 t2) (hc : (A.v x).toInt < 0)
      (hb : HExec E body A c t1 A1 c1) (hrest : HExec E (.loop x body) A1 c1 t2 A2 c2) :
      HExec E (.loop x body) A c (t1 + 5 + t2) A2 c2

/-! ## Compiler correctness -/

theorem bconst_size_indep (d d' : ℤ) (c : ℤ) : (bconst d c).size = (bconst d' c).size := by
  have hn : ∀ n : ℕ, (bnat d n).size = (bnat d' n).size := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      match n with
      | 0 => simp [bnat_zero, Stmt.size]
      | k + 1 =>
        rw [bnat_succ, bnat_succ]
        split_ifs <;> simp [Stmt.size, ih ((k + 1) / 2) (by omega)]
  unfold bconst; split_ifs <;> simp [Stmt.size, hn]

theorem toInt_addr {w : ℕ} (v : BitVec w) (t : Fin NA) (h0 : 0 ≤ v.toInt)
    (hw : Win w v.toInt.toNat) :
    (BitVec.ofInt w (-(100 + (t : ℤ))) - BitVec.ofInt w 32 * v).toInt =
      aaddr t v.toInt.toNat := by
  have hv : v = BitVec.ofInt w v.toInt := by simp
  have e : BitVec.ofInt w (-(100 + (t : ℤ))) - BitVec.ofInt w 32 * v =
      BitVec.ofInt w (aaddr t v.toInt.toNat) := by
    conv_lhs => rw [hv]
    rw [← BitVec.ofInt_mul, sub_eq_add_neg, ← BitVec.ofInt_neg, ← BitVec.ofInt_add]
    congr 1; unfold aaddr; omega
  rw [e, BitVec.toInt_ofInt]
  unfold Win at hw
  have hW : 1 ≤ w := by
    by_contra hc; push Not at hc; interval_cases w; simp at hw
  have hp : (2 : ℤ) ^ w = 2 * 2 ^ (w - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hw' : (100 + 32 * (v.toInt.toNat : ℤ) + 32) ≤ 2 ^ (w - 1) := by exact_mod_cast hw
  unfold aaddr
  have ht' : (t : ℕ) < 32 := t.isLt
  apply Int.bmod_eq_of_le_mul_two <;> push_cast <;> omega

theorem addrCode_exec {w : ℕ} (E : Env) (m : ℤ → BitVec w) (c : ℕ) (A : St w)
    (h : Rep m A) (t : Fin NA) (i : Fin NV) (h0 : 0 ≤ (A.v i).toInt) (hw : Win w (A.nat i)) :
    ∃ m', Exec hcfg E (addrCode t i) m c (addrCode t i).size m' c ∧ Rep m' A ∧
      (m' TB).toInt = aaddr t (A.nat i) := by
  obtain ⟨m1, E1, v1, o1⟩ := bconst_exec E TA (by decide) (by decide) 32 m c
  have E2 := Exec.op (cfg := hcfg) (E := E) (.mul TA TA (vaddr i)) m1 c
  simp only [Op.dc, Nat.add_zero] at E2
  set m2 := (Op.mul TA TA (vaddr i)).run E c m1
  obtain ⟨m3, E3, v3, o3⟩ := bconst_exec E TB (by decide) (by decide) (-(100 + (t : ℤ))) m2 c
  have E4 := Exec.op (cfg := hcfg) (E := E) (.sub TB TB TA) m3 c
  simp only [Op.dc, Nat.add_zero] at E4
  have E5 := Exec.seq _ _ _ _ _ _ _ _ _ _ E1 (Exec.seq _ _ _ _ _ _ _ _ _ _ E2
    (Exec.seq _ _ _ _ _ _ _ _ _ _ E3 E4))
  have hTmpA : Tmp TA := by unfold Tmp TA; decide
  have hTmpB : Tmp TB := by unfold Tmp TB; decide
  have hR1 : Rep m1 A := h.of_eq (fun x hx => by
    apply o1 <;> rintro rfl <;> exact hx (by simp [Tmp, TA, TONE, TN]))
  have hR2 : Rep m2 A := hR1.tmp hTmpA _
  have hR3 : Rep m3 A := hR2.of_eq (fun x hx => by
    apply o3 <;> rintro rfl <;> exact hx (by simp [Tmp, TB, TONE, TN]))
  have hs : (addrCode t i).size = (bconst TA 32).size +
      (1 + ((bconst TB (-(100 + (t : ℤ)))).size + 1)) := by simp [addrCode, Stmt.size]
  refine ⟨_, by rw [hs]; exact E5, hR3.tmp hTmpB _, ?_⟩
  simp only [upd_same]
  have a3 : m3 TA = m2 TA := o3 TA (by decide) (by decide) (by decide)
  have a2 : m2 TA = BitVec.ofInt w 32 * A.v i := by
    simp only [m2, Op.run, upd_same, v1]
    rw [hR1.1]
  rw [v3, a3, a2]
  exact toInt_addr (A.v i) t h0 hw

theorem HExec.sim {w : ℕ} {E : Env} {s : HS} {A A' : St w} {c c' t : ℕ}
    (h : HExec E s A c t A' c') :
    ∀ m, Rep m A → ∃ m', Exec hcfg E s.compile m c t m' c' ∧ Rep m' A' := by
  induction h with
  | skip A c => intro m hm; exact ⟨m, Exec.skip m c, hm⟩
  | setc x k A c =>
    intro m hm
    obtain ⟨m', E1, v, o⟩ := bconst_exec E (vaddr x) (by unfold vaddr TONE; omega)
      (by unfold vaddr TN; omega) k m c
    refine ⟨m', by rw [cC, bconst_size_indep 0 (vaddr x)]; exact E1, ?_⟩
    have : m' = upd (fun y => if y = TONE ∨ y = TN then m' y else m y) (vaddr x)
        (BitVec.ofInt w k) := by
      funext y; simp only [upd_eq]
      by_cases hy : y = vaddr x
      · rw [if_pos hy, ← v, hy]
      · rw [if_neg hy]; split_ifs with hh
        · rfl
        · push Not at hh; exact o y hy hh.1 hh.2
    rw [this]
    refine Rep.setv (hm.of_eq (fun y hy => ?_)) x _
    rw [if_neg]; rintro (rfl | rfl) <;> exact hy (by simp [Tmp, TONE, TN])
  | mov x y A c =>
    intro m hm
    have E1 := Exec.seq _ _ _ _ _ _ _ _ _ _ (Exec.op (cfg := hcfg) (E := E) (.sub TA TA TA) m c)
      (Exec.op (cfg := hcfg) (E := E) (.add (vaddr x) (vaddr y) TA) _ _)
    simp only [Op.dc, Nat.add_zero] at E1
    refine ⟨_, by simpa [HS.compile] using E1, ?_⟩
    have hT : Tmp TA := by unfold Tmp TA; decide
    have hm1 := hm.tmp hT ((m TA) - (m TA))
    simp only [Op.run]
    have : upd m TA (m TA - m TA) (vaddr y) + upd m TA (m TA - m TA) TA = A.v y := by
      rw [upd_same, upd_ne _ _ _ _ (tmp_ne_vaddr hT y).symm, BitVec.sub_self, BitVec.add_zero]
      exact hm.1 y
    rw [this]; exact hm1.setv x _
  | add x y z A c =>
    intro m hm; refine ⟨_, Exec.op _ m c, ?_⟩
    simp only [Op.run, hm.1]; exact hm.setv x _
  | sub x y z A c =>
    intro m hm; refine ⟨_, Exec.op _ m c, ?_⟩
    simp only [Op.run, hm.1]; exact hm.setv x _
  | mul x y z A c =>
    intro m hm; refine ⟨_, Exec.op _ m c, ?_⟩
    simp only [Op.run, hm.1]; exact hm.setv x _
  | udiv x y z A c =>
    intro m hm; refine ⟨_, Exec.op _ m c, ?_⟩
    simp only [Op.run, hm.1]; exact hm.setv x _
  | umod x y z A c =>
    intro m hm; refine ⟨_, Exec.op _ m c, ?_⟩
    simp only [Op.run, hm.1]; exact hm.setv x _
  | aget x t i A c h0 hw =>
    intro m hm
    obtain ⟨m1, E1, R1, hb⟩ := addrCode_exec E m c A hm t i h0 hw
    have E2 := Exec.seq _ _ _ _ _ _ _ _ _ _ E1
      (Exec.op (cfg := hcfg) (E := E) (.load (vaddr x) TB) m1 c)
    refine ⟨_, by rw [cA, show (addrCode t 0).size = (addrCode t i).size by
      simp [addrCode, Stmt.size]]; simpa [HS.compile, Op.dc] using E2, ?_⟩
    simp only [Op.run, hb, R1.2.1]; exact R1.setv x _
  | aset t i y A c h0 hw =>
    intro m hm
    obtain ⟨m1, E1, R1, hb⟩ := addrCode_exec E m c A hm t i h0 hw
    have E2 := Exec.seq _ _ _ _ _ _ _ _ _ _ E1
      (Exec.op (cfg := hcfg) (E := E) (.store TB (vaddr y)) m1 c)
    refine ⟨_, by rw [cA, show (addrCode t 0).size = (addrCode t i).size by
      simp [addrCode, Stmt.size]]; simpa [HS.compile, Op.dc] using E2, ?_⟩
    simp only [Op.run, hb, R1.1]; exact R1.seta t _ _
  | eget x p A c h0 =>
    intro m hm; refine ⟨_, Exec.op _ m c, ?_⟩
    simp only [Op.run, hm.1]
    have : m (A.v p).toInt = A.e (A.nat p) := by
      rw [← hm.2.2]; unfold St.nat; congr 1; omega
    rw [this]; exact hm.setv x _
  | eset p y A c h0 =>
    intro m hm; refine ⟨_, Exec.op _ m c, ?_⟩
    simp only [Op.run, hm.1]
    have : (A.v p).toInt = ((A.nat p : ℕ) : ℤ) := by unfold St.nat; omega
    rw [this]; exact hm.sete _ _
  | coin x y A c =>
    intro m hm; refine ⟨_, Exec.op (.coin (vaddr x) (vaddr y)) m c, ?_⟩
    simp only [Op.run, hm.1]; exact hm.setv x _
  | orc x y A c =>
    intro m hm; refine ⟨_, Exec.op (.orc (vaddr x) (vaddr y)) m c, ?_⟩
    simp only [Op.run, hm.1]; exact hm.setv x _
  | seq a b A c A1 c1 A2 c2 t1 t2 _ _ iha ihb =>
    intro m hm
    obtain ⟨m1, E1, R1⟩ := iha m hm
    obtain ⟨m2, E2, R2⟩ := ihb m1 R1
    exact ⟨m2, Exec.seq _ _ _ _ _ _ _ _ _ _ E1 E2, R2⟩
  | iteT x a b A c A' c' t hc _ ih =>
    intro m hm
    obtain ⟨m1, E1, R1⟩ := ih m hm
    exact ⟨m1, Exec.iteT _ _ _ _ _ _ _ _ (by rw [hm.1]; exact hc) E1, R1⟩
  | iteF x a b A c A' c' t hc _ ih =>
    intro m hm
    obtain ⟨m1, E1, R1⟩ := ih m hm
    exact ⟨_, Exec.iteF _ _ _ _ _ _ _ _ (by rw [hm.1]; exact hc) E1, R1.jump E⟩
  | loopF x body A c hc =>
    intro m hm
    exact ⟨_, Exec.loopF _ _ _ _ (by rw [hm.1]; exact hc), hm.jump E⟩
  | loopT x body A c A1 c1 A2 c2 t1 t2 hc _ _ ihb ihr =>
    intro m hm
    obtain ⟨m1, E1, R1⟩ := ihb m hm
    obtain ⟨m2, E2, R2⟩ := ihr _ (R1.jump E)
    exact ⟨m2, Exec.loopT _ _ _ _ _ _ _ _ _ _ (by rw [hm.1]; exact hc) E1 E2, R2⟩

/-- The program of a high-level statement: compiled code followed by `halt`. -/
def HS.prog (s : HS) : List OInstr := s.compile.prog hcfg

/-- **End-to-end:** a high-level run of `s` from a represented memory halts the compiled program
within `t + 1` steps, in a memory representing the final abstract state. -/
theorem HExec.run {w : ℕ} (hw : 0 < w) {E : Env} {s : HS} {A A' : St w} {c c' t : ℕ}
    (h : HExec E s A c t A' c') (m : ℤ → BitVec w) (hm : Rep m A) :
    ∃ m', Rep m' A' ∧ ∀ T, t + 1 ≤ T → oexec E.N E.f s.prog E.ω T 0 c m = some m' := by
  obtain ⟨m', E1, R⟩ := h.sim m hm
  exact ⟨m', R, Stmt.prog_run hcfg hw E1⟩

/-! ## Freeness predicates -/

def HS.EvalFree : HS → Prop
  | .orc _ _ => False
  | .seq a b => a.EvalFree ∧ b.EvalFree
  | .ite _ a b => a.EvalFree ∧ b.EvalFree
  | .loop _ b => b.EvalFree
  | _ => True

def HS.CoinFree : HS → Prop
  | .coin _ _ => False
  | .seq a b => a.CoinFree ∧ b.CoinFree
  | .ite _ a b => a.CoinFree ∧ b.CoinFree
  | .loop _ b => b.CoinFree
  | _ => True

theorem bnat_free (dst : ℤ) (n : ℕ) : (bnat dst n).EvalFree ∧ (bnat dst n).CoinFree := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [bnat_zero, Stmt.EvalFree, Stmt.CoinFree, Op.EvalFree, Op.CoinFree]
    | k + 1 =>
      have := ih ((k + 1) / 2) (by omega)
      rw [bnat_succ]
      split_ifs <;> simp_all [Stmt.EvalFree, Stmt.CoinFree, Op.EvalFree, Op.CoinFree]

theorem bconst_free (dst : ℤ) (k : ℤ) : (bconst dst k).EvalFree ∧ (bconst dst k).CoinFree := by
  have h1 := bnat_free dst k.toNat
  have h2 := bnat_free dst (-k).toNat
  unfold bconst; split_ifs <;> simp_all [Stmt.EvalFree, Stmt.CoinFree, Op.EvalFree, Op.CoinFree]

theorem HS.compile_evalFree (s : HS) (hs : s.EvalFree) : s.compile.EvalFree := by
  induction s with
  | setc x k => exact (bconst_free _ _).1
  | aget x t i =>
    simp [HS.compile, addrCode, Stmt.EvalFree, Op.EvalFree, (bconst_free _ _).1]
  | aset t i y =>
    simp [HS.compile, addrCode, Stmt.EvalFree, Op.EvalFree, (bconst_free _ _).1]
  | seq a b iha ihb => exact ⟨iha hs.1, ihb hs.2⟩
  | ite x a b iha ihb => exact ⟨iha hs.1, ihb hs.2⟩
  | loop x b ih => exact ih hs
  | orc => exact hs.elim
  | _ => simp [HS.compile, Stmt.EvalFree, Op.EvalFree]

theorem HS.compile_coinFree (s : HS) (hs : s.CoinFree) : s.compile.CoinFree := by
  induction s with
  | setc x k => exact (bconst_free _ _).2
  | aget x t i =>
    simp [HS.compile, addrCode, Stmt.CoinFree, Op.CoinFree, (bconst_free _ _).2]
  | aset t i y =>
    simp [HS.compile, addrCode, Stmt.CoinFree, Op.CoinFree, (bconst_free _ _).2]
  | seq a b iha ihb => exact ⟨iha hs.1, ihb hs.2⟩
  | ite x a b iha ihb => exact ⟨iha hs.1, ihb hs.2⟩
  | loop x b ih => exact ih hs
  | coin => exact hs.elim
  | _ => simp [HS.compile, Stmt.CoinFree, Op.CoinFree]

theorem HS.prog_coinFree (s : HS) (hs : s.CoinFree) : OCoinFree s.prog :=
  Stmt.prog_coinFree hcfg _ (s.compile_coinFree hs)

/-- For an eval-free high-level program, the coin RAM program `s.prog.map unbase` runs like
`s.prog` under any oracle. -/
theorem HS.exec_prog (s : HS) (hs : s.EvalFree) {w : ℕ} (N : ℕ) (f : ℕ → ℕ)
    (ω : Coins) (t pc c : ℕ) (m : ℤ → BitVec w) :
    exec (s.prog.map unbase) ω t pc c m = oexec N f s.prog ω t pc c m :=
  Stmt.exec_prog hcfg _ (s.compile_evalFree hs) N f ω t pc c m

end RS3_RR

/-!
# RR_Lib: reasoning toolkit for `HS` programs on the oracle word RAM

* word arithmetic (`iv`, in-range read-back);
* `Runs` (terminates within a cost bound with a postcondition), composition rules;
* loops: `hloop_count` (counter maintained by the body), `hloop_while` (decreasing measure),
  and the counted for-loop `forLoop` with invariant rule `forLoop_runs`;
* constants: cost bound for `setc`;
* comparisons `ltS`, `eqS`, and `sub_toInt_lt` for nonnegative values;
* array copy `copyArr`;
* worked example: summing an input array (`sumHS`, `sum_example`).
-/

set_option autoImplicit false

namespace RS3_RR

open MatroidSensOracle RecoveryStorage3SUM.Adaptive

/-! ## Word arithmetic -/

/-- Integers as machine words. -/
abbrev iv (w : ℕ) (x : ℤ) : BitVec w := BitVec.ofInt w x

theorem iv_add (w : ℕ) (x y : ℤ) : iv w (x + y) = iv w x + iv w y := BitVec.ofInt_add x y

theorem iv_neg (w : ℕ) (x : ℤ) : iv w (-x) = - iv w x := by
  apply BitVec.eq_of_toInt_eq
  simp only [iv, BitVec.toInt_ofInt, BitVec.toInt_neg]
  rw [Int.bmod_neg_bmod]

theorem iv_sub (w : ℕ) (x y : ℤ) : iv w (x - y) = iv w x - iv w y := by
  rw [sub_eq_add_neg, iv_add, iv_neg, BitVec.sub_eq_add_neg]

theorem iv_mul (w : ℕ) (x y : ℤ) : iv w (x * y) = iv w x * iv w y := BitVec.ofInt_mul x y

theorem iv_one (w : ℕ) : iv w 1 = 1 := by
  apply BitVec.eq_of_toNat_eq; simp [iv]

theorem iv_zero (w : ℕ) : iv w 0 = 0 := by simp [iv]

theorem iv_toInt {w : ℕ} (x : BitVec w) : iv w x.toInt = x := BitVec.ofInt_toInt

/-- In-range values read back exactly. -/
theorem toInt_iv {w : ℕ} {x : ℤ} (h1 : -(2 ^ w : ℤ) ≤ 2 * x) (h2 : 2 * x < 2 ^ w) :
    (iv w x).toInt = x := by
  simp only [iv, BitVec.toInt_ofInt]
  apply Int.bmod_eq_of_le_mul_two <;> push_cast <;> linarith

/-- Nonnegative values below `2^(w-1)` read back exactly. -/
theorem toInt_iv_nat {w : ℕ} {x : ℤ} (h0 : 0 ≤ x) (h : x < 2 ^ (w - 1)) : (iv w x).toInt = x := by
  rcases w with _ | w
  · simp at h; have : x = 0 := by omega
    subst this; simp
  · apply toInt_iv
    · have : (0 : ℤ) ≤ 2 ^ (w + 1) := by positivity
      linarith
    · simp only [Nat.add_sub_cancel] at h
      rw [pow_succ]; linarith

theorem toNat_iv {w : ℕ} {x : ℤ} (h1 : 0 ≤ x) (h2 : x < 2 ^ w) :
    (iv w x).toNat = x.toNat := by
  simp only [iv, BitVec.toNat_ofInt]
  rw [Int.emod_eq_of_lt h1 (by exact_mod_cast h2)]

theorem toInt_range {w : ℕ} (x : BitVec w) :
    -(2 ^ w : ℤ) ≤ 2 * x.toInt ∧ 2 * x.toInt < 2 ^ w := by
  constructor
  · have := BitVec.le_two_mul_toInt (x := x); exact_mod_cast this
  · have := BitVec.two_mul_toInt_lt (x := x); exact_mod_cast this

/-- Subtraction of two words of the same sign is exact. -/
theorem toInt_sub_same_sign {w : ℕ} {x y : BitVec w} (h : (x.toInt < 0 ↔ y.toInt < 0)) :
    (x - y).toInt = x.toInt - y.toInt := by
  rw [BitVec.toInt_sub]
  have hx := BitVec.toInt_lt (x := x); have hx' := BitVec.le_toInt (x := x)
  have hy := BitVec.toInt_lt (x := y); have hy' := BitVec.le_toInt (x := y)
  apply Int.bmod_eq_of_le_mul_two
  · rcases w with _ | w
    · simp at hx hx' ⊢; omega
    · have h2 : ((2 ^ (w + 1) : ℕ) : ℤ) = 2 * 2 ^ w := by push_cast; ring
      simp only [Nat.add_sub_cancel] at hx hx' hy hy'
      rw [h2]; by_cases hxx : x.toInt < 0 <;> omega
  · rcases w with _ | w
    · simp at hx hx' ⊢; omega
    · have h2 : ((2 ^ (w + 1) : ℕ) : ℤ) = 2 * 2 ^ w := by push_cast; ring
      simp only [Nat.add_sub_cancel] at hx hx' hy hy'
      rw [h2]; by_cases hxx : x.toInt < 0 <;> omega

/-- **Comparison via subtraction** (`lt` = `sub` + `bltz`): for nonnegative words,
`x - y` is negative iff `x < y`. -/
theorem sub_toInt_lt {w : ℕ} {x y : BitVec w} (hx : 0 ≤ x.toInt) (hy : 0 ≤ y.toInt) :
    (x - y).toInt < 0 ↔ x.toInt < y.toInt := by
  rw [toInt_sub_same_sign (by constructor <;> intro h <;> omega)]; omega

/-- Incrementing a small nonnegative word. -/
theorem toInt_add_one {w : ℕ} {x : BitVec w} {k : ℕ} (hx : x.toInt = k) (hk : (k : ℤ) + 1 < 2 ^ (w - 1)) :
    (x + 1).toInt = k + 1 := by
  rw [← iv_toInt x, hx, ← iv_one, ← iv_add]
  exact toInt_iv_nat (by positivity) hk

/-! ## State simp lemmas -/

section
variable {w : ℕ}

@[simp] theorem St.setv_v (A : St w) (x : Fin NV) (u : BitVec w) (y : Fin NV) :
    (A.setv x u).v y = if y = x then u else A.v y := by
  simp [St.setv, Function.update_apply]
@[simp] theorem St.setv_a (A : St w) (x : Fin NV) (u : BitVec w) : (A.setv x u).a = A.a := rfl
@[simp] theorem St.setv_e (A : St w) (x : Fin NV) (u : BitVec w) : (A.setv x u).e = A.e := rfl
@[simp] theorem St.seta_v (A : St w) (t : Fin NA) (k : ℕ) (u : BitVec w) :
    (A.seta t k u).v = A.v := rfl
@[simp] theorem St.seta_e (A : St w) (t : Fin NA) (k : ℕ) (u : BitVec w) :
    (A.seta t k u).e = A.e := rfl
@[simp] theorem St.seta_a (A : St w) (t : Fin NA) (k : ℕ) (u : BitVec w) (s : Fin NA) (l : ℕ) :
    (A.seta t k u).a s l = if s = t ∧ l = k then u else A.a s l := by
  simp only [St.seta, Function.update_apply]
  by_cases hs : s = t
  · subst hs; by_cases hl : l = k <;> simp [hl]
  · simp [hs]
@[simp] theorem St.sete_v (A : St w) (n : ℕ) (u : BitVec w) : (A.sete n u).v = A.v := rfl
@[simp] theorem St.sete_a (A : St w) (n : ℕ) (u : BitVec w) : (A.sete n u).a = A.a := rfl
@[simp] theorem St.sete_e (A : St w) (n : ℕ) (u : BitVec w) (p : ℕ) :
    (A.sete n u).e p = if p = n then u else A.e p := by
  simp [St.sete, Function.update_apply]

end

/-! ## Bounded runs -/

variable {w : ℕ} {E : Env}

/-- Sequential composition of a list of statements. -/
def seqs : List HS → HS
  | [] => .skip
  | s :: r => .seq s (seqs r)

/-- `s` started in `A` with coin index `c` terminates within `k` steps in a state satisfying `Post`. -/
def Runs (E : Env) (s : HS) (A : St w) (c : ℕ) (k : ℕ) (Post : St w → ℕ → Prop) : Prop :=
  ∃ t A' c', HExec E s A c t A' c' ∧ Post A' c' ∧ t ≤ k

theorem Runs.seq {s1 s2 : HS} {A : St w} {c k1 k2 : ℕ} {P1 P2 : St w → ℕ → Prop}
    (h1 : Runs E s1 A c k1 P1) (h2 : ∀ A1 c1, P1 A1 c1 → Runs E s2 A1 c1 k2 P2) :
    Runs E (.seq s1 s2) A c (k1 + k2) P2 := by
  obtain ⟨t1, A1, c1, E1, p1, ht1⟩ := h1
  obtain ⟨t2, A2, c2, E2, p2, ht2⟩ := h2 A1 c1 p1
  exact ⟨t1 + t2, A2, c2, HExec.seq _ _ _ _ _ _ _ _ _ _ E1 E2, p2, by omega⟩

theorem Runs.mono {s : HS} {A : St w} {c k k' : ℕ} {P P' : St w → ℕ → Prop}
    (h : Runs E s A c k P) (hk : k ≤ k') (hP : ∀ A' c', P A' c' → P' A' c') :
    Runs E s A c k' P' := by
  obtain ⟨t, A', c', E1, p, ht⟩ := h
  exact ⟨t, A', c', E1, hP _ _ p, by omega⟩

theorem Runs.ite {x : Fin NV} {a b : HS} {A : St w} {c ka kb : ℕ} {P : St w → ℕ → Prop}
    (ha : (A.v x).toInt < 0 → Runs E a A c ka P) (hb : ¬ (A.v x).toInt < 0 → Runs E b A c kb P) :
    Runs E (.ite x a b) A c (max ka kb + 5) P := by
  by_cases hc : (A.v x).toInt < 0
  · obtain ⟨t, A', c', E1, p, ht⟩ := ha hc
    exact ⟨t + 1, A', c', HExec.iteT _ _ _ _ _ _ _ _ hc E1, p, by omega⟩
  · obtain ⟨t, A', c', E1, p, ht⟩ := hb hc
    exact ⟨t + 5, A', c', HExec.iteF _ _ _ _ _ _ _ _ hc E1, p, by omega⟩

theorem Runs.iteT' {x : Fin NV} {a b : HS} {A : St w} {c k : ℕ} {P : St w → ℕ → Prop}
    (hc : (A.v x).toInt < 0) (h : Runs E a A c k P) : Runs E (.ite x a b) A c (k + 1) P := by
  obtain ⟨t, A', c', E1, p, ht⟩ := h
  exact ⟨t + 1, A', c', HExec.iteT _ _ _ _ _ _ _ _ hc E1, p, by omega⟩

theorem Runs.iteF' {x : Fin NV} {a b : HS} {A : St w} {c k : ℕ} {P : St w → ℕ → Prop}
    (hc : ¬ (A.v x).toInt < 0) (h : Runs E b A c k P) : Runs E (.ite x a b) A c (k + 5) P := by
  obtain ⟨t, A', c', E1, p, ht⟩ := h
  exact ⟨t + 5, A', c', HExec.iteF _ _ _ _ _ _ _ _ hc E1, p, by omega⟩

theorem Runs.prim {s : HS} {A A' : St w} {c c' t : ℕ} (h : HExec E s A c t A' c') :
    Runs E s A c t (fun B d => B = A' ∧ d = c') :=
  ⟨t, A', c', h, ⟨rfl, rfl⟩, le_refl _⟩

/-- A primitive step followed by a continuation. -/
theorem Runs.step {s1 s2 : HS} {A A1 : St w} {c c1 t1 k2 : ℕ} {P : St w → ℕ → Prop}
    (h1 : HExec E s1 A c t1 A1 c1) (h2 : Runs E s2 A1 c1 k2 P) :
    Runs E (.seq s1 s2) A c (t1 + k2) P :=
  Runs.seq (Runs.prim h1) (fun _ _ h => h.1 ▸ h.2 ▸ h2)

/-- `Runs.step` with a cost bound. -/
theorem Runs.step' {s1 s2 : HS} {A A1 : St w} {c c1 t1 k2 k : ℕ} {P : St w → ℕ → Prop}
    (h1 : HExec E s1 A c t1 A1 c1) (h2 : Runs E s2 A1 c1 k2 P) (hk : t1 + k2 ≤ k) :
    Runs E (.seq s1 s2) A c k P :=
  (Runs.step h1 h2).mono hk (fun _ _ h => h)

/-- `Runs.seq` with a cost bound. -/
theorem Runs.seq' {s1 s2 : HS} {A : St w} {c k1 k2 k : ℕ} {P1 P2 : St w → ℕ → Prop}
    (h1 : Runs E s1 A c k1 P1) (h2 : ∀ A1 c1, P1 A1 c1 → Runs E s2 A1 c1 k2 P2) (hk : k1 + k2 ≤ k) :
    Runs E (.seq s1 s2) A c k P2 :=
  (Runs.seq h1 h2).mono hk (fun _ _ h => h)

theorem Runs.skip (A : St w) (c : ℕ) : Runs E .skip A c 0 (fun B d => B = A ∧ d = c) :=
  Runs.prim (HExec.skip A c)

theorem Runs.done {A : St w} {c : ℕ} {P : St w → ℕ → Prop} (h : P A c) : Runs E .skip A c 0 P :=
  ⟨0, A, c, HExec.skip A c, h, le_rfl⟩

/-- **End-to-end:** a bounded run gives a halting run of the compiled program within `k + 1`. -/
theorem Runs.run (hw : 0 < w) {s : HS} {A : St w} {c k : ℕ} {P : St w → ℕ → Prop}
    (h : Runs E s A c k P) (m : ℤ → BitVec w) (hm : Rep m A) :
    ∃ m' A' c', P A' c' ∧ Rep m' A' ∧ oexec E.N E.f s.prog E.ω (k + 1) 0 c m = some m' := by
  obtain ⟨t, A', c', E1, p, ht⟩ := h
  obtain ⟨m', R, H⟩ := E1.run hw m hm
  exact ⟨m', A', c', p, R, H _ (by omega)⟩

/-- Same, for the coin RAM `exec` (eval-free programs). -/
theorem Runs.run_exec (hw : 0 < w) {s : HS} (hs : s.EvalFree) {A : St w} {c k : ℕ}
    {P : St w → ℕ → Prop} (h : Runs E s A c k P) (m : ℤ → BitVec w) (hm : Rep m A) :
    ∃ m' A' c', P A' c' ∧ Rep m' A' ∧ exec (s.prog.map unbase) E.ω (k + 1) 0 c m = some m' := by
  obtain ⟨m', A', c', p, R, H⟩ := h.run hw m hm
  exact ⟨m', A', c', p, R, by rw [HS.exec_prog s hs E.N E.f]; exact H⟩

/-! ## Loops -/

/-- Counted loop: the counter cell holds `k - N` after `k` iterations (maintained by the body). -/
theorem hloop_count (x : Fin NV) (body : HS) (N : ℕ) (cost : ℕ → ℕ)
    (Inv : ℕ → St w → ℕ → Prop)
    (hc : ∀ k A c, k ≤ N → Inv k A c → (A.v x).toInt = (k : ℤ) - N)
    (hstep : ∀ k, k < N → ∀ A c, Inv k A c → Runs E body A c (cost k) (Inv (k + 1))) :
    ∀ A c, Inv 0 A c →
      Runs E (.loop x body) A c ((∑ k ∈ Finset.range N, (cost k + 5)) + 5) (Inv N) := by
  suffices H : ∀ j k, k + j = N → ∀ A c, Inv k A c →
      Runs E (.loop x body) A c ((∑ i ∈ Finset.Ico k N, (cost i + 5)) + 5) (Inv N) by
    intro A c h; simpa using H N 0 (by omega) A c h
  intro j
  induction j with
  | zero =>
    intro k hk A c h
    have hkN : k = N := by omega
    subst hkN
    refine ⟨5, A, c, HExec.loopF _ _ _ _ ?_, h, by simp⟩
    rw [hc k A c le_rfl h]; simp
  | succ j ih =>
    intro k hk A c h
    have hlt : k < N := by omega
    obtain ⟨t1, A1, c1, E1, p1, ht1⟩ := hstep k hlt A c h
    obtain ⟨t2, A2, c2, E2, p2, ht2⟩ := ih (k + 1) (by omega) A1 c1 p1
    refine ⟨t1 + 5 + t2, A2, c2, ?_, p2, ?_⟩
    · exact HExec.loopT x body A c A1 c1 A2 c2 t1 t2 (by rw [hc k A c hlt.le h]; omega) E1 E2
    · rw [Finset.sum_eq_sum_Ico_succ_bot hlt]; omega

/-- Counted loop with a uniform per-iteration cost. -/
theorem hloop_count' (x : Fin NV) (body : HS) (N cost : ℕ) (Inv : ℕ → St w → ℕ → Prop)
    (hc : ∀ k A c, k ≤ N → Inv k A c → (A.v x).toInt = (k : ℤ) - N)
    (hstep : ∀ k, k < N → ∀ A c, Inv k A c → Runs E body A c cost (Inv (k + 1))) :
    ∀ A c, Inv 0 A c → Runs E (.loop x body) A c (N * (cost + 5) + 5) (Inv N) := by
  intro A c h
  have := hloop_count (E := E) x body N (fun _ => cost) Inv hc hstep A c h
  simpa [Finset.sum_const, Finset.card_range] using this

/-- While loop with a decreasing measure. -/
theorem hloop_while (x : Fin NV) (body : HS) (Inv : St w → ℕ → Prop) (μ : St w → ℕ) (cost : ℕ)
    (hstep : ∀ A c, Inv A c → (A.v x).toInt < 0 →
      Runs E body A c cost (fun A' c' => Inv A' c' ∧ μ A' < μ A)) :
    ∀ A c, Inv A c → Runs E (.loop x body) A c (μ A * (cost + 5) + 5)
      (fun A' c' => Inv A' c' ∧ ¬ (A'.v x).toInt < 0) := by
  intro A
  induction hm : μ A using Nat.strong_induction_on generalizing A with
  | _ n ih =>
    intro c h
    by_cases hc : (A.v x).toInt < 0
    · obtain ⟨t1, A1, c1, E1, ⟨p1, hμ⟩, ht1⟩ := hstep A c h hc
      obtain ⟨t2, A2, c2, E2, p2, ht2⟩ := ih (μ A1) (by omega) A1 rfl c1 p1
      refine ⟨t1 + 5 + t2, A2, c2, HExec.loopT x body A c A1 c1 A2 c2 t1 t2 hc E1 E2, p2, ?_⟩
      have : μ A1 * (cost + 5) + 5 ≤ (n - 1) * (cost + 5) + 5 := by
        have : μ A1 ≤ n - 1 := by omega
        exact Nat.add_le_add_right (Nat.mul_le_mul_right _ this) _
      have h2 : (n - 1) * (cost + 5) + (cost + 5) = n * (cost + 5) := by
        rw [← Nat.succ_mul]; congr 1; omega
      omega
    · exact ⟨5, A, c, HExec.loopF _ _ _ _ hc, ⟨h, hc⟩, by omega⟩

/-! ## Constants -/

theorem cC_m1 : cC (-1) = 6 := by decide
theorem cC_0 : cC 0 = 2 := by decide
theorem cC_1 : cC 1 = 4 := by decide
theorem cA_le (t : Fin NA) : cA t ≤ 30 := by revert t; decide

theorem bnat_size_le (d : ℤ) : ∀ n : ℕ, (bnat d n).size ≤ 2 * Nat.log 2 n + 3 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [bnat_zero, Stmt.size]
    | k + 1 =>
      have h := ih ((k + 1) / 2) (by omega)
      rw [bnat_succ]
      by_cases hk : (k + 1) / 2 = 0
      · have : k = 0 := by omega
        subst this; simp [Stmt.size, bnat_zero]
      · have hl : Nat.log 2 ((k + 1) / 2) = Nat.log 2 (k + 1) - 1 := Nat.log_div_base 2 (k + 1)
        have hl1 : 1 ≤ Nat.log 2 (k + 1) := Nat.le_log_of_pow_le (by norm_num) (by omega)
        split_ifs <;> simp only [Stmt.size] <;> omega

/-- Cost of building the constant `k`: logarithmic in `|k|`. -/
theorem cC_le (k : ℤ) : cC k ≤ 2 * Nat.log 2 k.natAbs + 7 := by
  unfold cC bconst
  split_ifs with h
  · have := bnat_size_le 0 k.toNat
    have e : k.toNat = k.natAbs := by omega
    simp only [Stmt.size]; rw [e] at this ⊢; omega
  · have := bnat_size_le 0 (-k).toNat
    have e : (-k).toNat = k.natAbs := by omega
    simp only [Stmt.size]; rw [e] at this ⊢; omega

/-- A constant set with `setc` reads back (nonnegative, in range). -/
theorem setc_toInt {k : ℤ} (h0 : 0 ≤ k) (h : k < 2 ^ (w - 1)) : (BitVec.ofInt w k).toInt = k :=
  toInt_iv_nat h0 h

/-! ## Signed comparison and equality

Scratch `d` (and `u`) are clobbered; `r` receives `-1` (true) or `0` (false). -/

/-- `r := (x < y) ? -1 : 0` on signed values, without overflow. -/
def ltS (x y r d : Fin NV) : HS :=
  .ite x (.ite y (.seq (.sub d x y) (.ite d (.setc r (-1)) (.setc r 0))) (.setc r (-1)))
    (.ite y (.setc r 0) (.seq (.sub d x y) (.ite d (.setc r (-1)) (.setc r 0))))

/-- `r := (x = y) ? -1 : 0`. -/
def eqS (x y r d u : Fin NV) : HS :=
  .seq (.sub d x y) (.ite d (.setc r 0)
    (.seq (.setc u 0) (.seq (.sub u u d) (.ite u (.setc r 0) (.setc r (-1))))))

def bTrue (w : ℕ) : BitVec w := BitVec.ofInt w (-1)
def bFalse (w : ℕ) : BitVec w := BitVec.ofInt w 0

theorem ltS_runs (x y r d : Fin NV) (A : St w) (c : ℕ) :
    Runs E (ltS x y r d) A c 40 (fun A' c' =>
      A'.v r = (if (A.v x).toInt < (A.v y).toInt then bTrue w else bFalse w) ∧
      (∀ z, z ≠ r → z ≠ d → A'.v z = A.v z) ∧ A'.a = A.a ∧ A'.e = A.e ∧ c' = c) := by
  set P : St w → ℕ → Prop := fun A' c' =>
      A'.v r = (if (A.v x).toInt < (A.v y).toInt then bTrue w else bFalse w) ∧
      (∀ z, z ≠ r → z ≠ d → A'.v z = A.v z) ∧ A'.a = A.a ∧ A'.e = A.e ∧ c' = c with hP
  have hsub : ((A.v x).toInt < 0 ↔ (A.v y).toInt < 0) →
      Runs E (.seq (.sub d x y) (.ite d (.setc r (-1)) (.setc r 0))) A c 20 P := by
    intro hs
    have hd := toInt_sub_same_sign hs
    set A1 := A.setv d (A.v x - A.v y) with hA1
    have hA1d : (A1.v d).toInt = (A.v x).toInt - (A.v y).toInt := by simp [A1, hd]
    by_cases hlt : (A.v x).toInt < (A.v y).toInt
    · refine ⟨1 + (cC (-1) + 1), A1.setv r (BitVec.ofInt w (-1)), c,
        HExec.seq _ _ _ _ _ _ _ _ _ _ (HExec.sub d x y A c)
          (HExec.iteT _ _ _ _ _ _ _ _ (by rw [hA1d]; omega) (HExec.setc r (-1) A1 c)), ?_,
          by norm_num [cC_m1]⟩
      refine ⟨by simp [if_pos hlt, bTrue], fun z hz hz' => by simp [A1, hz, hz'], rfl, rfl, rfl⟩
    · refine ⟨1 + (cC 0 + 5), A1.setv r (BitVec.ofInt w 0), c,
        HExec.seq _ _ _ _ _ _ _ _ _ _ (HExec.sub d x y A c)
          (HExec.iteF _ _ _ _ _ _ _ _ (by rw [hA1d]; omega) (HExec.setc r 0 A1 c)), ?_,
          by norm_num [cC_0]⟩
      refine ⟨by simp [if_neg hlt, bFalse], fun z hz hz' => by simp [A1, hz, hz'], rfl, rfl, rfl⟩
  unfold ltS
  by_cases hx : (A.v x).toInt < 0 <;> by_cases hy : (A.v y).toInt < 0
  · exact (Runs.iteT' hx (Runs.iteT' hy (hsub (by tauto)))).mono (by omega) (fun _ _ h => h)
  · refine (Runs.iteT' hx (Runs.iteF' hy (Runs.prim (HExec.setc r (-1) A c)))).mono
      (by norm_num [cC_m1]) ?_
    rintro _ _ ⟨rfl, rfl⟩
    exact ⟨by simp [if_pos (show (A.v x).toInt < (A.v y).toInt by omega), bTrue],
      fun z hz _ => by simp [hz], rfl, rfl, rfl⟩
  · refine (Runs.iteF' hx (Runs.iteT' hy (Runs.prim (HExec.setc r 0 A c)))).mono
      (by norm_num [cC_0]) ?_
    rintro _ _ ⟨rfl, rfl⟩
    exact ⟨by simp [if_neg (show ¬ (A.v x).toInt < (A.v y).toInt by omega), bFalse],
      fun z hz _ => by simp [hz], rfl, rfl, rfl⟩
  · exact (Runs.iteF' hx (Runs.iteF' hy (hsub (by tauto)))).mono (by omega) (fun _ _ h => h)

theorem bv_eq_of_sub {x y : BitVec w} (h1 : ¬ (x - y).toInt < 0)
    (h2 : ¬ (BitVec.ofInt w 0 - (x - y)).toInt < 0) : x = y := by
  set D := x - y with hD
  have hD0 : D = 0 := by
    by_contra hne
    apply h2
    have hlt : 0 < D.toInt := by
      rcases lt_or_eq_of_le (not_lt.mp h1) with h | h
      · exact h
      · exact absurd (BitVec.toInt_inj.mp (by rw [← h]; simp)) hne
    rw [show BitVec.ofInt w 0 = 0 by simp, zero_sub, BitVec.toInt_neg]
    have hlt2 := BitVec.toInt_lt (x := D)
    rcases w with _ | w
    · simp at hlt hlt2; omega
    · have h2' : (2:ℤ) ^ (w + 1) = 2 * 2 ^ w := by ring
      rw [Int.bmod_eq_of_le_mul_two] <;> simp only [Nat.add_sub_cancel] at hlt2 <;> push_cast <;> omega
  exact sub_eq_zero.mp hD0

theorem eqS_runs (x y r d u : Fin NV) (hdu : d ≠ u) (A : St w) (c : ℕ) :
    Runs E (eqS x y r d u) A c 40 (fun A' c' =>
      A'.v r = (if A.v x = A.v y then bTrue w else bFalse w) ∧
      (∀ z, z ≠ r → z ≠ d → z ≠ u → A'.v z = A.v z) ∧ A'.a = A.a ∧ A'.e = A.e ∧ c' = c) := by
  unfold eqS
  set A1 := A.setv d (A.v x - A.v y) with hA1
  have hA1d : A1.v d = A.v x - A.v y := by simp [A1]
  by_cases h1 : (A1.v d).toInt < 0
  · have hne : A.v x ≠ A.v y := by
      intro he; rw [hA1d, he, BitVec.sub_self] at h1; simp at h1
    refine ⟨1 + (cC 0 + 1), A1.setv r (BitVec.ofInt w 0), c,
      HExec.seq _ _ _ _ _ _ _ _ _ _ (HExec.sub d x y A c)
        (HExec.iteT _ _ _ _ _ _ _ _ h1 (HExec.setc r 0 A1 c)), ?_, by norm_num [cC_0]⟩
    exact ⟨by simp [if_neg hne, bFalse], fun z hz hz' _ => by simp [A1, hz, hz'], rfl, rfl, rfl⟩
  · set A2 := A1.setv u (BitVec.ofInt w 0) with hA2
    set A3 := A2.setv u (A2.v u - A2.v d) with hA3
    have hA3u : A3.v u = BitVec.ofInt w 0 - (A.v x - A.v y) := by
      simp [A3, A2, A1, hdu]
    by_cases h2 : (A3.v u).toInt < 0
    · have hne : A.v x ≠ A.v y := by
        intro he; rw [hA3u, he, BitVec.sub_self] at h2; simp at h2
      refine ⟨1 + ((cC 0 + (1 + (cC 0 + 1))) + 5), A3.setv r (BitVec.ofInt w 0), c,
        HExec.seq _ _ _ _ _ _ _ _ _ _ (HExec.sub d x y A c) (HExec.iteF _ _ _ _ _ _ _ _ h1
          (HExec.seq _ _ _ _ _ _ _ _ _ _ (HExec.setc u 0 A1 c)
            (HExec.seq _ _ _ _ _ _ _ _ _ _ (HExec.sub u u d A2 c)
            (HExec.iteT _ _ _ _ _ _ _ _ h2 (HExec.setc r 0 A3 c))))), ?_, by norm_num [cC_0]⟩
      exact ⟨by simp [if_neg hne, bFalse],
        fun z hz hz' hz'' => by simp [A3, A2, A1, hz, hz', hz''], rfl, rfl, rfl⟩
    · have he : A.v x = A.v y := bv_eq_of_sub (by rwa [hA1d] at h1) (by rwa [hA3u] at h2)
      refine ⟨1 + ((cC 0 + (1 + (cC (-1) + 5))) + 5), A3.setv r (BitVec.ofInt w (-1)), c,
        HExec.seq _ _ _ _ _ _ _ _ _ _ (HExec.sub d x y A c) (HExec.iteF _ _ _ _ _ _ _ _ h1
          (HExec.seq _ _ _ _ _ _ _ _ _ _ (HExec.setc u 0 A1 c)
            (HExec.seq _ _ _ _ _ _ _ _ _ _ (HExec.sub u u d A2 c)
            (HExec.iteF _ _ _ _ _ _ _ _ h2 (HExec.setc r (-1) A3 c))))), ?_,
        by norm_num [cC_0, cC_m1]⟩
      exact ⟨by simp [if_pos he, bTrue],
        fun z hz hz' hz'' => by simp [A3, A2, A1, hz, hz', hz''], rfl, rfl, rfl⟩

/-! ## Counted for-loop -/

/-- `for i in [0, [n]) do body`, with scratch `cv` (loop test `i - n`) and `one` (constant `1`). -/
def forLoop (i n cv one : Fin NV) (body : HS) : HS :=
  .seq (.setc one 1) (.seq (.setc i 0) (.seq (.sub cv i n)
    (.loop cv (.seq body (.seq (.add i i one) (.sub cv i n))))))

/-- **For-loop rule.** `Inv k` holds before iteration `k`; the body may read `i = k`, `one = 1`,
`n = N`, must preserve `i`, `n`, `one`, and may clobber `cv`. `Inv` must be insensitive to the
loop variables `i`, `cv`, `one`. Cost: `N * (cost + 7) + 12`. -/
theorem forLoop_runs (i n cv one : Fin NV) (hin : i ≠ n) (hicv : i ≠ cv) (hione : i ≠ one)
    (hncv : n ≠ cv) (hnone : n ≠ one) (hcvone : cv ≠ one)
    (body : HS) (N cost : ℕ) (hN : (N : ℤ) < 2 ^ (w - 1))
    (Inv : ℕ → St w → ℕ → Prop)
    (hframe : ∀ k A c (x : Fin NV) (u : BitVec w), (x = i ∨ x = cv ∨ x = one) → Inv k A c →
      Inv k (A.setv x u) c)
    (hstep : ∀ k, k < N → ∀ A c, Inv k A c → (A.v i).toInt = k → A.v one = 1 →
      (A.v n).toInt = N →
      Runs E body A c cost (fun A' c' => Inv (k + 1) A' c' ∧ A'.v i = A.v i ∧ A'.v n = A.v n ∧
        A'.v one = A.v one)) :
    ∀ A c, Inv 0 A c → (A.v n).toInt = N →
      Runs E (forLoop i n cv one body) A c (N * (cost + 7) + 12)
        (fun A' c' => Inv N A' c' ∧ (A'.v n).toInt = N) := by
  intro A c h0 hn0
  have hN0 : (0 : ℤ) ≤ N := by positivity
  let Inv' : ℕ → St w → ℕ → Prop := fun k B d =>
    Inv k B d ∧ (B.v i).toInt = k ∧ B.v one = 1 ∧ (B.v n).toInt = N ∧ (B.v cv).toInt = k - N
  have hloop := hloop_count' (E := E) cv (.seq body (.seq (.add i i one) (.sub cv i n))) N
    (cost + 2) Inv' (fun k B d _ h => h.2.2.2.2) (by
      intro k hk B d ⟨hI, hi, hone, hn, _⟩
      refine Runs.seq (hstep k hk B d hI hi hone hn) ?_
      rintro B1 d1 ⟨hI1, hi1, hn1, hone1⟩
      refine Runs.step' (HExec.add i i one B1 d1) ((Runs.prim (HExec.sub cv i n _ d1)).mono le_rfl ?_)
        le_rfl
      rintro B2 d2 ⟨rfl, rfl⟩
      have hvi : ((B1.v i) + B1.v one).toInt = (k : ℤ) + 1 := by
        rw [hone1, hone, hi1]
        exact toInt_add_one hi (by omega)
      refine ⟨hframe _ _ _ _ _ (Or.inr (Or.inl rfl)) (hframe _ _ _ _ _ (Or.inl rfl) hI1), ?_, ?_,
        ?_, ?_⟩
      · simp only [St.setv_v, if_neg hicv, if_true]; push_cast; exact hvi
      · simp only [St.setv_v, if_neg hcvone.symm, if_neg hione.symm]; rw [hone1, hone]
      · simp only [St.setv_v, if_neg hncv, if_neg hin.symm]; rw [hn1, hn]
      · simp only [St.setv_v, if_true, if_neg hin.symm]
        rw [toInt_sub_same_sign (by rw [hn1, hn, hvi]; constructor <;> intro h <;> omega), hn1, hn,
          hvi]
        push_cast; ring)
  refine Runs.step (HExec.setc one 1 A c) (Runs.step (HExec.setc i 0 _ c)
    (Runs.step (HExec.sub cv i n _ c) ((hloop _ c ?_).mono le_rfl ?_))) |>.mono ?_ (fun _ _ h => h)
  · refine ⟨hframe _ _ _ _ _ (Or.inr (Or.inl rfl)) (hframe _ _ _ _ _ (Or.inl rfl)
      (hframe _ _ _ _ _ (Or.inr (Or.inr rfl)) h0)), ?_, ?_, ?_, ?_⟩
    · simp only [St.setv_v, if_neg hicv, if_true]; simp
    · simp only [St.setv_v, if_neg hcvone.symm, if_neg hione.symm, if_true]; exact iv_one w
    · simp only [St.setv_v, if_neg hncv, if_neg hin.symm, if_neg hnone]; exact hn0
    · simp only [St.setv_v, if_true, if_neg hin.symm, if_neg hnone, if_neg hione]
      rw [toInt_sub_same_sign (by simp; omega)]; simp [hn0]
  · rintro B d ⟨hI, -, -, hn, -⟩; exact ⟨hI, hn⟩
  · rw [cC_1, cC_0]; nlinarith

/-! ## Array copy -/

/-- Copy entries `0 .. [n]-1` of array `t` into array `t'` (scratch `x`). -/
def copyArr (t t' : Fin NA) (i n cv one x : Fin NV) : HS :=
  forLoop i n cv one (.seq (.aget x t i) (.aset t' i x))

theorem Win.mono {k l : ℕ} (h : Win w l) (hkl : k ≤ l) : Win w k := by
  unfold Win at *; omega

theorem copyArr_runs (t t' : Fin NA) (htt : t ≠ t') (i n cv one x : Fin NV) (hin : i ≠ n)
    (hicv : i ≠ cv) (hione : i ≠ one) (hncv : n ≠ cv) (hnone : n ≠ one) (hcvone : cv ≠ one)
    (hxi : x ≠ i) (hxn : x ≠ n) (hxone : x ≠ one)
    (N : ℕ) (hN : (N : ℤ) < 2 ^ (w - 1)) (hW : Win w N) (A : St w) (c : ℕ)
    (hn : (A.v n).toInt = N) :
    Runs E (copyArr t t' i n cv one x) A c (N * 67 + 12) (fun A' c' =>
      c' = c ∧ A'.e = A.e ∧ (∀ z, z ≠ i → z ≠ cv → z ≠ one → z ≠ x → A'.v z = A.v z) ∧
      (∀ s, s ≠ t' → A'.a s = A.a s) ∧
      (∀ l, A'.a t' l = if l < N then A.a t l else A.a t' l)) := by
  let Inv : ℕ → St w → ℕ → Prop := fun k B d =>
    d = c ∧ B.e = A.e ∧ (∀ z, z ≠ i → z ≠ cv → z ≠ one → z ≠ x → B.v z = A.v z) ∧
      (∀ s, s ≠ t' → B.a s = A.a s) ∧ (∀ l, B.a t' l = if l < k then A.a t l else A.a t' l)
  have H := forLoop_runs (E := E) i n cv one hin hicv hione hncv hnone hcvone
    (.seq (.aget x t i) (.aset t' i x)) N 60 hN Inv ?_ ?_ A c
    ⟨rfl, rfl, fun _ _ _ _ _ => rfl, fun _ _ => rfl, fun l => by simp⟩ hn
  · refine H.mono (by omega) ?_
    rintro B d ⟨hI, -⟩; exact hI
  · rintro k B d y u hy ⟨h1, h2, h3, h4, h5⟩
    refine ⟨h1, h2, fun z a b e f => ?_, h4, h5⟩
    simp only [St.setv_v]
    rw [if_neg (by rintro rfl; rcases hy with rfl | rfl | rfl <;> contradiction)]
    exact h3 z a b e f
  · intro k hk B d ⟨h1, h2, h3, h4, h5⟩ hi _ hnB
    have h0 : 0 ≤ (B.v i).toInt := by rw [hi]; positivity
    have hnat : B.nat i = k := by unfold St.nat; rw [hi]; simp
    have hw : Win w (B.nat i) := by rw [hnat]; exact hW.mono hk.le
    have h0' : 0 ≤ ((B.setv x (B.a t (B.nat i))).v i).toInt := by
      simp only [St.setv_v, if_neg hxi.symm]; exact h0
    have hnat' : (B.setv x (B.a t (B.nat i))).nat i = k := by
      unfold St.nat; simp only [St.setv_v, if_neg hxi.symm]; rw [hi]; simp
    have hw' : Win w ((B.setv x (B.a t (B.nat i))).nat i) := by
      rw [hnat']; exact hW.mono hk.le
    refine Runs.step' (HExec.aget x t i B d h0 hw)
      ((Runs.prim (HExec.aset t' i x _ d h0' hw')).mono (k' := 30) (cA_le t') ?_)
      (by have := cA_le t; omega)
    rintro B2 d2 ⟨rfl, rfl⟩
    refine ⟨⟨h1, h2, fun z a b e f => ?_, fun s hs => ?_, fun l => ?_⟩, ?_, ?_, ?_⟩
    · simp only [St.seta_v, St.setv_v, if_neg f]; exact h3 z a b e f
    · funext l; simp only [St.seta_a, St.setv_a, hs, false_and, if_false]; rw [h4 s hs]
    · rw [St.seta_a, hnat']
      simp only [St.setv_a, true_and, St.setv_v, if_true, hnat]
      by_cases hl : l = k
      · subst hl; rw [if_pos rfl, if_pos (by omega), h4 t htt]
      · rw [if_neg hl, h5 l]
        by_cases hlk : l < k
        · rw [if_pos hlk, if_pos (by omega)]
        · rw [if_neg hlk, if_neg (by omega)]
    · simp only [St.seta_v, St.setv_v, if_neg hxi.symm]
    · simp only [St.seta_v, St.setv_v, if_neg hxn.symm]
    · simp only [St.seta_v, St.setv_v, if_neg hxone.symm]

/-! ## Worked example: summing an input array -/

/-- Input: cell `0` holds `n`, cells `1..n` hold the array. Output: cell `0` holds the sum.
Variables: `i = 0, n = 1, cv = 2, one = 3, p = 4, x = 5, acc = 6`. -/
def sumHS : HS :=
  .seq (.setc 4 0) (.seq (.eget 1 4) (.seq (.setc 6 0)
    (.seq (forLoop 0 1 2 3 (.seq (.add 4 0 3) (.seq (.eget 5 4) (.add 6 6 5))))
      (.seq (.setc 4 0) (.eset 4 6)))))

theorem sumHS_evalFree : sumHS.EvalFree := by
  simp [sumHS, forLoop, HS.EvalFree]

theorem loadWords_nat (w : ℕ) (ws : List ℤ) (k : ℕ) :
    loadWords w ws (k : ℤ) = BitVec.ofInt w (ws.getD k 0) := by
  simp [loadWords]

theorem sumHS_runs (xs : List ℤ) (hn : (xs.length : ℤ) + 1 < 2 ^ (w - 1)) (c : ℕ) :
    Runs E sumHS (St.init (loadWords w ((xs.length : ℤ) :: xs))) c (10 * xs.length + 20)
      (fun A' _ => A'.e 0 = BitVec.ofInt w xs.sum) := by
  set N := xs.length with hNdef
  set A0 := St.init (loadWords w ((N : ℤ) :: xs)) with hA0
  have he0 : ∀ k : ℕ, A0.e k = BitVec.ofInt w (((N : ℤ) :: xs).getD k 0) := fun k =>
    loadWords_nat w _ k
  -- prefix
  set A1 := A0.setv 4 (BitVec.ofInt w 0)
  have hp1 : 0 ≤ (A1.v 4).toInt := by simp [A1]
  have hp1n : A1.nat 4 = 0 := by simp [A1, St.nat]
  set A2 := A1.setv 1 (A1.e (A1.nat 4))
  set A3 := A2.setv 6 (BitVec.ofInt w 0)
  have hn3 : (A3.v 1).toInt = N := by
    simp only [A3, A2, St.setv_v, hp1n]
    simp only [Fin.isValue, Fin.reduceEq, if_false, if_true, A1, St.setv_e, he0, List.getD_cons_zero]
    exact toInt_iv_nat (by positivity) (by omega)
  let Inv : ℕ → St w → ℕ → Prop := fun k B _ =>
    B.e = A0.e ∧ B.v 6 = BitVec.ofInt w (xs.take k).sum
  have hL := forLoop_runs (E := E) 0 1 2 3 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (.seq (.add 4 0 3) (.seq (.eget 5 4) (.add 6 6 5))) N 3 (by omega)
    Inv ?_ ?_ A3 c ⟨rfl, by simp [A3]⟩ hn3
  · refine Runs.step' (HExec.setc 4 0 A0 c) (Runs.step' (HExec.eget 1 4 A1 c hp1)
      (Runs.step' (HExec.setc 6 0 A2 c) (Runs.seq' (k2 := 3) hL ?_ le_rfl) le_rfl) le_rfl) ?_
    · rintro B d ⟨⟨hBe, hBacc⟩, -⟩
      have hq : 0 ≤ ((B.setv 4 (BitVec.ofInt w 0)).v 4).toInt := by simp
      refine Runs.step' (HExec.setc 4 0 B d) ((Runs.prim (HExec.eset 4 6 _ d hq)).mono
        le_rfl ?_) (by simp [cC_0])
      rintro B' d' ⟨rfl, rfl⟩
      have : (B.setv 4 (BitVec.ofInt w 0)).nat 4 = 0 := by simp [St.nat]
      simp only [this, St.sete_e, if_true, St.setv_v, Fin.isValue, Fin.reduceEq, if_false, hBacc,
        hNdef, List.take_length]
    · simp only [cC_0]; omega
  · rintro k B d y u hy ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    simp only [St.setv_v]
    rw [if_neg (by rcases hy with rfl | rfl | rfl <;> decide)]; exact h2
  · intro k hk B d ⟨h1, h2⟩ hi hone _
    set B1 := B.setv 4 (B.v 0 + B.v 3)
    have hp : (B1.v 4).toInt = (k : ℤ) + 1 := by
      simp only [B1, St.setv_v, if_true, hone]; exact toInt_add_one hi (by omega)
    have hp0 : 0 ≤ (B1.v 4).toInt := by rw [hp]; positivity
    have hpn : B1.nat 4 = k + 1 := by unfold St.nat; rw [hp]; omega
    refine Runs.step' (HExec.add 4 0 3 B d) (Runs.step' (HExec.eget 5 4 B1 d hp0)
      ((Runs.prim (HExec.add 6 6 5 _ d)).mono (le_refl _) ?_) le_rfl) le_rfl
    rintro B' d' ⟨rfl, rfl⟩
    have hx : B1.e (B1.nat 4) = BitVec.ofInt w xs[k] := by
      rw [hpn]; simp only [B1, St.setv_e, h1, he0, List.getD_cons_succ]
      rw [List.getD_eq_getElem _ _ hk]
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · simp [B1, h1]
    · simp only [St.setv_v, if_true, Fin.isValue, Fin.reduceEq, if_false, hx]
      simp only [B1, St.setv_v, Fin.isValue, Fin.reduceEq, if_false, h2]
      rw [List.sum_take_succ _ _ hk, ← iv_add]
    · simp [B1]
    · simp [B1]
    · simp [B1]

/-- **Worked example (end to end).** On the coin RAM, the compiled summing program started on
`[n, x_0, …, x_{n-1}]` halts within `10 n + 21` steps with `∑ x_i` (mod `2^w`) in cell `0`. -/
theorem sum_example (w : ℕ) (xs : List ℤ) (hn : (xs.length : ℤ) + 1 < 2 ^ (w - 1)) (ω : Coins) :
    ∃ m, exec (sumHS.prog.map unbase) ω (10 * xs.length + 20 + 1) 0 0
        (loadWords w ((xs.length : ℤ) :: xs)) = some m ∧ m 0 = BitVec.ofInt w xs.sum := by
  have hw : 0 < w := by
    rcases w with _ | w
    · simp at hn; omega
    · omega
  have H := sumHS_runs (E := ⟨0, fun _ => 0, ω⟩) xs hn 0
  obtain ⟨m', A', c', hP, R, hrun⟩ := H.run_exec hw sumHS_evalFree _ (Rep.loadWords w _)
  refine ⟨m', hrun, ?_⟩
  have := R.2.2 0
  simp only [Nat.cast_zero] at this
  rw [this, hP]

/-! ## Coins, oracle values, fuel -/

theorem draw_lt (u : unitInterval) {M : ℕ} (hM : 0 < M) : draw u M < M := by
  unfold draw; omega

/-- A coin drawn below a positive bound `M = [y]` is a number `< M` read back exactly. -/
theorem cval_toNat (E : Env) {w : ℕ} (c : ℕ) (v : BitVec w) (hv : 0 < v.toNat) :
    (cval E c v).toNat = draw (E.ω c) v.toNat ∧ draw (E.ω c) v.toNat < v.toNat := by
  have h1 := draw_lt (E.ω c) hv
  have h2 := v.isLt
  refine ⟨?_, h1⟩
  unfold cval; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- The oracle value on an in-domain argument, read back as a natural number. -/
theorem oval_toNat (E : Env) {w : ℕ} (v : BitVec w) (h0 : 0 ≤ v.toInt) (hN : v.toInt < E.N)
    (hf : E.f v.toInt.toNat < 2 ^ w) : (oval E v).toNat = E.f v.toInt.toNat := by
  unfold oval; rw [if_pos ⟨h0, hN⟩, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hf]

/-- A bounded run halts the compiled program within every fuel `T ≥ k + 1`. -/
theorem Runs.run_le (hw : 0 < w) {s : HS} {A : St w} {c k : ℕ} {P : St w → ℕ → Prop}
    (h : Runs E s A c k P) (m : ℤ → BitVec w) (hm : Rep m A) :
    ∃ m' A' c', P A' c' ∧ Rep m' A' ∧
      ∀ T, k + 1 ≤ T → oexec E.N E.f s.prog E.ω T 0 c m = some m' := by
  obtain ⟨m', A', c', p, R, H⟩ := h.run hw m hm
  exact ⟨m', A', c', p, R, fun T hT => oexec_mono E _ _ _ _ _ _ H T hT⟩

end RS3_RR

set_option autoImplicit false

namespace RS3_W4b
open RecoveryStorage3SUM.FN RecoveryStorage3SUM.Rainbow

theorem pairLe_iff (x y : ℤ × ℤ) : pairLe x y = true ↔ x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2 ≤ y.2) := by
  unfold pairLe; simp

theorem pairLe_trans : ∀ a b c : ℤ × ℤ, pairLe a b = true → pairLe b c = true → pairLe a c = true := by
  intro a b c h1 h2
  rw [pairLe_iff] at *
  omega

theorem pairLe_total : ∀ a b : ℤ × ℤ, (pairLe a b || pairLe b a) = true := by
  intro a b
  rw [Bool.or_eq_true, pairLe_iff, pairLe_iff]
  omega

theorem pairLe_refl (a : ℤ × ℤ) : pairLe a a = true := by rw [pairLe_iff]; omega

/-- Unsorted pairs of table `i`. -/
def rawPairs (N : ℕ) (f : ℕ → ℕ) (pr : Params) (dr : ℕ → ℕ) (i : ℕ) : List (ℤ × ℤ) :=
  (List.finRange pr.m).map fun u =>
      ((chainEnd pr.P (gExt N f) (hashes pr dr i) (starts pr dr i u) : ℤ),
        (starts pr dr i u : ℤ))

theorem tablePairs_eq (N : ℕ) (f : ℕ → ℕ) (pr : Params) (dr : ℕ → ℕ) (i : ℕ) :
    tablePairs N f pr dr i = (rawPairs N f pr dr i).mergeSort pairLe := rfl

theorem tablePairs_sorted (N : ℕ) (f : ℕ → ℕ) (pr : Params) (dr : ℕ → ℕ) (i : ℕ) :
    (tablePairs N f pr dr i).Pairwise (fun a b => pairLe a b = true) :=
  List.pairwise_mergeSort pairLe_trans pairLe_total _

theorem mem_tablePairs (N : ℕ) (f : ℕ → ℕ) (pr : Params) (dr : ℕ → ℕ) (i : ℕ) (q : ℤ × ℤ) :
    q ∈ tablePairs N f pr dr i ↔ ∃ u : Fin pr.m,
      q = ((chainEnd pr.P (gExt N f) (hashes pr dr i) (starts pr dr i u) : ℤ),
        (starts pr dr i u : ℤ)) := by
  rw [tablePairs_eq, List.mem_mergeSort, rawPairs, List.mem_map]
  constructor
  · rintro ⟨u, _, rfl⟩; exact ⟨u, rfl⟩
  · rintro ⟨u, rfl⟩; exact ⟨u, List.mem_finRange u, rfl⟩

theorem length_tablePairs (N : ℕ) (f : ℕ → ℕ) (pr : Params) (dr : ℕ → ℕ) (i : ℕ) :
    (tablePairs N f pr dr i).length = pr.m := by
  rw [tablePairs_eq, List.length_mergeSort, rawPairs, List.length_map, List.length_finRange]

theorem sorted_le {l : List (ℤ × ℤ)} (hs : l.Pairwise (fun a b => pairLe a b = true))
    {i j : ℕ} (hij : i ≤ j) (hj : j < l.length) :
    pairLe (l[i]'(by omega)) (l[j]) = true := by
  rcases Nat.lt_or_eq_of_le hij with h | h
  · exact List.pairwise_iff_getElem.mp hs i j (by omega) hj h
  · subst h; exact pairLe_refl _

/-- Abstract lower-bound lemma on a sorted list of pairs. -/
theorem lb_abstract (tp : List (ℤ × ℤ)) (hsort : tp.Pairwise (fun a b => pairLe a b = true))
    (e : ℤ) (S : Finset ℕ) (hA : ∀ z ∈ S, (e, (z : ℤ)) ∈ tp)
    (hB : ∀ q ∈ tp, q.1 = e → ∃ z ∈ S, q.2 = z) (lo : ℕ) (hlo : lo ≤ tp.length)
    (hlt : ∀ k (hk : k < lo), (tp[k]'(by omega)).1 < e)
    (hge : ∀ k (hk : k < tp.length), lo ≤ k → e ≤ (tp[k]).1) :
    (∀ h : S.Nonempty, ∃ hl : lo < tp.length, (tp[lo]).1 = e ∧ (tp[lo]).2 = (S.min' h : ℤ)) ∧
    (¬ S.Nonempty → ∀ hl : lo < tp.length, (tp[lo]).1 ≠ e) := by
  have key : ∀ z ∈ S, ∃ hl : lo < tp.length, (tp[lo]).1 = e ∧ (tp[lo]).2 ≤ z := by
    intro z hz
    obtain ⟨k, hk, hkq⟩ := List.getElem_of_mem (hA z hz)
    have hklo : lo ≤ k := by
      by_contra hc
      have := hlt k (by omega)
      rw [hkq] at this; simp at this
    have hl : lo < tp.length := by omega
    refine ⟨hl, ?_⟩
    have h1 := sorted_le hsort hklo hk
    rw [hkq, pairLe_iff] at h1
    have h2 := hge lo hl le_rfl
    simp only at h1
    omega
  refine ⟨fun h => ?_, fun hne hl heq => ?_⟩
  · obtain ⟨hl, he, hle⟩ := key _ (Finset.min'_mem S h)
    refine ⟨hl, he, ?_⟩
    obtain ⟨z, hz, hzq⟩ := hB _ (List.getElem_mem _) he
    have hmin : (S.min' h : ℤ) ≤ z := by exact_mod_cast Finset.min'_le S z hz
    omega
  · obtain ⟨z, hz, _⟩ := hB _ (List.getElem_mem _) heq
    exact hne ⟨z, hz⟩

/-- The candidate set of `colQuery` is described by the table pairs. -/
theorem tablePairs_cands (N : ℕ) (f : ℕ → ℕ) (pr : Params) (dr : ℕ → ℕ) (i : ℕ) (e : ℕ) :
    let S := (Finset.univ.filter fun u : Fin pr.m =>
      chainEnd pr.P (gExt N f) (hashes pr dr i) (starts pr dr i u) = e).image (starts pr dr i)
    (∀ z ∈ S, ((e : ℤ), (z : ℤ)) ∈ tablePairs N f pr dr i) ∧
    (∀ q ∈ tablePairs N f pr dr i, q.1 = e → ∃ z ∈ S, q.2 = z) := by
  intro S
  constructor
  · intro z hz
    simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hz
    obtain ⟨u, hu, rfl⟩ := hz
    rw [mem_tablePairs]; exact ⟨u, by rw [hu]⟩
  · intro q hq he
    rw [mem_tablePairs] at hq
    obtain ⟨u, rfl⟩ := hq
    refine ⟨starts pr dr i u, ?_, rfl⟩
    simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    simp only at he
    exact ⟨u, by exact_mod_cast he, rfl⟩

theorem getD_flatMap_block {α β : Type*} (F : α → List β) (B : ℕ) (hB : ∀ x, (F x).length = B)
    (d : β) : ∀ (L : List α) (k r : ℕ) (hk : k < L.length), r < B →
      (L.flatMap F).getD (k * B + r) d = (F (L[k])).getD r d := by
  intro L
  induction L with
  | nil => intro k r hk; simp at hk
  | cons a L ih =>
    intro k r hk hr
    rw [List.flatMap_cons]
    rcases k with _ | k
    · simp only [zero_mul, zero_add, List.getElem_cons_zero]
      rw [List.getD_append _ _ _ _ (by rw [hB]; exact hr)]
    · have : (k + 1) * B + r = (F a).length + (k * B + r) := by rw [hB]; ring
      rw [this, List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left]
      simp only [List.getElem_cons_succ]
      exact ih k r (by simp at hk; omega) hr

theorem getD_pairs (l : List (ℤ × ℤ)) (u : ℕ) (hu : u < l.length) :
    (l.flatMap fun x => [x.1, x.2]).getD (2 * u) 0 = (l[u]).1 ∧
    (l.flatMap fun x => [x.1, x.2]).getD (2 * u + 1) 0 = (l[u]).2 := by
  have h0 := getD_flatMap_block (fun x : ℤ × ℤ => [x.1, x.2]) 2 (fun _ => rfl) 0 l u 0 hu (by norm_num)
  have h1 := getD_flatMap_block (fun x : ℤ × ℤ => [x.1, x.2]) 2 (fun _ => rfl) 0 l u 1 hu (by norm_num)
  rw [mul_comm u 2] at h0 h1
  simp only [add_zero] at h0
  rw [h0, h1]; simp

theorem length_flatMap_block {α β : Type*} (F : α → List β) (B : ℕ) (hB : ∀ x, (F x).length = B)
    (L : List α) : (L.flatMap F).length = L.length * B := by
  induction L with
  | nil => simp
  | cons a L ih => rw [List.flatMap_cons, List.length_append, ih, hB]; simp; ring

theorem getD_append_len {β : Type*} (L X : List β) (k : ℕ) (d : β) :
    (L ++ X).getD (L.length + k) d = X.getD k d := by
  rw [List.getD_append_right _ _ _ _ (by omega)]; simp

/-- Index facts of the stored list in the rainbow regime. -/
theorem storedList_rainbow (N T D : ℕ) (f : ℕ → ℕ) (dr : ℕ → ℕ)
    (hr : rainbowRegime (params N T D f)) :
    let pr := params N T D f
    let ws := storedList N T D f dr
    ws.length = 6 + 2 * (pr.ell * pr.t) + 2 * (pr.ell * pr.m) ∧
    ws.getD 0 0 = 1 ∧ ws.getD 1 0 = N ∧ ws.getD 2 0 = pr.P ∧ ws.getD 3 0 = pr.ell ∧
    ws.getD 4 0 = pr.m ∧ ws.getD 5 0 = pr.t ∧
    (∀ i j (hi : i < pr.ell) (hj : j < pr.t),
      ws.getD (6 + 2 * (i * pr.t + j)) 0 = (hashes pr dr i ⟨j, hj⟩).1 ∧
      ws.getD (6 + 2 * (i * pr.t + j) + 1) 0 = (hashes pr dr i ⟨j, hj⟩).2) ∧
    (∀ i u (hi : i < pr.ell) (hu : u < pr.m),
      ws.getD (6 + 2 * (pr.ell * pr.t) + 2 * (i * pr.m + u)) 0 =
        ((tablePairs N f pr dr i)[u]'(by rw [length_tablePairs]; exact hu)).1 ∧
      ws.getD (6 + 2 * (pr.ell * pr.t) + 2 * (i * pr.m + u) + 1) 0 =
        ((tablePairs N f pr dr i)[u]'(by rw [length_tablePairs]; exact hu)).2) := by
  intro pr ws
  have hws : ws = [1, (N : ℤ), (pr.P : ℤ), (pr.ell : ℤ), (pr.m : ℤ), (pr.t : ℤ)] ++
      ((List.range pr.ell).flatMap fun i => (List.finRange pr.t).flatMap fun j =>
        [((hashes pr dr i j).1 : ℤ), ((hashes pr dr i j).2 : ℤ)]) ++
      ((List.range pr.ell).flatMap fun i => (tablePairs N f pr dr i).flatMap fun x => [x.1, x.2]) := by
    simp only [ws, storedList, if_pos hr]; rfl
  set Hl := (List.range pr.ell).flatMap fun i => (List.finRange pr.t).flatMap fun j =>
        [((hashes pr dr i j).1 : ℤ), ((hashes pr dr i j).2 : ℤ)] with hHl
  set Pl := (List.range pr.ell).flatMap fun i => (tablePairs N f pr dr i).flatMap fun x => [x.1, x.2]
    with hPl
  have hinner : ∀ i, ((List.finRange pr.t).flatMap fun j =>
        [((hashes pr dr i j).1 : ℤ), ((hashes pr dr i j).2 : ℤ)]).length = 2 * pr.t := by
    intro i
    rw [length_flatMap_block _ 2 (fun _ => rfl), List.length_finRange]; ring
  have hinnerP : ∀ i, ((tablePairs N f pr dr i).flatMap fun x => [x.1, x.2]).length = 2 * pr.m := by
    intro i
    rw [length_flatMap_block _ 2 (fun _ => rfl), length_tablePairs]; ring
  have hHlen : Hl.length = pr.ell * (2 * pr.t) := by
    rw [hHl, length_flatMap_block _ _ hinner, List.length_range]
  have hPlen : Pl.length = pr.ell * (2 * pr.m) := by
    rw [hPl, length_flatMap_block _ _ hinnerP, List.length_range]
  rw [hws]
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · simp only [List.length_append, hHlen, hPlen, List.length_cons, List.length_nil]; ring
  · intro i j hi hj
    have hlt : i * (2 * pr.t) + (2 * j + 1) < Hl.length := by rw [hHlen]; nlinarith
    have hp := getD_pairs ((List.finRange pr.t).map fun j =>
      (((hashes pr dr i j).1 : ℤ), ((hashes pr dr i j).2 : ℤ))) j (by simpa using hj)
    simp only [List.flatMap_map, List.getElem_map, List.getElem_finRange] at hp
    simp only [Fin.cast_mk] at hp
    have hblk : ∀ r, r < 2 * pr.t → Hl.getD (i * (2 * pr.t) + r) 0 =
        ((List.finRange pr.t).flatMap fun j =>
          [((hashes pr dr i j).1 : ℤ), ((hashes pr dr i j).2 : ℤ)]).getD r 0 := by
      intro r hr
      rw [hHl, getD_flatMap_block _ _ hinner 0 _ i _ (by simpa using hi) hr]
      simp only [List.getElem_range]
    refine ⟨?_, ?_⟩
    · have e1 : 6 + 2 * (i * pr.t + j) = [(1 : ℤ), (N : ℤ), (pr.P : ℤ), (pr.ell : ℤ), (pr.m : ℤ),
          (pr.t : ℤ)].length + (i * (2 * pr.t) + 2 * j) := by simp; ring
      rw [e1, List.append_assoc, getD_append_len, List.getD_append _ _ _ _ (by omega),
        hblk _ (by omega)]
      exact hp.1
    · have e1 : 6 + 2 * (i * pr.t + j) + 1 = [(1 : ℤ), (N : ℤ), (pr.P : ℤ), (pr.ell : ℤ), (pr.m : ℤ),
          (pr.t : ℤ)].length + (i * (2 * pr.t) + (2 * j + 1)) := by simp; ring
      rw [e1, List.append_assoc, getD_append_len, List.getD_append _ _ _ _ (by omega),
        hblk _ (by omega)]
      exact hp.2
  · intro i u hi hu
    have hblk : ∀ r, r < 2 * pr.m → Pl.getD (i * (2 * pr.m) + r) 0 =
        ((tablePairs N f pr dr i).flatMap fun x => [x.1, x.2]).getD r 0 := by
      intro r hr
      rw [hPl, getD_flatMap_block _ _ hinnerP 0 _ i _ (by simpa using hi) hr]
      simp only [List.getElem_range]
    have hp := getD_pairs (tablePairs N f pr dr i) u (by rw [length_tablePairs]; exact hu)
    refine ⟨?_, ?_⟩
    · have e1 : 6 + 2 * (pr.ell * pr.t) + 2 * (i * pr.m + u) = [(1 : ℤ), (N : ℤ), (pr.P : ℤ),
          (pr.ell : ℤ), (pr.m : ℤ), (pr.t : ℤ)].length + (Hl.length + (i * (2 * pr.m) + 2 * u)) := by
        simp [hHlen]; ring
      rw [e1, List.append_assoc, getD_append_len, getD_append_len, hblk _ (by omega)]
      exact hp.1
    · have e1 : 6 + 2 * (pr.ell * pr.t) + 2 * (i * pr.m + u) + 1 = [(1 : ℤ), (N : ℤ), (pr.P : ℤ),
          (pr.ell : ℤ), (pr.m : ℤ), (pr.t : ℤ)].length +
          (Hl.length + (i * (2 * pr.m) + (2 * u + 1))) := by
        simp [hHlen]; ring
      rw [e1, List.append_assoc, getD_append_len, getD_append_len, hblk _ (by omega)]
      exact hp.2

/-- Encoding of an optional answer as a word value. -/
def encAns : Option ℕ → ℤ
  | some x => x
  | none => -1

/-- Index facts of the stored list in the table regime. -/
theorem storedList_table (N T D : ℕ) (f : ℕ → ℕ) (dr : ℕ → ℕ)
    (hr : ¬ rainbowRegime (params N T D f)) :
    let ws := storedList N T D f dr
    ws.length = 6 + N ∧ ws.getD 0 0 = 0 ∧ ws.getD 1 0 = N ∧
    (∀ y < N, ws.getD (6 + y) 0 = encAns (tableQuery N f y)) := by
  intro ws
  have hws : ws = [0, (N : ℤ), ((params N T D f).P : ℤ), ((params N T D f).ell : ℤ),
      ((params N T D f).m : ℤ), ((params N T D f).t : ℤ)] ++
      (List.range N).map fun y => match tableQuery N f y with
        | some x => (x : ℤ)
        | none => -1 := by
    simp only [ws, storedList, if_neg hr]; rfl
  rw [hws]
  refine ⟨by simp; ring, rfl, rfl, fun y hy => ?_⟩
  rw [List.getD_append_right _ _ _ _ (by simp)]
  simp only [List.length_cons, List.length_nil, Nat.add_sub_cancel_left]
  rw [List.getD_eq_getElem _ _ (by simpa using hy)]
  simp only [List.getElem_map, List.getElem_range]
  unfold encAns
  split <;> simp_all

end RS3_W4b

set_option autoImplicit false

namespace RS3_W4b
open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.FN RecoveryStorage3SUM.Rainbow
open RS3_RR

section
variable {w : ℕ}

theorem two_pow_w (hw : 0 < w) : (2 : ℤ) ^ w = 2 * 2 ^ (w - 1) := by
  rw [← pow_succ']; congr 1; omega

theorem toInt_ivS (hw : 0 < w) {z : ℤ} (h1 : -(2 ^ (w - 1) : ℤ) ≤ z) (h2 : z < 2 ^ (w - 1)) :
    (iv w z).toInt = z :=
  toInt_iv (by rw [two_pow_w hw]; omega) (by rw [two_pow_w hw]; omega)

theorem iv_natCast (a : ℕ) : iv w (a : ℤ) = BitVec.ofNat w a := BitVec.ofInt_natCast w a

theorem lt_two_pow_of {a : ℕ} (ha : (a : ℤ) < 2 ^ (w - 1)) : a < 2 ^ w := by
  have : (2 : ℤ) ^ (w - 1) ≤ 2 ^ w := pow_le_pow_right₀ (by norm_num) (by omega)
  exact_mod_cast (show (a : ℤ) < 2 ^ w by omega)

theorem iv_umod {a b : ℕ} (ha : (a : ℤ) < 2 ^ (w - 1)) (hb : (b : ℤ) < 2 ^ (w - 1)) :
    iv w (a : ℤ) % iv w (b : ℤ) = iv w ((a % b : ℕ) : ℤ) := by
  rw [iv_natCast, iv_natCast, iv_natCast]
  apply BitVec.eq_of_toNat_eq
  have ha' := lt_two_pow_of ha
  have hb' := lt_two_pow_of hb
  rw [BitVec.toNat_umod, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb', Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.mod_le _ _) ha')]

theorem iv_udiv {a b : ℕ} (ha : (a : ℤ) < 2 ^ (w - 1)) (hb : (b : ℤ) < 2 ^ (w - 1)) :
    iv w (a : ℤ) / iv w (b : ℤ) = iv w ((a / b : ℕ) : ℤ) := by
  rw [iv_natCast, iv_natCast, iv_natCast]
  apply BitVec.eq_of_toNat_eq
  have ha' := lt_two_pow_of ha
  have hb' := lt_two_pow_of hb
  rw [BitVec.toNat_udiv, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb', Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) ha')]

theorem nat_of_iv {A : St w} {x : Fin NV} {z : ℕ} (h : A.v x = iv w (z : ℤ))
    (hz : (z : ℤ) < 2 ^ (w - 1)) : A.nat x = z := by
  unfold St.nat; rw [h, toInt_iv_nat (by positivity) hz]; simp

theorem nonneg_of_iv {A : St w} {x : Fin NV} {z : ℕ} (h : A.v x = iv w (z : ℤ))
    (hz : (z : ℤ) < 2 ^ (w - 1)) : 0 ≤ (A.v x).toInt := by
  rw [h, toInt_iv_nat (by positivity) hz]; positivity

theorem oval_iv (E : Env) {x : ℕ} (hx : x < E.N) (hN : (E.N : ℤ) < 2 ^ (w - 1)) :
    oval E (iv w (x : ℤ)) = iv w ((E.f x : ℕ) : ℤ) := by
  unfold oval
  rw [toInt_iv_nat (by positivity) (by omega), iv_natCast]
  simp [hx]

theorem setv_ne (A : St w) (x z : Fin NV) (u : BitVec w) (h : z ≠ x) : (A.setv x u).v z = A.v z := by
  simp [h]

end

/-! ## Chain walk -/

/-- Hash pairs of table `i` as a function on columns. -/
def hsOf (t : ℕ) (H : ℕ → ℕ → ℕ × ℕ) (i : ℕ) : Fin t → ℕ × ℕ := fun j => H i j

/-- The stored hash pairs: pair `(i, j)` at cells `7 + 2(i t + j)` and `+1`. -/
def HashOK {w : ℕ} (e : ℕ → BitVec w) (t ell : ℕ) (H : ℕ → ℕ → ℕ × ℕ) : Prop :=
  ∀ i j, i < ell → j < t → e (7 + 2 * (i * t + j)) = iv w ((H i j).1 : ℤ) ∧
    e (7 + 2 * (i * t + j) + 1) = iv w ((H i j).2 : ℤ)

theorem walk_lt (P : ℕ) (hP : 0 < P) (g : ℕ → ℕ) {t : ℕ} (hs : Fin t → ℕ × ℕ) (a : ℕ) :
    ∀ k x, x < P → walk P g hs a k x < P := by
  intro k x hx
  induction k with
  | zero => simpa [walk] using hx
  | succ k ih =>
    simp only [walk]
    split_ifs
    · unfold hstep; exact Nat.mod_lt _ hP
    · exact ih

theorem gExt_lt (N P : ℕ) (f : ℕ → ℕ) (hf : ∀ x < N, f x < N) (hNP : N ≤ P) (x : ℕ) (hx : x < P) :
    gExt N f x < P := by
  unfold gExt; split_ifs with h
  · have := hf x h; omega
  · exact hx

/-- One step of the walk. Variables: `17` column counter, `20` one, `21` start column `a`,
`11` table `i`, `6` = `t`, `2` = `N`, `3` = `P`, `22` the point `x`; scratch `23..28`. -/
def walkBody : HS :=
  seqs [.add 23 21 17, .mul 24 11 6, .add 24 24 23, .add 24 24 24, .setc 28 7, .add 24 24 28,
    .eget 25 24, .add 24 24 20, .eget 26 24, .sub 28 22 2, .ite 28 (.orc 27 22) (.mov 27 22),
    .mul 27 25 27, .add 27 27 26, .umod 22 27 3]

/-- The walk loop: apply columns `a, …, a + cnt - 1` (`cnt` in variable `18`) to `x` (variable `22`). -/
def walkHS : HS := forLoop 17 18 19 20 walkBody

/-- Protected variables of the walk: everything below `17`, and `18`, `21`. -/
def WFrame (z : Fin NV) : Prop := z.val < 17 ∨ z = 18 ∨ z = 21

end RS3_W4b

set_option autoImplicit false

namespace RS3_W4b
open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.FN RecoveryStorage3SUM.Rainbow
open RS3_RR

section
variable {w : ℕ} {E : Env}

/-- Integer valuation of all variables. -/
def Rv (B : St w) (ρ : Fin NV → ℤ) : Prop := ∀ z, B.v z = iv w (ρ z)

theorem Rv.of (B : St w) : Rv B (fun z => (B.v z).toInt) := fun z => (iv_toInt _).symm

theorem Rv.setv {B : St w} {ρ : Fin NV → ℤ} (h : Rv B ρ) (x : Fin NV) (r : ℤ) :
    Rv (B.setv x (iv w r)) (Function.update ρ x r) := by
  intro z; by_cases hz : z = x
  · subst hz; simp
  · simp [hz, h z]

theorem R_add {B : St w} {ρ : Fin NV → ℤ} {e0 : ℕ → BitVec w} {c k : ℕ} {s : HS}
    {Q : St w → ℕ → Prop} (hρ : Rv B ρ) (he : B.e = e0) (x y z : Fin NV)
    (h : ∀ B', Rv B' (Function.update ρ x (ρ y + ρ z)) → B'.e = e0 → Runs E s B' c k Q) :
    Runs E (.seq (.add x y z) s) B c (1 + k) Q := by
  refine Runs.step (HExec.add x y z B c) ?_
  have := hρ.setv x (ρ y + ρ z)
  rw [iv_add, ← hρ y, ← hρ z] at this
  exact h _ this he

theorem R_sub {B : St w} {ρ : Fin NV → ℤ} {e0 : ℕ → BitVec w} {c k : ℕ} {s : HS}
    {Q : St w → ℕ → Prop} (hρ : Rv B ρ) (he : B.e = e0) (x y z : Fin NV)
    (h : ∀ B', Rv B' (Function.update ρ x (ρ y - ρ z)) → B'.e = e0 → Runs E s B' c k Q) :
    Runs E (.seq (.sub x y z) s) B c (1 + k) Q := by
  refine Runs.step (HExec.sub x y z B c) ?_
  have := hρ.setv x (ρ y - ρ z)
  rw [iv_sub, ← hρ y, ← hρ z] at this
  exact h _ this he

theorem R_mul {B : St w} {ρ : Fin NV → ℤ} {e0 : ℕ → BitVec w} {c k : ℕ} {s : HS}
    {Q : St w → ℕ → Prop} (hρ : Rv B ρ) (he : B.e = e0) (x y z : Fin NV)
    (h : ∀ B', Rv B' (Function.update ρ x (ρ y * ρ z)) → B'.e = e0 → Runs E s B' c k Q) :
    Runs E (.seq (.mul x y z) s) B c (1 + k) Q := by
  refine Runs.step (HExec.mul x y z B c) ?_
  have := hρ.setv x (ρ y * ρ z)
  rw [iv_mul, ← hρ y, ← hρ z] at this
  exact h _ this he

theorem R_setc {B : St w} {ρ : Fin NV → ℤ} {e0 : ℕ → BitVec w} {c k : ℕ} {s : HS}
    {Q : St w → ℕ → Prop} (hρ : Rv B ρ) (he : B.e = e0) (x : Fin NV) (r : ℤ)
    (h : ∀ B', Rv B' (Function.update ρ x r) → B'.e = e0 → Runs E s B' c k Q) :
    Runs E (.seq (.setc x r) s) B c (cC r + k) Q :=
  Runs.step (HExec.setc x r B c) (h _ (hρ.setv x r) he)

theorem R_mov {B : St w} {ρ : Fin NV → ℤ} {e0 : ℕ → BitVec w} {c k : ℕ} {s : HS}
    {Q : St w → ℕ → Prop} (hρ : Rv B ρ) (he : B.e = e0) (x y : Fin NV)
    (h : ∀ B', Rv B' (Function.update ρ x (ρ y)) → B'.e = e0 → Runs E s B' c k Q) :
    Runs E (.seq (.mov x y) s) B c (2 + k) Q := by
  refine Runs.step (HExec.mov x y B c) ?_
  have := hρ.setv x (ρ y)
  rw [← hρ y] at this
  exact h _ this he

theorem R_umod {B : St w} {ρ : Fin NV → ℤ} {e0 : ℕ → BitVec w} {c k : ℕ} {s : HS}
    {Q : St w → ℕ → Prop} (hρ : Rv B ρ) (he : B.e = e0) (x y z : Fin NV)
    (hy0 : 0 ≤ ρ y) (hy : ρ y < 2 ^ (w - 1)) (hz0 : 0 ≤ ρ z) (hz : ρ z < 2 ^ (w - 1))
    (h : ∀ B', Rv B' (Function.update ρ x (ρ y % ρ z)) → B'.e = e0 → Runs E s B' c k Q) :
    Runs E (.seq (.umod x y z) s) B c (1 + k) Q := by
  refine Runs.step (HExec.umod x y z B c) ?_
  have := hρ.setv x (ρ y % ρ z)
  obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le hy0
  obtain ⟨b, hb⟩ := Int.eq_ofNat_of_zero_le hz0
  have e1 : iv w (ρ y % ρ z) = B.v y % B.v z := by
    rw [hρ y, hρ z, ha, hb, iv_umod (by rw [← ha]; exact hy) (by rw [← hb]; exact hz)]
    push_cast; rfl
  rw [e1] at this
  exact h _ this he

theorem R_udiv {B : St w} {ρ : Fin NV → ℤ} {e0 : ℕ → BitVec w} {c k : ℕ} {s : HS}
    {Q : St w → ℕ → Prop} (hρ : Rv B ρ) (he : B.e = e0) (x y z : Fin NV)
    (hy0 : 0 ≤ ρ y) (hy : ρ y < 2 ^ (w - 1)) (hz0 : 0 ≤ ρ z) (hz : ρ z < 2 ^ (w - 1))
    (h : ∀ B', Rv B' (Function.update ρ x (ρ y / ρ z)) → B'.e = e0 → Runs E s B' c k Q) :
    Runs E (.seq (.udiv x y z) s) B c (1 + k) Q := by
  refine Runs.step (HExec.udiv x y z B c) ?_
  have := hρ.setv x (ρ y / ρ z)
  obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le hy0
  obtain ⟨b, hb⟩ := Int.eq_ofNat_of_zero_le hz0
  have e1 : iv w (ρ y / ρ z) = B.v y / B.v z := by
    rw [hρ y, hρ z, ha, hb, iv_udiv (by rw [← ha]; exact hy) (by rw [← hb]; exact hz)]
    push_cast; rfl
  rw [e1] at this
  exact h _ this he

theorem R_eget {B : St w} {ρ : Fin NV → ℤ} {e0 : ℕ → BitVec w} {c k : ℕ} {s : HS}
    {Q : St w → ℕ → Prop} (hρ : Rv B ρ) (he : B.e = e0) (x p : Fin NV) (n : ℕ) (r : ℤ)
    (hp : ρ p = n) (hn : (n : ℤ) < 2 ^ (w - 1)) (hr : e0 n = iv w r)
    (h : ∀ B', Rv B' (Function.update ρ x r) → B'.e = e0 → Runs E s B' c k Q) :
    Runs E (.seq (.eget x p) s) B c (1 + k) Q := by
  have hv : B.v p = iv w (n : ℤ) := by rw [hρ p, hp]
  refine Runs.step (HExec.eget x p B c (nonneg_of_iv hv hn)) ?_
  rw [nat_of_iv hv hn, he, hr]
  exact h _ (hρ.setv x r) he

theorem R_orc {B : St w} {ρ : Fin NV → ℤ} {e0 : ℕ → BitVec w} {c k : ℕ} {s : HS}
    {Q : St w → ℕ → Prop} (hρ : Rv B ρ) (he : B.e = e0) (x y : Fin NV) (n : ℕ)
    (hy : ρ y = n) (hnN : n < E.N) (hN : (E.N : ℤ) < 2 ^ (w - 1))
    (h : ∀ B', Rv B' (Function.update ρ x (E.f n)) → B'.e = e0 → Runs E s B' c k Q) :
    Runs E (.seq (.orc x y) s) B c (1 + k) Q := by
  refine Runs.step (HExec.orc x y B c) ?_
  have := hρ.setv x (E.f n)
  rw [← oval_iv E hnN hN, ← hy, ← hρ y] at this
  exact h _ this he

theorem R_add' {B : St w} {ρ : Fin NV → ℤ} {e0 : ℕ → BitVec w} {c k : ℕ} {s : HS}
    {Q : St w → ℕ → Prop} (hρ : Rv B ρ) (he : B.e = e0) (x y z : Fin NV) (r : ℤ)
    (hr : ρ y + ρ z = r)
    (h : ∀ B', Rv B' (Function.update ρ x r) → B'.e = e0 → Runs E s B' c k Q) :
    Runs E (.seq (.add x y z) s) B c (1 + k) Q :=
  R_add hρ he x y z (by rw [hr]; exact h)

theorem R_sub' {B : St w} {ρ : Fin NV → ℤ} {e0 : ℕ → BitVec w} {c k : ℕ} {s : HS}
    {Q : St w → ℕ → Prop} (hρ : Rv B ρ) (he : B.e = e0) (x y z : Fin NV) (r : ℤ)
    (hr : ρ y - ρ z = r)
    (h : ∀ B', Rv B' (Function.update ρ x r) → B'.e = e0 → Runs E s B' c k Q) :
    Runs E (.seq (.sub x y z) s) B c (1 + k) Q :=
  R_sub hρ he x y z (by rw [hr]; exact h)

theorem R_mul' {B : St w} {ρ : Fin NV → ℤ} {e0 : ℕ → BitVec w} {c k : ℕ} {s : HS}
    {Q : St w → ℕ → Prop} (hρ : Rv B ρ) (he : B.e = e0) (x y z : Fin NV) (r : ℤ)
    (hr : ρ y * ρ z = r)
    (h : ∀ B', Rv B' (Function.update ρ x r) → B'.e = e0 → Runs E s B' c k Q) :
    Runs E (.seq (.mul x y z) s) B c (1 + k) Q :=
  R_mul hρ he x y z (by rw [hr]; exact h)

theorem R_mov' {B : St w} {ρ : Fin NV → ℤ} {e0 : ℕ → BitVec w} {c k : ℕ} {s : HS}
    {Q : St w → ℕ → Prop} (hρ : Rv B ρ) (he : B.e = e0) (x y : Fin NV) (r : ℤ)
    (hr : ρ y = r)
    (h : ∀ B', Rv B' (Function.update ρ x r) → B'.e = e0 → Runs E s B' c k Q) :
    Runs E (.seq (.mov x y) s) B c (2 + k) Q :=
  R_mov hρ he x y (by rw [hr]; exact h)

theorem toInt_rv {B : St w} {ρ : Fin NV → ℤ} (hw : 0 < w) (hρ : Rv B ρ) (x : Fin NV)
    (h1 : -(2 ^ (w - 1) : ℤ) ≤ ρ x) (h2 : ρ x < 2 ^ (w - 1)) : (B.v x).toInt = ρ x := by
  rw [hρ x]; exact toInt_ivS hw h1 h2

end

/-! ## One walk step -/

theorem cC7_le : cC 7 ≤ 12 := by decide

theorem walkBody_cost_aux (q : ℕ) (hq : q ≤ 12) :
    1 + (1 + (1 + (1 + (q + (1 + (1 + (1 + (1 + (1 + ((max 1 2 + 5) +
      (1 + (1 + (1 + 0))))))))))))) ≤ 40 := by
  have h2 : max 1 2 = 2 := rfl
  rw [h2]; omega

set_option maxHeartbeats 1000000 in
theorem walkBody_runs {w : ℕ} (hw : 0 < w) (E : Env) (N P t ell : ℕ) (H : ℕ → ℕ → ℕ × ℕ)
    (Bnd : ℕ) (hBnd : (Bnd : ℤ) < 2 ^ (w - 1)) (hPB : P * P + 16 ≤ Bnd)
    (hLB : 2 * (ell * t) + 16 ≤ Bnd) (hNP : N ≤ P) (hP : 0 < P) (hEN : E.N = N)
    (hf : ∀ x < N, E.f x < N) (hH : ∀ i j, i < ell → j < t → (H i j).1 < P ∧ (H i j).2 < P)
    (i a k x : ℕ) (hi : i < ell) (hak : a + k < t) (hx : x < P)
    (B : St w) (c : ℕ) (e0 : ℕ → BitVec w) (he : B.e = e0) (hHash : HashOK e0 t ell H)
    (ρ : Fin NV → ℤ) (hρ : Rv B ρ)
    (h2 : ρ 2 = N) (h3 : ρ 3 = P) (h6 : ρ 6 = t) (h11 : ρ 11 = i) (h17 : ρ 17 = k) (h20 : ρ 20 = 1)
    (h21 : ρ 21 = a) (h22 : ρ 22 = x) :
    Runs E walkBody B c 40 (fun B' c' => ∃ ρ', Rv B' ρ' ∧
      ρ' 22 = (hstep P (gExt N E.f) (H i (a + k)) x : ℕ) ∧
      (∀ z : Fin NV, (z.val < 22 ∨ 29 ≤ z.val) → ρ' z = ρ z) ∧ B'.e = e0 ∧ c' = c) := by
  have hPP : (P : ℤ) * P + 16 ≤ Bnd := by exact_mod_cast hPB
  have hLL : 2 * ((ell : ℤ) * t) + 16 ≤ Bnd := by exact_mod_cast hLB
  have hit : (i * t + (a + k) : ℤ) < ell * t := by
    have : (i : ℤ) + 1 ≤ ell := by exact_mod_cast hi
    have : (a + k : ℤ) < t := by exact_mod_cast hak
    nlinarith
  obtain ⟨hHa, hHb⟩ := hHash i (a + k) hi hak
  obtain ⟨hHa', hHb'⟩ := hH i (a + k) hi hak
  have hxP : (x : ℤ) < P := by exact_mod_cast hx
  have hNPz : (N : ℤ) ≤ P := by exact_mod_cast hNP
  have hP1 : (1 : ℤ) ≤ P := by exact_mod_cast hP
  have hA : ((H i (a + k)).1 : ℤ) < P := by exact_mod_cast hHa'
  have hB' : ((H i (a + k)).2 : ℤ) < P := by exact_mod_cast hHb'
  have hPle : (P : ℤ) + 16 ≤ Bnd := by nlinarith
  unfold walkBody
  simp only [seqs]
  refine Runs.mono (k := 1 + (1 + (1 + (1 + (cC 7 + (1 + (1 + (1 + (1 + (1 + ((max 1 2 + 5) +
      (1 + (1 + (1 + 0)))))))))))))) ?_ (walkBody_cost_aux _ cC7_le) (fun _ _ h => h)
  refine R_add hρ he 23 21 17 fun B1 hρ1 he1 => ?_
  refine R_mul hρ1 he1 24 11 6 fun B2 hρ2 he2 => ?_
  refine R_add hρ2 he2 24 24 23 fun B3 hρ3 he3 => ?_
  refine R_add hρ3 he3 24 24 24 fun B4 hρ4 he4 => ?_
  refine R_setc hρ4 he4 28 7 fun B5 hρ5 he5 => ?_
  refine R_add hρ5 he5 24 24 28 fun B6 hρ6 he6 => ?_
  refine R_eget hρ6 he6 25 24 (7 + 2 * (i * t + (a + k))) ((H i (a + k)).1)
    (by simp [Function.update_apply, h11, h6, h21, h17]; ring) (by push_cast; nlinarith)
    (by rw [hHa]) fun B7 hρ7 he7 => ?_
  refine R_add hρ7 he7 24 24 20 fun B8 hρ8 he8 => ?_
  refine R_eget hρ8 he8 26 24 (7 + 2 * (i * t + (a + k)) + 1) ((H i (a + k)).2)
    (by simp [Function.update_apply, h11, h6, h21, h17, h20]; ring) (by push_cast; nlinarith)
    (by rw [hHb]) fun B9 hρ9 he9 => ?_
  refine R_sub hρ9 he9 28 22 2 fun B10 hρ10 he10 => ?_
  set ρ10 := Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update (Function.update (Function.update (Function.update ρ 23
    (ρ 21 + ρ 17)) 24 _) 24 _) 24 _) 28 7) 24 _) 25 _) 24 _) 26 _) 28 _ with hρ10def
  have r22 : ρ10 22 = x := by simp [ρ10, Function.update_apply, h22]
  have r28 : ρ10 28 = (x : ℤ) - N := by simp [ρ10, Function.update_apply, h22, h2]
  have r25 : ρ10 25 = (H i (a + k)).1 := by simp [ρ10, Function.update_apply]
  have r26 : ρ10 26 = (H i (a + k)).2 := by simp [ρ10, Function.update_apply]
  have r3 : ρ10 3 = P := by simp [ρ10, Function.update_apply, h3]
  have rfr : ∀ z : Fin NV, (z.val < 22 ∨ 29 ≤ z.val) → ρ10 z = ρ z := by
    intro z hz
    have : z ≠ 23 ∧ z ≠ 24 ∧ z ≠ 25 ∧ z ≠ 26 ∧ z ≠ 28 := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (intro h; subst h; exact absurd hz (by decide))
    simp [ρ10, Function.update_apply, this]
  clear_value ρ10
  have hcmp : (B10.v 28).toInt = (x : ℤ) - N :=
    by rw [toInt_rv hw hρ10 28 (by rw [r28]; omega) (by rw [r28]; omega), r28]
  -- gx := g x
  refine Runs.seq (Runs.ite (ka := 1) (kb := 2) (P := fun B' c' => ∃ ρ', Rv B' ρ' ∧
      ρ' = Function.update ρ10 27 (gExt N E.f x) ∧ B'.e = e0 ∧ c' = c) ?_ ?_) ?_
  · intro hlt
    have hxN : x < N := by rw [hcmp] at hlt; omega
    refine (Runs.prim (HExec.orc 27 22 B10 c)).mono le_rfl ?_
    rintro _ _ ⟨rfl, rfl⟩
    refine ⟨_, ?_, rfl, he10, rfl⟩
    have := hρ10.setv 27 (E.f x)
    rw [hρ10 22, r22, oval_iv E (by rw [hEN]; exact hxN) (by rw [hEN]; omega),
      show gExt N E.f x = E.f x from if_pos hxN]
    exact this
  · intro hlt
    have hxN : ¬ x < N := by rw [hcmp] at hlt; omega
    refine (Runs.prim (HExec.mov 27 22 B10 c)).mono le_rfl ?_
    rintro _ _ ⟨rfl, rfl⟩
    refine ⟨_, ?_, rfl, he10, rfl⟩
    have := hρ10.setv 27 x
    rw [hρ10 22, r22, show gExt N E.f x = x from if_neg hxN]
    exact this
  · rintro B11 c11 ⟨ρ11, hρ11, rfl, he11, rfl⟩
    have hgx : gExt N E.f x < P := gExt_lt N P E.f hf hNP x hx
    have hgxz : (gExt N E.f x : ℤ) < P := by exact_mod_cast hgx
    refine R_mul' hρ11 he11 27 25 27 (((H i (a + k)).1 : ℤ) * gExt N E.f x)
      (by simp [Function.update_apply, r25]) fun B12 hρ12 he12 => ?_
    refine R_add' hρ12 he12 27 27 26 (((H i (a + k)).1 : ℤ) * gExt N E.f x + (H i (a + k)).2)
      (by simp [Function.update_apply, r26]) fun B13 hρ13 he13 => ?_
    have hAg : ((H i (a + k)).1 : ℤ) * gExt N E.f x + (H i (a + k)).2 < P * P := by
      have h1 : ((H i (a + k)).1 : ℤ) ≤ P - 1 := by omega
      have h2 : (gExt N E.f x : ℤ) ≤ P - 1 := by omega
      have h3 : (0 : ℤ) ≤ (H i (a + k)).1 := by positivity
      have h4 : (0 : ℤ) ≤ gExt N E.f x := by positivity
      nlinarith
    refine R_umod hρ13 he13 22 27 3 (by simp only [Function.update_self]; positivity)
      (by simp only [Function.update_self]; nlinarith)
      (by simp [r3]) (by simp [r3]; omega) fun B14 hρ14 he14 => ?_
    refine Runs.done ⟨_, hρ14, ?_, ?_, he14, rfl⟩
    · simp [Function.update_apply, r25, r26, r3, hstep]
    · intro z hz
      have : z ≠ 27 ∧ z ≠ 22 := by
        refine ⟨?_, ?_⟩ <;> (intro h; subst h; exact absurd hz (by decide))
      simp [Function.update_apply, this, rfr z hz]

end RS3_W4b

set_option autoImplicit false

namespace RS3_W4b
open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.FN RecoveryStorage3SUM.Rainbow
open RS3_RR

/-- Variables preserved by the walk loop. -/
def WF (z : Fin NV) : Prop := z.val < 17 ∨ z.val = 18 ∨ z.val = 21 ∨ 29 ≤ z.val

theorem Rv.setv' {w : ℕ} {B : St w} {ρ : Fin NV → ℤ} (h : Rv B ρ) (x : Fin NV) (u : BitVec w) :
    Rv (B.setv x u) (Function.update ρ x u.toInt) := by
  have := h.setv x u.toInt; rwa [iv_toInt] at this

theorem walk_runs {w : ℕ} (hw : 0 < w) (E : Env) (N P t ell : ℕ) (H : ℕ → ℕ → ℕ × ℕ)
    (Bnd : ℕ) (hBnd : (Bnd : ℤ) < 2 ^ (w - 1)) (hPB : P * P + 16 ≤ Bnd)
    (hLB : 2 * (ell * t) + 16 ≤ Bnd) (hNP : N ≤ P) (hP : 0 < P) (hEN : E.N = N)
    (hf : ∀ x < N, E.f x < N) (hH : ∀ i j, i < ell → j < t → (H i j).1 < P ∧ (H i j).2 < P)
    (i a cnt x : ℕ) (hi : i < ell) (hac : a + cnt ≤ t) (hx : x < P)
    (B : St w) (c : ℕ) (e0 : ℕ → BitVec w) (he : B.e = e0) (hHash : HashOK e0 t ell H)
    (ρ : Fin NV → ℤ) (hρ : Rv B ρ)
    (h2 : ρ 2 = N) (h3 : ρ 3 = P) (h6 : ρ 6 = t) (h11 : ρ 11 = i) (h18 : ρ 18 = cnt)
    (h21 : ρ 21 = a) (h22 : ρ 22 = x) :
    Runs E walkHS B c (cnt * 47 + 12) (fun B' c' => ∃ ρ', Rv B' ρ' ∧
      ρ' 22 = (walk P (gExt N E.f) (hsOf t H i) a cnt x : ℕ) ∧
      (∀ z : Fin NV, WF z → ρ' z = ρ z) ∧ B'.e = e0 ∧ c' = c) := by
  have hcnt : (cnt : ℤ) < 2 ^ (w - 1) := by
    have h1 : cnt ≤ ell * t := le_trans (by omega) (Nat.le_mul_of_pos_left t (by omega))
    have : (cnt : ℤ) ≤ ell * t := by exact_mod_cast h1
    have : 2 * ((ell : ℤ) * t) + 16 ≤ Bnd := by exact_mod_cast hLB
    omega
  have h18i : (B.v 18).toInt = cnt := by
    have : (0 : ℤ) ≤ 2 ^ (w - 1) := by positivity
    rw [toInt_rv hw hρ 18 (by rw [h18]; omega) (by rw [h18]; exact hcnt), h18]
  let Inv : ℕ → St w → ℕ → Prop := fun k A d => ∃ ρ', Rv A ρ' ∧
    ρ' 22 = (walk P (gExt N E.f) (hsOf t H i) a k x : ℕ) ∧
    (∀ z : Fin NV, WF z → ρ' z = ρ z) ∧ A.e = e0 ∧ d = c
  have hL := forLoop_runs (E := E) 17 18 19 20 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) walkBody cnt 40 hcnt Inv ?_ ?_ B c
    ⟨ρ, hρ, by simp [walk, h22], fun _ _ => rfl, he, rfl⟩
    h18i
  · refine hL.mono (by omega) ?_
    rintro A d ⟨hI, -⟩; exact hI
  · rintro k A d y u hy ⟨ρ', hρ', h22', hfr, he', hd⟩
    have hne22 : (22 : Fin NV) ≠ y := by rcases hy with rfl | rfl | rfl <;> decide
    refine ⟨Function.update ρ' y u.toInt, hρ'.setv' y u, ?_, ?_, by simp [he'], hd⟩
    · rw [Function.update_of_ne hne22]; exact h22'
    · intro z hz
      have hzy : z ≠ y := by
        rintro rfl
        rcases hy with rfl | rfl | rfl <;> exact absurd hz (by unfold WF; decide)
      rw [Function.update_of_ne hzy]; exact hfr z hz
  · intro k hk A d ⟨ρ', hρ', h22', hfr, he', hd⟩ hi17 hone hn
    have hR1 : Rv A (Function.update (Function.update ρ' 17 k) 20 1) := by
      intro z
      by_cases hz20 : z = 20
      · subst hz20; simp [hone, iv_one]
      · rw [Function.update_of_ne hz20]
        by_cases hz17 : z = 17
        · subst hz17; simp only [Function.update_self]; rw [← hi17, iv_toInt]
        · rw [Function.update_of_ne hz17]; exact hρ' z
    have hfr1 : ∀ z : Fin NV, WF z →
        Function.update (Function.update ρ' 17 k) 20 1 z = ρ z := by
      intro z hz
      have h1 : z ≠ 20 := by rintro rfl; exact absurd hz (by unfold WF; decide)
      have h2' : z ≠ 17 := by rintro rfl; exact absurd hz (by unfold WF; decide)
      rw [Function.update_of_ne h1, Function.update_of_ne h2']; exact hfr z hz
    have hwx := walk_lt P hP (gExt N E.f) (hsOf t H i) a k x hx
    refine (walkBody_runs hw E N P t ell H Bnd hBnd hPB hLB hNP hP hEN hf hH i a k _ hi
      (by omega) hwx A d e0 he' hHash _ hR1
      (by rw [hfr1 2 (by unfold WF; decide), h2]) (by rw [hfr1 3 (by unfold WF; decide), h3])
      (by rw [hfr1 6 (by unfold WF; decide), h6]) (by rw [hfr1 11 (by unfold WF; decide), h11])
      (by simp) (by simp) (by rw [hfr1 21 (by unfold WF; decide), h21])
      (by rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), h22'])).mono
      le_rfl ?_
    rintro B' d' ⟨ρ'', hρ'', h22'', hfr'', he'', hd''⟩
    refine ⟨⟨ρ'', hρ'', ?_, ?_, he'', hd''.trans hd⟩, ?_, ?_, ?_⟩
    · rw [h22'']; congr 1; simp only [walk]; rw [dif_pos (by omega)]; rfl
    · intro z hz
      rw [hfr'' z (by unfold WF at hz; omega), hfr1 z hz]
    · rw [hρ'' 17, hfr'' 17 (by decide), ← hR1 17]
    · rw [hρ'' 18, hfr'' 18 (by decide), ← hR1 18]
    · rw [hρ'' 20, hfr'' 20 (by decide), ← hR1 20]

end RS3_W4b

set_option autoImplicit false

namespace RS3_W4b
open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.FN RecoveryStorage3SUM.Rainbow
open RS3_RR

section
variable {w : ℕ} {E : Env}

theorem R_udiv' {B : St w} {ρ : Fin NV → ℤ} {e0 : ℕ → BitVec w} {c k : ℕ} {s : HS}
    {Q : St w → ℕ → Prop} (hρ : Rv B ρ) (he : B.e = e0) (x y z : Fin NV) (r : ℤ)
    (hy0 : 0 ≤ ρ y) (hy : ρ y < 2 ^ (w - 1)) (hz0 : 0 ≤ ρ z) (hz : ρ z < 2 ^ (w - 1))
    (hr : ρ y / ρ z = r)
    (h : ∀ B', Rv B' (Function.update ρ x r) → B'.e = e0 → Runs E s B' c k Q) :
    Runs E (.seq (.udiv x y z) s) B c (1 + k) Q :=
  R_udiv hρ he x y z hy0 hy hz0 hz (by rw [hr]; exact h)

theorem R_umod' {B : St w} {ρ : Fin NV → ℤ} {e0 : ℕ → BitVec w} {c k : ℕ} {s : HS}
    {Q : St w → ℕ → Prop} (hρ : Rv B ρ) (he : B.e = e0) (x y z : Fin NV) (r : ℤ)
    (hy0 : 0 ≤ ρ y) (hy : ρ y < 2 ^ (w - 1)) (hz0 : 0 ≤ ρ z) (hz : ρ z < 2 ^ (w - 1))
    (hr : ρ y % ρ z = r)
    (h : ∀ B', Rv B' (Function.update ρ x r) → B'.e = e0 → Runs E s B' c k Q) :
    Runs E (.seq (.umod x y z) s) B c (1 + k) Q :=
  R_umod hρ he x y z hy0 hy hz0 hz (by rw [hr]; exact h)

theorem R_setc' {B : St w} {ρ : Fin NV → ℤ} {e0 : ℕ → BitVec w} {c k k' : ℕ} {s : HS}
    {Q : St w → ℕ → Prop} (hρ : Rv B ρ) (he : B.e = e0) (x : Fin NV) (r : ℤ) (hk : cC r + k ≤ k')
    (h : ∀ B', Rv B' (Function.update ρ x r) → B'.e = e0 → Runs E s B' c k Q) :
    Runs E (.seq (.setc x r) s) B c k' Q :=
  (R_setc hρ he x r h).mono hk (fun _ _ h => h)

end

theorem size_half {d d' : ℕ} (hd : 1 ≤ d) (h : d' ≤ d / 2) : Nat.size d' < Nat.size d := by
  have hs : 0 < Nat.size d := Nat.size_pos.mpr hd
  have h1 := Nat.lt_size_self d
  have h2 : d' < 2 ^ (Nat.size d - 1) := by
    have : 2 ^ Nat.size d = 2 * 2 ^ (Nat.size d - 1) := by
      rw [← pow_succ']; congr 1; omega
    omega
  have := Nat.size_le.mpr h2
  omega

theorem cC2_le : cC 2 ≤ 12 := by decide

/-- One binary-search step: `mid = (lo + hi) / 2`, read the end of pair `mid` of table `i`
(variables: `29` lo, `30` hi, `31` mid, `32` `lo - hi`, `35` the end `e` sought, `10` the pair
base `PB`, `11` the table `i`, `5` `m`, `16` one). -/
def bsBody : HS := seqs [.add 31 29 30, .setc 33 2, .udiv 31 31 33, .mul 24 11 5, .add 24 24 31,
  .add 24 24 24, .add 24 24 10, .eget 34 24, .sub 28 34 35,
  .ite 28 (.add 29 31 16) (.mov 30 31), .sub 32 29 30]

/-- Lower-bound binary search for `e` among the ends of the pairs of table `i`. -/
def bsHS : HS := seqs [.setc 29 0, .mov 30 5, .sub 32 29 30, .loop 32 bsBody]

/-- Pairs of table `i` stored at `PB + 2 (i m + q)`. -/
def PairOK {w : ℕ} (e0 : ℕ → BitVec w) (PB m i : ℕ) (tp : List (ℤ × ℤ)) : Prop :=
  ∀ q (hq : q < tp.length), e0 (PB + 2 * (i * m + q)) = iv w (tp[q]).1 ∧
    e0 (PB + 2 * (i * m + q) + 1) = iv w (tp[q]).2

set_option maxHeartbeats 1000000 in
theorem bsBody_runs {w : ℕ} (hw : 0 < w) (E : Env) (P m ell PB Bnd : ℕ)
    (hBnd : (Bnd : ℤ) < 2 ^ (w - 1)) (hPB : P * P + 16 ≤ Bnd) (hPBm : PB + 2 * (ell * m) + 16 ≤ Bnd)
    (tp : List (ℤ × ℤ)) (htp : tp.length = m)
    (hrng : ∀ q (hq : q < tp.length), 0 ≤ (tp[q]).1 ∧ (tp[q]).1 < P)
    (i lo hi mid : ℕ) (e : ℤ) (he0 : 0 ≤ e) (heP : e < P) (hiell : i < ell) (hlh : lo < hi)
    (hhm : hi ≤ m) (hmid : mid = (lo + hi) / 2)
    (B : St w) (c : ℕ) (e0 : ℕ → BitVec w) (he : B.e = e0) (hPair : PairOK e0 PB m i tp)
    (ρ : Fin NV → ℤ) (hρ : Rv B ρ) (h5 : ρ 5 = m) (h10 : ρ 10 = PB) (h11 : ρ 11 = i)
    (h16 : ρ 16 = 1) (h29 : ρ 29 = lo) (h30 : ρ 30 = hi) (h35 : ρ 35 = e) :
    Runs E bsBody B c 30 (fun B' c' => ∃ ρ', Rv B' ρ' ∧
      (((tp[mid]'(by omega)).1 < e ∧ ρ' 29 = ((mid + 1 : ℕ) : ℤ) ∧ ρ' 30 = hi) ∨
        (e ≤ (tp[mid]'(by omega)).1 ∧ ρ' 29 = lo ∧ ρ' 30 = mid)) ∧ ρ' 32 = ρ' 29 - ρ' 30 ∧
      (∀ z : Fin NV, (z.val < 24 ∨ 35 ≤ z.val) → ρ' z = ρ z) ∧ B'.e = e0 ∧ c' = c) := by
  have hmh : mid < hi := by omega
  have hlm : lo ≤ mid := by omega
  have hmm : mid < tp.length := by omega
  have hBz : (PB : ℤ) + 2 * (ell * m) + 16 ≤ Bnd := by exact_mod_cast hPBm
  have him : ((i * m + mid : ℕ) : ℤ) < ell * m := by
    have : i * m + mid < ell * m := by
      have : i * m + m ≤ ell * m := by nlinarith
      omega
    exact_mod_cast this
  have hmz : (m : ℤ) ≤ ell * m := by
    have : m ≤ ell * m := Nat.le_mul_of_pos_left m (by omega)
    exact_mod_cast this
  have hhz : (hi : ℤ) ≤ m := by exact_mod_cast hhm
  have hlz : (lo : ℤ) < hi := by exact_mod_cast hlh
  obtain ⟨hp1, hp2⟩ := hrng mid hmm
  obtain ⟨hPa, -⟩ := hPair mid hmm
  have hP2 : (P : ℤ) * P + 16 ≤ Bnd := by exact_mod_cast hPB
  have hPle : (P : ℤ) + 16 ≤ Bnd := by
    have : (P : ℤ) ≤ P * P := by nlinarith
    omega
  unfold bsBody
  simp only [seqs]
  refine Runs.mono (k := 1 + (cC 2 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + ((max 1 2 + 5) +
      (1 + 0))))))))))) ?_ (by have := cC2_le; have h2 : max 1 2 = 2 := rfl; rw [h2]; omega)
      (fun _ _ h => h)
  refine R_add hρ he 31 29 30 fun B1 hρ1 he1 => ?_
  refine R_setc hρ1 he1 33 2 fun B2 hρ2 he2 => ?_
  refine R_udiv' hρ2 he2 31 31 33 (mid : ℤ) (by simp [Function.update_apply, h29, h30]; positivity)
    (by simp [Function.update_apply, h29, h30]; omega) (by simp only [Function.update_self]; omega)
    (by simp only [Function.update_self]; omega)
    (by simp [Function.update_apply, h29, h30, hmid]) fun B3 hρ3 he3 => ?_
  refine R_mul' hρ3 he3 24 11 5 ((i : ℤ) * m) (by simp [Function.update_apply, h11, h5])
    fun B4 hρ4 he4 => ?_
  refine R_add' hρ4 he4 24 24 31 ((i : ℤ) * m + mid) (by simp [Function.update_apply])
    fun B5 hρ5 he5 => ?_
  refine R_add' hρ5 he5 24 24 24 (2 * ((i : ℤ) * m + mid)) (by simp [Function.update_apply]; ring)
    fun B6 hρ6 he6 => ?_
  refine R_add' hρ6 he6 24 24 10 (((PB + 2 * (i * m + mid) : ℕ) : ℤ))
    (by simp [Function.update_apply, h10]; ring) fun B7 hρ7 he7 => ?_
  refine R_eget hρ7 he7 34 24 (PB + 2 * (i * m + mid)) (tp[mid]).1 (by simp)
    (by push_cast at him ⊢; omega) hPa fun B8 hρ8 he8 => ?_
  refine R_sub' hρ8 he8 28 34 35 ((tp[mid]).1 - e) (by simp [Function.update_apply, h35])
    fun B9 hρ9 he9 => ?_
  set ρ9 := Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update (Function.update (Function.update ρ 31 _) 33 _) 31 _) 24 _)
    24 _) 24 _) 24 _) 34 _) 28 _ with hρ9def
  have r28 : ρ9 28 = (tp[mid]).1 - e := by simp [ρ9]
  have r31 : ρ9 31 = mid := by simp [ρ9, Function.update_apply]
  have r29 : ρ9 29 = lo := by simp [ρ9, Function.update_apply, h29]
  have r30 : ρ9 30 = hi := by simp [ρ9, Function.update_apply, h30]
  have r16 : ρ9 16 = 1 := by simp [ρ9, Function.update_apply, h16]
  have rfr : ∀ z : Fin NV, (z.val < 24 ∨ 35 ≤ z.val) → ρ9 z = ρ z := by
    intro z hz
    have : z ≠ 31 ∧ z ≠ 33 ∧ z ≠ 24 ∧ z ≠ 34 ∧ z ≠ 28 := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (intro h; subst h; exact absurd hz (by decide))
    simp [ρ9, Function.update_apply, this]
  clear_value ρ9
  have hcmp : (B9.v 28).toInt = (tp[mid]).1 - e := by
    rw [toInt_rv hw hρ9 28 (by rw [r28]; omega) (by rw [r28]; omega), r28]
  refine Runs.seq (Runs.ite (ka := 1) (kb := 2) (P := fun B' c' => ∃ ρ', Rv B' ρ' ∧
      (((tp[mid]).1 < e ∧ ρ' = Function.update ρ9 29 ((mid + 1 : ℕ) : ℤ)) ∨
        (e ≤ (tp[mid]).1 ∧ ρ' = Function.update ρ9 30 mid)) ∧ B'.e = e0 ∧ c' = c) ?_ ?_) ?_
  · intro hlt
    rw [hcmp] at hlt
    refine (Runs.prim (HExec.add 29 31 16 B9 c)).mono le_rfl ?_
    rintro _ _ ⟨rfl, rfl⟩
    refine ⟨_, ?_, Or.inl ⟨by omega, rfl⟩, he9, rfl⟩
    have := hρ9.setv 29 (ρ9 31 + ρ9 16)
    rw [iv_add, ← hρ9 31, ← hρ9 16] at this
    rw [r31, r16] at this
    have e : ((mid + 1 : ℕ) : ℤ) = ↑mid + 1 := by push_cast; ring
    rw [e]; exact this
  · intro hlt
    rw [hcmp] at hlt
    refine (Runs.prim (HExec.mov 30 31 B9 c)).mono le_rfl ?_
    rintro _ _ ⟨rfl, rfl⟩
    refine ⟨_, ?_, Or.inr ⟨by omega, rfl⟩, he9, rfl⟩
    have := hρ9.setv 30 (ρ9 31)
    rw [← hρ9 31] at this
    rwa [r31] at this
  · rintro B10 c10 ⟨ρ10, hρ10, hcase, he10, rfl⟩
    refine R_sub hρ10 he10 32 29 30 fun B11 hρ11 he11 => ?_
    refine Runs.done ⟨_, hρ11, ?_, by simp [Function.update_apply], ?_, he11, rfl⟩
    · rcases hcase with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
      · left; refine ⟨h1, ?_, ?_⟩ <;> simp [Function.update_apply, r30]
      · right; refine ⟨h1, ?_, ?_⟩ <;> simp [Function.update_apply, r29]
    · intro z hz
      have h32 : z ≠ 32 := by intro h; subst h; exact absurd hz (by decide)
      have h29' : z ≠ 29 := by intro h; subst h; exact absurd hz (by decide)
      have h30' : z ≠ 30 := by intro h; subst h; exact absurd hz (by decide)
      rcases hcase with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;>
        simp [Function.update_apply, h32, h29', h30', rfr z hz]

theorem bs_runs {w : ℕ} (hw : 0 < w) (E : Env) (P m ell PB Bnd : ℕ)
    (hBnd : (Bnd : ℤ) < 2 ^ (w - 1)) (hPB : P * P + 16 ≤ Bnd) (hPBm : PB + 2 * (ell * m) + 16 ≤ Bnd)
    (tp : List (ℤ × ℤ)) (htp : tp.length = m) (hsort : tp.Pairwise (fun a b => pairLe a b = true))
    (hrng : ∀ q (hq : q < tp.length), 0 ≤ (tp[q]).1 ∧ (tp[q]).1 < P)
    (i : ℕ) (e : ℤ) (he0 : 0 ≤ e) (heP : e < P) (hiell : i < ell)
    (B : St w) (c : ℕ) (e0 : ℕ → BitVec w) (he : B.e = e0) (hPair : PairOK e0 PB m i tp)
    (ρ : Fin NV → ℤ) (hρ : Rv B ρ) (h5 : ρ 5 = m) (h10 : ρ 10 = PB) (h11 : ρ 11 = i)
    (h16 : ρ 16 = 1) (h35 : ρ 35 = e) :
    Runs E bsHS B c (Nat.size m * 35 + 10) (fun B' c' => ∃ (ρ' : Fin NV → ℤ) (lo : ℕ), Rv B' ρ' ∧ ρ' 29 = lo ∧
      lo ≤ tp.length ∧ (∀ q (hq : q < lo) (hq' : q < tp.length), (tp[q]).1 < e) ∧
      (∀ q (hq : q < tp.length), lo ≤ q → e ≤ (tp[q]).1) ∧
      (∀ z : Fin NV, (z.val < 24 ∨ 35 ≤ z.val) → ρ' z = ρ z) ∧ B'.e = e0 ∧ c' = c) := by
  have hBz : (PB : ℤ) + 2 * (ell * m) + 16 ≤ Bnd := by exact_mod_cast hPBm
  have hmz : (m : ℤ) ≤ ell * m := by
    have : m ≤ ell * m := Nat.le_mul_of_pos_left m (by omega)
    exact_mod_cast this
  have hpos : (0 : ℤ) ≤ 2 ^ (w - 1) := by positivity
  let μ : St w → ℕ := fun A => Nat.size ((A.v 30).toInt - (A.v 29).toInt).toNat
  have hμ : ∀ (A : St w) (ρ' : Fin NV → ℤ) (lo hi : ℕ), Rv A ρ' → ρ' 29 = lo → ρ' 30 = hi →
      hi ≤ m → lo ≤ hi → μ A = Nat.size (hi - lo) := by
    intro A ρ' lo hi hA h29 h30 hhm hlh
    have : (hi : ℤ) ≤ m := by exact_mod_cast hhm
    have : (lo : ℤ) ≤ hi := by exact_mod_cast hlh
    simp only [μ]
    rw [toInt_rv hw hA 30 (by rw [h30]; omega) (by rw [h30]; omega),
      toInt_rv hw hA 29 (by rw [h29]; omega) (by rw [h29]; omega), h29, h30]
    congr 1; omega
  let Inv : St w → ℕ → Prop := fun A d => ∃ (ρ' : Fin NV → ℤ) (lo hi : ℕ), Rv A ρ' ∧ ρ' 29 = lo ∧ ρ' 30 = hi ∧
    ρ' 32 = (lo : ℤ) - hi ∧ lo ≤ hi ∧ hi ≤ m ∧
    (∀ q (hq : q < lo) (hq' : q < tp.length), (tp[q]).1 < e) ∧
    (∀ q (hq : q < tp.length), hi ≤ q → e ≤ (tp[q]).1) ∧
    (∀ z : Fin NV, (z.val < 24 ∨ 35 ≤ z.val) → ρ' z = ρ z) ∧ A.e = e0 ∧ d = c
  have hstep : ∀ A d, Inv A d → (A.v 32).toInt < 0 →
      Runs E bsBody A d 30 (fun A' d' => Inv A' d' ∧ μ A' < μ A) := by
    rintro A d ⟨ρ', lo, hi, hρ', h29', h30', h32', hlh, hhm, hlt, hge, hfr, he', hd⟩ hneg
    have : (hi : ℤ) ≤ m := by exact_mod_cast hhm
    have : (lo : ℤ) ≤ hi := by exact_mod_cast hlh
    rw [toInt_rv hw hρ' 32 (by rw [h32']; omega) (by rw [h32']; omega), h32'] at hneg
    have hlh' : lo < hi := by omega
    refine (bsBody_runs hw E P m ell PB Bnd hBnd hPB hPBm tp htp hrng i lo hi ((lo + hi) / 2) e
      he0 heP hiell hlh' hhm rfl A d e0 he' hPair ρ' hρ' (by rw [hfr 5 (by decide), h5])
      (by rw [hfr 10 (by decide), h10]) (by rw [hfr 11 (by decide), h11])
      (by rw [hfr 16 (by decide), h16]) h29' h30' (by rw [hfr 35 (by decide), h35])).mono le_rfl ?_
    rintro B' d' ⟨ρ'', hρ'', hcase, h32'', hfr'', he'', hd''⟩
    have hμA := hμ A ρ' lo hi hρ' h29' h30' hhm hlh
    have hfr3 : ∀ z : Fin NV, (z.val < 24 ∨ 35 ≤ z.val) → ρ'' z = ρ z := fun z hz =>
      (hfr'' z hz).trans (hfr z hz)
    rcases hcase with ⟨hlt', h29'', h30''⟩ | ⟨hge', h29'', h30''⟩
    · refine ⟨⟨ρ'', (lo + hi) / 2 + 1, hi, hρ'', h29'', h30'', by rw [h32'', h29'', h30''],
        by omega, hhm, ?_, hge, hfr3, he'', hd''.trans hd⟩, ?_⟩
      · intro q hq hq'
        have := sorted_le hsort (show q ≤ (lo + hi) / 2 by omega) (by omega)
        rw [pairLe_iff] at this
        omega
      · rw [hμ B' ρ'' _ hi hρ'' h29'' h30'' hhm (by omega), hμA]
        exact size_half (by omega) (by omega)
    · refine ⟨⟨ρ'', lo, (lo + hi) / 2, hρ'', h29'', h30'', by rw [h32'', h29'', h30''],
        by omega, by omega, hlt, ?_, hfr3, he'', hd''.trans hd⟩, ?_⟩
      · intro q hq hq'
        have := sorted_le hsort hq' hq
        rw [pairLe_iff] at this
        omega
      · rw [hμ B' ρ'' lo _ hρ'' h29'' h30'' (by omega) (by omega), hμA]
        exact size_half (by omega) (by omega)
  unfold bsHS
  simp only [seqs]
  refine Runs.mono (k := cC 0 + (2 + (1 + ((Nat.size m * 35 + 5) + 0)))) ?_
    (by rw [cC_0]; omega) (fun _ _ h => h)
  refine R_setc hρ he 29 0 fun B1 hρ1 he1 => ?_
  refine R_mov' hρ1 he1 30 5 m (by simp [Function.update_apply, h5]) fun B2 hρ2 he2 => ?_
  refine R_sub' hρ2 he2 32 29 30 (0 - m) (by simp [Function.update_apply]) fun B3 hρ3 he3 => ?_
  have hI3 : Inv B3 c := ⟨_, 0, m, hρ3, by simp [Function.update_apply],
    by simp [Function.update_apply], by simp, by omega, le_rfl, fun q hq => absurd hq (by omega),
    fun q hq hq' => by omega, fun z hz => by
      have h1 : z ≠ 32 := by intro h; subst h; exact absurd hz (by decide)
      have h2 : z ≠ 30 := by intro h; subst h; exact absurd hz (by decide)
      have h3 : z ≠ 29 := by intro h; subst h; exact absurd hz (by decide)
      simp [Function.update_apply, h1, h2, h3], he3, rfl⟩
  have hμ3 : μ B3 = Nat.size m := by
    rw [hμ B3 _ 0 m hρ3 (by simp [Function.update_apply]) (by simp [Function.update_apply])
      le_rfl (by omega)]; simp
  refine Runs.seq ((hloop_while 32 bsBody Inv μ 30 hstep B3 c hI3).mono (by rw [hμ3])
    (fun _ _ h => h)) ?_
  rintro A d ⟨⟨ρ', lo, hi, hρ', h29', h30', h32', hlh, hhm, hlt, hge, hfr, he', hd⟩, hnn⟩
  have : (hi : ℤ) ≤ m := by exact_mod_cast hhm
  have : (lo : ℤ) ≤ hi := by exact_mod_cast hlh
  rw [toInt_rv hw hρ' 32 (by rw [h32']; omega) (by rw [h32']; omega), h32'] at hnn
  have hlo : lo = hi := by omega
  subst hlo
  exact Runs.done ⟨ρ', lo, hρ', h29', by omega, hlt, hge, hfr, he', hd⟩

end RS3_W4b

set_option autoImplicit false

namespace RS3_W4b
open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.FN RecoveryStorage3SUM.Rainbow
open RS3_RR

theorem encAns_range (N : ℕ) (acc : Option ℕ) (hacc : ∀ z, acc = some z → z < N) :
    -1 ≤ encAns acc ∧ encAns acc < N := by
  cases acc with
  | none => simp [encAns]; omega
  | some a => have := hacc a rfl; simp [encAns]; omega

/-- Final check: `x` (variable `22`) is a preimage of `y` (variable `8`); if so and no answer yet
(`ans = -1`, variable `9`), record it. -/
def chkF : HS := seqs [.orc 27 22, .sub 28 27 8, .sub 23 8 27,
  .ite 28 .skip (.ite 23 .skip (.ite 9 (.mov 9 22) .skip))]

theorem chkF_runs {w : ℕ} (hw : 0 < w) (E : Env) (N Bnd : ℕ) (hBnd : (Bnd : ℤ) < 2 ^ (w - 1))
    (hNB : N + 16 ≤ Bnd) (hEN : E.N = N) (hf : ∀ x < N, E.f x < N)
    (x y : ℕ) (hx : x < N) (hy : y < N) (acc : Option ℕ) (hacc : ∀ z, acc = some z → z < N)
    (B : St w) (c : ℕ) (e0 : ℕ → BitVec w) (he : B.e = e0) (ρ : Fin NV → ℤ) (hρ : Rv B ρ)
    (h8 : ρ 8 = y) (h9 : ρ 9 = encAns acc) (h22 : ρ 22 = x) :
    Runs E chkF B c 20 (fun B' c' => ∃ ρ', Rv B' ρ' ∧
      ρ' 9 = encAns (acc.or (if E.f x = y then some x else none)) ∧
      (∀ z : Fin NV, z.val < 17 → z ≠ 9 → ρ' z = ρ z) ∧ B'.e = e0 ∧ c' = c) := by
  have hNz : (N : ℤ) + 16 ≤ Bnd := by exact_mod_cast hNB
  have hfxz : (E.f x : ℤ) < N := by exact_mod_cast hf x hx
  have hyz : (y : ℤ) < N := by exact_mod_cast hy
  have hpos : (0 : ℤ) ≤ 2 ^ (w - 1) := by positivity
  obtain ⟨hE1, hE2⟩ := encAns_range N acc hacc
  unfold chkF; simp only [seqs]
  refine Runs.mono (k := 1 + (1 + (1 + ((max 0 (max 0 (max 2 0 + 5) + 5) + 5) + 0)))) ?_
    (by norm_num) (fun _ _ h => h)
  refine R_orc hρ he 27 22 x h22 (by rw [hEN]; exact hx) (by rw [hEN]; omega) fun B1 hρ1 he1 => ?_
  refine R_sub' hρ1 he1 28 27 8 ((E.f x : ℤ) - y) (by simp [Function.update_apply, h8])
    fun B2 hρ2 he2 => ?_
  refine R_sub' hρ2 he2 23 8 27 ((y : ℤ) - E.f x) (by simp [Function.update_apply, h8])
    fun B3 hρ3 he3 => ?_
  set ρ3 := Function.update (Function.update (Function.update ρ 27 _) 28 _) 23 _ with hρ3def
  have r28 : ρ3 28 = E.f x - y := by simp [ρ3, Function.update_apply]
  have r23 : ρ3 23 = y - E.f x := by simp [ρ3]
  have r9 : ρ3 9 = encAns acc := by simp [ρ3, Function.update_apply, h9]
  have r22 : ρ3 22 = x := by simp [ρ3, Function.update_apply, h22]
  have rfr : ∀ z : Fin NV, z.val < 17 → ρ3 z = ρ z := by
    intro z hz
    have : z ≠ 27 ∧ z ≠ 28 ∧ z ≠ 23 := by
      refine ⟨?_, ?_, ?_⟩ <;> (intro h; subst h; exact absurd hz (by decide))
    simp [ρ3, Function.update_apply, this]
  clear_value ρ3
  have hc28 : (B3.v 28).toInt = E.f x - y := by
    rw [toInt_rv hw hρ3 28 (by rw [r28]; omega) (by rw [r28]; omega), r28]
  have hc23 : (B3.v 23).toInt = y - E.f x := by
    rw [toInt_rv hw hρ3 23 (by rw [r23]; omega) (by rw [r23]; omega), r23]
  have hc9 : (B3.v 9).toInt = encAns acc := by
    rw [toInt_rv hw hρ3 9 (by rw [r9]; omega) (by rw [r9]; omega), r9]
  have hdone : E.f x ≠ y → Runs E .skip B3 c 0 (fun B' c' => ∃ ρ', Rv B' ρ' ∧
      ρ' 9 = encAns (acc.or (if E.f x = y then some x else none)) ∧
      (∀ z : Fin NV, z.val < 17 → z ≠ 9 → ρ' z = ρ z) ∧ B'.e = e0 ∧ c' = c) := fun hne =>
    Runs.done ⟨ρ3, hρ3, by rw [r9, if_neg hne, Option.or_none], fun z hz _ => rfr z hz, he3, rfl⟩
  refine Runs.seq ?_ (fun _ _ h => Runs.done h)
  refine Runs.ite (ka := 0) (kb := max 0 (max 2 0 + 5) + 5)
    (fun h => hdone (by rw [hc28] at h; omega)) (fun h28 => ?_)
  refine Runs.ite (ka := 0) (kb := max 2 0 + 5) (fun h => hdone (by rw [hc23] at h; omega))
    (fun h23 => ?_)
  have hfy : E.f x = y := by rw [hc28] at h28; rw [hc23] at h23; omega
  refine Runs.ite (ka := 2) (kb := 0) (fun h9n => ?_) (fun h9n => ?_)
  · have hacc0 : acc = none := by
      cases acc with
      | none => rfl
      | some a => rw [hc9] at h9n; simp [encAns] at h9n; omega
    refine (Runs.prim (HExec.mov 9 22 B3 c)).mono le_rfl ?_
    rintro _ _ ⟨rfl, rfl⟩
    refine ⟨Function.update ρ3 9 x, ?_, by simp [hacc0, hfy, encAns],
      fun z hz h9' => by rw [Function.update_of_ne h9', rfr z hz], he3, rfl⟩
    have := hρ3.setv 9 (ρ3 22); rw [← hρ3 22] at this; rwa [r22] at this
  · obtain ⟨a, rfl⟩ : ∃ a, acc = some a := by
      cases acc with
      | none => rw [hc9] at h9n; simp [encAns] at h9n
      | some a => exact ⟨a, rfl⟩
    exact Runs.done ⟨ρ3, hρ3, by rw [r9]; simp, fun z hz _ => rfr z hz, he3, rfl⟩

/-- The pair at `lo` matches: walk its start (cell `[24] + 1`) to column `j` and check it. -/
def chkEq : HS := seqs [.add 24 24 16, .eget 36 24, .mov 22 36, .setc 21 0, .mov 18 14, walkHS,
  .sub 28 22 2, .ite 28 chkF .skip]

theorem chkEq_runs {w : ℕ} (hw : 0 < w) (E : Env) (N P t ell : ℕ) (H : ℕ → ℕ → ℕ × ℕ)
    (Bnd : ℕ) (hBnd : (Bnd : ℤ) < 2 ^ (w - 1)) (hPB : P * P + 16 ≤ Bnd)
    (hLB : 2 * (ell * t) + 16 ≤ Bnd) (hNP : N ≤ P) (hP : 0 < P) (hEN : E.N = N)
    (hf : ∀ x < N, E.f x < N) (hH : ∀ i j, i < ell → j < t → (H i j).1 < P ∧ (H i j).2 < P)
    (i j s n24 y : ℕ) (hi : i < ell) (hj : j ≤ t) (hs : s < P) (hn24 : n24 + 1 + 16 ≤ Bnd)
    (hy : y < N) (acc : Option ℕ) (hacc : ∀ z, acc = some z → z < N)
    (B : St w) (c : ℕ) (e0 : ℕ → BitVec w) (he : B.e = e0) (hHash : HashOK e0 t ell H)
    (hes : e0 (n24 + 1) = iv w (s : ℤ))
    (ρ : Fin NV → ℤ) (hρ : Rv B ρ)
    (h2 : ρ 2 = N) (h3 : ρ 3 = P) (h6 : ρ 6 = t) (h8 : ρ 8 = y) (h9 : ρ 9 = encAns acc)
    (h11 : ρ 11 = i) (h14 : ρ 14 = j) (h16 : ρ 16 = 1) (h24 : ρ 24 = n24) :
    Runs E chkEq B c (j * 47 + 50) (fun B' c' => ∃ ρ', Rv B' ρ' ∧
      ρ' 9 = encAns (acc.or (if walk P (gExt N E.f) (hsOf t H i) 0 j s < N ∧
        E.f (walk P (gExt N E.f) (hsOf t H i) 0 j s) = y then
        some (walk P (gExt N E.f) (hsOf t H i) 0 j s) else none)) ∧
      (∀ z : Fin NV, z.val < 17 → z ≠ 9 → ρ' z = ρ z) ∧ B'.e = e0 ∧ c' = c) := by
  have hPP : (P : ℤ) * P + 16 ≤ Bnd := by exact_mod_cast hPB
  have hPle : (P : ℤ) + 16 ≤ Bnd := by
    have : (P : ℤ) ≤ P * P := by nlinarith
    omega
  have hNPz : (N : ℤ) ≤ P := by exact_mod_cast hNP
  have hNB : N + 16 ≤ Bnd := by omega
  have hnz : (n24 : ℤ) + 1 + 16 ≤ Bnd := by exact_mod_cast hn24
  have hpos : (0 : ℤ) ≤ 2 ^ (w - 1) := by positivity
  unfold chkEq; simp only [seqs]
  refine Runs.mono (k := 1 + (1 + (2 + (cC 0 + (2 + ((j * 47 + 12) + (1 + ((max 20 0 + 5) +
    0)))))))) ?_ (by rw [cC_0]; omega) (fun _ _ h => h)
  refine R_add' hρ he 24 24 16 ((n24 + 1 : ℕ) : ℤ) (by simp [h24, h16]) fun B1 hρ1 he1 => ?_
  refine R_eget hρ1 he1 36 24 (n24 + 1) s (by simp) (by push_cast; omega) hes fun B2 hρ2 he2 => ?_
  refine R_mov' hρ2 he2 22 36 s (by simp) fun B3 hρ3 he3 => ?_
  refine R_setc hρ3 he3 21 0 fun B4 hρ4 he4 => ?_
  refine R_mov' hρ4 he4 18 14 j (by simp [Function.update_apply, h14]) fun B5 hρ5 he5 => ?_
  set ρ5 := Function.update (Function.update (Function.update (Function.update
    (Function.update ρ 24 _) 36 _) 22 _) 21 _) 18 _ with hρ5def
  have rfr : ∀ z : Fin NV, z.val < 17 → ρ5 z = ρ z := by
    intro z hz
    have : z ≠ 24 ∧ z ≠ 36 ∧ z ≠ 22 ∧ z ≠ 21 ∧ z ≠ 18 := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (intro h; subst h; exact absurd hz (by decide))
    simp [ρ5, Function.update_apply, this]
  have r18 : ρ5 18 = j := by simp [ρ5]
  have r21 : ρ5 21 = 0 := by simp [ρ5, Function.update_apply]
  have r22 : ρ5 22 = s := by simp [ρ5, Function.update_apply]
  clear_value ρ5
  refine Runs.seq (walk_runs hw E N P t ell H Bnd hBnd hPB hLB hNP hP hEN hf hH i 0 j s hi
    (by omega) hs B5 c e0 he5 hHash ρ5 hρ5 (by rw [rfr 2 (by decide), h2])
    (by rw [rfr 3 (by decide), h3]) (by rw [rfr 6 (by decide), h6])
    (by rw [rfr 11 (by decide), h11]) r18 r21 r22) ?_
  rintro B6 c6 ⟨ρ6, hρ6, h22', hfr6, he6, hc6⟩
  have hxP := walk_lt P hP (gExt N E.f) (hsOf t H i) 0 j s hs
  set x := walk P (gExt N E.f) (hsOf t H i) 0 j s with hxdef
  have hxz : (x : ℤ) < P := by exact_mod_cast hxP
  have hfr6' : ∀ z : Fin NV, z.val < 17 → ρ6 z = ρ z := fun z hz =>
    (hfr6 z (Or.inl hz)).trans (rfr z hz)
  refine R_sub' hρ6 he6 28 22 2 ((x : ℤ) - N) (by rw [h22', hfr6' 2 (by decide), h2])
    fun B7 hρ7 he7 => ?_
  have hc : (B7.v 28).toInt = x - N := by
    rw [toInt_rv hw hρ7 28 (by simp; omega) (by simp; omega)]; simp
  have hfr7 : ∀ z : Fin NV, z.val < 17 → Function.update ρ6 28 ((x : ℤ) - N) z = ρ z := by
    intro z hz
    rw [Function.update_of_ne (by intro h; subst h; exact absurd hz (by decide)), hfr6' z hz]
  refine Runs.seq (Runs.ite (ka := 20) (kb := 0) (fun hlt => ?_) (fun hge => ?_))
    (fun _ _ h => Runs.done h)
  · have hxN : x < N := by rw [hc] at hlt; omega
    refine (chkF_runs hw E N Bnd hBnd hNB hEN hf x y hxN hy acc hacc B7 c6 e0 he7 _ hρ7
      (by rw [hfr7 8 (by decide), h8]) (by rw [hfr7 9 (by decide), h9])
      (by rw [Function.update_of_ne (by decide), h22'])).mono le_rfl ?_
    rintro B' c' ⟨ρ', hρ', h9', hfr', he', hc'⟩
    refine ⟨ρ', hρ', ?_, fun z hz hz9 => by rw [hfr' z hz hz9, hfr7 z hz], he', hc'.trans hc6⟩
    rw [h9']; by_cases hfy : E.f x = y <;> simp [hfy, hxN]
  · have hxN : ¬ x < N := by rw [hc] at hge; omega
    refine Runs.done ⟨_, hρ7, ?_, fun z hz _ => hfr7 z hz, he7, hc6⟩
    rw [hfr7 9 (by decide), h9]; simp [hxN]

/-- Pair `lo` exists: read its end (cell `PB + 2 (i m + lo)`) and compare with `e`. -/
def chkIn : HS := seqs [.mul 24 11 5, .add 24 24 29, .add 24 24 24, .add 24 24 10, .eget 34 24,
  .sub 28 35 34, .ite 28 .skip chkEq]

/-- The column answer computed from the lower-bound index `lo`. -/
def colRes (N P t : ℕ) (f : ℕ → ℕ) (hs : Fin t → ℕ × ℕ) (tp : List (ℤ × ℤ)) (lo j y : ℕ)
    (e : ℤ) : Option ℕ :=
  if h : lo < tp.length then
    if (tp[lo]).1 = e then
      (if walk P (gExt N f) hs 0 j (tp[lo]).2.toNat < N ∧
          f (walk P (gExt N f) hs 0 j (tp[lo]).2.toNat) = y then
        some (walk P (gExt N f) hs 0 j (tp[lo]).2.toNat) else none)
    else none
  else none

set_option maxHeartbeats 1000000 in
theorem chkIn_runs {w : ℕ} (hw : 0 < w) (E : Env) (N P t ell m PB : ℕ) (H : ℕ → ℕ → ℕ × ℕ)
    (Bnd : ℕ) (hBnd : (Bnd : ℤ) < 2 ^ (w - 1)) (hPB : P * P + 16 ≤ Bnd)
    (hLB : 2 * (ell * t) + 16 ≤ Bnd) (hPBm : PB + 2 * (ell * m) + 16 ≤ Bnd)
    (hNP : N ≤ P) (hP : 0 < P) (hEN : E.N = N)
    (hf : ∀ x < N, E.f x < N) (hH : ∀ i j, i < ell → j < t → (H i j).1 < P ∧ (H i j).2 < P)
    (tp : List (ℤ × ℤ)) (htp : tp.length = m)
    (hrng : ∀ q (hq : q < tp.length), (0 ≤ (tp[q]).1 ∧ (tp[q]).1 < P) ∧
      (0 ≤ (tp[q]).2 ∧ (tp[q]).2 < P))
    (i j lo y : ℕ) (e : ℤ) (hi : i < ell) (hj : j ≤ t) (hlo : lo < tp.length)
    (hle : e ≤ (tp[lo]).1) (he0 : 0 ≤ e) (heP : e < P)
    (hy : y < N) (acc : Option ℕ) (hacc : ∀ z, acc = some z → z < N)
    (B : St w) (c : ℕ) (e0 : ℕ → BitVec w) (he : B.e = e0) (hHash : HashOK e0 t ell H)
    (hPair : PairOK e0 PB m i tp)
    (ρ : Fin NV → ℤ) (hρ : Rv B ρ)
    (h2 : ρ 2 = N) (h3 : ρ 3 = P) (h5 : ρ 5 = m) (h6 : ρ 6 = t) (h8 : ρ 8 = y)
    (h9 : ρ 9 = encAns acc) (h10 : ρ 10 = PB)
    (h11 : ρ 11 = i) (h14 : ρ 14 = j) (h16 : ρ 16 = 1) (h29 : ρ 29 = lo) (h35 : ρ 35 = e) :
    Runs E chkIn B c (j * 47 + 61) (fun B' c' => ∃ ρ', Rv B' ρ' ∧
      ρ' 9 = encAns (acc.or (colRes N P t E.f (hsOf t H i) tp lo j y e)) ∧
      (∀ z : Fin NV, z.val < 17 → z ≠ 9 → ρ' z = ρ z) ∧ B'.e = e0 ∧ c' = c) := by
  have hBz : (PB : ℤ) + 2 * (ell * m) + 16 ≤ Bnd := by exact_mod_cast hPBm
  have him : ((i * m + lo : ℕ) : ℤ) < ell * m := by
    have : i * m + lo < ell * m := by
      have : i * m + m ≤ ell * m := by nlinarith
      omega
    exact_mod_cast this
  obtain ⟨⟨hp1, hp2⟩, ⟨hq1, hq2⟩⟩ := hrng lo hlo
  obtain ⟨hPa, hPb⟩ := hPair lo hlo
  have hPP : (P : ℤ) * P + 16 ≤ Bnd := by exact_mod_cast hPB
  have hPle : (P : ℤ) + 16 ≤ Bnd := by
    have : (P : ℤ) ≤ P * P := by nlinarith
    omega
  have hpos : (0 : ℤ) ≤ 2 ^ (w - 1) := by positivity
  unfold chkIn; simp only [seqs]
  refine Runs.mono (k := 1 + (1 + (1 + (1 + (1 + (1 + ((max 0 (j * 47 + 50) + 5) + 0)))))))
    ?_ (by simp; omega) (fun _ _ h => h)
  refine R_mul' hρ he 24 11 5 ((i : ℤ) * m) (by simp [Function.update_apply, h11, h5])
    fun B4 hρ4 he4 => ?_
  refine R_add' hρ4 he4 24 24 29 ((i : ℤ) * m + lo) (by simp [Function.update_apply, h29])
    fun B5 hρ5 he5 => ?_
  refine R_add' hρ5 he5 24 24 24 (2 * ((i : ℤ) * m + lo)) (by simp [Function.update_apply]; ring)
    fun B6 hρ6 he6 => ?_
  refine R_add' hρ6 he6 24 24 10 (((PB + 2 * (i * m + lo) : ℕ) : ℤ))
    (by simp [Function.update_apply, h10]; ring) fun B7 hρ7 he7 => ?_
  refine R_eget hρ7 he7 34 24 (PB + 2 * (i * m + lo)) (tp[lo]).1 (by simp)
    (by push_cast at him ⊢; omega) hPa fun B8 hρ8 he8 => ?_
  refine R_sub' hρ8 he8 28 35 34 (e - (tp[lo]).1) (by simp [Function.update_apply, h35])
    fun B9 hρ9 he9 => ?_
  set ρ9 := Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update ρ 24 _) 24 _) 24 _) 24 _) 34 _) 28 _ with hρ9def
  have r28 : ρ9 28 = e - (tp[lo]).1 := by simp [ρ9]
  have r24 : ρ9 24 = ((PB + 2 * (i * m + lo) : ℕ) : ℤ) := by simp [ρ9, Function.update_apply]
  have rfr : ∀ z : Fin NV, z.val < 17 → ρ9 z = ρ z := by
    intro z hz
    have : z ≠ 24 ∧ z ≠ 34 ∧ z ≠ 28 := by
      refine ⟨?_, ?_, ?_⟩ <;> (intro h; subst h; exact absurd hz (by decide))
    simp [ρ9, Function.update_apply, this]
  clear_value ρ9
  have hc : (B9.v 28).toInt = e - (tp[lo]).1 := by
    rw [toInt_rv hw hρ9 28 (by rw [r28]; omega) (by rw [r28]; omega), r28]
  refine Runs.seq (Runs.ite (ka := 0) (kb := j * 47 + 50) (fun hlt => ?_) (fun hge => ?_))
    (fun _ _ h => Runs.done h)
  · rw [hc] at hlt
    refine Runs.done ⟨ρ9, hρ9, ?_, fun z hz _ => rfr z hz, he9, rfl⟩
    rw [rfr 9 (by decide), h9, colRes, dif_pos hlo, if_neg (by omega), Option.or_none]
  · rw [hc] at hge
    have heq : (tp[lo]).1 = e := by omega
    obtain ⟨s, hs⟩ := Int.eq_ofNat_of_zero_le hq1
    have hsP : s < P := by omega
    refine (chkEq_runs hw E N P t ell H Bnd hBnd hPB hLB hNP hP hEN hf hH i j s
      (PB + 2 * (i * m + lo)) y hi hj hsP (by push_cast at him; omega) hy acc hacc B9 c e0 he9
      hHash (by rw [hPb, hs]) ρ9 hρ9 (by rw [rfr 2 (by decide), h2]) (by rw [rfr 3 (by decide), h3])
      (by rw [rfr 6 (by decide), h6]) (by rw [rfr 8 (by decide), h8]) (by rw [rfr 9 (by decide), h9])
      (by rw [rfr 11 (by decide), h11]) (by rw [rfr 14 (by decide), h14])
      (by rw [rfr 16 (by decide), h16]) r24).mono le_rfl ?_
    rintro B' c' ⟨ρ', hρ', h9', hfr', he', hc'⟩
    refine ⟨ρ', hρ', ?_, fun z hz hz9 => by rw [hfr' z hz hz9, rfr z hz], he', hc'⟩
    rw [h9', colRes, dif_pos hlo, if_pos heq, hs, Int.toNat_natCast]

/-- The check after the binary search: if `lo < m` look at pair `lo`. -/
def chkHS : HS := seqs [.sub 28 29 5, .ite 28 chkIn .skip]

theorem chk_runs {w : ℕ} (hw : 0 < w) (E : Env) (N P t ell m PB : ℕ) (H : ℕ → ℕ → ℕ × ℕ)
    (Bnd : ℕ) (hBnd : (Bnd : ℤ) < 2 ^ (w - 1)) (hPB : P * P + 16 ≤ Bnd)
    (hLB : 2 * (ell * t) + 16 ≤ Bnd) (hPBm : PB + 2 * (ell * m) + 16 ≤ Bnd)
    (hNP : N ≤ P) (hP : 0 < P) (hEN : E.N = N)
    (hf : ∀ x < N, E.f x < N) (hH : ∀ i j, i < ell → j < t → (H i j).1 < P ∧ (H i j).2 < P)
    (tp : List (ℤ × ℤ)) (htp : tp.length = m)
    (hrng : ∀ q (hq : q < tp.length), (0 ≤ (tp[q]).1 ∧ (tp[q]).1 < P) ∧
      (0 ≤ (tp[q]).2 ∧ (tp[q]).2 < P))
    (i j lo y : ℕ) (e : ℤ) (hi : i < ell) (hj : j ≤ t) (hlo : lo ≤ tp.length)
    (hge : ∀ q (hq : q < tp.length), lo ≤ q → e ≤ (tp[q]).1) (he0 : 0 ≤ e) (heP : e < P)
    (hy : y < N) (acc : Option ℕ) (hacc : ∀ z, acc = some z → z < N)
    (B : St w) (c : ℕ) (e0 : ℕ → BitVec w) (he : B.e = e0) (hHash : HashOK e0 t ell H)
    (hPair : PairOK e0 PB m i tp)
    (ρ : Fin NV → ℤ) (hρ : Rv B ρ)
    (h2 : ρ 2 = N) (h3 : ρ 3 = P) (h5 : ρ 5 = m) (h6 : ρ 6 = t) (h8 : ρ 8 = y)
    (h9 : ρ 9 = encAns acc) (h10 : ρ 10 = PB)
    (h11 : ρ 11 = i) (h14 : ρ 14 = j) (h16 : ρ 16 = 1) (h29 : ρ 29 = lo) (h35 : ρ 35 = e) :
    Runs E chkHS B c (j * 47 + 67) (fun B' c' => ∃ ρ', Rv B' ρ' ∧
      ρ' 9 = encAns (acc.or (colRes N P t E.f (hsOf t H i) tp lo j y e)) ∧
      (∀ z : Fin NV, z.val < 17 → z ≠ 9 → ρ' z = ρ z) ∧ B'.e = e0 ∧ c' = c) := by
  have hBz : (PB : ℤ) + 2 * (ell * m) + 16 ≤ Bnd := by exact_mod_cast hPBm
  have hmz : (m : ℤ) ≤ ell * m := by
    have : m ≤ ell * m := Nat.le_mul_of_pos_left m (by omega)
    exact_mod_cast this
  have hpos : (0 : ℤ) ≤ 2 ^ (w - 1) := by positivity
  have hlz : (lo : ℤ) ≤ m := by rw [← htp]; exact_mod_cast hlo
  unfold chkHS; simp only [seqs]
  refine Runs.mono (k := 1 + ((max (j * 47 + 61) 0 + 5) + 0)) ?_ (by simp; omega)
    (fun _ _ h => h)
  refine R_sub' hρ he 28 29 5 ((lo : ℤ) - m) (by simp [h29, h5]) fun B1 hρ1 he1 => ?_
  have rfr : ∀ z : Fin NV, z.val < 17 → Function.update ρ 28 ((lo : ℤ) - m) z = ρ z := by
    intro z hz
    rw [Function.update_of_ne (by intro h; subst h; exact absurd hz (by decide))]
  have hc : (B1.v 28).toInt = lo - m := by
    rw [toInt_rv hw hρ1 28 (by simp; omega) (by simp; omega)]; simp
  refine Runs.seq (Runs.ite (ka := j * 47 + 61) (kb := 0) (fun hlt => ?_) (fun hge' => ?_))
    (fun _ _ h => Runs.done h)
  · rw [hc] at hlt
    have hlo' : lo < tp.length := by omega
    refine (chkIn_runs hw E N P t ell m PB H Bnd hBnd hPB hLB hPBm hNP hP hEN hf hH tp htp hrng
      i j lo y e hi hj hlo' (hge lo hlo' le_rfl) he0 heP hy acc hacc B1 c e0 he1 hHash hPair _ hρ1
      (by rw [rfr 2 (by decide), h2]) (by rw [rfr 3 (by decide), h3]) (by rw [rfr 5 (by decide), h5])
      (by rw [rfr 6 (by decide), h6]) (by rw [rfr 8 (by decide), h8]) (by rw [rfr 9 (by decide), h9])
      (by rw [rfr 10 (by decide), h10]) (by rw [rfr 11 (by decide), h11])
      (by rw [rfr 14 (by decide), h14]) (by rw [rfr 16 (by decide), h16])
      (by rw [Function.update_of_ne (by decide), h29])
      (by rw [Function.update_of_ne (by decide), h35])).mono le_rfl ?_
    rintro B' c' ⟨ρ', hρ', h9', hfr', he', hc'⟩
    exact ⟨ρ', hρ', h9', fun z hz hz9 => by rw [hfr' z hz hz9, rfr z hz], he', hc'⟩
  · rw [hc] at hge'
    have hlo' : ¬ lo < tp.length := by omega
    refine Runs.done ⟨_, hρ1, ?_, fun z hz _ => rfr z hz, he1, rfl⟩
    rw [rfr 9 (by decide), h9, colRes, dif_neg hlo', Option.or_none]

end RS3_W4b

set_option autoImplicit false

namespace RS3_W4b
open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.FN RecoveryStorage3SUM.Rainbow
open RS3_RR

/-- The candidate starts of `colQuery` for the end `e`. -/
def candsOf (N : ℕ) (f : ℕ → ℕ) (P : ℕ) {m t : ℕ} (s : Fin m → ℕ) (hs : Fin t → ℕ × ℕ) (e : ℕ) :
    Finset ℕ :=
  (Finset.univ.filter fun i : Fin m => chainEnd P (gExt N f) hs (s i) = e).image s

theorem colRes_eq (N P : ℕ) {m t : ℕ} (f : ℕ → ℕ) (s : Fin m → ℕ) (hs : Fin t → ℕ × ℕ)
    (tp : List (ℤ × ℤ)) (hsort : tp.Pairwise (fun a b => pairLe a b = true))
    (hA : ∀ e : ℕ, ∀ z ∈ candsOf N f P s hs e, ((e : ℤ), (z : ℤ)) ∈ tp)
    (hB : ∀ e : ℕ, ∀ q ∈ tp, q.1 = e → ∃ z ∈ candsOf N f P s hs e, q.2 = z)
    (y : ℕ) (j : Fin t) (lo : ℕ) (hlo : lo ≤ tp.length)
    (hlt : ∀ q (hq : q < lo) (hq' : q < tp.length), (tp[q]).1 <
      (walk P (gExt N f) hs (j + 1) (t - (j + 1)) (((hs j).1 * y + (hs j).2) % P) : ℕ))
    (hge : ∀ q (hq : q < tp.length), lo ≤ q →
      ((walk P (gExt N f) hs (j + 1) (t - (j + 1)) (((hs j).1 * y + (hs j).2) % P) : ℕ) : ℤ) ≤
        (tp[q]).1) :
    colRes N P t f hs tp lo j y
      (walk P (gExt N f) hs (j + 1) (t - (j + 1)) (((hs j).1 * y + (hs j).2) % P) : ℕ) =
      colQuery N f P s hs y j := by
  set e := walk P (gExt N f) hs (j + 1) (t - (j + 1)) (((hs j).1 * y + (hs j).2) % P) with hedef
  have L := lb_abstract tp hsort (e : ℤ) (candsOf N f P s hs e) (hA e) (hB e) lo hlo
    (fun k hk => hlt k hk _) hge
  dsimp only [colQuery]
  rw [← hedef]
  change _ = if h : (candsOf N f P s hs e).Nonempty then _ else none
  by_cases hne : (candsOf N f P s hs e).Nonempty
  · obtain ⟨hl, h1, h2⟩ := L.1 hne
    rw [colRes, dif_pos hl, if_pos h1, dif_pos hne, h2, Int.toNat_natCast]
    rfl
  · rw [dif_neg hne, colRes]
    by_cases hl : lo < tp.length
    · rw [dif_pos hl, if_neg (L.2 hne hl)]
    · rw [dif_neg hl]

theorem Runs.seqSkip {w : ℕ} {E : Env} {s : HS} {A : St w} {c k : ℕ} {P : St w → ℕ → Prop}
    (h : Runs E s A c k P) : Runs E (.seq s .skip) A c (k + 0) P :=
  Runs.seq h (fun _ _ h => Runs.done h)

/-- One column `j` (variable `14`) of table `i` (variable `11`). -/
def colBody : HS := seqs [.mul 24 11 6, .add 24 24 14, .add 24 24 24, .setc 28 7, .add 24 24 28,
  .eget 25 24, .add 24 24 16, .eget 26 24,
  .mul 27 25 8, .add 27 27 26, .umod 22 27 3,
  .add 21 14 16, .sub 18 6 21, walkHS, .mov 35 22, bsHS, chkHS]

theorem colBody_cost (q t j sm : ℕ) (hq : q ≤ 12) (hj : j < t) :
    1 + (1 + (1 + (q + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (((t - (j + 1)) * 47 + 12) +
      (2 + ((sm * 35 + 10) + ((j * 47 + 67) + 0)))))))))))))))) ≤ t * 47 + sm * 35 + 120 := by
  have h1 : (t - (j + 1)) * 47 + j * 47 ≤ t * 47 := by
    rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
  linarith

set_option maxHeartbeats 1000000 in
theorem colBody_runs {w : ℕ} (hw : 0 < w) (E : Env) (N P t ell m PB : ℕ) (H : ℕ → ℕ → ℕ × ℕ)
    (Bnd : ℕ) (hBnd : (Bnd : ℤ) < 2 ^ (w - 1)) (hPB : P * P + 16 ≤ Bnd)
    (hLB : 2 * (ell * t) + 16 ≤ Bnd) (hPBm : PB + 2 * (ell * m) + 16 ≤ Bnd)
    (hNP : N ≤ P) (hP : 0 < P) (hEN : E.N = N)
    (hf : ∀ x < N, E.f x < N) (hH : ∀ i j, i < ell → j < t → (H i j).1 < P ∧ (H i j).2 < P)
    (i : ℕ) (S : Fin m → ℕ) (tp : List (ℤ × ℤ)) (htp : tp.length = m)
    (hsort : tp.Pairwise (fun a b => pairLe a b = true))
    (hrng : ∀ q (hq : q < tp.length), (0 ≤ (tp[q]).1 ∧ (tp[q]).1 < P) ∧
      (0 ≤ (tp[q]).2 ∧ (tp[q]).2 < P))
    (hA : ∀ e : ℕ, ∀ z ∈ candsOf N E.f P S (hsOf t H i) e, ((e : ℤ), (z : ℤ)) ∈ tp)
    (hB : ∀ e : ℕ, ∀ q ∈ tp, q.1 = e → ∃ z ∈ candsOf N E.f P S (hsOf t H i) e, q.2 = z)
    (j y : ℕ) (hi : i < ell) (hj : j < t)
    (hy : y < N) (acc : Option ℕ) (hacc : ∀ z, acc = some z → z < N)
    (B : St w) (c : ℕ) (e0 : ℕ → BitVec w) (he : B.e = e0) (hHash : HashOK e0 t ell H)
    (hPair : PairOK e0 PB m i tp)
    (ρ : Fin NV → ℤ) (hρ : Rv B ρ)
    (h2 : ρ 2 = N) (h3 : ρ 3 = P) (h5 : ρ 5 = m) (h6 : ρ 6 = t) (h8 : ρ 8 = y)
    (h9 : ρ 9 = encAns acc) (h10 : ρ 10 = PB)
    (h11 : ρ 11 = i) (h14 : ρ 14 = j) (h16 : ρ 16 = 1) :
    Runs E colBody B c (t * 47 + Nat.size m * 35 + 120) (fun B' c' => ∃ ρ', Rv B' ρ' ∧
      ρ' 9 = encAns (acc.or (colQuery N E.f P S (hsOf t H i) y ⟨j, hj⟩)) ∧
      (∀ z : Fin NV, z.val < 17 → z ≠ 9 → ρ' z = ρ z) ∧ B'.e = e0 ∧ c' = c) := by
  have hPP : (P : ℤ) * P + 16 ≤ Bnd := by exact_mod_cast hPB
  have hLL : 2 * ((ell : ℤ) * t) + 16 ≤ Bnd := by exact_mod_cast hLB
  have hit : (i * t + j : ℤ) < ell * t := by
    have : (i : ℤ) + 1 ≤ ell := by exact_mod_cast hi
    have : (j : ℤ) < t := by exact_mod_cast hj
    nlinarith
  have htz : (t : ℤ) ≤ ell * t := by
    have : t ≤ ell * t := Nat.le_mul_of_pos_left t (by omega)
    exact_mod_cast this
  obtain ⟨hHa, hHb⟩ := hHash i j hi hj
  obtain ⟨hHa', hHb'⟩ := hH i j hi hj
  have hNPz : (N : ℤ) ≤ P := by exact_mod_cast hNP
  have hP1 : (1 : ℤ) ≤ P := by exact_mod_cast hP
  have hA' : ((H i j).1 : ℤ) < P := by exact_mod_cast hHa'
  have hB' : ((H i j).2 : ℤ) < P := by exact_mod_cast hHb'
  have hyz : (y : ℤ) < N := by exact_mod_cast hy
  have hPle : (P : ℤ) + 16 ≤ Bnd := by nlinarith
  have hpos : (0 : ℤ) ≤ 2 ^ (w - 1) := by positivity
  have hAy : ((H i j).1 : ℤ) * y + (H i j).2 < P * P := by
    have h1 : ((H i j).1 : ℤ) ≤ P - 1 := by omega
    have h2 : (y : ℤ) ≤ P - 1 := by omega
    have h3 : (0 : ℤ) ≤ (H i j).1 := by positivity
    have h4 : (0 : ℤ) ≤ y := by positivity
    nlinarith
  unfold colBody
  simp only [seqs]
  refine Runs.mono ?_ (colBody_cost _ t j (Nat.size m) cC7_le hj) (fun _ _ h => h)
  refine R_mul hρ he 24 11 6 fun B1 hρ1 he1 => ?_
  refine R_add hρ1 he1 24 24 14 fun B2 hρ2 he2 => ?_
  refine R_add hρ2 he2 24 24 24 fun B3 hρ3 he3 => ?_
  refine R_setc hρ3 he3 28 7 fun B4 hρ4 he4 => ?_
  refine R_add hρ4 he4 24 24 28 fun B5 hρ5 he5 => ?_
  refine R_eget hρ5 he5 25 24 (7 + 2 * (i * t + j)) ((H i j).1)
    (by simp [Function.update_apply, h11, h6, h14]; ring) (by push_cast; nlinarith)
    (by rw [hHa]) fun B6 hρ6 he6 => ?_
  refine R_add hρ6 he6 24 24 16 fun B7 hρ7 he7 => ?_
  refine R_eget hρ7 he7 26 24 (7 + 2 * (i * t + j) + 1) ((H i j).2)
    (by simp [Function.update_apply, h11, h6, h14, h16]; ring) (by push_cast; nlinarith)
    (by rw [hHb]) fun B8 hρ8 he8 => ?_
  refine R_mul' hρ8 he8 27 25 8 (((H i j).1 : ℤ) * y) (by simp [Function.update_apply, h8])
    fun B9 hρ9 he9 => ?_
  refine R_add' hρ9 he9 27 27 26 (((H i j).1 : ℤ) * y + (H i j).2) (by simp [Function.update_apply])
    fun B10 hρ10 he10 => ?_
  refine R_umod' hρ10 he10 22 27 3 ((((H i j).1 * y + (H i j).2) % P : ℕ) : ℤ)
    (by simp only [Function.update_self]; positivity) (by simp only [Function.update_self]; omega)
    (by simp [Function.update_apply, h3]) (by simp [Function.update_apply, h3]; omega)
    (by simp [Function.update_apply, h3]) fun B11 hρ11 he11 => ?_
  refine R_add' hρ11 he11 21 14 16 (((j + 1 : ℕ) : ℤ)) (by simp [Function.update_apply, h14, h16])
    fun B12 hρ12 he12 => ?_
  refine R_sub' hρ12 he12 18 6 21 (((t - (j + 1) : ℕ) : ℤ))
    (by simp [Function.update_apply, h6]; omega) fun B13 hρ13 he13 => ?_
  set ρ13 := Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update (Function.update ρ 24 _) 24 _) 24 _) 28 _) 24 _) 25 _)
    24 _) 26 _) 27 _) 27 _) 22 _) 21 _) 18 _ with hρ13def
  have rfr : ∀ z : Fin NV, z.val < 17 → ρ13 z = ρ z := by
    intro z hz
    have : z ≠ 24 ∧ z ≠ 28 ∧ z ≠ 25 ∧ z ≠ 26 ∧ z ≠ 27 ∧ z ≠ 22 ∧ z ≠ 21 ∧ z ≠ 18 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro h; subst h; exact absurd hz (by decide))
    simp [ρ13, Function.update_apply, this]
  have r18 : ρ13 18 = (t - (j + 1) : ℕ) := by simp [ρ13]
  have r21 : ρ13 21 = (j + 1 : ℕ) := by simp [ρ13, Function.update_apply]
  have r22 : ρ13 22 = (((H i j).1 * y + (H i j).2) % P : ℕ) := by
    simp [ρ13, Function.update_apply]
  clear_value ρ13
  have huP : ((H i j).1 * y + (H i j).2) % P < P := Nat.mod_lt _ hP
  refine Runs.seq (walk_runs hw E N P t ell H Bnd hBnd hPB hLB hNP hP hEN hf hH i (j + 1)
    (t - (j + 1)) _ hi (by omega) huP B13 c e0 he13 hHash ρ13 hρ13 (by rw [rfr 2 (by decide), h2])
    (by rw [rfr 3 (by decide), h3]) (by rw [rfr 6 (by decide), h6])
    (by rw [rfr 11 (by decide), h11]) r18 r21 r22) ?_
  rintro B14 c14 ⟨ρ14, hρ14, h22', hfr14, he14, hc14⟩
  have hfr14' : ∀ z : Fin NV, z.val < 17 → ρ14 z = ρ z := fun z hz =>
    (hfr14 z (Or.inl hz)).trans (rfr z hz)
  have heP := walk_lt P hP (gExt N E.f) (hsOf t H i) (j + 1) (t - (j + 1)) _ huP
  set e := walk P (gExt N E.f) (hsOf t H i) (j + 1) (t - (j + 1))
    (((H i j).1 * y + (H i j).2) % P) with hedef
  refine R_mov' hρ14 he14 35 22 (e : ℤ) h22' fun B15 hρ15 he15 => ?_
  have hfr15 : ∀ z : Fin NV, z.val < 17 → Function.update ρ14 35 (e : ℤ) z = ρ z := by
    intro z hz
    rw [Function.update_of_ne (by intro h; subst h; exact absurd hz (by decide)), hfr14' z hz]
  have hePz : (e : ℤ) < P := by exact_mod_cast heP
  refine Runs.seq (bs_runs hw E P m ell PB Bnd hBnd hPB hPBm tp htp hsort (fun q hq => (hrng q hq).1)
    i e (by positivity) hePz hi B15 c14 e0 he15 hPair _ hρ15 (by rw [hfr15 5 (by decide), h5])
    (by rw [hfr15 10 (by decide), h10]) (by rw [hfr15 11 (by decide), h11])
    (by rw [hfr15 16 (by decide), h16]) (by simp)) ?_
  rintro B16 c16 ⟨ρ16, lo, hρ16, h29, hlo, hlt, hge, hfr16, he16, hc16⟩
  have hfr16' : ∀ z : Fin NV, z.val < 17 → ρ16 z = ρ z := fun z hz =>
    (hfr16 z (Or.inl (by omega))).trans (hfr15 z hz)
  refine Runs.seqSkip <| (chk_runs hw E N P t ell m PB H Bnd hBnd hPB hLB hPBm hNP hP hEN hf hH tp htp hrng i j lo
    y e hi hj.le hlo hge (by positivity) hePz hy acc hacc B16 c16 e0 he16 hHash hPair ρ16 hρ16
    (by rw [hfr16' 2 (by decide), h2]) (by rw [hfr16' 3 (by decide), h3])
    (by rw [hfr16' 5 (by decide), h5]) (by rw [hfr16' 6 (by decide), h6])
    (by rw [hfr16' 8 (by decide), h8]) (by rw [hfr16' 9 (by decide), h9])
    (by rw [hfr16' 10 (by decide), h10]) (by rw [hfr16' 11 (by decide), h11])
    (by rw [hfr16' 14 (by decide), h14]) (by rw [hfr16' 16 (by decide), h16]) h29
    (by rw [hfr16 35 (Or.inr (by decide))]; simp)).mono le_rfl ?_
  rintro B' c' ⟨ρ', hρ', h9', hfr', he', hc'⟩
  refine ⟨ρ', hρ', ?_, fun z hz hz9 => by rw [hfr' z hz hz9, hfr16' z hz], he',
    hc'.trans (hc16.trans hc14)⟩
  rw [h9']
  exact congrArg (fun o => encAns (acc.or o))
    (colRes_eq N P E.f S (hsOf t H i) tp hsort hA hB y ⟨j, hj⟩ lo hlo hlt hge)

end RS3_W4b

set_option autoImplicit false

namespace RS3_W4b
open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.FN RecoveryStorage3SUM.Rainbow
open RS3_RR

/-! ## Pure accumulator facts -/

theorem fold_or {α β : Type} (F : α → Option β) :
    ∀ (l : List α) (a : Option β), l.foldl (fun a x => a.or (F x)) a = a.or (l.filterMap F).head? := by
  intro l
  induction l with
  | nil => intro a; simp
  | cons x l ih =>
    intro a
    rw [List.foldl_cons, ih]
    cases h : F x with
    | none => simp [List.filterMap_cons, h]
    | some b => cases a <;> simp [List.filterMap_cons, h]

theorem head_filterMap_head {α β : Type} (L : α → List β) :
    ∀ l : List α, (l.filterMap fun i => (L i).head?).head? = (l.flatMap L).head? := by
  intro l
  induction l with
  | nil => simp
  | cons x l ih =>
    cases h : L x with
    | nil => simp [List.filterMap_cons, h, ih]
    | cons b r => simp [List.filterMap_cons, h]

theorem map_val_finRange (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem <;> simp

theorem filterMap_finRange {β : Type} (n : ℕ) (F : Fin n → Option β) :
    (List.finRange n).filterMap F =
      (List.range n).filterMap (fun j => if h : j < n then F ⟨j, h⟩ else none) := by
  rw [← map_val_finRange, List.filterMap_map]
  congr 1; funext j; simp [j.isLt]

theorem colQuery_lt (N P : ℕ) (f : ℕ → ℕ) {m t : ℕ} (s : Fin m → ℕ) (hs : Fin t → ℕ × ℕ)
    (y : ℕ) (j : Fin t) (x : ℕ) (h : colQuery N f P s hs y j = some x) : x < N := by
  unfold colQuery at h
  simp only at h
  split_ifs at h with h1 h2
  · simp at h; rw [← h]; exact h2.1

theorem or_lt (N : ℕ) (a b : Option ℕ) (ha : ∀ z, a = some z → z < N)
    (hb : ∀ z, b = some z → z < N) : ∀ z, a.or b = some z → z < N := by
  intro z h
  cases a with
  | none => exact hb z (by simpa using h)
  | some a' => exact ha z (by simpa using h)

/-! ## The row loop (columns of one table) -/

def rowHS : HS := forLoop 14 6 15 16 colBody

/-- The answer of column `j` of a table (`⊥` past the last column). -/
def colAns (N P t m : ℕ) (f : ℕ → ℕ) (S : Fin m → ℕ) (hs : Fin t → ℕ × ℕ) (y j : ℕ) : Option ℕ :=
  if h : j < t then colQuery N f P S hs y ⟨j, h⟩ else none

theorem colAns_lt (N P t m : ℕ) (f : ℕ → ℕ) (S : Fin m → ℕ) (hs : Fin t → ℕ × ℕ) (y j : ℕ) :
    ∀ z, colAns N P t m f S hs y j = some z → z < N := by
  intro z h
  unfold colAns at h
  split_ifs at h with hj
  exact colQuery_lt N P f S hs y _ z h

theorem row_runs {w : ℕ} (hw : 0 < w) (E : Env) (N P t ell m PB : ℕ) (H : ℕ → ℕ → ℕ × ℕ)
    (Bnd : ℕ) (hBnd : (Bnd : ℤ) < 2 ^ (w - 1)) (hPB : P * P + 16 ≤ Bnd)
    (hLB : 2 * (ell * t) + 16 ≤ Bnd) (hPBm : PB + 2 * (ell * m) + 16 ≤ Bnd)
    (hNP : N ≤ P) (hP : 0 < P) (hEN : E.N = N)
    (hf : ∀ x < N, E.f x < N) (hH : ∀ i j, i < ell → j < t → (H i j).1 < P ∧ (H i j).2 < P)
    (i : ℕ) (S : Fin m → ℕ) (tp : List (ℤ × ℤ)) (htp : tp.length = m)
    (hsort : tp.Pairwise (fun a b => pairLe a b = true))
    (hrng : ∀ q (hq : q < tp.length), (0 ≤ (tp[q]).1 ∧ (tp[q]).1 < P) ∧
      (0 ≤ (tp[q]).2 ∧ (tp[q]).2 < P))
    (hA : ∀ e : ℕ, ∀ z ∈ candsOf N E.f P S (hsOf t H i) e, ((e : ℤ), (z : ℤ)) ∈ tp)
    (hB : ∀ e : ℕ, ∀ q ∈ tp, q.1 = e → ∃ z ∈ candsOf N E.f P S (hsOf t H i) e, q.2 = z)
    (y : ℕ) (hi : i < ell)
    (hy : y < N) (acc : Option ℕ) (hacc : ∀ z, acc = some z → z < N)
    (B : St w) (c : ℕ) (e0 : ℕ → BitVec w) (he : B.e = e0) (hHash : HashOK e0 t ell H)
    (hPair : PairOK e0 PB m i tp)
    (ρ : Fin NV → ℤ) (hρ : Rv B ρ)
    (h2 : ρ 2 = N) (h3 : ρ 3 = P) (h5 : ρ 5 = m) (h6 : ρ 6 = t) (h8 : ρ 8 = y)
    (h9 : ρ 9 = encAns acc) (h10 : ρ 10 = PB) (h11 : ρ 11 = i) :
    Runs E rowHS B c (t * ((t * 47 + Nat.size m * 35 + 120) + 7) + 12) (fun B' c' => ∃ ρ', Rv B' ρ' ∧
      ρ' 9 = encAns ((List.range t).foldl
        (fun a j => a.or (colAns N P t m E.f S (hsOf t H i) y j)) acc) ∧
      (∀ z : Fin NV, z.val < 14 → z ≠ 9 → ρ' z = ρ z) ∧ B'.e = e0 ∧ c' = c) := by
  have hpos : (0 : ℤ) ≤ 2 ^ (w - 1) := by positivity
  have htw : (t : ℤ) < 2 ^ (w - 1) := by
    have h1 : t ≤ ell * t := Nat.le_mul_of_pos_left t (by omega)
    have : (t : ℤ) ≤ ell * t := by exact_mod_cast h1
    have : 2 * ((ell : ℤ) * t) + 16 ≤ Bnd := by exact_mod_cast hLB
    omega
  have h6i : (B.v 6).toInt = t := by
    rw [toInt_rv hw hρ 6 (by rw [h6]; omega) (by rw [h6]; omega), h6]
  let Fj : ℕ → Option ℕ := fun j => colAns N P t m E.f S (hsOf t H i) y j
  let Inv : ℕ → St w → ℕ → Prop := fun k A d => ∃ ρ', Rv A ρ' ∧
    ρ' 9 = encAns ((List.range k).foldl (fun a j => a.or (Fj j)) acc) ∧
    (∀ z, (List.range k).foldl (fun a j => a.or (Fj j)) acc = some z → z < N) ∧
    (∀ z : Fin NV, z.val < 14 → z ≠ 9 → ρ' z = ρ z) ∧ A.e = e0 ∧ d = c
  have hL := forLoop_runs (E := E) 14 6 15 16 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) colBody t (t * 47 + Nat.size m * 35 + 120) htw Inv ?_ ?_ B c
    ⟨ρ, hρ, by simp [h9], by simpa using hacc, fun _ _ _ => rfl, he, rfl⟩ h6i
  · refine hL.mono le_rfl ?_
    rintro A d ⟨⟨ρ', h1, h2', -, h4, h5', h6'⟩, -⟩
    exact ⟨ρ', h1, h2', h4, h5', h6'⟩
  · rintro k A d x u hx ⟨ρ', hρ', h9', hacc', hfr, he', hd⟩
    have hne9 : (9 : Fin NV) ≠ x := by rcases hx with rfl | rfl | rfl <;> decide
    refine ⟨Function.update ρ' x u.toInt, hρ'.setv' x u, ?_, hacc', ?_, by simp [he'], hd⟩
    · rw [Function.update_of_ne hne9]; exact h9'
    · intro z hz hz9
      have hzx : z ≠ x := by
        rintro rfl
        rcases hx with rfl | rfl | rfl <;> exact absurd hz (by decide)
      rw [Function.update_of_ne hzx]; exact hfr z hz hz9
  · intro k hk A d ⟨ρ', hρ', h9', hacc', hfr, he', hd⟩ hi14 hone hn
    have hR1 : Rv A (Function.update (Function.update ρ' 14 k) 16 1) := by
      intro z
      by_cases hz16 : z = 16
      · subst hz16; simp [hone]
      · rw [Function.update_of_ne hz16]
        by_cases hz14 : z = 14
        · subst hz14; simp only [Function.update_self]; rw [← hi14, iv_toInt]
        · rw [Function.update_of_ne hz14]; exact hρ' z
    have hfr1 : ∀ z : Fin NV, z.val < 14 → z ≠ 9 →
        Function.update (Function.update ρ' 14 k) 16 1 z = ρ z := by
      intro z hz hz9
      rw [Function.update_of_ne (by rintro rfl; exact absurd hz (by decide)),
        Function.update_of_ne (by rintro rfl; exact absurd hz (by decide))]
      exact hfr z hz hz9
    refine (colBody_runs hw E N P t ell m PB H Bnd hBnd hPB hLB hPBm hNP hP hEN hf hH i S tp htp
      hsort hrng hA hB k y hi hk hy _ hacc' A d e0 he' hHash hPair _ hR1
      (by rw [hfr1 2 (by decide) (by decide), h2]) (by rw [hfr1 3 (by decide) (by decide), h3])
      (by rw [hfr1 5 (by decide) (by decide), h5]) (by rw [hfr1 6 (by decide) (by decide), h6])
      (by rw [hfr1 8 (by decide) (by decide), h8])
      (by rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), h9'])
      (by rw [hfr1 10 (by decide) (by decide), h10]) (by rw [hfr1 11 (by decide) (by decide), h11])
      (by simp) (by simp)).mono le_rfl ?_
    rintro B' d' ⟨ρ'', hρ'', h9'', hfr'', he'', hd''⟩
    have hstepF : (List.range (k + 1)).foldl (fun a j => a.or (Fj j)) acc =
        ((List.range k).foldl (fun a j => a.or (Fj j)) acc).or
          (colQuery N E.f P S (hsOf t H i) y ⟨k, hk⟩) := by
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      simp only [Fj, colAns, dif_pos hk]
    refine ⟨⟨ρ'', hρ'', by rw [hstepF, h9''], ?_, ?_, he'', hd''.trans hd⟩, ?_, ?_, ?_⟩
    · rw [hstepF]
      exact or_lt N _ _ hacc' (fun z h => colQuery_lt N P E.f S _ y _ z h)
    · intro z hz hz9
      rw [hfr'' z (by omega) hz9, hfr1 z hz hz9]
    · rw [hρ'' 14, hfr'' 14 (by decide) (by decide), ← hR1 14]
    · rw [hρ'' 6, hfr'' 6 (by decide) (by decide), ← hR1 6]
    · rw [hρ'' 16, hfr'' 16 (by decide) (by decide), ← hR1 16]

/-! ## The table loop -/

def tabHS : HS := forLoop 11 4 12 13 rowHS

/-- Data of table `i`: its sorted pairs `tp`, stored at `PB + 2 (i m + q)`. -/
def TabOK {w : ℕ} (N P t m : ℕ) (f : ℕ → ℕ) (H : ℕ → ℕ → ℕ × ℕ) (S : Fin m → ℕ)
    (tp : List (ℤ × ℤ)) (i : ℕ) (e0 : ℕ → BitVec w) (PB : ℕ) : Prop :=
  tp.length = m ∧ tp.Pairwise (fun a b => pairLe a b = true) ∧
    (∀ q (hq : q < tp.length), (0 ≤ (tp[q]).1 ∧ (tp[q]).1 < P) ∧ (0 ≤ (tp[q]).2 ∧ (tp[q]).2 < P)) ∧
    (∀ e : ℕ, ∀ z ∈ candsOf N f P S (hsOf t H i) e, ((e : ℤ), (z : ℤ)) ∈ tp) ∧
    (∀ e : ℕ, ∀ q ∈ tp, q.1 = e → ∃ z ∈ candsOf N f P S (hsOf t H i) e, q.2 = z) ∧
    PairOK e0 PB m i tp

/-- The accumulated answer after the tables `< k`. -/
def tabFold (N P t m : ℕ) (f : ℕ → ℕ) (S : ℕ → Fin m → ℕ) (H : ℕ → ℕ → ℕ × ℕ) (y k : ℕ) :
    Option ℕ :=
  (List.range k).foldl (fun a i => (List.range t).foldl
    (fun a j => a.or (colAns N P t m f (S i) (hsOf t H i) y j)) a) none

theorem tab_runs {w : ℕ} (hw : 0 < w) (E : Env) (N P t ell m PB : ℕ) (H : ℕ → ℕ → ℕ × ℕ)
    (Bnd : ℕ) (hBnd : (Bnd : ℤ) < 2 ^ (w - 1)) (hPB : P * P + 16 ≤ Bnd)
    (hLB : 2 * (ell * t) + 16 ≤ Bnd) (hPBm : PB + 2 * (ell * m) + 16 ≤ Bnd) (hEB : ell + 16 ≤ Bnd)
    (hNP : N ≤ P) (hP : 0 < P) (hEN : E.N = N)
    (hf : ∀ x < N, E.f x < N) (hH : ∀ i j, i < ell → j < t → (H i j).1 < P ∧ (H i j).2 < P)
    (S : ℕ → Fin m → ℕ) (TP : ℕ → List (ℤ × ℤ)) (y : ℕ) (hy : y < N)
    (B : St w) (c : ℕ) (e0 : ℕ → BitVec w) (he : B.e = e0) (hHash : HashOK e0 t ell H)
    (hTab : ∀ i < ell, TabOK N P t m E.f H (S i) (TP i) i e0 PB)
    (ρ : Fin NV → ℤ) (hρ : Rv B ρ)
    (h2 : ρ 2 = N) (h3 : ρ 3 = P) (h4 : ρ 4 = ell) (h5 : ρ 5 = m) (h6 : ρ 6 = t) (h8 : ρ 8 = y)
    (h9 : ρ 9 = -1) (h10 : ρ 10 = PB) :
    Runs E tabHS B c (ell * ((t * ((t * 47 + Nat.size m * 35 + 120) + 7) + 12) + 7) + 12)
      (fun B' c' => ∃ ρ', Rv B' ρ' ∧ ρ' 9 = encAns (tabFold N P t m E.f S H y ell) ∧
        B'.e = e0 ∧ c' = c) := by
  have hpos : (0 : ℤ) ≤ 2 ^ (w - 1) := by positivity
  have hew : (ell : ℤ) < 2 ^ (w - 1) := by
    have : (ell : ℤ) + 16 ≤ Bnd := by exact_mod_cast hEB
    omega
  have h4i : (B.v 4).toInt = ell := by
    rw [toInt_rv hw hρ 4 (by rw [h4]; omega) (by rw [h4]; omega), h4]
  let Inv : ℕ → St w → ℕ → Prop := fun k A d => ∃ ρ', Rv A ρ' ∧
    ρ' 9 = encAns (tabFold N P t m E.f S H y k) ∧
    (∀ z, tabFold N P t m E.f S H y k = some z → z < N) ∧
    (∀ z : Fin NV, z.val < 11 → z ≠ 9 → ρ' z = ρ z) ∧ A.e = e0 ∧ d = c
  have hL := forLoop_runs (E := E) 11 4 12 13 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) rowHS ell ((t * ((t * 47 + Nat.size m * 35 + 120) + 7) + 12)) hew Inv
    ?_ ?_ B c ⟨ρ, hρ, by simp [h9, tabFold, encAns], by simp [tabFold], fun _ _ _ => rfl, he, rfl⟩ h4i
  · refine hL.mono le_rfl ?_
    rintro A d ⟨⟨ρ', h1, h2', -, -, h5', h6'⟩, -⟩
    exact ⟨ρ', h1, h2', h5', h6'⟩
  · rintro k A d x u hx ⟨ρ', hρ', h9', hacc', hfr, he', hd⟩
    have hne9 : (9 : Fin NV) ≠ x := by rcases hx with rfl | rfl | rfl <;> decide
    refine ⟨Function.update ρ' x u.toInt, hρ'.setv' x u, ?_, hacc', ?_, by simp [he'], hd⟩
    · rw [Function.update_of_ne hne9]; exact h9'
    · intro z hz hz9
      have hzx : z ≠ x := by
        rintro rfl
        rcases hx with rfl | rfl | rfl <;> exact absurd hz (by decide)
      rw [Function.update_of_ne hzx]; exact hfr z hz hz9
  · intro k hk A d ⟨ρ', hρ', h9', hacc', hfr, he', hd⟩ hi11 hone hn
    obtain ⟨htp, hsort, hrng, hA, hB, hPair⟩ := hTab k hk
    have hR1 : Rv A (Function.update (Function.update ρ' 11 k) 13 1) := by
      intro z
      by_cases hz13 : z = 13
      · subst hz13; simp [hone]
      · rw [Function.update_of_ne hz13]
        by_cases hz11 : z = 11
        · subst hz11; simp only [Function.update_self]; rw [← hi11, iv_toInt]
        · rw [Function.update_of_ne hz11]; exact hρ' z
    have hfr1 : ∀ z : Fin NV, z.val < 11 → z ≠ 9 →
        Function.update (Function.update ρ' 11 k) 13 1 z = ρ z := by
      intro z hz hz9
      rw [Function.update_of_ne (by rintro rfl; exact absurd hz (by decide)),
        Function.update_of_ne (by rintro rfl; exact absurd hz (by decide))]
      exact hfr z hz hz9
    refine (row_runs hw E N P t ell m PB H Bnd hBnd hPB hLB hPBm hNP hP hEN hf hH k (S k) (TP k) htp
      hsort hrng hA hB y hk hy _ hacc' A d e0 he' hHash hPair _ hR1
      (by rw [hfr1 2 (by decide) (by decide), h2]) (by rw [hfr1 3 (by decide) (by decide), h3])
      (by rw [hfr1 5 (by decide) (by decide), h5]) (by rw [hfr1 6 (by decide) (by decide), h6])
      (by rw [hfr1 8 (by decide) (by decide), h8])
      (by rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), h9'])
      (by rw [hfr1 10 (by decide) (by decide), h10]) (by simp)).mono le_rfl ?_
    rintro B' d' ⟨ρ'', hρ'', h9'', hfr'', he'', hd''⟩
    have hstepF : tabFold N P t m E.f S H y (k + 1) = (List.range t).foldl
        (fun a j => a.or (colAns N P t m E.f (S k) (hsOf t H k) y j))
        (tabFold N P t m E.f S H y k) := by
      unfold tabFold
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hlt' : ∀ z, tabFold N P t m E.f S H y (k + 1) = some z → z < N := by
      rw [hstepF, fold_or]
      refine or_lt N _ _ hacc' ?_
      intro z hz
      obtain ⟨j, -, hj⟩ := List.mem_filterMap.mp (List.mem_of_mem_head? hz)
      exact colAns_lt N P t m E.f _ _ y j z hj
    refine ⟨⟨ρ'', hρ'', by rw [hstepF, h9''], hlt', ?_, he'', hd''.trans hd⟩, ?_, ?_, ?_⟩
    · intro z hz hz9
      rw [hfr'' z (by omega) hz9, hfr1 z hz hz9]
    · rw [hρ'' 11, hfr'' 11 (by decide) (by decide), ← hR1 11]
    · rw [hρ'' 4, hfr'' 4 (by decide) (by decide), ← hR1 4]
    · rw [hρ'' 13, hfr'' 13 (by decide) (by decide), ← hR1 13]

/-- The table loop computes `rainbowQuery`-style first answer. -/
theorem tabFold_eq (N P t m : ℕ) (f : ℕ → ℕ) (S : ℕ → Fin m → ℕ) (H : ℕ → ℕ → ℕ × ℕ) (y ell : ℕ) :
    tabFold N P t m f S H y ell = ((List.range ell).flatMap fun i =>
      (List.finRange t).filterMap fun j => colQuery N f P (S i) (hsOf t H i) y j).head? := by
  unfold tabFold
  simp only [fold_or]
  rw [← head_filterMap_head]
  have : ∀ i, ((List.range t).filterMap fun j => colAns N P t m f (S i) (hsOf t H i) y j) =
      (List.finRange t).filterMap fun j => colQuery N f P (S i) (hsOf t H i) y j := by
    intro i; rw [filterMap_finRange]; rfl
  simp only [this]
  have key := fold_or (fun i => ((List.finRange t).filterMap fun j =>
    colQuery N f P (S i) (hsOf t H i) y j).head?) (List.range ell) none
  simpa using key

end RS3_W4b

set_option autoImplicit false

namespace RS3_W4b
open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.FN RecoveryStorage3SUM.Rainbow
open RS3_RR

theorem chainPt_lt (P : ℕ) (hP : 0 < P) (g : ℕ → ℕ) {t : ℕ} (hs : Fin t → ℕ × ℕ) (s : ℕ)
    (hs0 : s < P) : ∀ j, chainPt P g hs s j < P := by
  intro j
  induction j with
  | zero => simpa [chainPt] using hs0
  | succ k ih =>
    simp only [chainPt]
    split_ifs
    · unfold hstep; exact Nat.mod_lt _ hP
    · exact ih

/-- The query memory: cell `a + 1` holds the `a`-th stored word, cell `|ws| + 1` the query. -/
theorem qm_cells {w : ℕ} (hw : 0 < w) (ws : List ℤ) (mP : ℤ → BitVec w) (hS : StoredAs ws mP)
    (q : List ℤ) :
    (∀ a < ws.length, queryMemory w mP q ((a : ℤ) + 1) = iv w (ws.getD a 0)) ∧
      queryMemory w mP q ((ws.length : ℤ) + 1) = iv w (q.getD 0 0) := by
  obtain ⟨h0, hc⟩ := hS
  have hL : storedLength mP = ws.length * w := h0
  have hW : storedWords w (storedLength mP) = ws.length := by
    rw [hL]; unfold storedWords
    apply Nat.div_eq_of_lt_le
    · rw [Nat.mul_comm]; omega
    · rw [Nat.succ_mul]; omega
  constructor
  · intro a ha
    unfold queryMemory
    rw [if_neg (by omega), if_neg (by omega), if_pos (by rw [hW]; omega)]
    have ht : ((a : ℤ) + 1).toNat - 1 = a := by omega
    rw [ht, hc a ha]
    have hlt : (BitVec.ofInt w (ws.getD a 0)).toNat < 2 ^ (storedLength mP - a * w) := by
      refine lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by norm_num) ?_)
      rw [hL]
      have : (a + 1) * w ≤ ws.length * w := Nat.mul_le_mul_right _ ha
      rw [Nat.succ_mul] at this
      omega
    rw [Nat.mod_eq_of_lt hlt, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · unfold queryMemory
    rw [if_neg (by omega), if_neg (by omega), if_neg (by rw [hW]; omega), hW]
    have ht : ((ws.length : ℤ) + 1).toNat - 1 - ws.length = 0 := by omega
    rw [ht]

theorem cC_le12 : cC 1 ≤ 12 ∧ cC 2 ≤ 12 ∧ cC 3 ≤ 12 ∧ cC 4 ≤ 12 ∧ cC 5 ≤ 12 ∧ cC 6 ≤ 12 ∧
    cC 7 ≤ 12 ∧ cC 0 ≤ 12 ∧ cC (-1) ≤ 12 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide⟩

/-- Read the header `[regime, N, P, ℓ, m, t]` from cells `1..6`; `28 := -regime`. -/
def hdrHS : HS := seqs [.setc 7 1, .eget 1 7, .setc 7 2, .eget 2 7, .setc 7 3, .eget 3 7,
  .setc 7 4, .eget 4 7, .setc 7 5, .eget 5 7, .setc 7 6, .eget 6 7, .setc 28 0, .sub 28 28 1]

theorem hdr_runs {w : ℕ} (E : Env) (h16 : (16 : ℤ) < 2 ^ (w - 1)) (reg N P ell m t : ℤ)
    (B : St w) (c : ℕ) (e0 : ℕ → BitVec w) (he : B.e = e0) (ρ : Fin NV → ℤ) (hρ : Rv B ρ)
    (e1 : e0 1 = iv w reg) (e2 : e0 2 = iv w N) (e3 : e0 3 = iv w P) (e4 : e0 4 = iv w ell)
    (e5 : e0 5 = iv w m) (e6 : e0 6 = iv w t) :
    Runs E hdrHS B c 90 (fun B' c' => ∃ ρ', Rv B' ρ' ∧ ρ' 1 = reg ∧ ρ' 2 = N ∧ ρ' 3 = P ∧
      ρ' 4 = ell ∧ ρ' 5 = m ∧ ρ' 6 = t ∧ ρ' 28 = -reg ∧ B'.e = e0 ∧ c' = c) := by
  obtain ⟨c1, c2, c3, c4, c5, c6, -, c0, -⟩ := cC_le12
  unfold hdrHS; simp only [seqs]
  refine Runs.mono (k := cC 1 + (1 + (cC 2 + (1 + (cC 3 + (1 + (cC 4 + (1 + (cC 5 + (1 +
    (cC 6 + (1 + (cC 0 + (1 + 0))))))))))))))  ?_ (by rw [cC_1, cC_0]; linarith) (fun _ _ h => h)
  refine R_setc hρ he 7 1 fun B1 hρ1 he1 => ?_
  refine R_eget hρ1 he1 1 7 1 reg (by simp) (by norm_num; omega) e1 fun B2 hρ2 he2 => ?_
  refine R_setc hρ2 he2 7 2 fun B3 hρ3 he3 => ?_
  refine R_eget hρ3 he3 2 7 2 N (by simp) (by norm_num; omega) e2 fun B4 hρ4 he4 => ?_
  refine R_setc hρ4 he4 7 3 fun B5 hρ5 he5 => ?_
  refine R_eget hρ5 he5 3 7 3 P (by simp) (by norm_num; omega) e3 fun B6 hρ6 he6 => ?_
  refine R_setc hρ6 he6 7 4 fun B7 hρ7 he7 => ?_
  refine R_eget hρ7 he7 4 7 4 ell (by simp) (by norm_num; omega) e4 fun B8 hρ8 he8 => ?_
  refine R_setc hρ8 he8 7 5 fun B9 hρ9 he9 => ?_
  refine R_eget hρ9 he9 5 7 5 m (by simp) (by norm_num; omega) e5 fun B10 hρ10 he10 => ?_
  refine R_setc hρ10 he10 7 6 fun B11 hρ11 he11 => ?_
  refine R_eget hρ11 he11 6 7 6 t (by simp) (by norm_num; omega) e6 fun B12 hρ12 he12 => ?_
  refine R_setc hρ12 he12 28 0 fun B13 hρ13 he13 => ?_
  refine R_sub hρ13 he13 28 28 1 fun B14 hρ14 he14 => ?_
  refine Runs.done ⟨_, hρ14, ?_, ?_, ?_, ?_, ?_, ?_, ?_, he14, rfl⟩ <;>
    simp [Function.update_apply]

/-- Write the answer (variable `9`) into cell `0`. -/
def finHS : HS := seqs [.setc 7 0, .eset 7 9]

theorem fin_runs {w : ℕ} (E : Env) (B : St w) (c : ℕ) (ρ : Fin NV → ℤ) (hρ : Rv B ρ) :
    Runs E finHS B c 3 (fun B' _ => B'.e 0 = iv w (ρ 9)) := by
  unfold finHS; simp only [seqs]
  refine Runs.mono (k := cC 0 + (1 + 0)) ?_ (by rw [cC_0]) (fun _ _ h => h)
  refine R_setc (e0 := B.e) hρ rfl 7 0 fun B1 hρ1 he1 => ?_
  have hv : B1.v 7 = 0 := by rw [hρ1 7]; simp
  refine Runs.step (HExec.eset 7 9 B1 c (by rw [hv]; simp)) (Runs.done (P := fun B' _ =>
    B'.e 0 = iv w (ρ 9)) ?_)
  have hn : B1.nat 7 = 0 := by unfold St.nat; rw [hv]; simp
  rw [St.sete_e, hn, if_pos rfl, hρ1 9]
  simp

/-- Rainbow regime: compute `PB = 7 + 2ℓt`, read `y` from cell `7 + 2ℓt + 2ℓm`, run the tables. -/
def rainHS : HS := seqs [.mul 24 4 6, .add 24 24 24, .setc 28 7, .add 10 24 28, .mul 25 4 5,
  .add 25 25 25, .add 7 10 25, .eget 8 7, .setc 9 (-1), tabHS]

/-- The cost of the table loop. -/
def tabCost (t ell m : ℕ) : ℕ := ell * ((t * ((t * 47 + Nat.size m * 35 + 120) + 7) + 12) + 7) + 12

theorem rain_runs {w : ℕ} (hw : 0 < w) (E : Env) (N P t ell m : ℕ) (H : ℕ → ℕ → ℕ × ℕ)
    (Bnd : ℕ) (hBnd : (Bnd : ℤ) < 2 ^ (w - 1)) (hPB : P * P + 16 ≤ Bnd)
    (hLB : 2 * (ell * t) + 16 ≤ Bnd) (hPBm : 7 + 2 * (ell * t) + 2 * (ell * m) + 16 ≤ Bnd)
    (hEB : ell + 16 ≤ Bnd)
    (hNP : N ≤ P) (hP : 0 < P) (hEN : E.N = N)
    (hf : ∀ x < N, E.f x < N) (hH : ∀ i j, i < ell → j < t → (H i j).1 < P ∧ (H i j).2 < P)
    (S : ℕ → Fin m → ℕ) (TP : ℕ → List (ℤ × ℤ)) (y : ℕ) (hy : y < N)
    (B : St w) (c : ℕ) (e0 : ℕ → BitVec w) (he : B.e = e0) (hHash : HashOK e0 t ell H)
    (hTab : ∀ i < ell, TabOK N P t m E.f H (S i) (TP i) i e0 (7 + 2 * (ell * t)))
    (hyc : e0 (7 + 2 * (ell * t) + 2 * (ell * m)) = iv w (y : ℤ))
    (ρ : Fin NV → ℤ) (hρ : Rv B ρ)
    (h2 : ρ 2 = N) (h3 : ρ 3 = P) (h4 : ρ 4 = ell) (h5 : ρ 5 = m) (h6 : ρ 6 = t) :
    Runs E rainHS B c (tabCost t ell m + 31) (fun B' c' => ∃ ρ', Rv B' ρ' ∧
      ρ' 9 = encAns (tabFold N P t m E.f S H y ell) ∧ B'.e = e0 ∧ c' = c) := by
  have hBz : (7 : ℤ) + 2 * (ell * t) + 2 * (ell * m) + 16 ≤ Bnd := by exact_mod_cast hPBm
  unfold rainHS; simp only [seqs]
  refine Runs.mono (k := 1 + (1 + (cC 7 + (1 + (1 + (1 + (1 + (1 + (cC (-1) +
    (tabCost t ell m + 0)))))))))) ?_
    (by have := cC7_le; rw [cC_m1]; generalize cC 7 = q at *; generalize tabCost t ell m = r; omega)
    (fun _ _ h => h)
  refine R_mul' hρ he 24 4 6 ((ell : ℤ) * t) (by simp [h4, h6]) fun B1 hρ1 he1 => ?_
  refine R_add' hρ1 he1 24 24 24 (2 * ((ell : ℤ) * t)) (by simp; ring) fun B2 hρ2 he2 => ?_
  refine R_setc hρ2 he2 28 7 fun B3 hρ3 he3 => ?_
  refine R_add' hρ3 he3 10 24 28 (((7 + 2 * (ell * t) : ℕ) : ℤ))
    (by simp [Function.update_apply]; ring) fun B4 hρ4 he4 => ?_
  refine R_mul' hρ4 he4 25 4 5 ((ell : ℤ) * m) (by simp [Function.update_apply, h4, h5])
    fun B5 hρ5 he5 => ?_
  refine R_add' hρ5 he5 25 25 25 (2 * ((ell : ℤ) * m)) (by simp; ring) fun B6 hρ6 he6 => ?_
  refine R_add' hρ6 he6 7 10 25 (((7 + 2 * (ell * t) + 2 * (ell * m) : ℕ) : ℤ))
    (by simp [Function.update_apply]) fun B7 hρ7 he7 => ?_
  refine R_eget hρ7 he7 8 7 (7 + 2 * (ell * t) + 2 * (ell * m)) y (by simp)
    (by push_cast; omega) hyc fun B8 hρ8 he8 => ?_
  refine R_setc hρ8 he8 9 (-1) fun B9 hρ9 he9 => ?_
  refine Runs.seqSkip (tab_runs hw E N P t ell m (7 + 2 * (ell * t)) H Bnd hBnd hPB hLB hPBm hEB
    hNP hP hEN hf hH S TP y hy B9 c e0 he9 hHash hTab _ hρ9 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;>
    simp [Function.update_apply, h2, h3, h4, h5, h6]

/-- Table regime: `y` at cell `7 + N`, the answer at cell `7 + y`. -/
def tableHS : HS := seqs [.setc 28 7, .add 7 2 28, .eget 8 7, .add 7 8 28, .eget 9 7]

theorem table_runs {w : ℕ} (E : Env) (N y : ℕ) (ans : ℤ) (Bnd : ℕ)
    (hBnd : (Bnd : ℤ) < 2 ^ (w - 1)) (hNB : N + 32 ≤ Bnd) (hy : y < N)
    (B : St w) (c : ℕ) (e0 : ℕ → BitVec w) (he : B.e = e0) (ρ : Fin NV → ℤ) (hρ : Rv B ρ)
    (h2 : ρ 2 = N) (hyc : e0 (7 + N) = iv w (y : ℤ)) (hac : e0 (7 + y) = iv w ans) :
    Runs E tableHS B c 20 (fun B' c' => ∃ ρ', Rv B' ρ' ∧ ρ' 9 = ans ∧ B'.e = e0 ∧ c' = c) := by
  have hNz : (N : ℤ) + 32 ≤ Bnd := by exact_mod_cast hNB
  unfold tableHS; simp only [seqs]
  refine Runs.mono (k := cC 7 + (1 + (1 + (1 + (1 + 0))))) ?_
    (by have := cC7_le; generalize cC 7 = q at *; omega) (fun _ _ h => h)
  refine R_setc hρ he 28 7 fun B1 hρ1 he1 => ?_
  refine R_add' hρ1 he1 7 2 28 (((7 + N : ℕ) : ℤ)) (by simp [Function.update_apply, h2]; ring)
    fun B2 hρ2 he2 => ?_
  refine R_eget hρ2 he2 8 7 (7 + N) y (by simp) (by push_cast; omega) hyc fun B3 hρ3 he3 => ?_
  refine R_add' hρ3 he3 7 8 28 (((7 + y : ℕ) : ℤ)) (by simp [Function.update_apply]; ring)
    fun B4 hρ4 he4 => ?_
  refine R_eget hρ4 he4 9 7 (7 + y) ans (by simp) (by push_cast; omega) hac fun B5 hρ5 he5 => ?_
  exact Runs.done ⟨_, hρ5, by simp, he5, rfl⟩

def mainHS : HS := .seq hdrHS (.seq (.ite 28 rainHS tableHS) finHS)

theorem mainHS_coinFree : mainHS.CoinFree := by
  simp [mainHS, hdrHS, rainHS, tableHS, finHS, tabHS, rowHS, colBody, walkHS, bsHS, chkHS, chkIn,
    chkEq, chkF, walkBody, bsBody, forLoop, seqs, HS.CoinFree]

theorem main_rain {w : ℕ} (hw : 0 < w) (E : Env) (N P t ell m : ℕ) (H : ℕ → ℕ → ℕ × ℕ)
    (Bnd : ℕ) (hBnd : (Bnd : ℤ) < 2 ^ (w - 1)) (hPB : P * P + 16 ≤ Bnd)
    (hLB : 2 * (ell * t) + 16 ≤ Bnd) (hPBm : 7 + 2 * (ell * t) + 2 * (ell * m) + 16 ≤ Bnd)
    (hEB : ell + 16 ≤ Bnd)
    (hNP : N ≤ P) (hP : 0 < P) (hEN : E.N = N)
    (hf : ∀ x < N, E.f x < N) (hH : ∀ i j, i < ell → j < t → (H i j).1 < P ∧ (H i j).2 < P)
    (S : ℕ → Fin m → ℕ) (TP : ℕ → List (ℤ × ℤ)) (y : ℕ) (hy : y < N)
    (B : St w) (c : ℕ) (e0 : ℕ → BitVec w) (he : B.e = e0) (hHash : HashOK e0 t ell H)
    (hTab : ∀ i < ell, TabOK N P t m E.f H (S i) (TP i) i e0 (7 + 2 * (ell * t)))
    (hyc : e0 (7 + 2 * (ell * t) + 2 * (ell * m)) = iv w (y : ℤ))
    (e1 : e0 1 = iv w 1) (e2 : e0 2 = iv w N) (e3 : e0 3 = iv w P) (e4 : e0 4 = iv w ell)
    (e5 : e0 5 = iv w m) (e6 : e0 6 = iv w t) (ρ : Fin NV → ℤ) (hρ : Rv B ρ) :
    Runs E mainHS B c (90 + ((tabCost t ell m + 31 + 1) + 3)) (fun B' _ =>
      B'.e 0 = iv w (encAns (tabFold N P t m E.f S H y ell))) := by
  have hPP : (P : ℤ) * P + 16 ≤ Bnd := by exact_mod_cast hPB
  have h16 : (16 : ℤ) < 2 ^ (w - 1) := by
    have : (0 : ℤ) ≤ P * P := by positivity
    omega
  refine Runs.seq (hdr_runs E h16 1 N P ell m t B c e0 he ρ hρ e1 e2 e3 e4 e5 e6) ?_
  rintro B1 c1 ⟨ρ1, hρ1, r1, r2, r3, r4, r5, r6, r28, he1, -⟩
  have hc : (B1.v 28).toInt < 0 := by
    rw [toInt_rv hw hρ1 28 (by rw [r28]; omega) (by rw [r28]; omega), r28]; norm_num
  refine Runs.seq (Runs.iteT' hc (rain_runs hw E N P t ell m H Bnd hBnd hPB hLB hPBm hEB hNP hP
    hEN hf hH S TP y hy B1 c1 e0 he1 hHash hTab hyc ρ1 hρ1 r2 r3 r4 r5 r6)) ?_
  rintro B2 c2 ⟨ρ2, hρ2, r9, -, -⟩
  exact (fin_runs E B2 c2 ρ2 hρ2).mono le_rfl (fun B' _ h => by rw [h, r9])

theorem main_table {w : ℕ} (hw : 0 < w) (E : Env) (N y : ℕ) (P ell m t ans : ℤ) (Bnd : ℕ)
    (hBnd : (Bnd : ℤ) < 2 ^ (w - 1)) (hNB : N + 32 ≤ Bnd) (hy : y < N)
    (B : St w) (c : ℕ) (e0 : ℕ → BitVec w) (he : B.e = e0)
    (hyc : e0 (7 + N) = iv w (y : ℤ)) (hac : e0 (7 + y) = iv w ans)
    (e1 : e0 1 = iv w 0) (e2 : e0 2 = iv w N) (e3 : e0 3 = iv w P) (e4 : e0 4 = iv w ell)
    (e5 : e0 5 = iv w m) (e6 : e0 6 = iv w t) (ρ : Fin NV → ℤ) (hρ : Rv B ρ) :
    Runs E mainHS B c (90 + ((20 + 5) + 3)) (fun B' _ => B'.e 0 = iv w ans) := by
  have hNz : (N : ℤ) + 32 ≤ Bnd := by exact_mod_cast hNB
  have h16 : (16 : ℤ) < 2 ^ (w - 1) := by omega
  refine Runs.seq (hdr_runs E h16 0 N P ell m t B c e0 he ρ hρ e1 e2 e3 e4 e5 e6) ?_
  rintro B1 c1 ⟨ρ1, hρ1, r1, r2, r3, r4, r5, r6, r28, he1, -⟩
  have hc : ¬ (B1.v 28).toInt < 0 := by
    rw [toInt_rv hw hρ1 28 (by rw [r28]; omega) (by rw [r28]; omega), r28]; norm_num
  refine Runs.seq (Runs.iteF' hc (table_runs E N y ans Bnd hBnd hNB hy B1 c1 e0 he1 ρ1 hρ1 r2 hyc
    hac)) ?_
  rintro B2 c2 ⟨ρ2, hρ2, r9, -, -⟩
  exact (fin_runs E B2 c2 ρ2 hρ2).mono le_rfl (fun B' _ h => by rw [h, r9])

end RS3_W4b

set_option autoImplicit false

namespace RS3_W4b
open RecoveryStorage3SUM.FN

theorem width_bound (A b N : ℕ) (hb : 2 * A + 3 ≤ b) :
    A * (N + 2) ^ 2 < 2 ^ (b * (Nat.log 2 (N + 2) + 1) - 1) := by
  set L := Nat.log 2 (N + 2)
  have h1 : N + 2 < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have h2 : (N + 2) ^ b ≤ 2 ^ (b * (L + 1)) := by
    rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left h1.le b
  have h3 : 2 * A < 2 ^ (b - 2) :=
    lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h4 : 2 ^ (b - 2) ≤ (N + 2) ^ (b - 2) := Nat.pow_le_pow_left (by omega) _
  have h5 : (N + 2) ^ b = (N + 2) ^ 2 * (N + 2) ^ (b - 2) := by rw [← pow_add]; congr 1; omega
  have h6 : 2 ^ (b * (L + 1)) = 2 * 2 ^ (b * (L + 1) - 1) := by
    rw [← pow_succ']; congr 1
    have : 0 < b * (L + 1) := Nat.mul_pos (by omega) (by omega)
    omega
  have hX : 0 < (N + 2) ^ 2 := by positivity
  have h7 : 2 * A * (N + 2) ^ 2 < 2 ^ (b - 2) * (N + 2) ^ 2 := Nat.mul_lt_mul_of_pos_right h3 hX
  have h8 : 2 ^ (b - 2) * (N + 2) ^ 2 ≤ (N + 2) ^ b := by
    rw [h5, mul_comm]; exact Nat.mul_le_mul_left _ h4
  have : 2 * (A * (N + 2) ^ 2) < 2 * 2 ^ (b * (L + 1) - 1) := by
    rw [← h6]; calc 2 * (A * (N + 2) ^ 2) = 2 * A * (N + 2) ^ 2 := by ring
      _ < _ := lt_of_lt_of_le h7 (h8.trans h2)
  omega

theorem log_ge_one' (N : ℕ) (hN : 1 ≤ N) : 1 ≤ Real.log ((N : ℝ) + 2) := by
  rw [Real.le_log_iff_exp_le (by positivity)]
  have := Real.exp_one_lt_d9
  have : (1 : ℝ) ≤ N := by exact_mod_cast hN
  linarith

theorem natLog_le (n : ℕ) (hn : n ≠ 0) : (Nat.log 2 n : ℝ) ≤ 2 * Real.log n := by
  have h1 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 hn
  have h2 : ((2 : ℝ) ^ Nat.log 2 n) ≤ n := by exact_mod_cast h1
  have h3 : Real.log ((2 : ℝ) ^ Nat.log 2 n) ≤ Real.log n :=
    Real.log_le_log (by positivity) h2
  rw [Real.log_pow] at h3
  have h4 := Real.log_two_gt_d9
  have h5 : (0 : ℝ) ≤ Nat.log 2 n := Nat.cast_nonneg _
  nlinarith

theorem size_le_log (m N : ℕ) (hN : 1 ≤ N) (hm : m ≤ 2 * N) : (Nat.size m : ℝ) ≤ 4 * Real.log ((N : ℝ) + 2) := by
  have hs : Nat.size m ≤ Nat.log 2 (N + 2) + 2 := by
    apply Nat.size_le.mpr
    calc m < 2 * (N + 2) := by omega
      _ ≤ 2 * 2 ^ (Nat.log 2 (N + 2) + 1) :=
          Nat.mul_le_mul_left _ (Nat.lt_pow_succ_log_self (by norm_num) _).le
      _ = 2 ^ (Nat.log 2 (N + 2) + 2) := by rw [← pow_succ']
  have hl := natLog_le (N + 2) (by omega)
  have hL := log_ge_one' N hN
  have : ((Nat.size m : ℕ) : ℝ) ≤ (Nat.log 2 (N + 2) : ℝ) + 2 := by exact_mod_cast hs
  push_cast at hl
  linarith

theorem time_bound (K : ℝ) (hK : 0 < K) (T ell t m : ℕ) (Lg : ℝ) (hLg : 1 ≤ Lg) (hT : 1 ≤ T)
    (ht : 1 ≤ t) (h1 : ((ell * t * t : ℕ) : ℝ) ≤ K * T) (hs : (Nat.size m : ℝ) ≤ 4 * Lg) :
    ((tabCost t ell m + 126 : ℕ) : ℝ) ≤ (400 * K + 200) * Lg ^ 1 * T := by
  have hY : ((ell * t : ℕ) : ℝ) ≤ K * T := by
    refine le_trans ?_ h1
    exact_mod_cast Nat.le_mul_of_pos_right _ ht
  have hZ : ((ell : ℕ) : ℝ) ≤ K * T := by
    refine le_trans ?_ hY
    exact_mod_cast Nat.le_mul_of_pos_right _ ht
  have hs0 : (0 : ℝ) ≤ Nat.size m := Nat.cast_nonneg _
  have hKT : (0 : ℝ) ≤ K * T := by positivity
  have hYs : ((ell * t : ℕ) : ℝ) * Nat.size m ≤ (K * T) * (4 * Lg) :=
    mul_le_mul hY hs hs0 hKT
  have hKTL : K * T ≤ K * T * Lg := by nlinarith
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hTL : (T : ℝ) ≤ T * Lg := by nlinarith
  have hcost : ((tabCost t ell m + 126 : ℕ) : ℝ) = 47 * ((ell * t * t : ℕ) : ℝ) +
      35 * (((ell * t : ℕ) : ℝ) * Nat.size m) + 127 * ((ell * t : ℕ) : ℝ) + 19 * ((ell : ℕ) : ℝ) +
      138 := by
    unfold tabCost; push_cast; ring
  rw [hcost, pow_one]
  nlinarith

end RS3_W4b

set_option autoImplicit false

namespace RS3_W4b
open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.FN RecoveryStorage3SUM.Rainbow
open RS3_RR

theorem decode_enc {w : ℕ} (hw : 0 < w) (m : ℤ → BitVec w) (r : Option ℕ) (N : ℕ)
    (hN : (N : ℤ) < 2 ^ (w - 1)) (hr : ∀ x, r = some x → x < N) (h0 : m 0 = iv w (encAns r)) :
    decodeAnswer m = r := by
  unfold decodeAnswer
  have hpos : (0 : ℤ) ≤ 2 ^ (w - 1) := by positivity
  cases r with
  | none =>
    rw [h0, if_pos]
    show (iv w (-1)).toInt < 0
    rw [toInt_ivS hw (by omega) (by omega)]; norm_num
  | some x =>
    have hx := hr x rfl
    have hxz : (x : ℤ) < N := by exact_mod_cast hx
    rw [h0, if_neg]
    · show some (iv w (x : ℤ)).toNat = some x
      have h2 : (x : ℤ) < 2 ^ w := by
        have : (2 : ℤ) ^ (w - 1) ≤ 2 ^ w := pow_le_pow_right₀ (by norm_num) (by omega)
        omega
      rw [toNat_iv (by positivity) h2]; simp
    · show ¬ (iv w (x : ℤ)).toInt < 0
      rw [toInt_ivS hw (by omega) (by omega)]; omega

theorem rainbowQuery_lt (N : ℕ) (f : ℕ → ℕ) (pr : Params) (dr : ℕ → ℕ) (y x : ℕ)
    (h : rainbowQuery N f pr dr y = some x) : x < N := by
  unfold rainbowQuery at h
  have hm := List.mem_of_mem_head? h
  obtain ⟨i, -, hi⟩ := List.mem_flatMap.mp hm
  obtain ⟨j, -, hj⟩ := List.mem_filterMap.mp hi
  exact colQuery_lt N pr.P f _ _ y j x hj

theorem tableQuery_lt (N : ℕ) (f : ℕ → ℕ) (y x : ℕ) (h : tableQuery N f y = some x) : x < N := by
  unfold tableQuery at h
  have hm := List.mem_of_mem_head? h
  exact List.mem_range.mp (List.mem_filter.mp hm).1

theorem rbound (K' N T ell m t P : ℕ) (hNP : P ≤ 2 * N) (hm : 1 ≤ m) (ht : 1 ≤ t) (hTN : T ≤ N)
    (n1 : ell * t * t ≤ K' * N) (n2 : ell * m * t ≤ K' * (N + 2) * N) :
    P * P + 2 * (ell * t) + 2 * (ell * m) + ell + 100 ≤ (105 + 6 * K') * (N + 2) ^ 2 := by
  have a1 : ell * t ≤ ell * t * t := Nat.le_mul_of_pos_right _ ht
  have a2 : ell * m ≤ ell * m * t := Nat.le_mul_of_pos_right _ ht
  have a3 : ell ≤ ell * m := Nat.le_mul_of_pos_right _ hm
  have a4 : P * P ≤ (2 * N) * (2 * N) := Nat.mul_le_mul hNP hNP
  have a5 : K' * N ≤ K' * (N + 2) ^ 2 := Nat.mul_le_mul_left _ (by nlinarith)
  have a6 : K' * (N + 2) * N ≤ K' * (N + 2) ^ 2 := by
    rw [pow_two, mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
  nlinarith

theorem rho0 {w : ℕ} (m0 : ℤ → BitVec w) : Rv (St.init m0) (fun _ => 0) := by
  intro z; show (0 : BitVec w) = iv w 0; simp [iv]

theorem rain_final (D : ℕ) (K : ℝ) (hK : 0 < K) (b N T : ℕ) (f : ℕ → ℕ) (hN : 1 ≤ N) (hT : 1 ≤ T)
    (hTN : T ≤ N) (hf : IsSelfMap N f) (hb : 2 * (105 + 6 * ⌈K⌉₊) + 3 ≤ b)
    (hr : rainbowRegime (params N T D f))
    (hNP : N ≤ (params N T D f).P) (hP2 : (params N T D f).P ≤ 2 * N)
    (hP0 : 0 < (params N T D f).P)
    (hm1 : 1 ≤ (params N T D f).m) (ht1 : 1 ≤ (params N T D f).t)
    (hmtP : (params N T D f).m * (params N T D f).t ≤ (params N T D f).P)
    (hltt : (((params N T D f).ell * (params N T D f).t * (params N T D f).t : ℕ) : ℝ) ≤ K * T)
    (hlmt : (((params N T D f).ell * (params N T D f).m * (params N T D f).t : ℕ) : ℝ) ≤
      K * Real.log ((N : ℝ) + 2) * N)
    (dr : ℕ → ℕ) (hdr : ∀ i, dr i < (params N T D f).P)
    (mP : ℤ → BitVec (wordWidth b N)) (hS : StoredAs (storedList N T D f dr) mP) (y : ℕ)
    (hy : y < N) (ω' : Coins) :
    ∃ m, oexec N f mainHS.prog ω' ⌈(400 * K + 200) * Real.log ((N : ℝ) + 2) ^ 1 * (T : ℝ)⌉₊ 0 0
        (queryMemory (wordWidth b N) mP [(y : ℤ)]) = some m ∧
      decodeAnswer m = fnQuery N T D f dr y := by
  obtain ⟨hlen, g0, g1, g2, g3, g4, g5, ghash, gpair⟩ := storedList_rainbow N T D f dr hr
  set pr := params N T D f with hpr
  have hw : 0 < wordWidth b N := Nat.mul_pos (by omega) (by omega)
  set K' := ⌈K⌉₊ with hK'
  have hKK : K ≤ K' := Nat.le_ceil K
  have hLg := log_ge_one' N hN
  have hlog : Real.log ((N : ℝ) + 2) ≤ (N : ℝ) + 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < N + 2 by positivity); linarith
  have hT' : (T : ℝ) ≤ N := by exact_mod_cast hTN
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hK'0 : (0 : ℝ) ≤ K' := Nat.cast_nonneg _
  have n1 : pr.ell * pr.t * pr.t ≤ K' * N := by
    have : ((pr.ell * pr.t * pr.t : ℕ) : ℝ) ≤ ((K' * N : ℕ) : ℝ) := by
      rw [Nat.cast_mul K' N]
      exact hltt.trans (mul_le_mul hKK hT' (by positivity) hK'0)
    exact_mod_cast this
  have n2 : pr.ell * pr.m * pr.t ≤ K' * (N + 2) * N := by
    have : ((pr.ell * pr.m * pr.t : ℕ) : ℝ) ≤ ((K' * (N + 2) * N : ℕ) : ℝ) := by
      rw [show ((K' * (N + 2) * N : ℕ) : ℝ) = (K' : ℝ) * ((N : ℝ) + 2) * N by push_cast; ring]
      refine hlmt.trans (mul_le_mul (mul_le_mul hKK hlog (by linarith) hK'0) le_rfl hN0
        (by positivity))
    exact_mod_cast this
  have hBnd' := rbound K' N T pr.ell pr.m pr.t pr.P hP2 hm1 ht1 hTN n1 n2
  have hW := width_bound (105 + 6 * K') b N hb
  have hBndw : ((pr.P * pr.P + 2 * (pr.ell * pr.t) + 2 * (pr.ell * pr.m) + pr.ell + 100 : ℕ) : ℤ) <
      2 ^ ((wordWidth b N) - 1) := by
    have : pr.P * pr.P + 2 * (pr.ell * pr.t) + 2 * (pr.ell * pr.m) + pr.ell + 100 < 2 ^ ((wordWidth b N) - 1) :=
      lt_of_le_of_lt hBnd' hW
    exact_mod_cast this
  have hNP2 : N ≤ pr.P * pr.P := le_trans hNP (Nat.le_mul_of_pos_right _ hP0)
  let E : Env := ⟨N, f, ω'⟩
  set m0 := queryMemory (wordWidth b N) mP [(y : ℤ)] with hm0
  have qm := qm_cells hw _ mP hS [(y : ℤ)]
  have cell : ∀ a < (storedList N T D f dr).length,
      m0 ((a + 1 : ℕ) : ℤ) = iv (wordWidth b N) ((storedList N T D f dr).getD a 0) := by
    intro a ha; push_cast; exact qm.1 a ha
  have celly : m0 (((storedList N T D f dr).length + 1 : ℕ) : ℤ) = iv (wordWidth b N) (y : ℤ) := by
    push_cast; rw [hm0, qm.2]; simp
  let H : ℕ → ℕ → ℕ × ℕ := fun i j => if h : j < pr.t then hashes pr dr i ⟨j, h⟩ else (0, 0)
  have hhs : ∀ i, hsOf pr.t H i = hashes pr dr i := by
    intro i; funext j; simp [hsOf, H, j.isLt]
  have hHash : HashOK (St.init m0).e pr.t pr.ell H := by
    intro i j hi hj
    have hij : i * pr.t + j < pr.ell * pr.t := by
      have : i * pr.t + pr.t ≤ pr.ell * pr.t := by nlinarith
      omega
    obtain ⟨a1, a2⟩ := ghash i j hi hj
    constructor
    · show m0 ((7 + 2 * (i * pr.t + j) : ℕ) : ℤ) = _
      rw [show 7 + 2 * (i * pr.t + j) = (6 + 2 * (i * pr.t + j)) + 1 by ring,
        cell _ (by rw [hlen]; omega), a1]; simp [H, hj]
    · show m0 ((7 + 2 * (i * pr.t + j) + 1 : ℕ) : ℤ) = _
      rw [show 7 + 2 * (i * pr.t + j) + 1 = (6 + 2 * (i * pr.t + j) + 1) + 1 by ring,
        cell _ (by rw [hlen]; omega), a2]; simp [H, hj]
  have hTab : ∀ i < pr.ell, TabOK N pr.P pr.t pr.m E.f H (starts pr dr i) (tablePairs N f pr dr i) i
      (St.init m0).e (7 + 2 * (pr.ell * pr.t)) := by
    intro i hi
    refine ⟨length_tablePairs N f pr dr i, tablePairs_sorted N f pr dr i, ?_, ?_, ?_, ?_⟩
    · intro q hq
      have hmem := List.getElem_mem hq
      rw [mem_tablePairs] at hmem
      obtain ⟨u, hu⟩ := hmem
      rw [hu]
      dsimp only
      have hsu : starts pr dr i u < pr.P := hdr _
      exact ⟨⟨by positivity, by exact_mod_cast chainPt_lt pr.P hP0 _ _ _ hsu _⟩,
        ⟨by positivity, by exact_mod_cast hsu⟩⟩
    · intro e z hz
      simp only [candsOf, hhs] at hz
      exact (tablePairs_cands N f pr dr i e).1 z hz
    · intro e q hq hq1
      obtain ⟨z, hz, hz2⟩ := (tablePairs_cands N f pr dr i e).2 q hq hq1
      exact ⟨z, by simp only [candsOf, hhs]; exact hz, hz2⟩
    · intro q hq
      have hq' : q < pr.m := by rw [length_tablePairs] at hq; exact hq
      have hiq : i * pr.m + q < pr.ell * pr.m := by
        have : i * pr.m + pr.m ≤ pr.ell * pr.m := by nlinarith
        omega
      obtain ⟨p1, p2⟩ := gpair i q hi hq'
      constructor
      · show m0 ((7 + 2 * (pr.ell * pr.t) + 2 * (i * pr.m + q) : ℕ) : ℤ) = _
        rw [show 7 + 2 * (pr.ell * pr.t) + 2 * (i * pr.m + q) =
          (6 + 2 * (pr.ell * pr.t) + 2 * (i * pr.m + q)) + 1 by ring,
          cell _ (by rw [hlen]; omega), p1]
      · show m0 ((7 + 2 * (pr.ell * pr.t) + 2 * (i * pr.m + q) + 1 : ℕ) : ℤ) = _
        rw [show 7 + 2 * (pr.ell * pr.t) + 2 * (i * pr.m + q) + 1 =
          (6 + 2 * (pr.ell * pr.t) + 2 * (i * pr.m + q) + 1) + 1 by ring,
          cell _ (by rw [hlen]; omega), p2]
  have hH : ∀ i j, i < pr.ell → j < pr.t → (H i j).1 < pr.P ∧ (H i j).2 < pr.P := by
    intro i j _ hj; simp only [H, dif_pos hj, hashes]; exact ⟨hdr _, hdr _⟩
  have hyc : (St.init m0).e (7 + 2 * (pr.ell * pr.t) + 2 * (pr.ell * pr.m)) = iv (wordWidth b N) (y : ℤ) := by
    show m0 ((7 + 2 * (pr.ell * pr.t) + 2 * (pr.ell * pr.m) : ℕ) : ℤ) = _
    rw [show 7 + 2 * (pr.ell * pr.t) + 2 * (pr.ell * pr.m) = (storedList N T D f dr).length + 1 by
      rw [hlen]; ring]
    exact celly
  have e1 : (St.init m0).e 1 = iv (wordWidth b N) 1 := by
    show m0 ((0 + 1 : ℕ) : ℤ) = _; rw [cell 0 (by omega), g0]
  have e2 : (St.init m0).e 2 = iv (wordWidth b N) N := by
    show m0 ((1 + 1 : ℕ) : ℤ) = _; rw [cell 1 (by omega), g1]
  have e3 : (St.init m0).e 3 = iv (wordWidth b N) pr.P := by
    show m0 ((2 + 1 : ℕ) : ℤ) = _; rw [cell 2 (by omega), g2]
  have e4 : (St.init m0).e 4 = iv (wordWidth b N) pr.ell := by
    show m0 ((3 + 1 : ℕ) : ℤ) = _; rw [cell 3 (by omega), g3]
  have e5 : (St.init m0).e 5 = iv (wordWidth b N) pr.m := by
    show m0 ((4 + 1 : ℕ) : ℤ) = _; rw [cell 4 (by omega), g4]
  have e6 : (St.init m0).e 6 = iv (wordWidth b N) pr.t := by
    show m0 ((5 + 1 : ℕ) : ℤ) = _; rw [cell 5 (by omega), g5]
  have hR := main_rain hw E N pr.P pr.t pr.ell pr.m H _ hBndw (by omega) (by omega) (by omega)
    (by omega) hNP hP0 rfl hf hH (starts pr dr) (tablePairs N f pr dr) y hy (St.init m0) 0 _ rfl
    hHash hTab hyc e1 e2 e3 e4 e5 e6 _ (rho0 m0)
  obtain ⟨m', A', c', hpost, hrep, hrun⟩ := hR.run_le hw m0 (Rep.queryMemory (wordWidth b N) mP [(y : ℤ)])
  refine ⟨m', hrun _ ?_, ?_⟩
  · have hmle : pr.m ≤ 2 * N := le_trans (Nat.le_mul_of_pos_right _ ht1) (hmtP.trans hP2)
    have htb := time_bound K hK T pr.ell pr.t pr.m (Real.log ((N : ℝ) + 2)) hLg hT ht1 hltt
      (size_le_log pr.m N hN hmle)
    have h2 := Nat.le_ceil ((400 * K + 200) * Real.log ((N : ℝ) + 2) ^ 1 * T)
    have : tabCost pr.t pr.ell pr.m + 126 ≤
        ⌈(400 * K + 200) * Real.log ((N : ℝ) + 2) ^ 1 * T⌉₊ := by exact_mod_cast htb.trans h2
    generalize tabCost pr.t pr.ell pr.m = q at *
    generalize ⌈(400 * K + 200) * Real.log ((N : ℝ) + 2) ^ 1 * T⌉₊ = r at *
    omega
  · have hm0' : m' 0 = A'.e 0 := by simpa using hrep.2.2 0
    have hq : fnQuery N T D f dr y = tabFold N pr.P pr.t pr.m E.f (starts pr dr) H y pr.ell := by
      rw [fnQuery, if_pos hr, tabFold_eq]
      simp only [hhs]
      rfl
    have hNw : (N : ℤ) < 2 ^ (wordWidth b N - 1) := by
      have : N < 2 ^ (wordWidth b N - 1) :=
        lt_of_le_of_lt (le_trans hNP2 (by omega)) (lt_of_le_of_lt hBnd' hW)
      exact_mod_cast this
    apply decode_enc hw m' _ N hNw
    · intro x hx; rw [fnQuery, if_pos hr] at hx; exact rainbowQuery_lt N f pr dr y x hx
    · rw [hm0', hpost, hq]

theorem table_final (D : ℕ) (K : ℝ) (hK : 0 < K) (b N T : ℕ) (f : ℕ → ℕ) (hN : 1 ≤ N) (hT : 1 ≤ T)
    (hf : IsSelfMap N f) (hb : 2 * (105 + 6 * ⌈K⌉₊) + 3 ≤ b)
    (hr : ¬ rainbowRegime (params N T D f)) (dr : ℕ → ℕ)
    (mP : ℤ → BitVec (wordWidth b N)) (hS : StoredAs (storedList N T D f dr) mP) (y : ℕ)
    (hy : y < N) (ω' : Coins) :
    ∃ m, oexec N f mainHS.prog ω' ⌈(400 * K + 200) * Real.log ((N : ℝ) + 2) ^ 1 * (T : ℝ)⌉₊ 0 0
        (queryMemory (wordWidth b N) mP [(y : ℤ)]) = some m ∧
      decodeAnswer m = fnQuery N T D f dr y := by
  obtain ⟨hlen, g0, g1, gans⟩ := storedList_table N T D f dr hr
  have hw : 0 < wordWidth b N := Nat.mul_pos (by omega) (by omega)
  have hW := width_bound (105 + 6 * ⌈K⌉₊) b N hb
  have hB1 : N + 100 ≤ (105 + 6 * ⌈K⌉₊) * (N + 2) ^ 2 := by nlinarith
  have hBndw : ((N + 100 : ℕ) : ℤ) < 2 ^ (wordWidth b N - 1) := by
    have : N + 100 < 2 ^ (wordWidth b N - 1) := lt_of_le_of_lt hB1 hW
    exact_mod_cast this
  let E : Env := ⟨N, f, ω'⟩
  set m0 := queryMemory (wordWidth b N) mP [(y : ℤ)] with hm0
  have qm := qm_cells hw _ mP hS [(y : ℤ)]
  have cell : ∀ a < (storedList N T D f dr).length,
      m0 ((a + 1 : ℕ) : ℤ) = iv (wordWidth b N) ((storedList N T D f dr).getD a 0) := by
    intro a ha; push_cast; exact qm.1 a ha
  have hyc : (St.init m0).e (7 + N) = iv (wordWidth b N) (y : ℤ) := by
    show m0 ((7 + N : ℕ) : ℤ) = _
    rw [show 7 + N = (storedList N T D f dr).length + 1 by rw [hlen]; ring]
    push_cast; rw [hm0, qm.2]; simp
  have hac : (St.init m0).e (7 + y) = iv (wordWidth b N) (encAns (tableQuery N f y)) := by
    show m0 ((7 + y : ℕ) : ℤ) = _
    rw [show 7 + y = (6 + y) + 1 by ring, cell _ (by rw [hlen]; omega), gans y hy]
  have e1 : (St.init m0).e 1 = iv (wordWidth b N) 0 := by
    show m0 ((0 + 1 : ℕ) : ℤ) = _; rw [cell 0 (by omega), g0]
  have e2 : (St.init m0).e 2 = iv (wordWidth b N) N := by
    show m0 ((1 + 1 : ℕ) : ℤ) = _; rw [cell 1 (by omega), g1]
  have e3 : (St.init m0).e 3 = iv (wordWidth b N) ((storedList N T D f dr).getD 2 0) := by
    show m0 ((2 + 1 : ℕ) : ℤ) = _; rw [cell 2 (by omega)]
  have e4 : (St.init m0).e 4 = iv (wordWidth b N) ((storedList N T D f dr).getD 3 0) := by
    show m0 ((3 + 1 : ℕ) : ℤ) = _; rw [cell 3 (by omega)]
  have e5 : (St.init m0).e 5 = iv (wordWidth b N) ((storedList N T D f dr).getD 4 0) := by
    show m0 ((4 + 1 : ℕ) : ℤ) = _; rw [cell 4 (by omega)]
  have e6 : (St.init m0).e 6 = iv (wordWidth b N) ((storedList N T D f dr).getD 5 0) := by
    show m0 ((5 + 1 : ℕ) : ℤ) = _; rw [cell 5 (by omega)]
  have hR := main_table hw E N y _ _ _ _ (encAns (tableQuery N f y)) (N + 100) hBndw (by omega) hy
    (St.init m0) 0 _ rfl hyc hac e1 e2 e3 e4 e5 e6 _ (rho0 m0)
  obtain ⟨m', A', c', hpost, hrep, hrun⟩ :=
    hR.run_le hw m0 (Rep.queryMemory (wordWidth b N) mP [(y : ℤ)])
  refine ⟨m', hrun _ ?_, ?_⟩
  · have hLg := log_ge_one' N hN
    have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
    have h1 : ((119 : ℕ) : ℝ) ≤ (400 * K + 200) * Real.log ((N : ℝ) + 2) ^ 1 * T := by
      rw [pow_one]
      have : (1 : ℝ) ≤ Real.log ((N : ℝ) + 2) * T := by nlinarith
      have : (0 : ℝ) ≤ K * (Real.log ((N : ℝ) + 2) * T) := by positivity
      push_cast; nlinarith
    have h2 := Nat.le_ceil ((400 * K + 200) * Real.log ((N : ℝ) + 2) ^ 1 * T)
    have : 119 ≤ ⌈(400 * K + 200) * Real.log ((N : ℝ) + 2) ^ 1 * T⌉₊ := by
      exact_mod_cast h1.trans h2
    omega
  · have hm0' : m' 0 = A'.e 0 := by simpa using hrep.2.2 0
    have hNw : (N : ℤ) < 2 ^ (wordWidth b N - 1) := by push_cast at hBndw; omega
    apply decode_enc hw m' _ N hNw
    · intro x hx; rw [fnQuery, if_neg hr] at hx; exact tableQuery_lt N f y x hx
    · rw [hm0', hpost, fnQuery, if_neg hr]

end RS3_W4b

open MatroidSensOracle RecoveryStorage3SUM.Adaptive in
theorem solution (D : ℕ) (hD : 1 ≤ D) :
    ∃ (b₀ e : ℕ) (C : ℝ) (Q : List OInstr), 0 < C ∧ OCoinFree Q ∧
      ∀ b, b₀ ≤ b → ∀ (N T : ℕ) (f : ℕ → ℕ), 1 ≤ N → 1 ≤ T → T ≤ N → IsSelfMap N f →
        ∀ (dr : ℕ → ℕ), (∀ i, dr i < (RecoveryStorage3SUM.FN.params N T D f).P) →
        ∀ mP : ℤ → BitVec (wordWidth b N),
          RecoveryStorage3SUM.FN.StoredAs (RecoveryStorage3SUM.FN.storedList N T D f dr) mP →
        ∀ y < N, ∀ ω' : Coins, ∃ m,
          oexec N f Q ω' ⌈C * Real.log ((N : ℝ) + 2) ^ e * (T : ℝ)⌉₊ 0 0
              (queryMemory (wordWidth b N) mP [(y : ℤ)]) = some m ∧
            decodeAnswer m = RecoveryStorage3SUM.FN.fnQuery N T D f dr y := by
  obtain ⟨K, hK, hKb⟩ := RecoveryStorage3SUM.FN.fn_param_bounds D hD
  refine ⟨2 * (105 + 6 * ⌈K⌉₊) + 3, 1, 400 * K + 200, RS3_W4b.mainHS.prog, by positivity,
    RS3_RR.HS.prog_coinFree _ RS3_W4b.mainHS_coinFree, ?_⟩
  intro b hb N T f hN hT hTN hf dr hdr mP hS y hy ω'
  obtain ⟨hNP, hP2, hPp, -, -, hrain, -⟩ := hKb N T f hN hT hTN hf
  by_cases hr : RecoveryStorage3SUM.FN.rainbowRegime (RecoveryStorage3SUM.FN.params N T D f)
  · obtain ⟨hm1, ht1, -, hmtP, -, -, -, hltt, hlmt⟩ := hrain hr
    exact RS3_W4b.rain_final D K hK b N T f hN hT hTN hf hb hr hNP hP2 hPp.pos hm1 ht1 hmtP hltt
      hlmt dr hdr mP hS y hy ω'
  · exact RS3_W4b.table_final D K hK b N T f hN hT hf hb hr dr mP hS y hy ω'

