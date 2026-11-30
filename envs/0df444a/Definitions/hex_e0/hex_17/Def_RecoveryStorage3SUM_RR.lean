-- Prove2me | Definitions.hex_e0.hex_17.Def_RecoveryStorage3SUM_RR
-- name    : RecoveryStorage3SUM_RR
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T06:54:30.411232+00:00
-- url     : https://prove2.me/theorems/e0178344-fe41-4108-ab9a-b103c1821290
-- title:
--   Verified structured programming on the oracle word RAM
-- statement:
--   A verified structured programming layer for the word RAM with coins and an evaluation oracle. It provides a statement language with assignments, arithmetic, indirect memory access, coins and oracle calls, sequencing, conditionals and loops. Statements compile to machine instructions, and the compilation comes with a simulation theorem that has exact step counts. On top of this sit a no-aliasing layer of variables and arrays with Hoare-style run specifications, counted loops, signed comparisons, and word-arithmetic lemmas.
--
--   It is the common infrastructure for the machine-level proofs of Lemmas 2.1 and 2.3. The file contains supporting lemmas, since its role is to package verified program constructions.
-- source:
--   Carmel, Kosoburd, Krauthgamer, STOC 2027 submission #561, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/561.pdf

import Mathlib
import Definitions.hex_b6.hex_51.Def_RecoveryStorage3SUM_Adaptive_OracleMachine

section
set_option autoImplicit false

namespace RS3_RR

open MatroidSensOracle RecoveryStorage3SUM.Adaptive

structure Env where
  N : ℕ
  f : ℕ → ℕ
  ω : Coins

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

def oval (E : Env) {w : ℕ} (v : BitVec w) : BitVec w :=
  BitVec.ofNat w (if 0 ≤ v.toInt ∧ v.toInt < E.N then E.f v.toInt.toNat else 0)

noncomputable def cval (E : Env) {w : ℕ} (c : ℕ) (v : BitVec w) : BitVec w :=
  BitVec.ofNat w (draw (E.ω c) v.toNat)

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

def Op.dc : Op → ℕ
  | .coin _ _ => 1
  | _ => 0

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

theorem Reach.halts {E : Env} {w : ℕ} {P : List OInstr} {pc c pc' c' : ℕ}
    {m m' : ℤ → BitVec w} {k : ℕ} (h : Reach E P pc c m pc' c' m' k)
    (hh : P.getD pc' (.base .halt) = .base .halt) :
    ∀ T, k + 1 ≤ T → E.run P T pc c m = some m' := by
  intro T hT
  obtain ⟨j, rfl⟩ : ∃ j, T = k + (j + 1) := ⟨T - k - 1, by omega⟩
  rw [h]; exact oexec_halt E P j pc' c' m' hh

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

structure Cfg where
  j1 : ℤ
  j2 : ℤ
  hne : j1 ≠ j2

noncomputable def setJ (E : Env) {w : ℕ} (cfg : Cfg) (m : ℤ → BitVec w) : ℤ → BitVec w :=
  (Op.sub cfg.j2 cfg.j2 cfg.j1).run E 0 ((Op.sub cfg.j2 cfg.j1 cfg.j1).run E 0
    ((Op.one cfg.j1).run E 0 m))

theorem setJ_env (E E' : Env) {w : ℕ} (cfg : Cfg) (m : ℤ → BitVec w) : setJ E cfg m = setJ E' cfg m :=
  rfl

theorem setJ_ne (E : Env) {w : ℕ} (cfg : Cfg) (m : ℤ → BitVec w) (x : ℤ) (h1 : x ≠ cfg.j1)
    (h2 : x ≠ cfg.j2) : setJ E cfg m x = m x := by
  simp [setJ, Op.run, upd_eq, h1, h2]

inductive Stmt where
  | skip
  | op (o : Op)
  | seq (a b : Stmt)
  | ite (c : ℤ) (a b : Stmt)      
  | loop (c : ℤ) (body : Stmt)    

def jumpCode (cfg : Cfg) (target : ℕ) : List OInstr :=
  [.base (.one cfg.j1), .base (.sub cfg.j2 cfg.j1 cfg.j1), .base (.sub cfg.j2 cfg.j2 cfg.j1),
   .base (.bltz cfg.j2 target)]

def Stmt.size : Stmt → ℕ
  | .skip => 0
  | .op _ => 1
  | .seq a b => a.size + b.size
  | .ite _ a b => 1 + b.size + 4 + a.size
  | .loop _ body => 1 + 4 + body.size + 4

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

theorem Stmt.sim (cfg : Cfg) {E : Env} {w : ℕ} (hw : 0 < w)
    {s : Stmt} {m m' : ℤ → BitVec w} {c c' t : ℕ}
    (hex : Exec cfg E s m c t m' c') (P : List OInstr) (base : ℕ)
    (hP : Contains P base (s.code cfg base)) (fuel : ℕ) :
    oexec E.N E.f P E.ω (t + fuel) base c m =
      oexec E.N E.f P E.ω fuel (base + (s.code cfg base).length) c' m' := by
  rw [Stmt.code_length]; exact Stmt.reach cfg hw hex P base hP fuel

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
end

section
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

def bnatF (dst : ℤ) : ℕ → ℕ → Stmt
  | 0, _ => .op (.sub dst dst dst)
  | f + 1, n =>
    if n = 0 then .op (.sub dst dst dst)
    else if n % 2 = 0 then .seq (bnatF dst f (n / 2)) (.op (.add dst dst dst))
    else .seq (bnatF dst f (n / 2)) (.seq (.op (.add dst dst dst)) (.op (.add dst dst TONE)))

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

def St.nat {w : ℕ} (A : St w) (x : Fin NV) : ℕ := (A.v x).toInt.toNat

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
  | coin (x y : Fin NV)     
  | orc (x y : Fin NV)      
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

def Win (w k : ℕ) : Prop := 100 + 32 * k + 32 ≤ 2 ^ (w - 1)

def cA (t : Fin NA) : ℕ := (addrCode t 0).size + 1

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

def HS.prog (s : HS) : List OInstr := s.compile.prog hcfg

theorem HExec.run {w : ℕ} (hw : 0 < w) {E : Env} {s : HS} {A A' : St w} {c c' t : ℕ}
    (h : HExec E s A c t A' c') (m : ℤ → BitVec w) (hm : Rep m A) :
    ∃ m', Rep m' A' ∧ ∀ T, t + 1 ≤ T → oexec E.N E.f s.prog E.ω T 0 c m = some m' := by
  obtain ⟨m', E1, R⟩ := h.sim m hm
  exact ⟨m', R, Stmt.prog_run hcfg hw E1⟩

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

theorem HS.exec_prog (s : HS) (hs : s.EvalFree) {w : ℕ} (N : ℕ) (f : ℕ → ℕ)
    (ω : Coins) (t pc c : ℕ) (m : ℤ → BitVec w) :
    exec (s.prog.map unbase) ω t pc c m = oexec N f s.prog ω t pc c m :=
  Stmt.exec_prog hcfg _ (s.compile_evalFree hs) N f ω t pc c m

end RS3_RR
end

section
set_option autoImplicit false

namespace RS3_RR

open MatroidSensOracle RecoveryStorage3SUM.Adaptive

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

theorem toInt_iv {w : ℕ} {x : ℤ} (h1 : -(2 ^ w : ℤ) ≤ 2 * x) (h2 : 2 * x < 2 ^ w) :
    (iv w x).toInt = x := by
  simp only [iv, BitVec.toInt_ofInt]
  apply Int.bmod_eq_of_le_mul_two <;> push_cast <;> linarith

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

theorem sub_toInt_lt {w : ℕ} {x y : BitVec w} (hx : 0 ≤ x.toInt) (hy : 0 ≤ y.toInt) :
    (x - y).toInt < 0 ↔ x.toInt < y.toInt := by
  rw [toInt_sub_same_sign (by constructor <;> intro h <;> omega)]; omega

theorem toInt_add_one {w : ℕ} {x : BitVec w} {k : ℕ} (hx : x.toInt = k) (hk : (k : ℤ) + 1 < 2 ^ (w - 1)) :
    (x + 1).toInt = k + 1 := by
  rw [← iv_toInt x, hx, ← iv_one, ← iv_add]
  exact toInt_iv_nat (by positivity) hk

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

variable {w : ℕ} {E : Env}

def seqs : List HS → HS
  | [] => .skip
  | s :: r => .seq s (seqs r)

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

theorem Runs.step {s1 s2 : HS} {A A1 : St w} {c c1 t1 k2 : ℕ} {P : St w → ℕ → Prop}
    (h1 : HExec E s1 A c t1 A1 c1) (h2 : Runs E s2 A1 c1 k2 P) :
    Runs E (.seq s1 s2) A c (t1 + k2) P :=
  Runs.seq (Runs.prim h1) (fun _ _ h => h.1 ▸ h.2 ▸ h2)

theorem Runs.step' {s1 s2 : HS} {A A1 : St w} {c c1 t1 k2 k : ℕ} {P : St w → ℕ → Prop}
    (h1 : HExec E s1 A c t1 A1 c1) (h2 : Runs E s2 A1 c1 k2 P) (hk : t1 + k2 ≤ k) :
    Runs E (.seq s1 s2) A c k P :=
  (Runs.step h1 h2).mono hk (fun _ _ h => h)

theorem Runs.seq' {s1 s2 : HS} {A : St w} {c k1 k2 k : ℕ} {P1 P2 : St w → ℕ → Prop}
    (h1 : Runs E s1 A c k1 P1) (h2 : ∀ A1 c1, P1 A1 c1 → Runs E s2 A1 c1 k2 P2) (hk : k1 + k2 ≤ k) :
    Runs E (.seq s1 s2) A c k P2 :=
  (Runs.seq h1 h2).mono hk (fun _ _ h => h)

theorem Runs.skip (A : St w) (c : ℕ) : Runs E .skip A c 0 (fun B d => B = A ∧ d = c) :=
  Runs.prim (HExec.skip A c)

theorem Runs.done {A : St w} {c : ℕ} {P : St w → ℕ → Prop} (h : P A c) : Runs E .skip A c 0 P :=
  ⟨0, A, c, HExec.skip A c, h, le_rfl⟩

theorem Runs.run (hw : 0 < w) {s : HS} {A : St w} {c k : ℕ} {P : St w → ℕ → Prop}
    (h : Runs E s A c k P) (m : ℤ → BitVec w) (hm : Rep m A) :
    ∃ m' A' c', P A' c' ∧ Rep m' A' ∧ oexec E.N E.f s.prog E.ω (k + 1) 0 c m = some m' := by
  obtain ⟨t, A', c', E1, p, ht⟩ := h
  obtain ⟨m', R, H⟩ := E1.run hw m hm
  exact ⟨m', A', c', p, R, H _ (by omega)⟩

theorem Runs.run_exec (hw : 0 < w) {s : HS} (hs : s.EvalFree) {A : St w} {c k : ℕ}
    {P : St w → ℕ → Prop} (h : Runs E s A c k P) (m : ℤ → BitVec w) (hm : Rep m A) :
    ∃ m' A' c', P A' c' ∧ Rep m' A' ∧ exec (s.prog.map unbase) E.ω (k + 1) 0 c m = some m' := by
  obtain ⟨m', A', c', p, R, H⟩ := h.run hw m hm
  exact ⟨m', A', c', p, R, by rw [HS.exec_prog s hs E.N E.f]; exact H⟩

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

theorem hloop_count' (x : Fin NV) (body : HS) (N cost : ℕ) (Inv : ℕ → St w → ℕ → Prop)
    (hc : ∀ k A c, k ≤ N → Inv k A c → (A.v x).toInt = (k : ℤ) - N)
    (hstep : ∀ k, k < N → ∀ A c, Inv k A c → Runs E body A c cost (Inv (k + 1))) :
    ∀ A c, Inv 0 A c → Runs E (.loop x body) A c (N * (cost + 5) + 5) (Inv N) := by
  intro A c h
  have := hloop_count (E := E) x body N (fun _ => cost) Inv hc hstep A c h
  simpa [Finset.sum_const, Finset.card_range] using this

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

theorem cC_le (k : ℤ) : cC k ≤ 2 * Nat.log 2 k.natAbs + 7 := by
  unfold cC bconst
  split_ifs with h
  · have := bnat_size_le 0 k.toNat
    have e : k.toNat = k.natAbs := by omega
    simp only [Stmt.size]; rw [e] at this ⊢; omega
  · have := bnat_size_le 0 (-k).toNat
    have e : (-k).toNat = k.natAbs := by omega
    simp only [Stmt.size]; rw [e] at this ⊢; omega

theorem setc_toInt {k : ℤ} (h0 : 0 ≤ k) (h : k < 2 ^ (w - 1)) : (BitVec.ofInt w k).toInt = k :=
  toInt_iv_nat h0 h

def ltS (x y r d : Fin NV) : HS :=
  .ite x (.ite y (.seq (.sub d x y) (.ite d (.setc r (-1)) (.setc r 0))) (.setc r (-1)))
    (.ite y (.setc r 0) (.seq (.sub d x y) (.ite d (.setc r (-1)) (.setc r 0))))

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

def forLoop (i n cv one : Fin NV) (body : HS) : HS :=
  .seq (.setc one 1) (.seq (.setc i 0) (.seq (.sub cv i n)
    (.loop cv (.seq body (.seq (.add i i one) (.sub cv i n))))))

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

theorem draw_lt (u : unitInterval) {M : ℕ} (hM : 0 < M) : draw u M < M := by
  unfold draw; omega

theorem cval_toNat (E : Env) {w : ℕ} (c : ℕ) (v : BitVec w) (hv : 0 < v.toNat) :
    (cval E c v).toNat = draw (E.ω c) v.toNat ∧ draw (E.ω c) v.toNat < v.toNat := by
  have h1 := draw_lt (E.ω c) hv
  have h2 := v.isLt
  refine ⟨?_, h1⟩
  unfold cval; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem oval_toNat (E : Env) {w : ℕ} (v : BitVec w) (h0 : 0 ≤ v.toInt) (hN : v.toInt < E.N)
    (hf : E.f v.toInt.toNat < 2 ^ w) : (oval E v).toNat = E.f v.toInt.toNat := by
  unfold oval; rw [if_pos ⟨h0, hN⟩, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hf]

theorem Runs.run_le (hw : 0 < w) {s : HS} {A : St w} {c k : ℕ} {P : St w → ℕ → Prop}
    (h : Runs E s A c k P) (m : ℤ → BitVec w) (hm : Rep m A) :
    ∃ m' A' c', P A' c' ∧ Rep m' A' ∧
      ∀ T, k + 1 ≤ T → oexec E.N E.f s.prog E.ω T 0 c m = some m' := by
  obtain ⟨m', A', c', p, R, H⟩ := h.run hw m hm
  exact ⟨m', A', c', p, R, fun T hT => oexec_mono E _ _ _ _ _ _ H T hT⟩

end RS3_RR
end


