-- Prove2me | Definitions.hex_e8.hex_2b.Def_CMatch_TPA
-- name    : CMatch_TPA
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T13:38:50.701953+00:00
-- url     : https://prove2.me/theorems/e82b5860-7962-55ad-8d8a-0f3993699527
-- title:
--   Catalytic matching: initialization and top-level program
-- statement:
--   Computes the vertex count and all layout parameters, and runs Phase 1 (graph), Phase 1 (graph with dummies), Phase 2 and restorations; correctness of the top-level program. It is one unit of the machine-checked proof that maximum matching is in catalytic logspace with polynomial time (main theorem `maximum_matching_in_clp`). The proof works in a register language L1, which is compiled to the platform's catalytic Turing machine model. The algorithm combines compress-or-compute over catalyst blocks, Geelen's local search for maximum-rank evaluations of the Tutte matrix, and isolation via a threshold test on weighted determinants, all evaluated by a catalytic Berkowitz engine working modulo $2^K$.
-- source:
--   Agarwala–Mertz, Maximum Matching and Related Problems in Catalytic Logspace (mission resources), §3; implementation of the catalytic algorithm

import Definitions.hex_7a.hex_41.Def_CatalyticMatching_General_SearchRelations
import Definitions.hex_66.hex_3f.Def_CMatch_IF

section
namespace CatalyticMatching.Impl
variable {x : List Bool} {w : ℕ}
inductive SL where
  | mov (r a : Reg)
  | add (r a : Reg)
  | sub (r a : Reg)
  | shl (r : Reg)
  | inc (r : Reg)
  | clr (r : Reg)
  | mul (r a b : Reg)
abbrev slTb : ℕ := 500
def SL.dst : SL → Reg
  | .mov r _ => r
  | .add r _ => r
  | .sub r _ => r
  | .shl r => r
  | .inc r => r
  | .clr r => r
  | .mul r _ _ => r
def SL.val (f : Reg → ℕ) : SL → ℕ
  | .mov _ a => f a
  | .add r a => f r + f a
  | .sub r a => f r - f a
  | .shl r => 2 * f r
  | .inc r => f r + 1
  | .clr _ => 0
  | .mul _ a b => f a * f b
def SL.eval (i : SL) (f : Reg → ℕ) : Reg → ℕ := Function.update f i.dst (i.val f)
def SL.regs : SL → List Reg
  | .mov r a => [r, a]
  | .add r a => [r, a]
  | .sub r a => [r, a]
  | .shl r => [r]
  | .inc r => [r]
  | .clr r => [r]
  | .mul r a b => [r, a, b]
def SL.fits (w : ℕ) (f : Reg → ℕ) (i : SL) : Prop :=
  (∀ q ∈ i.regs, ¬ Scr slTb libScr q) ∧
  match i with
  | .mul _ a b => 2 * (f a * f b) < 2 ^ w
  | i => i.val f < 2 ^ w
def SL.prog (L : LibOps) : SL → Prog NR
  | .mov r a => .op (.mov r a)
  | .add r a => .op (.add r a)
  | .sub r a => .op (.sub r a)
  | .shl r => .op (.shl r)
  | .inc r => .op (.inc r)
  | .clr r => .op (.clr r)
  | .mul r a b => L.mul r a b slTb
def slEval : List SL → (Reg → ℕ) → (Reg → ℕ)
  | [], f => f
  | i :: l, f => slEval l (i.eval f)
def slFits (w : ℕ) : List SL → (Reg → ℕ) → Prop
  | [], _ => True
  | i :: l, f => i.fits w f ∧ slFits w l (i.eval f)
def slProg (L : LibOps) : List SL → Prog NR
  | [] => .skip
  | i :: l => .seq (i.prog L) (slProg L l)
def SLPost (x : List Bool) (w : ℕ) (g : Reg → ℕ) (s s' : St NR) : Prop :=
  (∀ q, ¬ Scr slTb libScr q → s'.reg q = g q) ∧ s'.cat = s.cat ∧ s'.out = s.out ∧
  RegOK w s' ∧ s'.ih ≤ x.length + 1 ∧ s'.ch ≤ s'.cat.length
theorem SL.ok (L : LibOps) (hL : LibOK L) (i : SL) (s : St NR) (f : Reg → ℕ)
    (hf : ∀ q, ¬ Scr slTb libScr q → s.reg q = f q) (hfit : i.fits w f) (hs : RegOK w s)
    (h1 : s.ih ≤ x.length + 1) (h2 : s.ch ≤ s.cat.length) :
    Terminates x w (i.prog L) s (SLPost x w (i.eval f) s) (20 * (w + 2)) := by
  have hpos : 1 ≤ 20 * (w + 2) := by omega
  obtain ⟨hregs, hv⟩ := hfit
  have upd : ∀ (r : Reg) (v : ℕ) q, ¬ Scr slTb libScr q →
      (setReg s r v).reg q = Function.update f r v q := by
    intro r v q hq
    by_cases h : q = r
    · subst h; simp
    · rw [setReg_reg_ne _ _ h, Function.update_of_ne h]; exact hf q hq
  have prim : ∀ (o : Op NR) (r : Reg) (v : ℕ), o.sem x w s = setReg s r v → v < 2 ^ w →
      Terminates x w (.op o) s (SLPost x w (Function.update f r v) s) (20 * (w + 2)) := by
    intro o r v ho hv'
    refine Terminates.op ⟨fun q hq => by rw [ho]; exact upd r v q hq, by rw [ho]; rfl,
      by rw [ho]; rfl, ?_, ?_, ?_⟩ hpos
    · rw [ho]; exact hs.setReg hv'
    · rw [ho]; exact h1
    · rw [ho]; exact h2
  cases i with
  | mov r a =>
    have ha := hf a (hregs a (by simp [SL.regs]))
    simp only [SL.val] at hv
    exact prim _ r (f a) (by simp [Op.sem, ha]) hv
  | add r a =>
    have ha := hf a (hregs a (by simp [SL.regs]))
    have hr := hf r (hregs r (by simp [SL.regs]))
    simp only [SL.val] at hv
    exact prim _ r (f r + f a) (by simp [Op.sem, ha, hr, Nat.mod_eq_of_lt hv]) hv
  | sub r a =>
    have ha := hf a (hregs a (by simp [SL.regs]))
    have hr := hf r (hregs r (by simp [SL.regs]))
    simp only [SL.val] at hv
    exact prim _ r (f r - f a) (by simp [Op.sem, ha, hr]) hv
  | shl r =>
    have hr := hf r (hregs r (by simp [SL.regs]))
    simp only [SL.val] at hv
    exact prim _ r (2 * f r) (by simp [Op.sem, hr, Nat.mod_eq_of_lt hv]) hv
  | inc r =>
    have hr := hf r (hregs r (by simp [SL.regs]))
    simp only [SL.val] at hv
    exact prim _ r (f r + 1) (by simp [Op.sem, hr, Nat.mod_eq_of_lt hv]) hv
  | clr r =>
    simp only [SL.val] at hv
    exact prim _ r 0 (by simp [Op.sem]) hv
  | mul r a b =>
    have hr' := hregs r (by simp [SL.regs])
    have ha' := hregs a (by simp [SL.regs])
    have hb' := hregs b (by simp [SL.regs])
    have ha := hf a ha'
    have hb := hf b hb'
    obtain ⟨s', t, he, ⟨hval, hfr, hok⟩, ht⟩ := hL.mul x w r a b slTb s (by norm_num) hr' ha' hb' hs
      (by rw [ha, hb]; exact hv)
    have hh := Exec.heads he h1 h2
    refine ⟨s', t, he, ⟨fun q hq => ?_, hfr.2.1, hfr.2.2, hok, hh.1, hh.2⟩, ht⟩
    by_cases hqr : q = r
    · subst hqr; simp [SL.eval, SL.dst, SL.val, hval, ha, hb]
    · rw [hfr.1 q (by rintro (h | h); exact hqr h; exact hq h)]
      simp [SL.eval, SL.dst, Function.update_of_ne hqr, hf q hq]
theorem slProg_ok (L : LibOps) (hL : LibOK L) : ∀ (l : List SL) (s : St NR) (f : Reg → ℕ),
    (∀ q, ¬ Scr slTb libScr q → s.reg q = f q) → slFits w l f → RegOK w s →
    s.ih ≤ x.length + 1 → s.ch ≤ s.cat.length →
    Terminates x w (slProg L l) s (SLPost x w (slEval l f) s) (l.length * (20 * (w + 2))) := by
  intro l
  induction l with
  | nil =>
    intro s f hf _ hs h1 h2
    exact Terminates.skip ⟨hf, rfl, rfl, hs, h1, h2⟩
  | cons i l ih =>
    intro s f hf hfit hs h1 h2
    have := Terminates.seq (F := SLPost x w (slEval l (i.eval f)) s)
      (SL.ok L hL i s f hf hfit.1 hs h1 h2) (fun s' hs' =>
      (ih s' (i.eval f) hs'.1 hfit.2 hs'.2.2.2.1 hs'.2.2.2.2.1 hs'.2.2.2.2.2).mono
        (fun s₂ hp => ⟨hp.1, hp.2.1.trans hs'.2.1, hp.2.2.1.trans hs'.2.2.1, hp.2.2.2⟩) le_rfl)
    refine this.mono (fun _ h => h) (by simp [List.length_cons]; ring_nf; omega)
end CatalyticMatching.Impl
end

section
namespace CatalyticMatching.Impl
variable {x : List Bool} {w : ℕ}
theorem setReg_setReg_same (s : St NR) (r : Reg) (u v : ℕ) :
    setReg (setReg s r u) r v = setReg s r v := by
  simp [setReg, Function.update_idem]
theorem setReg_comm (s : St NR) {r q : Reg} (h : r ≠ q) (u v : ℕ) :
    setReg (setReg s r u) q v = setReg (setReg s q v) r u := by
  simp [setReg, Function.update_comm h]
theorem st_ext {s t : St NR} (h1 : s.reg = t.reg) (h2 : s.ih = t.ih) (h3 : s.ch = t.ch)
    (h4 : s.cat = t.cat) (h5 : s.out = t.out) : s = t := by
  cases s; cases t; simp_all
def cntP (r : Reg) : Prog NR :=
  .seq (.op .inR) (.loop (.inSym (some true)) (.seq (.op (.inc r)) (.op .inR)))
theorem cnt_loop (r : Reg) (n : ℕ) (hx1 : ∀ k, k < n → x[k]? = some true)
    (hx2 : x[n]? = some false) (hn : n < 2 ^ w) :
    ∀ j k (s : St NR), k + j = n → s.ih = k + 1 → s.reg r = k →
      Exec x w (.loop (.inSym (some true)) (.seq (.op (.inc r)) (.op .inR))) s
        { setReg s r n with ih := n + 1 } (3 * j + 1) := by
  have hxl : n < x.length := by
    by_contra h; rw [List.getElem?_eq_none (by omega)] at hx2; simp at hx2
  intro j
  induction j with
  | zero =>
    intro k s hk hih hr
    have : ({ setReg s r n with ih := n + 1 } : St NR) = s := by
      cases s; simp only [setReg] at *; simp only [St.mk.injEq]
      refine ⟨?_, by omega, trivial, trivial, trivial⟩
      funext q; by_cases h : q = r
      · subst h; simp; omega
      · simp [Function.update_of_ne h]
    rw [this]
    obtain rfl : k = n := by omega
    exact .loopF (by simp [Cond.eval, inSymAt, hih, hx2])
  | succ j ih =>
    intro k s hk hih hr
    have hkn : k < n := by omega
    have h1 : Exec x w (.seq (.op (.inc r)) (.op .inR)) s (Op.sem x w .inR (Op.sem x w (.inc r) s)) 2 :=
      .seq (.op _ _) (.op _ _)
    set s1 := Op.sem x w .inR (Op.sem x w (.inc r) s) with hs1
    have e1 : s1.reg r = k + 1 := by
      simp [s1, Op.sem, setReg, hr, Nat.mod_eq_of_lt (show k + 1 < 2 ^ w by omega)]
    have e2 : s1.ih = k + 1 + 1 := by
      simp [s1, Op.sem, setReg, hih]; omega
    have h2 := ih (k + 1) s1 (by omega) e2 e1
    have := Exec.loopT (c := .inSym (some true)) (by simp [Cond.eval, inSymAt, hih, hx1 k hkn]) h1 h2
    have hfin : ({ setReg s1 r n with ih := n + 1 } : St NR) = { setReg s r n with ih := n + 1 } := by
      simp only [s1, Op.sem, setReg]
      simp [Function.update_idem]
    rw [hfin] at this
    simpa [show 2 + (3 * j + 1) + 1 = 3 * (j + 1) + 1 by ring] using this
theorem cnt_exec (r : Reg) (n : ℕ) (hx1 : ∀ k, k < n → x[k]? = some true)
    (hx2 : x[n]? = some false) (hn : n < 2 ^ w) (s : St NR) (hih : s.ih = 0) (hr : s.reg r = 0) :
    Exec x w (cntP r) s { setReg s r n with ih := n + 1 } (3 * n + 2) := by
  have hxl : n < x.length := by
    by_contra h; rw [List.getElem?_eq_none (by omega)] at hx2; simp at hx2
  have h1 := Exec.op (x := x) (w := w) Op.inR s
  have e : (Op.inR.sem x w s).ih = 0 + 1 := by simp [Op.sem, hih]
  have h2 := cnt_loop r n hx1 hx2 hn n 0 (Op.inR.sem x w s) (by omega) e (by simp [Op.sem, hr])
  have := Exec.seq h1 h2
  have hfin : ({ setReg (Op.inR.sem x w s) r n with ih := n + 1 } : St NR) =
      { setReg s r n with ih := n + 1 } := by simp [Op.sem, setReg]
  rw [hfin] at this
  simpa [cntP, show 1 + (3 * n + 1) = 3 * n + 2 by ring] using this
theorem size_half_succ {v : ℕ} (hv : 0 < v) : Nat.size (v / 2) + 1 = Nat.size v := by
  apply le_antisymm
  · exact size_half_lt hv
  · rw [Nat.size_le, pow_succ]
    have := Nat.lt_size_self (v / 2)
    omega
theorem size_eq_gLg (n : ℕ) : Nat.size (4 * n * n + 4 * n + 4) = gLg n := by
  unfold gLg
  apply le_antisymm
  · exact Nat.size_le.2 (Nat.lt_pow_succ_log_self (by norm_num) _)
  · exact Nat.lt_size.2 (Nat.pow_log_le_self 2 (by omega))
def lgP (T R : Reg) : Prog NR := .loop (.neg (.zero T)) (.seq (.op (.shr T)) (.op (.inc R)))
theorem lg_exec (T R : Reg) (hTR : T ≠ R) :
    ∀ v (s : St NR), s.reg T = v → s.reg R + Nat.size v < 2 ^ w →
      Exec x w (lgP T R) s (setReg (setReg s T 0) R (s.reg R + Nat.size v)) (3 * Nat.size v + 1) := by
  intro v
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    intro s hT hR
    rcases Nat.eq_zero_or_pos v with hv | hv
    · subst hv
      have : setReg (setReg s T 0) R (s.reg R + Nat.size 0) = s := by
        cases s; simp only [setReg, Nat.size_zero, Nat.add_zero, St.mk.injEq, and_true]
        funext q
        by_cases h1 : q = R
        · subst h1; simp
        · by_cases h2 : q = T
          · subst h2; simp [Function.update_of_ne h1]; exact hT.symm
          · simp [Function.update_of_ne h1, Function.update_of_ne h2]
      rw [this]; exact .loopF (by simp [Cond.eval, hT])
    · have h1 : Exec x w (.seq (.op (.shr T)) (.op (.inc R))) s
          (Op.sem x w (.inc R) (Op.sem x w (.shr T) s)) 2 := .seq (.op _ _) (.op _ _)
      have hsz := size_half_lt hv
      set s1 := Op.sem x w (.inc R) (Op.sem x w (.shr T) s) with hs1
      have hsize : Nat.size (v / 2) + 1 = Nat.size v := size_half_succ hv
      have e1 : s1.reg T = v / 2 := by
        simp [s1, Op.sem, setReg_reg_ne _ _ hTR, hT]
      have e2 : s1.reg R = s.reg R + 1 := by
        simp [s1, Op.sem, setReg_reg_ne _ _ hTR.symm, Nat.mod_eq_of_lt (show s.reg R + 1 < 2 ^ w by omega)]
      have h2 := ih (v / 2) (by omega) s1 e1 (by rw [e2]; omega)
      have := Exec.loopT (c := .neg (.zero T)) (by simp [Cond.eval, hT]; omega) h1 h2
      have hfin : setReg (setReg s1 T 0) R (s1.reg R + Nat.size (v / 2)) =
          setReg (setReg s T 0) R (s.reg R + Nat.size v) := by
        rw [e2, show s.reg R + 1 + Nat.size (v / 2) = s.reg R + Nat.size v by omega]
        simp only [s1, Op.sem]
        apply st_ext <;> try rfl
        funext q; simp only [setReg, Function.update_apply]; split_ifs <;> simp_all
      rw [hfin] at this
      simpa [lgP, show 2 + (3 * Nat.size (v / 2) + 1) + 1 = 3 * Nat.size v + 1 by omega] using this
def powP (P C : Reg) : Prog NR := .loop (.neg (.zero C)) (.seq (.op (.shl P)) (.op (.dec C)))
theorem pow_exec (P C : Reg) (hPC : P ≠ C) :
    ∀ c (s : St NR), s.reg C = c → s.reg P * 2 ^ c < 2 ^ w →
      Exec x w (powP P C) s (setReg (setReg s P (s.reg P * 2 ^ c)) C 0) (3 * c + 1) := by
  intro c
  induction c with
  | zero =>
    intro s hC _
    have : setReg (setReg s P (s.reg P * 2 ^ 0)) C 0 = s := by
      cases s; simp only [setReg, pow_zero, Nat.mul_one, St.mk.injEq, and_true]
      funext q
      by_cases h1 : q = C
      · subst h1; simp; exact hC.symm
      · by_cases h2 : q = P
        · subst h2; simp [Function.update_of_ne h1]
        · simp [Function.update_of_ne h1, Function.update_of_ne h2]
    rw [this]; exact .loopF (by simp [Cond.eval, hC])
  | succ c ih =>
    intro s hC hP
    have h1 : Exec x w (.seq (.op (.shl P)) (.op (.dec C))) s
        (Op.sem x w (.dec C) (Op.sem x w (.shl P) s)) 2 := .seq (.op _ _) (.op _ _)
    set s1 := Op.sem x w (.dec C) (Op.sem x w (.shl P) s) with hs1
    have hlt : 2 * s.reg P < 2 ^ w := by
      have : 2 * s.reg P ≤ s.reg P * 2 ^ (c + 1) := by
        rw [pow_succ]; nlinarith [Nat.one_le_two_pow (n := c)]
      omega
    have e1 : s1.reg C = c := by
      simp [s1, Op.sem, setReg_reg_ne _ _ hPC.symm, hC]
    have e2 : s1.reg P = 2 * s.reg P := by
      simp [s1, Op.sem, setReg_reg_ne _ _ hPC, Nat.mod_eq_of_lt hlt]
    have h2 := ih s1 e1 (by rw [e2, pow_succ] at *; nlinarith)
    have := Exec.loopT (c := .neg (.zero C)) (by simp [Cond.eval, hC]) h1 h2
    have hfin : setReg (setReg s1 P (s1.reg P * 2 ^ c)) C 0 =
        setReg (setReg s P (s.reg P * 2 ^ (c + 1))) C 0 := by
      rw [e2, show 2 * s.reg P * 2 ^ c = s.reg P * 2 ^ (c + 1) by ring]
      simp only [s1, Op.sem]
      apply st_ext <;> try rfl
      funext q; simp only [setReg, Function.update_apply]; split_ifs <;> simp_all
    rw [hfin] at this
    simpa [powP, show 2 + (3 * c + 1) + 1 = 3 * (c + 1) + 1 by ring] using this
end CatalyticMatching.Impl
end

section
namespace CatalyticMatching.Impl
variable {x : List Bool} {w : ℕ}
def T0 : Reg := rg 48
def T1 : Reg := rg 49
def T2 : Reg := rg 50
def T3 : Reg := rg 51
def T4 : Reg := rg 52
def T5 : Reg := rg 53
def T6 : Reg := rg 54
def T7 : Reg := rg 55
theorem rg_eq_rg_iff (a b : ℕ) : rg a = rg b ↔ a % 512 = b % 512 := by
  unfold rg; rw [Fin.mk.injEq]
theorem scr_rg_iff (tb k a : ℕ) : Scr tb k (rg a) ↔ tb ≤ a % 512 ∧ a % 512 < tb + k := by
  unfold Scr rg; rfl
def cA : List SL := [.mul T0 RN RN]
def cB : List SL := [.add T0 RN, .shl T0, .shl T0, .inc T0, .inc T0, .inc T0, .inc T0, .clr RLg]
def cC : List SL :=
  [.mov RN2 RN, .shl RN2, .mov RB RLg, .shl RB, .shl RB, .shl RB, .mov RY RN2, .inc RY, .inc RY,
   .mov T3 RLg, .add T3 RB, .clr T1, .inc T1, .mov T2 RB, .mov T4 RB, .shl T4, .add T4 RLg,
   .mov R4Lg RLg, .shl R4Lg, .shl R4Lg, .clr RRA]
def cD : List SL := [.mul RS RN2 RN2, .mul Rs RN2 T3, .mul T5 RN2 T4]
def cE : List SL := [.mul RBS RS RB, .inc Rs, .inc Rs, .inc T5, .inc T5, .mul T6 RN2 T1]
def cF : List SL := [.mul RRB RS RBS, .inc T6]
def cG : List SL := [.mul T7 Rs T6, .mov RRC RRB, .shl RRC, .mov REB RRC, .shl REB]
def cH : List SL := [.inc T7, .mov RK T5, .add RK T7]
def globP (L : LibOps) : Prog NR :=
  .seq (slProg L cA) (.seq (slProg L cB) (.seq (lgP T0 RLg) (.seq (slProg L cC) (.seq (slProg L cD)
    (.seq (powP T1 T2) (.seq (slProg L cE) (.seq (slProg L cF) (.seq (slProg L cG) (slProg L cH)))))))))
def ChPost (x : List Bool) (w : ℕ) (l : List SL) (s s' : St NR) : Prop :=
  (∀ q, ¬ Scr slTb libScr q → s'.reg q = slEval l s.reg q) ∧ s'.cat = s.cat ∧ s'.out = s.out ∧
  RegOK w s' ∧ HeadsOK x s'
theorem chunk_ok (L : LibOps) (hL : LibOK L) (l : List SL) (s : St NR) (hfit : slFits w l s.reg)
    (hs : RegOK w s) (hh : HeadsOK x s) :
    Terminates x w (slProg L l) s (ChPost x w l s) (l.length * (20 * (w + 2))) :=
  (slProg_ok L hL l s s.reg (fun _ _ => rfl) hfit hs hh.1 hh.2).mono
    (fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩) le_rfl
structure GBounds (n w B : ℕ) : Prop where
  hA : ∀ a, a ≤ B → a < 2 ^ w
  hM : ∀ a b, a ≤ B → b ≤ B → 2 * (a * b) < 2 ^ w
  hn1 : 1 ≤ n
  hlg1 : 1 ≤ gLg n
  hV : 4 * (n * n) + 4 * n + 4 ≤ B
  hlg : 17 * gLg n + 4 * n + 4 ≤ B
  hS : gS n ≤ B
  hB : gB n ≤ B
  hgs : gN2 n * (gLg n + gB n) + 2 ≤ B
  hP : 2 ^ gB n ≤ B
  hNP : gN2 n * 2 ^ gB n + 1 ≤ B
  hBS : gBS n ≤ B
  hK1 : gN2 n * (gLg n + 2 * gB n) + 2 ≤ B
  hK2 : gs n * (gN2 n * 2 ^ gB n + 1) + 1 ≤ B
  hK : gK n ≤ B
  hRB : 4 * (gS n * gBS n) ≤ B
theorem stageA (L : LibOps) (hL : LibOK L) {n B : ℕ} (hb : GBounds n w B) (s : St NR)
    (h0 : s.reg RN = n) (hs : RegOK w s) (hh : HeadsOK x s) :
    Terminates x w (slProg L cA) s (fun s' => (s'.reg RN = n ∧ s'.reg T0 = n * n) ∧
      s'.cat = s.cat ∧ s'.out = s.out ∧ RegOK w s' ∧ HeadsOK x s') (1 * (20 * (w + 2))) := by
  obtain ⟨hA, hM, hn1, hlg1, hV, hlg, hS, hB, hgs, hP, hNP, hBS, hK1, hK2, hK, hRB⟩ := hb
  have eN2 : gN2 n = 2 * n := rfl
  have eY : gY n = gN2 n + 2 := rfl
  have es : gs n = gN2 n * (gLg n + gB n) + 2 := rfl
  have eB : gB n = 8 * gLg n := rfl
  have eS : gS n = gN2 n * gN2 n := rfl
  have eBS : gBS n = gS n * gB n := rfl
  have eRB : gRB n = gS n * gBS n := rfl
  have eRC : gRC n = 2 * (gS n * gBS n) := rfl
  have eEB : gEB n = 4 * (gS n * gBS n) := rfl
  have eRA : gRA n = 0 := rfl
  have hw : w ≠ 0 := by
    intro h; subst h; have := hA 1 (by omega); simp at this
  have eK : gK n = (gN2 n * (gLg n + 2 * gB n) + 2) + (gs n * (gN2 n * 2 ^ gB n + 1) + 1) := rfl
  simp only [RN, RN2, RS, RLg, RB, RBS, RK, Rs, REB, RY, RRA, RRB, RRC, R4Lg, T0, T1, T2, T3, T4, T5, T6, T7] at h0 ⊢
  refine (chunk_ok L hL cA s ?_ hs hh).mono (fun s' h => ⟨?_, h.2⟩) le_rfl
  · simp only [cA, slFits, SL.fits, SL.regs, SL.val, SL.eval, SL.dst, Function.update_apply, rg_eq_rg_iff, scr_rg_iff, slTb, libScr, RN, RN2, RS, RLg, RB, RBS, RK, Rs, REB, RY, RRA, RRB, RRC, R4Lg, T0, T1, T2, T3, T4, T5, T6, T7, h0]
    norm_num
    repeat' apply And.intro
    all_goals first | (unfold Scr; decide) | exact hw | (apply hM <;> omega) | (apply hA; omega)
  · have hr := h.1
    simp only [scr_rg_iff, slTb, libScr] at hr
    refine ⟨?_, ?_⟩ <;>
    · rw [hr _ (by unfold Scr; decide)]
      simp [cA, slEval, SL.eval, SL.dst, SL.val, Function.update_apply, rg_eq_rg_iff, RN, RN2, RS, RLg, RB, RBS, RK, Rs, REB, RY, RRA, RRB, RRC, R4Lg, T0, T1, T2, T3, T4, T5, T6, T7, h0]
      try first | omega | ring
theorem stageB (L : LibOps) (hL : LibOK L) {n B : ℕ} (hb : GBounds n w B) (s : St NR)
    (h0 : s.reg RN = n) (h1 : s.reg T0 = n * n) (hs : RegOK w s) (hh : HeadsOK x s) :
    Terminates x w (slProg L cB) s (fun s' => (s'.reg RN = n ∧ s'.reg T0 = 4 * n * n + 4 * n + 4 ∧ s'.reg RLg = 0) ∧
      s'.cat = s.cat ∧ s'.out = s.out ∧ RegOK w s' ∧ HeadsOK x s') (8 * (20 * (w + 2))) := by
  obtain ⟨hA, hM, hn1, hlg1, hV, hlg, hS, hB, hgs, hP, hNP, hBS, hK1, hK2, hK, hRB⟩ := hb
  have eN2 : gN2 n = 2 * n := rfl
  have eY : gY n = gN2 n + 2 := rfl
  have es : gs n = gN2 n * (gLg n + gB n) + 2 := rfl
  have eB : gB n = 8 * gLg n := rfl
  have eS : gS n = gN2 n * gN2 n := rfl
  have eBS : gBS n = gS n * gB n := rfl
  have eRB : gRB n = gS n * gBS n := rfl
  have eRC : gRC n = 2 * (gS n * gBS n) := rfl
  have eEB : gEB n = 4 * (gS n * gBS n) := rfl
  have eRA : gRA n = 0 := rfl
  have hw : w ≠ 0 := by
    intro h; subst h; have := hA 1 (by omega); simp at this
  have eK : gK n = (gN2 n * (gLg n + 2 * gB n) + 2) + (gs n * (gN2 n * 2 ^ gB n + 1) + 1) := rfl
  simp only [RN, RN2, RS, RLg, RB, RBS, RK, Rs, REB, RY, RRA, RRB, RRC, R4Lg, T0, T1, T2, T3, T4, T5, T6, T7] at h0 h1 ⊢
  refine (chunk_ok L hL cB s ?_ hs hh).mono (fun s' h => ⟨?_, h.2⟩) le_rfl
  · simp only [cB, slFits, SL.fits, SL.regs, SL.val, SL.eval, SL.dst, Function.update_apply, rg_eq_rg_iff, scr_rg_iff, slTb, libScr, RN, RN2, RS, RLg, RB, RBS, RK, Rs, REB, RY, RRA, RRB, RRC, R4Lg, T0, T1, T2, T3, T4, T5, T6, T7, h0, h1]
    norm_num
    repeat' apply And.intro
    all_goals first | (unfold Scr; decide) | exact hw | (apply hM <;> omega) | (apply hA; omega)
  · have hr := h.1
    simp only [scr_rg_iff, slTb, libScr] at hr
    refine ⟨?_, ?_, ?_⟩ <;>
    · rw [hr _ (by unfold Scr; decide)]
      simp [cB, slEval, SL.eval, SL.dst, SL.val, Function.update_apply, rg_eq_rg_iff, RN, RN2, RS, RLg, RB, RBS, RK, Rs, REB, RY, RRA, RRB, RRC, R4Lg, T0, T1, T2, T3, T4, T5, T6, T7, h0, h1]
      try first | omega | ring
theorem stageC (L : LibOps) (hL : LibOK L) {n B : ℕ} (hb : GBounds n w B) (s : St NR)
    (h0 : s.reg RN = n) (h1 : s.reg RLg = gLg n) (hs : RegOK w s) (hh : HeadsOK x s) :
    Terminates x w (slProg L cC) s (fun s' => (s'.reg RN = n ∧ s'.reg RLg = gLg n ∧ s'.reg RN2 = gN2 n ∧ s'.reg RB = gB n ∧ s'.reg RY = gY n ∧ s'.reg T3 = gLg n + gB n ∧ s'.reg T1 = 1 ∧ s'.reg T2 = gB n ∧ s'.reg T4 = gLg n + 2 * gB n ∧ s'.reg R4Lg = 4 * gLg n ∧ s'.reg RRA = gRA n) ∧
      s'.cat = s.cat ∧ s'.out = s.out ∧ RegOK w s' ∧ HeadsOK x s') (21 * (20 * (w + 2))) := by
  obtain ⟨hA, hM, hn1, hlg1, hV, hlg, hS, hB, hgs, hP, hNP, hBS, hK1, hK2, hK, hRB⟩ := hb
  have eN2 : gN2 n = 2 * n := rfl
  have eY : gY n = gN2 n + 2 := rfl
  have es : gs n = gN2 n * (gLg n + gB n) + 2 := rfl
  have eB : gB n = 8 * gLg n := rfl
  have eS : gS n = gN2 n * gN2 n := rfl
  have eBS : gBS n = gS n * gB n := rfl
  have eRB : gRB n = gS n * gBS n := rfl
  have eRC : gRC n = 2 * (gS n * gBS n) := rfl
  have eEB : gEB n = 4 * (gS n * gBS n) := rfl
  have eRA : gRA n = 0 := rfl
  have hw : w ≠ 0 := by
    intro h; subst h; have := hA 1 (by omega); simp at this
  have eK : gK n = (gN2 n * (gLg n + 2 * gB n) + 2) + (gs n * (gN2 n * 2 ^ gB n + 1) + 1) := rfl
  simp only [RN, RN2, RS, RLg, RB, RBS, RK, Rs, REB, RY, RRA, RRB, RRC, R4Lg, T0, T1, T2, T3, T4, T5, T6, T7] at h0 h1 ⊢
  refine (chunk_ok L hL cC s ?_ hs hh).mono (fun s' h => ⟨?_, h.2⟩) le_rfl
  · simp only [cC, slFits, SL.fits, SL.regs, SL.val, SL.eval, SL.dst, Function.update_apply, rg_eq_rg_iff, scr_rg_iff, slTb, libScr, RN, RN2, RS, RLg, RB, RBS, RK, Rs, REB, RY, RRA, RRB, RRC, R4Lg, T0, T1, T2, T3, T4, T5, T6, T7, h0, h1]
    norm_num
    repeat' apply And.intro
    all_goals first | (unfold Scr; decide) | exact hw | (apply hM <;> omega) | (apply hA; omega)
  · have hr := h.1
    simp only [scr_rg_iff, slTb, libScr] at hr
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · rw [hr _ (by unfold Scr; decide)]
      simp [cC, slEval, SL.eval, SL.dst, SL.val, Function.update_apply, rg_eq_rg_iff, RN, RN2, RS, RLg, RB, RBS, RK, Rs, REB, RY, RRA, RRB, RRC, R4Lg, T0, T1, T2, T3, T4, T5, T6, T7, h0, h1]
      try first | omega | ring
theorem stageD (L : LibOps) (hL : LibOK L) {n B : ℕ} (hb : GBounds n w B) (s : St NR)
    (h0 : s.reg RN = n) (h1 : s.reg RLg = gLg n) (h2 : s.reg RN2 = gN2 n) (h3 : s.reg RB = gB n) (h4 : s.reg RY = gY n) (h5 : s.reg T3 = gLg n + gB n) (h6 : s.reg T1 = 1) (h7 : s.reg T2 = gB n) (h8 : s.reg T4 = gLg n + 2 * gB n) (h9 : s.reg R4Lg = 4 * gLg n) (h10 : s.reg RRA = gRA n) (hs : RegOK w s) (hh : HeadsOK x s) :
    Terminates x w (slProg L cD) s (fun s' => (s'.reg RN = n ∧ s'.reg RLg = gLg n ∧ s'.reg RN2 = gN2 n ∧ s'.reg RB = gB n ∧ s'.reg RY = gY n ∧ s'.reg T1 = 1 ∧ s'.reg T2 = gB n ∧ s'.reg R4Lg = 4 * gLg n ∧ s'.reg RRA = gRA n ∧ s'.reg RS = gS n ∧ s'.reg Rs = gN2 n * (gLg n + gB n) ∧ s'.reg T5 = gN2 n * (gLg n + 2 * gB n)) ∧
      s'.cat = s.cat ∧ s'.out = s.out ∧ RegOK w s' ∧ HeadsOK x s') (3 * (20 * (w + 2))) := by
  obtain ⟨hA, hM, hn1, hlg1, hV, hlg, hS, hB, hgs, hP, hNP, hBS, hK1, hK2, hK, hRB⟩ := hb
  have eN2 : gN2 n = 2 * n := rfl
  have eY : gY n = gN2 n + 2 := rfl
  have es : gs n = gN2 n * (gLg n + gB n) + 2 := rfl
  have eB : gB n = 8 * gLg n := rfl
  have eS : gS n = gN2 n * gN2 n := rfl
  have eBS : gBS n = gS n * gB n := rfl
  have eRB : gRB n = gS n * gBS n := rfl
  have eRC : gRC n = 2 * (gS n * gBS n) := rfl
  have eEB : gEB n = 4 * (gS n * gBS n) := rfl
  have eRA : gRA n = 0 := rfl
  have hw : w ≠ 0 := by
    intro h; subst h; have := hA 1 (by omega); simp at this
  have eK : gK n = (gN2 n * (gLg n + 2 * gB n) + 2) + (gs n * (gN2 n * 2 ^ gB n + 1) + 1) := rfl
  simp only [RN, RN2, RS, RLg, RB, RBS, RK, Rs, REB, RY, RRA, RRB, RRC, R4Lg, T0, T1, T2, T3, T4, T5, T6, T7] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 ⊢
  refine (chunk_ok L hL cD s ?_ hs hh).mono (fun s' h => ⟨?_, h.2⟩) le_rfl
  · simp only [cD, slFits, SL.fits, SL.regs, SL.val, SL.eval, SL.dst, Function.update_apply, rg_eq_rg_iff, scr_rg_iff, slTb, libScr, RN, RN2, RS, RLg, RB, RBS, RK, Rs, REB, RY, RRA, RRB, RRC, R4Lg, T0, T1, T2, T3, T4, T5, T6, T7, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    norm_num
    repeat' apply And.intro
    all_goals first | (unfold Scr; decide) | exact hw | (apply hM <;> omega) | (apply hA; omega)
  · have hr := h.1
    simp only [scr_rg_iff, slTb, libScr] at hr
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · rw [hr _ (by unfold Scr; decide)]
      simp [cD, slEval, SL.eval, SL.dst, SL.val, Function.update_apply, rg_eq_rg_iff, RN, RN2, RS, RLg, RB, RBS, RK, Rs, REB, RY, RRA, RRB, RRC, R4Lg, T0, T1, T2, T3, T4, T5, T6, T7, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
      try first | omega | ring
theorem stageE (L : LibOps) (hL : LibOK L) {n B : ℕ} (hb : GBounds n w B) (s : St NR)
    (h0 : s.reg RN = n) (h1 : s.reg RLg = gLg n) (h2 : s.reg RN2 = gN2 n) (h3 : s.reg RB = gB n) (h4 : s.reg RY = gY n) (h5 : s.reg T1 = 2 ^ gB n) (h6 : s.reg R4Lg = 4 * gLg n) (h7 : s.reg RRA = gRA n) (h8 : s.reg RS = gS n) (h9 : s.reg Rs = gN2 n * (gLg n + gB n)) (h10 : s.reg T5 = gN2 n * (gLg n + 2 * gB n)) (hs : RegOK w s) (hh : HeadsOK x s) :
    Terminates x w (slProg L cE) s (fun s' => (s'.reg RN = n ∧ s'.reg RLg = gLg n ∧ s'.reg RN2 = gN2 n ∧ s'.reg RB = gB n ∧ s'.reg RY = gY n ∧ s'.reg R4Lg = 4 * gLg n ∧ s'.reg RRA = gRA n ∧ s'.reg RS = gS n ∧ s'.reg Rs = gs n ∧ s'.reg T5 = gN2 n * (gLg n + 2 * gB n) + 2 ∧ s'.reg RBS = gBS n ∧ s'.reg T6 = gN2 n * 2 ^ gB n) ∧
      s'.cat = s.cat ∧ s'.out = s.out ∧ RegOK w s' ∧ HeadsOK x s') (6 * (20 * (w + 2))) := by
  obtain ⟨hA, hM, hn1, hlg1, hV, hlg, hS, hB, hgs, hP, hNP, hBS, hK1, hK2, hK, hRB⟩ := hb
  have eN2 : gN2 n = 2 * n := rfl
  have eY : gY n = gN2 n + 2 := rfl
  have es : gs n = gN2 n * (gLg n + gB n) + 2 := rfl
  have eB : gB n = 8 * gLg n := rfl
  have eS : gS n = gN2 n * gN2 n := rfl
  have eBS : gBS n = gS n * gB n := rfl
  have eRB : gRB n = gS n * gBS n := rfl
  have eRC : gRC n = 2 * (gS n * gBS n) := rfl
  have eEB : gEB n = 4 * (gS n * gBS n) := rfl
  have eRA : gRA n = 0 := rfl
  have hw : w ≠ 0 := by
    intro h; subst h; have := hA 1 (by omega); simp at this
  have eK : gK n = (gN2 n * (gLg n + 2 * gB n) + 2) + (gs n * (gN2 n * 2 ^ gB n + 1) + 1) := rfl
  simp only [RN, RN2, RS, RLg, RB, RBS, RK, Rs, REB, RY, RRA, RRB, RRC, R4Lg, T0, T1, T2, T3, T4, T5, T6, T7] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 ⊢
  refine (chunk_ok L hL cE s ?_ hs hh).mono (fun s' h => ⟨?_, h.2⟩) le_rfl
  · simp only [cE, slFits, SL.fits, SL.regs, SL.val, SL.eval, SL.dst, Function.update_apply, rg_eq_rg_iff, scr_rg_iff, slTb, libScr, RN, RN2, RS, RLg, RB, RBS, RK, Rs, REB, RY, RRA, RRB, RRC, R4Lg, T0, T1, T2, T3, T4, T5, T6, T7, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    norm_num
    repeat' apply And.intro
    all_goals first | (unfold Scr; decide) | exact hw | (apply hM <;> omega) | (apply hA; omega)
  · have hr := h.1
    simp only [scr_rg_iff, slTb, libScr] at hr
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · rw [hr _ (by unfold Scr; decide)]
      simp [cE, slEval, SL.eval, SL.dst, SL.val, Function.update_apply, rg_eq_rg_iff, RN, RN2, RS, RLg, RB, RBS, RK, Rs, REB, RY, RRA, RRB, RRC, R4Lg, T0, T1, T2, T3, T4, T5, T6, T7, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
      try first | omega | ring
theorem stageF (L : LibOps) (hL : LibOK L) {n B : ℕ} (hb : GBounds n w B) (s : St NR)
    (h0 : s.reg RN = n) (h1 : s.reg RLg = gLg n) (h2 : s.reg RN2 = gN2 n) (h3 : s.reg RB = gB n) (h4 : s.reg RY = gY n) (h5 : s.reg R4Lg = 4 * gLg n) (h6 : s.reg RRA = gRA n) (h7 : s.reg RS = gS n) (h8 : s.reg Rs = gs n) (h9 : s.reg T5 = gN2 n * (gLg n + 2 * gB n) + 2) (h10 : s.reg RBS = gBS n) (h11 : s.reg T6 = gN2 n * 2 ^ gB n) (hs : RegOK w s) (hh : HeadsOK x s) :
    Terminates x w (slProg L cF) s (fun s' => (s'.reg RN = n ∧ s'.reg RLg = gLg n ∧ s'.reg RN2 = gN2 n ∧ s'.reg RB = gB n ∧ s'.reg RY = gY n ∧ s'.reg R4Lg = 4 * gLg n ∧ s'.reg RRA = gRA n ∧ s'.reg RS = gS n ∧ s'.reg Rs = gs n ∧ s'.reg T5 = gN2 n * (gLg n + 2 * gB n) + 2 ∧ s'.reg RBS = gBS n ∧ s'.reg T6 = gN2 n * 2 ^ gB n + 1 ∧ s'.reg RRB = gRB n) ∧
      s'.cat = s.cat ∧ s'.out = s.out ∧ RegOK w s' ∧ HeadsOK x s') (2 * (20 * (w + 2))) := by
  obtain ⟨hA, hM, hn1, hlg1, hV, hlg, hS, hB, hgs, hP, hNP, hBS, hK1, hK2, hK, hRB⟩ := hb
  have eN2 : gN2 n = 2 * n := rfl
  have eY : gY n = gN2 n + 2 := rfl
  have es : gs n = gN2 n * (gLg n + gB n) + 2 := rfl
  have eB : gB n = 8 * gLg n := rfl
  have eS : gS n = gN2 n * gN2 n := rfl
  have eBS : gBS n = gS n * gB n := rfl
  have eRB : gRB n = gS n * gBS n := rfl
  have eRC : gRC n = 2 * (gS n * gBS n) := rfl
  have eEB : gEB n = 4 * (gS n * gBS n) := rfl
  have eRA : gRA n = 0 := rfl
  have hw : w ≠ 0 := by
    intro h; subst h; have := hA 1 (by omega); simp at this
  have eK : gK n = (gN2 n * (gLg n + 2 * gB n) + 2) + (gs n * (gN2 n * 2 ^ gB n + 1) + 1) := rfl
  simp only [RN, RN2, RS, RLg, RB, RBS, RK, Rs, REB, RY, RRA, RRB, RRC, R4Lg, T0, T1, T2, T3, T4, T5, T6, T7] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 ⊢
  refine (chunk_ok L hL cF s ?_ hs hh).mono (fun s' h => ⟨?_, h.2⟩) le_rfl
  · simp only [cF, slFits, SL.fits, SL.regs, SL.val, SL.eval, SL.dst, Function.update_apply, rg_eq_rg_iff, scr_rg_iff, slTb, libScr, RN, RN2, RS, RLg, RB, RBS, RK, Rs, REB, RY, RRA, RRB, RRC, R4Lg, T0, T1, T2, T3, T4, T5, T6, T7, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
    norm_num
    repeat' apply And.intro
    all_goals first | (unfold Scr; decide) | exact hw | (apply hM <;> omega) | (apply hA; omega)
  · have hr := h.1
    simp only [scr_rg_iff, slTb, libScr] at hr
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · rw [hr _ (by unfold Scr; decide)]
      simp [cF, slEval, SL.eval, SL.dst, SL.val, Function.update_apply, rg_eq_rg_iff, RN, RN2, RS, RLg, RB, RBS, RK, Rs, REB, RY, RRA, RRB, RRC, R4Lg, T0, T1, T2, T3, T4, T5, T6, T7, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
      try first | omega | ring
theorem stageG (L : LibOps) (hL : LibOK L) {n B : ℕ} (hb : GBounds n w B) (s : St NR)
    (h0 : s.reg RN = n) (h1 : s.reg RLg = gLg n) (h2 : s.reg RN2 = gN2 n) (h3 : s.reg RB = gB n) (h4 : s.reg RY = gY n) (h5 : s.reg R4Lg = 4 * gLg n) (h6 : s.reg RRA = gRA n) (h7 : s.reg RS = gS n) (h8 : s.reg Rs = gs n) (h9 : s.reg T5 = gN2 n * (gLg n + 2 * gB n) + 2) (h10 : s.reg RBS = gBS n) (h11 : s.reg T6 = gN2 n * 2 ^ gB n + 1) (h12 : s.reg RRB = gRB n) (hs : RegOK w s) (hh : HeadsOK x s) :
    Terminates x w (slProg L cG) s (fun s' => (s'.reg RN = n ∧ s'.reg RLg = gLg n ∧ s'.reg RN2 = gN2 n ∧ s'.reg RB = gB n ∧ s'.reg RY = gY n ∧ s'.reg R4Lg = 4 * gLg n ∧ s'.reg RRA = gRA n ∧ s'.reg RS = gS n ∧ s'.reg Rs = gs n ∧ s'.reg T5 = gN2 n * (gLg n + 2 * gB n) + 2 ∧ s'.reg RBS = gBS n ∧ s'.reg RRB = gRB n ∧ s'.reg T7 = gs n * (gN2 n * 2 ^ gB n + 1) ∧ s'.reg RRC = gRC n ∧ s'.reg REB = gEB n) ∧
      s'.cat = s.cat ∧ s'.out = s.out ∧ RegOK w s' ∧ HeadsOK x s') (5 * (20 * (w + 2))) := by
  obtain ⟨hA, hM, hn1, hlg1, hV, hlg, hS, hB, hgs, hP, hNP, hBS, hK1, hK2, hK, hRB⟩ := hb
  have eN2 : gN2 n = 2 * n := rfl
  have eY : gY n = gN2 n + 2 := rfl
  have es : gs n = gN2 n * (gLg n + gB n) + 2 := rfl
  have eB : gB n = 8 * gLg n := rfl
  have eS : gS n = gN2 n * gN2 n := rfl
  have eBS : gBS n = gS n * gB n := rfl
  have eRB : gRB n = gS n * gBS n := rfl
  have eRC : gRC n = 2 * (gS n * gBS n) := rfl
  have eEB : gEB n = 4 * (gS n * gBS n) := rfl
  have eRA : gRA n = 0 := rfl
  have hw : w ≠ 0 := by
    intro h; subst h; have := hA 1 (by omega); simp at this
  have eK : gK n = (gN2 n * (gLg n + 2 * gB n) + 2) + (gs n * (gN2 n * 2 ^ gB n + 1) + 1) := rfl
  simp only [RN, RN2, RS, RLg, RB, RBS, RK, Rs, REB, RY, RRA, RRB, RRC, R4Lg, T0, T1, T2, T3, T4, T5, T6, T7] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 ⊢
  refine (chunk_ok L hL cG s ?_ hs hh).mono (fun s' h => ⟨?_, h.2⟩) le_rfl
  · simp only [cG, slFits, SL.fits, SL.regs, SL.val, SL.eval, SL.dst, Function.update_apply, rg_eq_rg_iff, scr_rg_iff, slTb, libScr, RN, RN2, RS, RLg, RB, RBS, RK, Rs, REB, RY, RRA, RRB, RRC, R4Lg, T0, T1, T2, T3, T4, T5, T6, T7, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]
    norm_num
    repeat' apply And.intro
    all_goals first | (unfold Scr; decide) | exact hw | (apply hM <;> omega) | (apply hA; omega)
  · have hr := h.1
    simp only [scr_rg_iff, slTb, libScr] at hr
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · rw [hr _ (by unfold Scr; decide)]
      simp [cG, slEval, SL.eval, SL.dst, SL.val, Function.update_apply, rg_eq_rg_iff, RN, RN2, RS, RLg, RB, RBS, RK, Rs, REB, RY, RRA, RRB, RRC, R4Lg, T0, T1, T2, T3, T4, T5, T6, T7, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]
      try first | omega | ring
theorem stageH (L : LibOps) (hL : LibOK L) {n B : ℕ} (hb : GBounds n w B) (s : St NR)
    (h0 : s.reg RN = n) (h1 : s.reg RLg = gLg n) (h2 : s.reg RN2 = gN2 n) (h3 : s.reg RB = gB n) (h4 : s.reg RY = gY n) (h5 : s.reg R4Lg = 4 * gLg n) (h6 : s.reg RRA = gRA n) (h7 : s.reg RS = gS n) (h8 : s.reg Rs = gs n) (h9 : s.reg T5 = gN2 n * (gLg n + 2 * gB n) + 2) (h10 : s.reg RBS = gBS n) (h11 : s.reg RRB = gRB n) (h12 : s.reg T7 = gs n * (gN2 n * 2 ^ gB n + 1)) (h13 : s.reg RRC = gRC n) (h14 : s.reg REB = gEB n) (hs : RegOK w s) (hh : HeadsOK x s) :
    Terminates x w (slProg L cH) s (fun s' => (s'.reg RN = n ∧ s'.reg RLg = gLg n ∧ s'.reg RN2 = gN2 n ∧ s'.reg RB = gB n ∧ s'.reg RY = gY n ∧ s'.reg R4Lg = 4 * gLg n ∧ s'.reg RRA = gRA n ∧ s'.reg RS = gS n ∧ s'.reg Rs = gs n ∧ s'.reg RBS = gBS n ∧ s'.reg RRB = gRB n ∧ s'.reg RRC = gRC n ∧ s'.reg REB = gEB n ∧ s'.reg RK = gK n) ∧
      s'.cat = s.cat ∧ s'.out = s.out ∧ RegOK w s' ∧ HeadsOK x s') (3 * (20 * (w + 2))) := by
  obtain ⟨hA, hM, hn1, hlg1, hV, hlg, hS, hB, hgs, hP, hNP, hBS, hK1, hK2, hK, hRB⟩ := hb
  have eN2 : gN2 n = 2 * n := rfl
  have eY : gY n = gN2 n + 2 := rfl
  have es : gs n = gN2 n * (gLg n + gB n) + 2 := rfl
  have eB : gB n = 8 * gLg n := rfl
  have eS : gS n = gN2 n * gN2 n := rfl
  have eBS : gBS n = gS n * gB n := rfl
  have eRB : gRB n = gS n * gBS n := rfl
  have eRC : gRC n = 2 * (gS n * gBS n) := rfl
  have eEB : gEB n = 4 * (gS n * gBS n) := rfl
  have eRA : gRA n = 0 := rfl
  have hw : w ≠ 0 := by
    intro h; subst h; have := hA 1 (by omega); simp at this
  have eK : gK n = (gN2 n * (gLg n + 2 * gB n) + 2) + (gs n * (gN2 n * 2 ^ gB n + 1) + 1) := rfl
  simp only [RN, RN2, RS, RLg, RB, RBS, RK, Rs, REB, RY, RRA, RRB, RRC, R4Lg, T0, T1, T2, T3, T4, T5, T6, T7] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 ⊢
  refine (chunk_ok L hL cH s ?_ hs hh).mono (fun s' h => ⟨?_, h.2⟩) le_rfl
  · simp only [cH, slFits, SL.fits, SL.regs, SL.val, SL.eval, SL.dst, Function.update_apply, rg_eq_rg_iff, scr_rg_iff, slTb, libScr, RN, RN2, RS, RLg, RB, RBS, RK, Rs, REB, RY, RRA, RRB, RRC, R4Lg, T0, T1, T2, T3, T4, T5, T6, T7, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]
    norm_num
    repeat' apply And.intro
    all_goals first | (unfold Scr; decide) | exact hw | (apply hM <;> omega) | (apply hA; omega)
  · have hr := h.1
    simp only [scr_rg_iff, slTb, libScr] at hr
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · rw [hr _ (by unfold Scr; decide)]
      simp [cH, slEval, SL.eval, SL.dst, SL.val, Function.update_apply, rg_eq_rg_iff, RN, RN2, RS, RLg, RB, RBS, RK, Rs, REB, RY, RRA, RRB, RRC, R4Lg, T0, T1, T2, T3, T4, T5, T6, T7, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]
      try first | omega | ring
end CatalyticMatching.Impl
namespace CatalyticMatching.Impl
variable {x : List Bool} {w : ℕ}
def GPost (x : List Bool) (w n : ℕ) (s0 s : St NR) : Prop :=
  Globals n s ∧ s.cat = s0.cat ∧ s.out = s0.out ∧ RegOK w s ∧ HeadsOK x s
def globCost (w n : ℕ) : ℕ := 49 * (20 * (w + 2)) + (3 * gLg n + 1) + (3 * gB n + 1)
theorem glob_ok (L : LibOps) (hL : LibOK L) {n B : ℕ} (hb : GBounds n w B) (s0 : St NR)
    (h0 : s0.reg RN = n) (hs : RegOK w s0) (hh : HeadsOK x s0) :
    Terminates x w (globP L) s0 (GPost x w n s0) (globCost w n) := by
  have hA := hb.hA
  have hlgw : gLg n < 2 ^ w := hA _ (by have := hb.hlg; omega)
  have hpw : 1 * 2 ^ gB n < 2 ^ w := by simpa using hA _ hb.hP
  unfold globP globCost
  refine Terminates.mono (B := (1 * (20 * (w + 2)) + (8 * (20 * (w + 2)) + ((3 * gLg n + 1) + (21 * (20 * (w + 2)) + (3 * (20 * (w + 2)) + ((3 * gB n + 1) + (6 * (20 * (w + 2)) + (2 * (20 * (w + 2)) + (5 * (20 * (w + 2)) + 3 * (20 * (w + 2))))))))))))
    (Terminates.seq (stageA L hL hb s0 h0 hs hh) fun s1 h1 => ?_) (fun _ h => h) (by omega)
  obtain ⟨⟨a0, a1⟩, c1, o1, r1, k1⟩ := h1
  refine Terminates.seq (stageB L hL hb s1 a0 a1 r1 k1) fun s2 h2 => ?_
  obtain ⟨⟨b0, b1, b2⟩, c2, o2, r2, k2⟩ := h2
  have hV : s2.reg T0 = 4 * n * n + 4 * n + 4 := b1
  have e3 := lg_exec (x := x) (w := w) T0 RLg (by unfold T0 RLg; decide) _ s2 hV
    (by rw [b2, size_eq_gLg]; simpa using hlgw)
  rw [b2, size_eq_gLg, Nat.zero_add] at e3
  set s3 := setReg (setReg s2 T0 0) RLg (gLg n) with hs3
  have r3 : RegOK w s3 := (r2.setReg (Nat.pos_of_ne_zero (by positivity))).setReg hlgw
  have k3 : HeadsOK x s3 := k2
  have d0 : s3.reg RN = n := by
    rw [hs3, setReg_reg_ne _ _ (by unfold RN RLg; decide), setReg_reg_ne _ _ (by unfold RN T0; decide)]; exact b0
  have d1 : s3.reg RLg = gLg n := by rw [hs3]; simp
  refine Terminates.seq (Terminates.ofExec e3 (show (fun s => s = s3) s3 from rfl)) fun s3' hs3' => ?_
  subst hs3'
  refine Terminates.seq (stageC L hL hb s3 d0 d1 r3 k3) fun s4 h4 => ?_
  obtain ⟨⟨f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10⟩, c4, o4, r4, k4⟩ := h4
  refine Terminates.seq (stageD L hL hb s4 f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 r4 k4) fun s5 h5 => ?_
  obtain ⟨⟨g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11⟩, c5, o5, r5, k5⟩ := h5
  have e6 := pow_exec (x := x) (w := w) T1 T2 (by unfold T1 T2; decide) _ s5 g6 (by rw [g5]; exact hpw)
  rw [g5, Nat.one_mul] at e6
  set s6 := setReg (setReg s5 T1 (2 ^ gB n)) T2 0 with hs6
  have r6 : RegOK w s6 := (r5.setReg (by simpa using hpw)).setReg (Nat.pos_of_ne_zero (by positivity))
  have k6 : HeadsOK x s6 := k5
  have tr : ∀ q : Reg, q ≠ T1 → q ≠ T2 → s6.reg q = s5.reg q := by
    intro q h1 h2; rw [hs6, setReg_reg_ne _ _ h2, setReg_reg_ne _ _ h1]
  have m1 : s6.reg T1 = 2 ^ gB n := by
    rw [hs6, setReg_reg_ne _ _ (by unfold T1 T2; decide)]; simp
  refine Terminates.seq (Terminates.ofExec e6 (show (fun s => s = s6) s6 from rfl)) fun s6' hs6' => ?_
  subst hs6'
  have n0 := (tr RN (by unfold RN T1; decide) (by unfold RN T2; decide)).trans g0
  have n1 := (tr RLg (by unfold RLg T1; decide) (by unfold RLg T2; decide)).trans g1
  have n2 := (tr RN2 (by unfold RN2 T1; decide) (by unfold RN2 T2; decide)).trans g2
  have n3 := (tr RB (by unfold RB T1; decide) (by unfold RB T2; decide)).trans g3
  have n4 := (tr RY (by unfold RY T1; decide) (by unfold RY T2; decide)).trans g4
  have n7 := (tr R4Lg (by unfold R4Lg T1; decide) (by unfold R4Lg T2; decide)).trans g7
  have n8 := (tr RRA (by unfold RRA T1; decide) (by unfold RRA T2; decide)).trans g8
  have n9 := (tr RS (by unfold RS T1; decide) (by unfold RS T2; decide)).trans g9
  have n10 := (tr Rs (by unfold Rs T1; decide) (by unfold Rs T2; decide)).trans g10
  have n11 := (tr T5 (by unfold T5 T1; decide) (by unfold T5 T2; decide)).trans g11
  refine Terminates.seq (stageE L hL hb s6 n0 n1 n2 n3 n4 m1 n7 n8 n9 n10 n11 r6 k6) fun s7 h7 => ?_
  obtain ⟨⟨p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11⟩, c7, o7, r7, k7⟩ := h7
  refine Terminates.seq (stageF L hL hb s7 p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 r7 k7) fun s8 h8 => ?_
  obtain ⟨⟨q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12⟩, c8, o8, r8, k8⟩ := h8
  refine Terminates.seq (stageG L hL hb s8 q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 r8 k8) fun s9 h9 => ?_
  obtain ⟨⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14⟩, c9, o9, r9, k9⟩ := h9
  refine (stageH L hL hb s9 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14 r9 k9).mono ?_ le_rfl
  rintro s10 ⟨⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13⟩, c10, o10, r10, k10⟩
  refine ⟨⟨v0, v2, v7, v1, v3, v9, v13, v8, v12, v4, v6, v10, v11, v5⟩, ?_, ?_, r10, k10⟩
  · rw [c10, c9, c8, c7, hs6]; simp only [setReg_cat]; rw [c5, c4, hs3]; simp only [setReg_cat]; rw [c2, c1]
  · rw [o10, o9, o8, o7, hs6]; simp only [setReg_out]; rw [o5, o4, hs3]; simp only [setReg_out]; rw [o2, o1]
end CatalyticMatching.Impl
end

section
namespace CatalyticMatching.Impl
theorem gBounds_of (n C w : ℕ) (hn : 1 ≤ n) (hW : WideOK n C w) (hU : gU n ≤ C) :
    GBounds n w (2 ^ gB n + C + gK n + 16) := by
  set B := 2 ^ gB n + C + gK n + 16 with hBdef
  have hB16 : 16 ≤ B := Nat.le_add_left _ _
  have hB8 : B ^ 8 < 2 ^ w := hW
  have hBB : 2 * (B * B) ≤ B ^ 8 := by
    have : B ^ 8 = B ^ 6 * (B * B) := by ring
    rw [this]
    have : 2 ≤ B ^ 6 := le_trans (by omega) (Nat.le_self_pow (by norm_num) B)
    exact Nat.mul_le_mul_right _ this
  have hA : ∀ a, a ≤ B → a < 2 ^ w := by
    intro a ha
    have : B ≤ 2 * (B * B) := by nlinarith
    omega
  have hM : ∀ a b, a ≤ B → b ≤ B → 2 * (a * b) < 2 ^ w := by
    intro a b ha hb
    have : a * b ≤ B * B := Nat.mul_le_mul ha hb
    omega
  have hlg1 : 1 ≤ gLg n := by unfold gLg; omega
  have hV : 4 * n * n + 4 * n + 4 < 2 ^ gLg n := by
    unfold gLg; exact Nat.lt_pow_succ_log_self (by norm_num) _
  have hlgb : 2 ^ gLg n ≤ 2 ^ gB n := Nat.pow_le_pow_right (by norm_num) (by unfold gB; omega)
  have eN2 : gN2 n = 2 * n := rfl
  have es : gs n = gN2 n * (gLg n + gB n) + 2 := rfl
  have eB : gB n = 8 * gLg n := rfl
  have eS : gS n = gN2 n * gN2 n := rfl
  have eBS : gBS n = gS n * gB n := rfl
  have eK : gK n = (gN2 n * (gLg n + 2 * gB n) + 2) + (gs n * (gN2 n * 2 ^ gB n + 1) + 1) := rfl
  have eU : gU n = 4 * (gS n * gBS n) + gESZ n := rfl
  have hN2 : 2 ≤ gN2 n := by omega
  have hS1 : 1 ≤ gS n := by rw [eS]; nlinarith
  have hBS1 : 1 ≤ gBS n := by rw [eBS]; nlinarith
  have hgs1 : 1 ≤ gs n := by omega
  have hK1' : gN2 n * (gLg n + 2 * gB n) + 2 ≤ gK n := by omega
  have hK2' : gs n * (gN2 n * 2 ^ gB n + 1) + 1 ≤ gK n := by omega
  have hNP' : gN2 n * 2 ^ gB n + 1 ≤ gs n * (gN2 n * 2 ^ gB n + 1) := Nat.le_mul_of_pos_left _ hgs1
  have hgs' : gs n ≤ gs n * (gN2 n * 2 ^ gB n + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have h17 : 17 * gLg n ≤ gN2 n * (gLg n + 2 * gB n) := by
    have : gLg n + 2 * gB n = 17 * gLg n := by omega
    rw [this]; exact Nat.le_mul_of_pos_left _ (by omega)
  have hRB' : 4 * (gS n * gBS n) ≤ C := by omega
  have hS' : gS n ≤ gS n * gBS n := Nat.le_mul_of_pos_right _ hBS1
  have hBS' : gBS n ≤ gS n * gBS n := Nat.le_mul_of_pos_left _ hS1
  refine ⟨hA, hM, hn, hlg1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try omega
  · have : 4 * (n * n) = 4 * n * n := by ring
    omega
end CatalyticMatching.Impl
end

section
namespace CatalyticMatching.Impl
open CatalyticMatching.General
theorem list_ext_getD {l l' : List Bool} (hlen : l'.length = l.length)
    (h : ∀ i, l'.getD i false = l.getD i false) : l' = l := by
  apply List.ext_getElem hlen
  intro i h1 h2
  have := h i
  rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at this
  exact this
theorem dummyG_zero {n : ℕ} (G : SimpleGraph (Fin n)) :
    (dummyG G 0 : SimpleGraph (Fin n)) = G := by
  ext p q
  simp only [dummyG, dummyAdj]
  constructor
  · rintro (⟨hp, hq, h⟩ | h | h)
    · exact h
    · have := q.isLt; omega
    · have := p.isLt; omega
  · intro h; exact Or.inl ⟨p.isLt, q.isLt, h⟩
theorem matchingNumber_dummyG_zero {n : ℕ} (G : SimpleGraph (Fin n)) :
    matchingNumber (n := n + 0) (dummyG G 0) = matchingNumber G := by
  show matchingNumber (n := n) (dummyG G 0) = _
  rw [dummyG_zero]
theorem vertexPairs_length (n : ℕ) : (vertexPairs n).length = n * n := by
  simp [vertexPairs, List.length_flatMap]
theorem graphBits_length {n : ℕ} (G : SimpleGraph (Fin n)) :
    (graphBits G).length = n + 1 + n * n := by
  simp [graphBits, vertexPairs_length]; ring
theorem graphBits_get_lt {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) (hk : k < n) :
    (graphBits G)[k]? = some true := by
  unfold graphBits
  rw [List.append_assoc, List.getElem?_append_left (by simp; omega)]
  simp [hk]
theorem graphBits_get_n {n : ℕ} (G : SimpleGraph (Fin n)) :
    (graphBits G)[n]? = some false := by
  unfold graphBits
  rw [List.append_assoc, List.getElem?_append_right (by simp)]
  simp
theorem p2Bits_max (hDR : DummyRestrict) {n : ℕ} (G : SimpleGraph (Fin n))
    (S : Fin (n + (n - 2 * matchingNumber G)) → Fin (n + (n - 2 * matchingNumber G)) → Prop)
    (hS : IsPMPairs (dummyG G (n - 2 * matchingNumber G)) S) :
    maximumMatchingRelation (graphBits G) (p2Bits n (n - 2 * matchingNumber G) S) := by
  classical
  obtain ⟨M, hM, hcard, hiff⟩ := hDR G S hS
  refine ⟨n, G, M, rfl, ?_, hM, hcard⟩
  unfold p2Bits matchingBits
  apply List.map_congr_left
  rintro ⟨i, j⟩ _
  simp only [Fin.castLE]
  apply decide_eq_decide.2
  have hlt : ∀ p q, S p q → p < q := fun p q h => (hS.1 p q h).1
  rcases lt_trichotomy i j with h | h | h
  · rw [← hiff i j h]
    constructor
    · rintro (h1 | h1)
      · exact h1
      · exfalso; have := hlt _ _ h1; rw [Fin.mk_lt_mk] at this; exact absurd h (by rw [Fin.lt_def]; omega)
    · intro h1; exact Or.inl h1
  · subst h
    constructor
    · rintro (h1 | h1) <;> (exfalso; have := hlt _ _ h1; exact lt_irrefl _ this)
    · rintro ⟨e, -, he⟩
      have := e.2
      rw [he] at this
      exact absurd this (by simp)
  · have key := hiff j i h
    constructor
    · rintro (h1 | h1)
      · exfalso; have := hlt _ _ h1; rw [Fin.mk_lt_mk] at this; exact absurd h (by rw [Fin.lt_def]; omega)
      · obtain ⟨e, he, he'⟩ := key.2 h1
        exact ⟨e, he, by rw [he', Sym2.eq_swap]⟩
    · rintro ⟨e, he, he'⟩
      exact Or.inr (key.1 ⟨e, he, by rw [he', Sym2.eq_swap]⟩)
theorem mmr_zero (hTN : TwoNuLe) (G : SimpleGraph (Fin 0)) :
    maximumMatchingRelation (graphBits G) [] := by
  classical
  refine ⟨0, G, ∅, rfl, ?_, ?_, ?_⟩
  · simp [matchingBits, vertexPairs]
  · intro v; exact v.elim0
  · have := hTN G; simp at this ⊢; omega
end CatalyticMatching.Impl
end

section
namespace CatalyticMatching.Impl
open CatalyticMatching.General
theorem rg_val_eq (k : ℕ) : (rg k).val = k % 512 := rfl
theorem slEval_frame : ∀ (l : List SL) (f : Reg → ℕ) (q : Reg), (∀ i ∈ l, i.dst.val ≠ q.val) →
    slEval l f q = f q := by
  intro l
  induction l with
  | nil => intro f q _; rfl
  | cons i l ih =>
    intro f q h
    simp only [slEval]
    rw [ih _ q (fun j hj => h j (List.mem_cons_of_mem _ hj))]
    simp only [SL.eval]
    rw [Function.update_of_ne (fun e => h i (List.mem_cons_self) (by rw [e]))]
theorem globals_of {n : ℕ} {s s' : St NR} (h : Globals n s) (hk : ∀ q : Reg, q.val < 16 → s'.reg q = s.reg q) :
    Globals n s' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := h
  have e : ∀ k, k < 16 → s'.reg (rg k) = s.reg (rg k) := fun k hk' => hk _ (by rw [rg_val_eq]; omega)
  exact ⟨(e 1 (by norm_num)).trans h1, (e 2 (by norm_num)).trans h2, (e 3 (by norm_num)).trans h3,
    (e 4 (by norm_num)).trans h4, (e 5 (by norm_num)).trans h5, (e 6 (by norm_num)).trans h6,
    (e 7 (by norm_num)).trans h7, (e 8 (by norm_num)).trans h8, (e 9 (by norm_num)).trans h9,
    (e 10 (by norm_num)).trans h10, (e 11 (by norm_num)).trans h11, (e 12 (by norm_num)).trans h12,
    (e 13 (by norm_num)).trans h13, (e 14 (by norm_num)).trans h14⟩
theorem rank_matOf_congr {N N' : ℕ} (h : N = N') (f : ℕ → ℕ → ℤ) :
    ((matOf N f).map (Int.cast : ℤ → ℚ)).rank = ((matOf N' f).map (Int.cast : ℤ → ℚ)).rank := by
  subst h; rfl
theorem aV_congr (cat : List Bool) (n2 : ℕ) (P P' : OPar) (h1 : P.pe = 0) (h2 : P'.pe = 0)
    (hb : P.sb = P'.sb) (ht : P.st = P'.st) (hw : P.sw = P'.sw) (hp : P.sp = P'.sp) (i j : ℕ) :
    aV cat n2 P i j = aV cat n2 P' i j := by
  simp [aV, h1, h2, hb, ht, hw, hp]
theorem M1_rank_congr (x cat : List Bool) (n : ℕ) (P P' : OPar) (hN : P.N = P'.N) (hd : P.d = P'.d)
    (hz : P.zf = 0) (hz' : P'.zf = 0) (hm : P.mf = 0) (hm' : P'.mf = 0) (h1 : P.pe = 0) (h2 : P'.pe = 0)
    (hb : P.sb = P'.sb) (ht : P.st = P'.st) (hw : P.sw = P'.sw) (hp : P.sp = P'.sp) :
    (M1 x cat n P).rank = (M1 x cat n P').rank := by
  have hT : tutteZ x cat n (gN2 n) P = tutteZ x cat n (gN2 n) P' := by
    funext i j
    simp only [tutteZ, adjM, keepM, hz, hz', hm, hm', hd, aV_congr cat (gN2 n) P P' h1 h2 hb ht hw hp]
    simp
  unfold M1; rw [hT]; exact rank_matOf_congr hN _
theorem twoNu_dummy (hDH : DummyHasPM) (hTE : TwoNuEqIffPM) {n : ℕ} (G : SimpleGraph (Fin n)) :
    2 * matchingNumber (dummyG G (n - 2 * matchingNumber G)) = n + (n - 2 * matchingNumber G) :=
  (hTE _).2 (hDH G)
end CatalyticMatching.Impl
end

section
namespace CatalyticMatching.Impl
open CatalyticMatching.General
variable {x : List Bool} {w : ℕ}
theorem Terminates.bnd {P : Prog NR} {s : St NR} {Q : St NR → Prop} {B B' : ℕ}
    (h : Terminates x w P s Q B) (hB : B ≤ B') : Terminates x w P s Q B' := h.mono (fun _ h => h) hB
def preA : List SL := [.clr RDd, .mov RDim RN, .clr P1Base]
def saveR : List SL := [.mov T0 P1Rank]
def preB : List SL := [.mov RDd RN, .sub RDd T0, .mov RDim RN, .add RDim RDd, .mov P1Base RRB]
def preP2 : List SL := [.mov RDd RN, .sub RDd T0, .mov RDim RN, .add RDim RDd,
  .mov RSb P1Sb, .mov RSt P1St, .mov RSw P1Sw, .mov RSp P1Sp, .clr RPe, .clr RZf, .clr RMf]
def mainP (L : LibOps) (P1 : P1Ops) (P2 : P2Ops) : Prog NR :=
  .seq (slProg L preA) (.seq (P1.fwd 64) (.seq (slProg L saveR) (.seq (P1.restore 64)
    (.seq (slProg L preB) (.seq (P1.fwd 64) (.seq (slProg L preP2) (.seq (P2.run 64) (P1.restore 64))))))))
def mainCost (n L C w : ℕ) : ℕ :=
  preA.length * (20 * (w + 2)) + (pc n L C w 40 + (saveR.length * (20 * (w + 2)) + (pc n L C w 40 +
    (preB.length * (20 * (w + 2)) + (pc n L C w 40 + (preP2.length * (20 * (w + 2)) +
      (pc n L C w 50 + pc n L C w 40)))))))
theorem stdPre_of {n : ℕ} {s s' : St NR} (hs : StdPre x w n s) (hg : ∀ q : Reg, q.val < 16 → s'.reg q = s.reg q)
    (hr : RegOK w s') (hh : HeadsOK x s') (hl : s'.cat.length = s.cat.length) : StdPre x w n s' := by
  obtain ⟨h1, h2, h3, _, _, h6, h7⟩ := hs
  exact ⟨h1, h2, globals_of h3 hg, hr, hh, hl ▸ h6, hl ▸ h7⟩
theorem slEval_frame2 (l : List SL) (f : Reg → ℕ) (q : Reg) (h : q.val ∉ l.map (fun i => i.dst.val)) :
    slEval l f q = f q :=
  slEval_frame l f q (fun i hi e => h (List.mem_map.2 ⟨i, hi, e⟩))
theorem slEval_frame_iv (l : List SL) (f : Reg → ℕ) (q : Reg) (a b : ℕ)
    (h : ∀ v ∈ l.map (fun i => i.dst.val), v < a ∨ b ≤ v) (hq : a ≤ q.val ∧ q.val < b) :
    slEval l f q = f q :=
  slEval_frame2 l f q (fun hm => by have := h _ hm; omega)
theorem main_ok (L : LibOps) (hL : LibOK L) (P1 : P1Ops) (P2 : P2Ops) (hP1 : P1OK P1) (hP2 : P2OK P2)
    (hDH : DummyHasPM) (hTE : TwoNuEqIffPM) (hDR : DummyRestrict)
    {n : ℕ} (G : SimpleGraph (Fin n)) (hx : x = graphBits G) (s : St NR) (hs : StdPre x w n s)
    (hout : s.out = []) :
    Terminates x w (mainP L P1 P2) s (fun s' => s'.cat = s.cat ∧ maximumMatchingRelation x s'.out)
      (mainCost n x.length s.cat.length w) := by
  have hs0 := hs
  obtain ⟨hn, hlen, hgl, hreg, hheads, hU, hW⟩ := hs0
  have hb := gBounds_of n s.cat.length w hn hW hU
  have hA := hb.hA
  have hw : w ≠ 0 := by intro h; subst h; have := hA 1 (by have := hb.hV; omega); simp at this
  have hp0 : 0 < 2 ^ w := Nat.pos_of_ne_zero (by positivity)
  have hnB : n < 2 ^ w := hA _ (by have := hb.hV; nlinarith)
  have hgRB : gRB n < 2 ^ w := hA _ (by have := hb.hRB; unfold gRB; omega)
  unfold mainP mainCost
  refine Terminates.seq (slProg_ok L hL preA s s.reg (fun _ _ => rfl) ?_ hreg hheads.1 hheads.2)
    fun s1 h1 => ?_
  · simp [preA, slFits, SL.fits, SL.regs, SL.val, SL.eval, SL.dst, Function.update_apply, rg_eq_rg_iff,
      scr_rg_iff, slTb, libScr, RN, RRB, RDd, RDim, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, RSb, RSt, RSw, RSp, RPe, RZf, RMf, T0, hp0]
    exact hreg _
  obtain ⟨e1, c1, o1, r1, k1h, k1c⟩ := h1
  have k1 : HeadsOK x s1 := ⟨k1h, k1c⟩
  have g1 : ∀ q : Reg, q.val < 16 → s1.reg q = s.reg q := by
    intro q hq
    rw [e1 q (by unfold Scr slTb libScr; omega), slEval_frame_iv _ _ _ 0 16 (by simp only [preA, List.map_cons, List.map_nil, SL.dst, RN, RRB, RDd, RDim, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, RSb, RSt, RSw, RSp, RPe, RZf, RMf, T0, rg_val_eq, NR, Nat.reduceMod]; decide) ⟨Nat.zero_le _, hq⟩]
  have v1 : s1.reg RDd = 0 ∧ s1.reg RDim = n ∧ s1.reg P1Base = 0 := by
    have hRN := hgl.1
    simp only [RN] at hRN
    refine ⟨?_, ?_, ?_⟩ <;> (rw [e1 _ (by unfold Scr; decide)]; simp [preA, slEval, SL.eval, SL.dst, SL.val, Function.update_apply, rg_eq_rg_iff, RN, RRB, RDd, RDim, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, RSb, RSt, RSw, RSp, RPe, RZf, RMf, T0, hRN])
  have std1 : StdPre x w n s1 := stdPre_of hs g1 r1 k1 (by rw [c1])
  refine Terminates.seq (Terminates.bnd (hP1.ok x w n G 0 0 64 s1 hx std1 v1.1 (by rw [v1.2.1]; rfl) (by omega)
    v1.2.2 (by unfold p1Size gEB; omega) (by norm_num) (by norm_num)) (le_of_eq (by rw [c1])))
    fun s2 h2 => ?_
  obtain ⟨hpost2, hrest2⟩ := h2
  obtain ⟨hr2, hrank2, hsw2, hsp2, hfld2, hval2, hlen2, hcat2, hfr2, hbase2, hout2, hreg2, hheads2⟩ := hpost2
  have g2 : ∀ q : Reg, q.val < 16 → s2.reg q = s1.reg q := fun q hq =>
    hfr2 q (by unfold ParamReg; omega) (by unfold P1Reg; omega) (by unfold Scr; omega)
  have hr : s2.reg P1Rank = 2 * matchingNumber G := by rw [hr2, matchingNumber_dummyG_zero]
  refine Terminates.seq (slProg_ok L hL saveR s2 s2.reg (fun _ _ => rfl) ?_ hreg2 hheads2.1 hheads2.2)
    fun s3 h3 => ?_
  · simp [saveR, slFits, SL.fits, SL.regs, SL.val, SL.eval, SL.dst, Function.update_apply, rg_eq_rg_iff, scr_rg_iff, slTb, libScr, RN, RRB, RDd, RDim, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, RSb, RSt, RSw, RSp, RPe, RZf, RMf, T0, hp0]
    exact hreg2 _
  obtain ⟨e3, c3, o3, r3, k3h, k3c⟩ := h3
  have k3 : HeadsOK x s3 := ⟨k3h, k3c⟩
  have g3 : ∀ q : Reg, q.val < 16 → s3.reg q = s2.reg q := by
    intro q hq
    rw [e3 q (by unfold Scr slTb libScr; omega), slEval_frame_iv _ _ _ 0 16 (by simp only [saveR, List.map_cons, List.map_nil, SL.dst, RN, RRB, RDd, RDim, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, RSb, RSt, RSw, RSp, RPe, RZf, RMf, T0, rg_val_eq, NR, Nat.reduceMod]; decide) ⟨Nat.zero_le _, hq⟩]
  have p3 : ∀ q : Reg, P1Reg q → s3.reg q = s2.reg q := by
    intro q hq
    unfold P1Reg at hq
    rw [e3 q (by unfold Scr slTb libScr; omega), slEval_frame_iv _ _ _ 36 48 (by simp only [saveR, List.map_cons, List.map_nil, SL.dst, RN, RRB, RDd, RDim, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, RSb, RSt, RSw, RSp, RPe, RZf, RMf, T0, rg_val_eq, NR, Nat.reduceMod]; decide) hq]
  have t3 : s3.reg T0 = 2 * matchingNumber G := by
    rw [e3 _ (by unfold Scr; decide)]; simp only [P1Rank, T0] at hr; simp [saveR, slEval, SL.eval, SL.dst, SL.val, Function.update_apply, rg_eq_rg_iff, RN, RRB, RDd, RDim, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, RSb, RSt, RSw, RSp, RPe, RZf, RMf, T0, hr]
  have std3 : StdPre x w n s3 :=
    stdPre_of hs (fun q hq => (g3 q hq).trans ((g2 q hq).trans (g1 q hq))) r3 k3 (by rw [c3, hlen2, c1])
  refine Terminates.seq (Terminates.bnd (hrest2 s3 std3 p3 (by rw [c3]) (fun i _ _ => by rw [c3]))
    (le_of_eq (by rw [c1]))) fun s4 h4 => ?_
  obtain ⟨hlen4, hcat4, hfr4, hout4, hreg4, hheads4⟩ := h4
  have g4 : ∀ q : Reg, q.val < 16 → s4.reg q = s3.reg q := fun q hq =>
    hfr4 q (by unfold ParamReg; omega) (by unfold P1Reg; omega) (by unfold Scr; omega)
  have t4 : s4.reg T0 = 2 * matchingNumber G := by
    rw [hfr4 T0 (by unfold ParamReg T0; decide) (by unfold P1Reg T0; decide) (by unfold Scr T0; decide), t3]
  have cat4 : s4.cat = s.cat := by
    apply list_ext_getD (by rw [hlen4, c3, hlen2, c1])
    intro i
    rw [hcat4 i]
    split_ifs with hi
    · rw [c1]
    · rw [c3, hcat2 i (by omega), c1]
  have gl4 : ∀ q : Reg, q.val < 16 → s4.reg q = s.reg q := fun q hq =>
    (g4 q hq).trans ((g3 q hq).trans ((g2 q hq).trans (g1 q hq)))
  have hRN4 : s4.reg (rg 1) = n := (gl4 (rg 1) (by rw [rg_val_eq]; omega)).trans hgl.1
  have hRRB4 : s4.reg (rg 12) = gRB n := (gl4 (rg 12) (by rw [rg_val_eq]; omega)).trans hgl.2.2.2.2.2.2.2.2.2.2.2.1
  simp only [T0] at t4
  refine Terminates.seq (slProg_ok L hL preB s4 s4.reg (fun _ _ => rfl) ?_ hreg4 hheads4.1 hheads4.2)
    fun s5 h5 => ?_
  · simp [preB, slFits, SL.fits, SL.regs, SL.val, SL.eval, SL.dst, Function.update_apply, rg_eq_rg_iff, scr_rg_iff, slTb, libScr, RN, RRB, RDd, RDim, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, RSb, RSt, RSw, RSp, RPe, RZf, RMf, T0, hp0, hRN4, hRRB4, t4]
    refine ⟨hnB, lt_of_le_of_lt (Nat.sub_le _ _) hnB, hnB, hA _ (by have := hb.hlg; omega), hgRB⟩
  obtain ⟨e5, c5, o5, r5, k5h, k5c⟩ := h5
  have k5 : HeadsOK x s5 := ⟨k5h, k5c⟩
  have g5 : ∀ q : Reg, q.val < 16 → s5.reg q = s4.reg q := by
    intro q hq
    rw [e5 q (by unfold Scr slTb libScr; omega), slEval_frame_iv _ _ _ 0 16 (by simp only [preB, List.map_cons, List.map_nil, SL.dst, RN, RRB, RDd, RDim, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, RSb, RSt, RSw, RSp, RPe, RZf, RMf, T0, rg_val_eq, NR, Nat.reduceMod]; decide) ⟨Nat.zero_le _, hq⟩]
  have v5 : s5.reg RDd = n - 2 * matchingNumber G ∧ s5.reg RDim = n + (n - 2 * matchingNumber G) ∧
      s5.reg P1Base = gRB n ∧ s5.reg (rg 48) = 2 * matchingNumber G := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (rw [e5 _ (by unfold Scr; decide)]; simp [preB, slEval, SL.eval, SL.dst, SL.val, Function.update_apply, rg_eq_rg_iff, RN, RRB, RDd, RDim, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, RSb, RSt, RSw, RSp, RPe, RZf, RMf, T0, hRN4, hRRB4, t4])
  have std5 : StdPre x w n s5 :=
    stdPre_of hs (fun q hq => (g5 q hq).trans (gl4 q hq)) r5 k5 (by rw [c5, cat4])
  refine Terminates.seq (Terminates.bnd (hP1.ok x w n G (n - 2 * matchingNumber G) (gRB n) 64 s5 hx std5
    v5.1 v5.2.1 (by omega) v5.2.2.1 (by unfold p1Size gEB gRB; omega) (by norm_num) (by norm_num))
    (le_of_eq (by rw [c5, cat4]))) fun s6 h6 => ?_
  obtain ⟨hpost6, hrest6⟩ := h6
  obtain ⟨hr6, hrank6, hsw6, hsp6, hfld6, hval6, hlen6, hcat6, hfr6, hbase6, hout6, hreg6, hheads6⟩ := hpost6
  have g6 : ∀ q : Reg, q.val < 16 → s6.reg q = s5.reg q := fun q hq =>
    hfr6 q (by unfold ParamReg; omega) (by unfold P1Reg; omega) (by unfold Scr; omega)
  have t6 : s6.reg (rg 48) = 2 * matchingNumber G := by
    rw [hfr6 _ (by unfold ParamReg; decide) (by unfold P1Reg; decide) (by unfold Scr; decide), v5.2.2.2]
  have gl6 : ∀ q : Reg, q.val < 16 → s6.reg q = s.reg q := fun q hq =>
    (g6 q hq).trans ((g5 q hq).trans (gl4 q hq))
  have hRN6 : s6.reg (rg 1) = n := (gl6 (rg 1) (by rw [rg_val_eq]; omega)).trans hgl.1
  refine Terminates.seq (slProg_ok L hL preP2 s6 s6.reg (fun _ _ => rfl) ?_ hreg6 hheads6.1 hheads6.2)
    fun s7 h7 => ?_
  · simp [preP2, slFits, SL.fits, SL.regs, SL.val, SL.eval, SL.dst, Function.update_apply, rg_eq_rg_iff, scr_rg_iff, slTb, libScr, RN, RRB, RDd, RDim, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, RSb, RSt, RSw, RSp, RPe, RZf, RMf, T0, hp0, hRN6, t6]
    repeat' apply And.intro
    all_goals first | exact hreg6 _ | exact hnB | exact lt_of_le_of_lt (Nat.sub_le _ _) hnB |
      exact hA _ (by have := hb.hlg; omega)
  obtain ⟨e7, c7, o7, r7, k7h, k7c⟩ := h7
  have k7 : HeadsOK x s7 := ⟨k7h, k7c⟩
  have g7 : ∀ q : Reg, q.val < 16 → s7.reg q = s6.reg q := by
    intro q hq
    rw [e7 q (by unfold Scr slTb libScr; omega), slEval_frame_iv _ _ _ 0 16 (by simp only [preP2, List.map_cons, List.map_nil, SL.dst, RN, RRB, RDd, RDim, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, RSb, RSt, RSw, RSp, RPe, RZf, RMf, T0, rg_val_eq, NR, Nat.reduceMod]; decide) ⟨Nat.zero_le _, hq⟩]
  have p7 : ∀ q : Reg, P1Reg q → s7.reg q = s6.reg q := by
    intro q hq
    unfold P1Reg at hq
    rw [e7 q (by unfold Scr slTb libScr; omega), slEval_frame_iv _ _ _ 36 48 (by simp only [preP2, List.map_cons, List.map_nil, SL.dst, RN, RRB, RDd, RDim, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, RSb, RSt, RSw, RSp, RPe, RZf, RMf, T0, rg_val_eq, NR, Nat.reduceMod]; decide) hq]
  have v7 : s7.reg RDd = n - 2 * matchingNumber G ∧ s7.reg RDim = n + (n - 2 * matchingNumber G) ∧
      s7.reg RSb = s6.reg P1Sb ∧ s7.reg RSt = s6.reg P1St ∧ s7.reg RSw = s6.reg P1Sw ∧
      s7.reg RSp = s6.reg P1Sp ∧ s7.reg RPe = 0 ∧ s7.reg RZf = 0 ∧ s7.reg RMf = 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (rw [e7 _ (by unfold Scr; decide)]; simp [preP2, slEval, SL.eval, SL.dst, SL.val, Function.update_apply, rg_eq_rg_iff, RN, RRB, RDd, RDim, P1Base, P1Rank, P1Sb, P1St, P1Sw, P1Sp, RSb, RSt, RSw, RSp, RPe, RZf, RMf, T0, hRN6, t6])
  have std7 : StdPre x w n s7 :=
    stdPre_of hs (fun q hq => (g7 q hq).trans (gl6 q hq)) r7 k7 (by rw [c7, hlen6, c5, cat4])
  have hd : n + (n - 2 * matchingNumber G) = 2 * matchingNumber (dummyG G (n - 2 * matchingNumber G)) :=
    (twoNu_dummy hDH hTE G).symm
  have hfld7 : ∀ e, e < gS n → (opar s7).sb + e * (opar s7).st + (opar s7).sw ≤ gRC n := by
    intro e he
    have := (hfld6 e he).2
    show s7.reg RSb + e * s7.reg RSt + s7.reg RSw ≤ gRC n
    rw [v7.2.2.1, v7.2.2.2.1, v7.2.2.2.2.1]
    have e1 : gRC n = gRB n + p1Size n := by unfold gRC gRB p1Size; ring
    rw [e1]; exact this
  have hval7 : ∀ i j, i < n + (n - 2 * matchingNumber G) → j < n + (n - 2 * matchingNumber G) →
      1 ≤ aV s7.cat (gN2 n) (opar s7) i j ∧ aV s7.cat (gN2 n) (opar s7) i j ≤ 2 ^ gB n := by
    intro i j hi hj
    rw [c7, aV_congr s6.cat (gN2 n) (opar s7) (p1Src s6 { opar s5 with pe := 0, zf := 0, mf := 0 }) v7.2.2.2.2.2.2.1 rfl v7.2.2.1 v7.2.2.2.1 v7.2.2.2.2.1
      v7.2.2.2.2.2.1]
    exact hval6 i j hi hj
  have hrank7 : (M1 x s7.cat n (opar s7)).rank = n + (n - 2 * matchingNumber G) := by
    rw [c7, M1_rank_congr x s6.cat n (opar s7) (p1Src s6 { opar s5 with pe := 0, zf := 0, mf := 0 }) (v7.2.1.trans v5.2.1.symm) (v7.1.trans v5.1.symm)
      v7.2.2.2.2.2.2.2.1 rfl v7.2.2.2.2.2.2.2.2 rfl v7.2.2.2.2.2.2.1 rfl v7.2.2.1 v7.2.2.2.1
      v7.2.2.2.2.1 v7.2.2.2.2.2.1]
    rw [hrank6, ← hd]
  refine Terminates.seq (Terminates.bnd (hP2.ok x w n G (n - 2 * matchingNumber G) 64 s7 hx std7 rfl
    v7.1 v7.2.1 v7.2.2.2.2.2.2.1 v7.2.2.2.2.2.2.2.1 v7.2.2.2.2.2.2.2.2
    (by show s7.reg RSw ≤ gB n; rw [v7.2.2.2.2.1]; exact hsw6)
    (by show s7.reg RSp ≤ 1; rw [v7.2.2.2.2.2.1]; exact hsp6)
    hfld7 hval7 hrank7 (by norm_num) (by norm_num))
    (le_of_eq (by rw [c7, hlen6, c5, cat4]))) fun s8 h8 => ?_
  obtain ⟨⟨S, hS, hout8⟩, c8, hfr8, hreg8, hheads8⟩ := h8
  have g8 : ∀ q : Reg, q.val < 16 → s8.reg q = s7.reg q := fun q hq =>
    hfr8 q (by unfold ParamReg; omega) (by unfold Scr; omega)
  have p8 : ∀ q : Reg, P1Reg q → s8.reg q = s6.reg q := fun q hq =>
    (hfr8 q (by unfold ParamReg; unfold P1Reg at hq; omega) (by unfold Scr; unfold P1Reg at hq; omega)).trans
      (p7 q hq)
  have std8 : StdPre x w n s8 :=
    stdPre_of hs (fun q hq => (g8 q hq).trans ((g7 q hq).trans (gl6 q hq))) hreg8 hheads8
      (by rw [c8, c7, hlen6, c5, cat4])
  refine Terminates.bnd (hrest6 s8 std8 p8 (by rw [c8, c7]) (fun i _ _ => by rw [c8, c7]))
    (le_of_eq (by rw [c5, cat4])) |>.mono ?_ le_rfl
  rintro s9 ⟨hlen9, hcat9, -, hout9, -, -⟩
  refine ⟨?_, ?_⟩
  · apply list_ext_getD (by rw [hlen9, c8, c7, hlen6, c5, cat4])
    intro i
    rw [hcat9 i]
    split_ifs with hi
    · rw [c5, cat4]
    · rw [c8, c7, hcat6 i (by omega), c5, cat4]
  · rw [hout9, hout8, o7, hout6, o5, hout4, o3, hout2, o1, hout, List.nil_append, hx]
    exact p2Bits_max hDR G S hS
end CatalyticMatching.Impl
end


