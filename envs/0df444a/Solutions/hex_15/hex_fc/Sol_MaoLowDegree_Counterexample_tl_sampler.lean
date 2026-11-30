-- Prove2me | solution 1 for MaoLowDegree.Counterexample.tl_sampler
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T07:38:25.101086+00:00
-- url     : https://prove2.me/submissions/2d2f823b-f4b8-43b1-8ef4-f0d870e20a3c

import Definitions.hex_6f.hex_04.Def_MaoLowDegree_TL_DSL
import Definitions.hex_14.hex_eb.Def_MaoLowDegree_TL_Spec
import Theorems.hex_73.hex_25.Thm_MaoLowDegree_Counterexample_tl_dsl_top

open Classical
noncomputable section
set_option autoImplicit false
namespace MaoLowDegree.Counterexample
namespace SMP
open DSL
section Spec
variable (M : ℕ) (inp adv : List Bool) (coins : ℕ → Bool)
def Spec (P : ℕ → DState → Prop) (p : Stmt) (Q : ℕ → DState → Prop) (B : ℕ) : Prop :=
  ∀ t d, P t d → (∃ t' d', Exec M inp adv coins p t d t' d') ∧
    ∀ t' d', Exec M inp adv coins p t d t' d' → Q t' d' ∧ t' ≤ t + B
def lst : List BitInstr → Stmt
  | [] => .skip
  | i :: l => .seq (.ins i) (lst l)
def runL : ℕ → DState → List BitInstr → DState
  | _, d, [] => d
  | t, d, i :: l => runL (t + 1) (basicEff M inp adv (coins t) d i) l
variable {M inp adv coins}
theorem exec_lst (l : List BitInstr) : ∀ t d t' d',
    Exec M inp adv coins (lst l) t d t' d' ↔ t' = t + l.length ∧ d' = runL M inp adv coins t d l := by
  induction l with
  | nil =>
    intro t d t' d'
    constructor
    · intro h; cases h; exact ⟨by simp, rfl⟩
    · rintro ⟨rfl, rfl⟩; exact Exec.skip _ _
  | cons i l ih =>
    intro t d t' d'
    constructor
    · intro h
      cases h with
      | seq h1 h2 =>
        cases h1
        rw [ih] at h2
        obtain ⟨rfl, rfl⟩ := h2
        simp [runL]; omega
    · rintro ⟨rfl, rfl⟩
      refine Exec.seq (Exec.ins i t d) ?_
      rw [ih]; simp [runL]; omega
theorem Spec.lst {P Q : ℕ → DState → Prop} (l : List BitInstr)
    (h : ∀ t d, P t d → Q (t + l.length) (runL M inp adv coins t d l)) :
    Spec M inp adv coins P (lst l) Q l.length := by
  intro t d hd
  refine ⟨⟨_, _, (exec_lst l t d _ _).2 ⟨rfl, rfl⟩⟩, ?_⟩
  intro t' d' he
  obtain ⟨rfl, rfl⟩ := (exec_lst l t d t' d').1 he
  exact ⟨h t d hd, le_rfl⟩
theorem Spec.conseq {P P' Q Q' : ℕ → DState → Prop} {p : Stmt} {B B' : ℕ}
    (h : Spec M inp adv coins P p Q B)
    (hP : ∀ t d, P' t d → P t d) (hQ : ∀ t d, Q t d → Q' t d) (hB : B ≤ B') :
    Spec M inp adv coins P' p Q' B' := by
  intro t d hd
  obtain ⟨h1, h2⟩ := h t d (hP t d hd)
  exact ⟨h1, fun t' d' he => let ⟨a, b⟩ := h2 t' d' he; ⟨hQ _ _ a, by omega⟩⟩
theorem Spec.weakenB {P Q : ℕ → DState → Prop} {p : Stmt} {B B' : ℕ}
    (h : Spec M inp adv coins P p Q B) (hB : B ≤ B') : Spec M inp adv coins P p Q B' :=
  Spec.conseq h (fun _ _ h => h) (fun _ _ h => h) hB
theorem Spec.strengthen {P P' Q : ℕ → DState → Prop} {p : Stmt} {B : ℕ}
    (h : Spec M inp adv coins P p Q B) (hP : ∀ t d, P' t d → P t d) :
    Spec M inp adv coins P' p Q B :=
  Spec.conseq h hP (fun _ _ h => h) le_rfl
theorem Spec.ghost {P : ℕ → DState → Prop} {Q : (ℕ → Bool) → ℕ → DState → Prop} {p : Stmt} {B : ℕ}
    (h : ∀ m0, Spec M inp adv coins (fun t d => P t d ∧ d.mem = m0) p (Q m0) B) :
    Spec M inp adv coins P p (fun t d => ∃ m0, (∃ t0 d0, P t0 d0 ∧ d0.mem = m0) ∧ Q m0 t d) B := by
  intro t d hd
  obtain ⟨h1, h2⟩ := h d.mem t d ⟨hd, rfl⟩
  exact ⟨h1, fun t' d' he => ⟨⟨d.mem, ⟨t, d, hd, rfl⟩, (h2 t' d' he).1⟩, (h2 t' d' he).2⟩⟩
theorem Spec.of_false {P Q : ℕ → DState → Prop} {p : Stmt} {B : ℕ} (h : ∀ t d, ¬ P t d) :
    Spec M inp adv coins P p Q B := fun t d hd => absurd hd (h t d)
theorem Spec.seq {P Q R : ℕ → DState → Prop} {p q : Stmt} {B1 B2 : ℕ}
    (h1 : Spec M inp adv coins P p Q B1) (h2 : Spec M inp adv coins Q q R B2) :
    Spec M inp adv coins P (.seq p q) R (B1 + B2) := by
  intro t d hd
  obtain ⟨⟨t1, d1, e1⟩, h1'⟩ := h1 t d hd
  obtain ⟨hq1, _⟩ := h1' t1 d1 e1
  obtain ⟨⟨t2, d2, e2⟩, _⟩ := h2 t1 d1 hq1
  refine ⟨⟨t2, d2, Exec.seq e1 e2⟩, ?_⟩
  intro t' d' he
  cases he with
  | seq e1' e2' =>
    obtain ⟨hq, ht1⟩ := h1' _ _ e1'
    obtain ⟨hr, ht2⟩ := (h2 _ _ hq).2 _ _ e2'
    exact ⟨hr, by omega⟩
theorem Spec.loop (r : ℕ) (b : Stmt) (N Bb : ℕ) (I P Q : ℕ → ℕ → DState → Prop)
    (hb : ∀ k < N, Spec M inp adv coins (P k) b (Q k) Bb)
    (hIP : ∀ k < N, ∀ t d, I k t d → d.reg r ≠ 0 ∧ P k (t + 1) d)
    (hQI : ∀ k < N, ∀ t d, Q k t d → I (k + 1) (t + 1) d)
    (R : ℕ → DState → Prop)
    (hN : ∀ t d, I N t d → d.reg r = 0 ∧ R (t + 1) d) :
    Spec M inp adv coins (I 0) (.loop r b) R (N * (Bb + 2) + 1) := by
  suffices H : ∀ j k, k + j = N → Spec M inp adv coins (I k) (.loop r b) R (j * (Bb + 2) + 1) from
    H N 0 (by omega)
  intro j
  induction j with
  | zero =>
    intro k hk
    simp only [add_zero] at hk
    subst hk
    intro t d hd
    have hz := (hN t d hd).1
    refine ⟨⟨_, _, Exec.loopExit hz⟩, ?_⟩
    intro t' d' he
    cases he with
    | loopExit _ => exact ⟨(hN t d hd).2, by omega⟩
    | loopStep hnz _ _ => exact absurd hz hnz
  | succ j ih =>
    intro k hk
    have hkN : k < N := by omega
    intro t d hd
    obtain ⟨hnz, hp⟩ := hIP k hkN t d hd
    obtain ⟨⟨t1, d1, e1⟩, hb'⟩ := hb k hkN (t + 1) d hp
    obtain ⟨hq1, _⟩ := hb' t1 d1 e1
    have hI1 := hQI k hkN t1 d1 hq1
    obtain ⟨⟨t2, d2, e2⟩, _⟩ := ih (k + 1) (by omega) (t1 + 1) d1 hI1
    refine ⟨⟨t2, d2, Exec.loopStep hnz e1 e2⟩, ?_⟩
    intro t' d' he
    cases he with
    | loopExit hz => exact absurd hz hnz
    | loopStep _ e1' e2' =>
      obtain ⟨hq, ht1⟩ := hb' _ _ e1'
      obtain ⟨hr, ht2⟩ := (ih (k + 1) (by omega) _ _ (hQI k hkN _ _ hq)).2 _ _ e2'
      refine ⟨hr, ?_⟩
      have : (j + 1) * (Bb + 2) = j * (Bb + 2) + (Bb + 2) := by ring
      omega
theorem Spec.ins {P Q : ℕ → DState → Prop} (i : BitInstr)
    (h : ∀ t d, P t d → Q (t + 1) (basicEff M inp adv (coins t) d i)) :
    Spec M inp adv coins P (.ins i) Q 1 := by
  intro t d hd
  refine ⟨⟨_, _, Exec.ins i t d⟩, ?_⟩
  intro t' d' he
  cases he
  exact ⟨h t d hd, le_rfl⟩
theorem Spec.rep (c : ℕ) (b : Stmt) (N Bb : ℕ) (I Pb Qb : ℕ → ℕ → DState → Prop)
    (R : ℕ → DState → Prop)
    (hb : ∀ k < N, Spec M inp adv coins (Pb k) b (Qb k) Bb)
    (hIP : ∀ k < N, ∀ t d, I k t d → d.reg c ≠ 0 ∧ Pb k (t + 1) d)
    (hQI : ∀ k < N, ∀ t d, Qb k t d →
      I (k + 1) (t + 2) (basicEff M inp adv (coins t) d (.dec c)))
    (hN : ∀ t d, I N t d → d.reg c = 0 ∧ R (t + 1) d) :
    Spec M inp adv coins (I 0) (.loop c (.seq b (.ins (.dec c)))) R (N * (Bb + 1 + 2) + 1) := by
  apply Spec.loop c _ N (Bb + 1) I Pb (fun k t d => I (k + 1) (t + 1) d) ?_ ?_ ?_ R hN
  · intro k hk
    exact Spec.seq (hb k hk) (Spec.ins _ (fun t d hq => hQI k hk t d hq))
  · exact hIP
  · intro k _ t d h; exact h
theorem Spec.repL (c : ℕ) (l : List BitInstr) (N : ℕ) (I : ℕ → ℕ → DState → Prop)
    (R : ℕ → DState → Prop)
    (hstep : ∀ k < N, ∀ t d, I k t d → d.reg c ≠ 0 ∧
      I (k + 1) (t + 1 + l.length + 2)
        (basicEff M inp adv (coins (t + 1 + l.length)) (runL M inp adv coins (t + 1) d l) (.dec c)))
    (hN : ∀ t d, I N t d → d.reg c = 0 ∧ R (t + 1) d) :
    Spec M inp adv coins (I 0) (.loop c (.seq (SMP.lst l) (.ins (.dec c)))) R
      (N * (l.length + 1 + 2) + 1) := by
  apply Spec.rep c (SMP.lst l) N l.length I (fun k t d => ∃ t0, t = t0 + 1 ∧ I k t0 d)
    (fun k t d => ∃ t0 d0, t = t0 + 1 + l.length ∧ I k t0 d0 ∧ d = runL M inp adv coins (t0 + 1) d0 l)
    R ?_ ?_ ?_ hN
  · intro k hk
    apply Spec.lst
    rintro t d ⟨t0, rfl, hI⟩
    exact ⟨t0, d, rfl, hI, rfl⟩
  · intro k hk t d hI
    exact ⟨(hstep k hk t d hI).1, t, rfl, hI⟩
  · rintro k hk t d ⟨t0, d0, rfl, hI, rfl⟩
    have := (hstep k hk t0 d0 hI).2
    convert this using 2
theorem dec_val (v : ℕ) (h1 : 1 ≤ v) (h2 : v < M) : (v + M - 1) % M % M = v - 1 := by
  rw [Nat.mod_mod, show v + M - 1 = (v - 1) + M by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega)]
end Spec
section NI
variable {M : ℕ} {inp adv : List Bool}
def insLow (L : ℕ → Bool) : BitInstr → Prop
  | .constant _ _ => True
  | .copy dst s => L dst = true → L s = true
  | .add dst u v => L dst = true → L u = true ∧ L v = true
  | .sub dst u v => L dst = true → L u = true ∧ L v = true
  | .inc _ => True
  | .dec _ => True
  | .band dst u v => L dst = true → L u = true ∧ L v = true
  | .bxor dst u v => L dst = true → L u = true ∧ L v = true
  | .load dst _ => L dst = false
  | .store _ _ => True
  | .input dst a => L dst = true → L a = true
  | .advice dst a => L dst = true → L a = true
  | .coin dst => L dst = false
  | .emit _ => True
  | .jump _ => True
  | .zeroJump _ _ => True
  | .halt => True
def LowOK (L : ℕ → Bool) : Stmt → Prop
  | .ins i => insLow L i
  | .seq p q => LowOK L p ∧ LowOK L q
  | .ite r p q => L r = true ∧ LowOK L p ∧ LowOK L q
  | .loop r b => L r = true ∧ LowOK L b
  | .skip => True
def LowEq (L : ℕ → Bool) (d1 d2 : DState) : Prop := ∀ r, L r = true → d1.reg r = d2.reg r
theorem basicEff_lowEq (L : ℕ → Bool) (i : BitInstr) (hi : insLow L i) (c1 c2 : Bool)
    (d1 d2 : DState) (h : LowEq L d1 d2) :
    LowEq L (basicEff M inp adv c1 d1 i) (basicEff M inp adv c2 d2 i) := by
  intro r hr
  cases i with
  | constant dst v =>
    by_cases he : r = dst
    · subst he; simp [basicEff]
    · simp [basicEff, Function.update_apply, he, h r hr]
  | copy dst s =>
    by_cases he : r = dst
    · subst he; simp [basicEff, h s (hi hr)]
    · simp [basicEff, Function.update_apply, he, h r hr]
  | add dst u v =>
    by_cases he : r = dst
    · subst he; simp [basicEff, h u (hi hr).1, h v (hi hr).2]
    · simp [basicEff, Function.update_apply, he, h r hr]
  | sub dst u v =>
    by_cases he : r = dst
    · subst he; simp [basicEff, h u (hi hr).1, h v (hi hr).2]
    · simp [basicEff, Function.update_apply, he, h r hr]
  | inc dst =>
    by_cases he : r = dst
    · subst he; simp [basicEff, h _ hr]
    · simp [basicEff, Function.update_apply, he, h r hr]
  | dec dst =>
    by_cases he : r = dst
    · subst he; simp [basicEff, h _ hr]
    · simp [basicEff, Function.update_apply, he, h r hr]
  | band dst u v =>
    by_cases he : r = dst
    · subst he; simp [basicEff, h u (hi hr).1, h v (hi hr).2]
    · simp [basicEff, Function.update_apply, he, h r hr]
  | bxor dst u v =>
    by_cases he : r = dst
    · subst he; simp [basicEff, h u (hi hr).1, h v (hi hr).2]
    · simp [basicEff, Function.update_apply, he, h r hr]
  | load dst a =>
    by_cases he : r = dst
    · subst he; simp [insLow] at hi; rw [hi] at hr; exact absurd hr (by simp)
    · simp [basicEff, Function.update_apply, he, h r hr]
  | store a s => exact h r hr
  | input dst a =>
    by_cases he : r = dst
    · subst he; simp [basicEff, h a (hi hr)]
    · simp [basicEff, Function.update_apply, he, h r hr]
  | advice dst a =>
    by_cases he : r = dst
    · subst he; simp [basicEff, h a (hi hr)]
    · simp [basicEff, Function.update_apply, he, h r hr]
  | coin dst =>
    by_cases he : r = dst
    · subst he; simp [insLow] at hi; rw [hi] at hr; exact absurd hr (by simp)
    · simp [basicEff, Function.update_apply, he, h r hr]
  | emit s => exact h r hr
  | jump _ => exact h r hr
  | zeroJump _ _ => exact h r hr
  | halt => exact h r hr
theorem exec_ni (L : ℕ → Bool) {c1 c2 : ℕ → Bool} {p : Stmt} {t t1 t2 : ℕ}
    {d1 d1' d2 d2' : DState}
    (h1 : Exec M inp adv c1 p t d1 t1 d1') (hL : LowOK L p)
    (h2 : Exec M inp adv c2 p t d2 t2 d2') (hd : LowEq L d1 d2) :
    t1 = t2 ∧ LowEq L d1' d2' := by
  induction h1 generalizing t2 d2 d2' with
  | ins i t d =>
    cases h2; exact ⟨rfl, basicEff_lowEq L i hL _ _ _ _ hd⟩
  | skip t d => cases h2; exact ⟨rfl, hd⟩
  | seq e1 e2 ih1 ih2 =>
    cases h2 with
    | seq f1 f2 =>
      obtain ⟨rfl, hl⟩ := ih1 hL.1 f1 hd
      exact ih2 hL.2 f2 hl
  | iteZ hz e ih =>
    cases h2 with
    | iteZ _ f => exact ih hL.2.1 f hd
    | iteNZ hnz _ => exact absurd (by rw [← hd _ hL.1]; exact hz) hnz
  | iteNZ hnz e ih =>
    cases h2 with
    | iteZ hz _ => exact absurd (by rw [hd _ hL.1]; exact hz) hnz
    | iteNZ _ f => obtain ⟨rfl, hl⟩ := ih hL.2.2 f hd; exact ⟨rfl, hl⟩
  | loopExit hz =>
    cases h2 with
    | loopExit _ => exact ⟨rfl, hd⟩
    | loopStep hnz _ _ => exact absurd (by rw [← hd _ hL.1]; exact hz) hnz
  | loopStep hnz e1 e2 ih1 ih2 =>
    cases h2 with
    | loopExit hz => exact absurd (by rw [hd _ hL.1]; exact hz) hnz
    | loopStep _ f1 f2 =>
      obtain ⟨rfl, hl⟩ := ih1 hL.2 f1 hd
      exact ih2 hL f2 hl
end NI
section NoCoin
variable {M : ℕ} {inp adv : List Bool}
def NoCoin : Stmt → Prop
  | .ins i => ∀ r, i ≠ .coin r
  | .seq p q => NoCoin p ∧ NoCoin q
  | .ite _ p q => NoCoin p ∧ NoCoin q
  | .loop _ b => NoCoin b
  | .skip => True
theorem exec_nocoin {c1 c2 : ℕ → Bool} {p : Stmt} {t t' : ℕ} {d d' : DState}
    (h : Exec M inp adv c1 p t d t' d') (hp : NoCoin p) : Exec M inp adv c2 p t d t' d' := by
  induction h with
  | ins i t d =>
    have : basicEff M inp adv (c1 t) d i = basicEff M inp adv (c2 t) d i := by
      cases i <;> simp_all [basicEff, NoCoin]
    rw [this]; exact Exec.ins i t d
  | skip t d => exact Exec.skip t d
  | seq _ _ ih1 ih2 => exact Exec.seq (ih1 hp.1) (ih2 hp.2)
  | iteZ hz _ ih => exact Exec.iteZ hz (ih hp.1)
  | iteNZ hnz _ ih => exact Exec.iteNZ hnz (ih hp.2)
  | loopExit hz => exact Exec.loopExit hz
  | loopStep hnz _ _ ih1 ih2 => exact Exec.loopStep hnz (ih1 hp) (ih2 hp)
theorem exec_det {c : ℕ → Bool} {p : Stmt} {t t1 t2 : ℕ} {d d1 d2 : DState}
    (h1 : Exec M inp adv c p t d t1 d1) (h2 : Exec M inp adv c p t d t2 d2) : t1 = t2 ∧ d1 = d2 := by
  induction h1 generalizing t2 d2 with
  | ins i t d => cases h2; exact ⟨rfl, rfl⟩
  | skip t d => cases h2; exact ⟨rfl, rfl⟩
  | seq e1 e2 ih1 ih2 =>
    cases h2 with
    | seq f1 f2 => obtain ⟨rfl, rfl⟩ := ih1 f1; exact ih2 f2
  | iteZ hz e ih =>
    cases h2 with
    | iteZ _ f => exact ih f
    | iteNZ hnz _ => exact absurd hz hnz
  | iteNZ hnz e ih =>
    cases h2 with
    | iteZ hz _ => exact absurd hz hnz
    | iteNZ _ f => obtain ⟨rfl, rfl⟩ := ih f; exact ⟨rfl, rfl⟩
  | loopExit hz =>
    cases h2 with
    | loopExit _ => exact ⟨rfl, rfl⟩
    | loopStep hnz _ _ => exact absurd hz hnz
  | loopStep hnz e1 e2 ih1 ih2 =>
    cases h2 with
    | loopExit hz => exact absurd hz hnz
    | loopStep _ f1 f2 => obtain ⟨rfl, rfl⟩ := ih1 f1; exact ih2 f2
end NoCoin
section Frame
variable {M : ℕ} {inp adv : List Bool} {coins : ℕ → Bool}
def wrI : BitInstr → Option ℕ
  | .constant dst _ => some dst
  | .copy dst _ => some dst
  | .add dst _ _ => some dst
  | .sub dst _ _ => some dst
  | .inc dst => some dst
  | .dec dst => some dst
  | .band dst _ _ => some dst
  | .bxor dst _ _ => some dst
  | .load dst _ => some dst
  | .input dst _ => some dst
  | .advice dst _ => some dst
  | .coin dst => some dst
  | _ => none
def Wr (x : ℕ) : Stmt → Bool
  | .ins i => decide (wrI i = some x)
  | .seq p q => Wr x p || Wr x q
  | .ite _ p q => Wr x p || Wr x q
  | .loop _ b => Wr x b
  | .skip => false
def isStore : BitInstr → Bool
  | .store _ _ => true
  | _ => false
def isEmit : BitInstr → Bool
  | .emit _ => true
  | _ => false
def AnyI (f : BitInstr → Bool) : Stmt → Bool
  | .ins i => f i
  | .seq p q => AnyI f p || AnyI f q
  | .ite _ p q => AnyI f p || AnyI f q
  | .loop _ b => AnyI f b
  | .skip => false
theorem basicEff_reg_frame (c : Bool) (d : DState) (i : BitInstr) (x : ℕ) (h : wrI i ≠ some x) :
    (basicEff M inp adv c d i).reg x = d.reg x := by
  cases i <;> simp_all [basicEff, wrI, Function.update_apply, Ne.symm]
theorem exec_reg_frame {p : Stmt} {t t' : ℕ} {d d' : DState} (x : ℕ)
    (h : Exec M inp adv coins p t d t' d') (hx : Wr x p = false) : d'.reg x = d.reg x := by
  induction h with
  | ins i t d => exact basicEff_reg_frame _ d i x (by simpa [Wr] using hx)
  | skip => rfl
  | seq _ _ ih1 ih2 => simp [Wr] at hx; rw [ih2 (by simp [hx]), ih1 (by simp [hx])]
  | iteZ _ _ ih => simp [Wr] at hx; exact ih (by simp [hx])
  | iteNZ _ _ ih => simp [Wr] at hx; exact ih (by simp [hx])
  | loopExit _ => rfl
  | loopStep _ _ _ ih1 ih2 => rw [ih2 hx, ih1 (by simpa [Wr] using hx)]
theorem exec_mem_frame {p : Stmt} {t t' : ℕ} {d d' : DState}
    (h : Exec M inp adv coins p t d t' d') (hx : AnyI isStore p = false) : d'.mem = d.mem := by
  induction h with
  | ins i t d => cases i <;> simp_all [basicEff, AnyI, isStore]
  | skip => rfl
  | seq _ _ ih1 ih2 => simp [AnyI] at hx; rw [ih2 (by simp [hx]), ih1 (by simp [hx])]
  | iteZ _ _ ih => simp [AnyI] at hx; exact ih (by simp [hx])
  | iteNZ _ _ ih => simp [AnyI] at hx; exact ih (by simp [hx])
  | loopExit _ => rfl
  | loopStep _ _ _ ih1 ih2 => rw [ih2 hx, ih1 (by simpa [AnyI] using hx)]
theorem exec_out_frame {p : Stmt} {t t' : ℕ} {d d' : DState}
    (h : Exec M inp adv coins p t d t' d') (hx : AnyI isEmit p = false) : d'.output = d.output := by
  induction h with
  | ins i t d => cases i <;> simp_all [basicEff, AnyI, isEmit]
  | skip => rfl
  | seq _ _ ih1 ih2 => simp [AnyI] at hx; rw [ih2 (by simp [hx]), ih1 (by simp [hx])]
  | iteZ _ _ ih => simp [AnyI] at hx; exact ih (by simp [hx])
  | iteNZ _ _ ih => simp [AnyI] at hx; exact ih (by simp [hx])
  | loopExit _ => rfl
  | loopStep _ _ _ ih1 ih2 => rw [ih2 hx, ih1 (by simpa [AnyI] using hx)]
theorem Spec.frame {P Q : ℕ → DState → Prop} {p : Stmt} {B : ℕ}
    (h : Spec M inp adv coins P p Q B) (F : DState → Prop)
    (hpres : ∀ t d t' d', Exec M inp adv coins p t d t' d' → F d → F d') :
    Spec M inp adv coins (fun t d => P t d ∧ F d) p (fun t d => Q t d ∧ F d) B := by
  intro t d ⟨hp, hf⟩
  obtain ⟨h1, h2⟩ := h t d hp
  exact ⟨h1, fun t' d' he => ⟨⟨(h2 t' d' he).1, hpres _ _ _ _ he hf⟩, (h2 t' d' he).2⟩⟩
theorem Spec.keep {P Q : ℕ → DState → Prop} {p : Stmt} {B : ℕ}
    (h : Spec M inp adv coins P p Q B) (S : List (ℕ × ℕ)) (hS : ∀ x ∈ S, Wr x.1 p = false) :
    Spec M inp adv coins (fun t d => P t d ∧ ∀ x ∈ S, d.reg x.1 = x.2) p
      (fun t d => Q t d ∧ ∀ x ∈ S, d.reg x.1 = x.2) B :=
  Spec.frame h _ (fun _ _ _ _ he hf x hx => by rw [exec_reg_frame x.1 he (hS x hx)]; exact hf x hx)
theorem Spec.keepMem {P Q : ℕ → DState → Prop} {p : Stmt} {B : ℕ}
    (h : Spec M inp adv coins P p Q B) (F : (ℕ → Bool) → Prop) (hS : AnyI isStore p = false) :
    Spec M inp adv coins (fun t d => P t d ∧ F d.mem) p (fun t d => Q t d ∧ F d.mem) B :=
  Spec.frame h _ (fun _ _ _ _ he hf => by rw [exec_mem_frame he hS]; exact hf)
theorem Spec.keepOut {P Q : ℕ → DState → Prop} {p : Stmt} {B : ℕ}
    (h : Spec M inp adv coins P p Q B) (F : List Bool → Prop) (hS : AnyI isEmit p = false) :
    Spec M inp adv coins (fun t d => P t d ∧ F d.output) p (fun t d => Q t d ∧ F d.output) B :=
  Spec.frame h _ (fun _ _ _ _ he hf => by rw [exec_out_frame he hS]; exact hf)
def RegsEq (S : List (ℕ × ℕ)) (d : DState) : Prop := ∀ x ∈ S, d.reg x.1 = x.2
theorem spec_accum (c a s N A0 S0 : ℕ) (hca : c ≠ a) (hcs : c ≠ s) (has : a ≠ s)
    (hM : A0 + N * S0 < M) (hN : N < M) :
    Spec M inp adv coins (fun _ d => d.reg c = N ∧ d.reg a = A0 ∧ d.reg s = S0)
      (.loop c (.seq (SMP.lst [.add a a s]) (.ins (.dec c))))
      (fun _ d => d.reg c = 0 ∧ d.reg a = A0 + N * S0 ∧ d.reg s = S0) (N * (1 + 1 + 2) + 1) := by
  refine Spec.conseq (Spec.repL c [.add a a s] N
    (fun k _ d => d.reg c = N - k ∧ d.reg a = A0 + k * S0 ∧ d.reg s = S0 ∧ k ≤ N) _ ?_ ?_)
    (fun t d ⟨h1, h2, h3⟩ => ⟨by omega, by simp [h2], h3, by omega⟩) (fun _ _ h => h) le_rfl
  · intro k hk t d ⟨h1, h2, h3, _⟩
    have hk1 : (k + 1) * S0 ≤ N * S0 := Nat.mul_le_mul_right _ (by omega)
    refine ⟨by omega, ?_⟩
    simp only [runL, basicEff, Function.update_apply, if_neg hca, if_neg (Ne.symm hcs),
      if_neg (Ne.symm has), if_neg (Ne.symm hca), h1, h2, h3, ↓reduceIte]
    refine ⟨?_, ?_, trivial, by omega⟩
    · rw [dec_val _ (by omega) (by omega)]; omega
    · have e : k * S0 + S0 = (k + 1) * S0 := by ring
      rw [Nat.mod_eq_of_lt (by omega)]; omega
  · intro t d ⟨h1, h2, h3, _⟩; exact ⟨by omega, by omega, h2, h3⟩
end Frame
end SMP
end MaoLowDegree.Counterexample
open Classical
noncomputable section
set_option autoImplicit false
namespace MaoLowDegree.Counterexample
namespace SMP
open DSL BitInstr
def rep (c : ℕ) (b : Stmt) : Stmt := .loop c (.seq b (.ins (dec c)))
def readN : Stmt := .seq (lst [constant 1 0, constant 20 0, input 21 20])
  (.loop 21 (lst [inc 1, inc 20, input 21 20]))
def readM : Stmt := .seq (lst [constant 2 0, constant 20 0, advice 21 20])
  (.loop 21 (lst [inc 2, inc 20, advice 21 20]))
def readK : Stmt := .seq (lst [inc 20, constant 3 0, advice 21 20])
  (.seq (.loop 21 (lst [inc 3, inc 20, advice 21 20])) (lst [inc 20, copy 14 20]))
def mkConsts (r : ℕ) : Stmt :=
  .seq (lst [constant 6 1, constant 7 8, constant 13 4, constant 8 r, add 4 1 1, constant 5 0, copy 22 1])
  (.seq (rep 22 (lst [add 5 5 4]))
  (.seq (lst [copy 22 3]) (.seq (rep 22 (lst [add 5 5 3]))
  (.seq (lst [constant 9 0, copy 22 4]) (.seq (rep 22 (lst [add 9 9 7]))
  (.seq (lst [constant 10 0, copy 22 3]) (.seq (rep 22 (lst [add 10 10 7]))
  (.seq (lst [add 11 10 7, constant 12 0, copy 22 1]) (.seq (rep 22 (lst [add 12 12 9]))
  (.seq (lst [add 12 12 7, inc 12, inc 12, inc 12, copy 15 14, copy 22 1])
  (rep 22 (.seq (lst [copy 23 8]) (rep 23 (lst [add 15 15 2]))))))))))))))
def KJ : Stmt := .seq (lst [advice 34 26, inc 26, copy 33 28, copy 25 30])
  (rep 25 (lst [load 35 33, band 35 35 34, store 32 35, add 32 32 7, add 33 33 7, inc 31]))
def KR : Stmt := .seq (lst [copy 32 29, constant 31 0, copy 24 2])
  (.seq (rep 24 KJ) (lst [copy 30 31, copy 38 28, copy 28 29, copy 29 38]))
def VK : Stmt := .seq (lst [constant 37 0, copy 33 28, copy 25 30])
  (.seq (rep 25 (lst [advice 19 36, inc 36, load 35 33, band 35 35 19, bxor 37 37 35, add 33 33 7]))
  (lst [store 27 37, add 27 27 7]))
def VI : Stmt := .seq (lst [constant 28 0, constant 29 1, store 28 6, constant 30 1, copy 23 8])
  (.seq (rep 23 KR) (.seq (lst [copy 36 15, copy 24 3]) (rep 24 VK)))
def VEC : Stmt := .seq (lst [constant 27 2, copy 26 14, copy 22 1]) (rep 22 VI)
def prologue (r : ℕ) : Stmt := .seq readN (.seq readM (.seq readK (.seq (mkConsts r) VEC)))
def BJ : Stmt := .seq (lst [copy 50 6, copy 45 43, copy 46 44, copy 49 4])
  (.seq (rep 49 (lst [load 51 45, load 52 46, bxor 53 51 52, bxor 53 53 6, band 50 50 53,
      add 45 45 7, add 46 46 7]))
  (lst [add 42 42 50, add 44 44 9]))
def BI : Stmt := .seq (lst [constant 44 3, copy 48 1]) (.seq (rep 48 BJ) (lst [add 43 43 9]))
def DRAW : Stmt := .seq (lst [constant 40 3, copy 41 5]) (rep 41 (lst [coin 51, store 40 51, add 40 40 7]))
def CHECK : Stmt := .seq (lst [constant 42 0, constant 43 3, copy 47 1])
  (.seq (rep 47 BI) (lst [sub 39 42 1]))
def body : Stmt := .seq DRAW CHECK
def EJ : Stmt := .seq (lst [constant 55 0, copy 45 43, copy 46 44, copy 49 4])
  (.seq (rep 49 (lst [load 52 45, load 51 46, bxor 53 51 52, bxor 56 55 52, band 56 53 56,
      bxor 55 55 56, add 45 45 7, add 46 46 7]))
  (lst [add 54 54 55, add 44 44 9]))
def EI : Stmt := .seq (lst [constant 54 0, constant 44 3, copy 48 1])
  (.seq (rep 48 EJ)
  (.seq (lst [constant 57 0, copy 59 3]) (.seq (rep 59 (lst [add 57 57 54]))
  (.seq (lst [add 57 57 57, add 57 57 57, add 57 57 57, add 58 57 13, copy 59 3])
  (.seq (rep 59 (lst [load 51 60, store 58 51, add 60 60 7, add 58 58 7]))
  (lst [add 43 43 9]))))))
def E1 : Stmt := .seq (lst [constant 43 3, constant 60 2, copy 47 1]) (rep 47 EI)
def EA : Stmt := .seq (lst [dec 66, copy 68 66, load 75 69, load 76 70, copy 71 69, add 71 71 7,
    copy 72 70, add 72 72 7, copy 74 73])
  (.seq (rep 68 (lst [load 77 71, load 78 72, load 79 74, band 80 75 78, band 81 77 76,
      bxor 80 80 81, band 80 80 79, bxor 82 82 80, add 71 71 7, add 72 72 7, add 74 74 7]))
  (lst [add 69 69 7, add 70 70 7, add 73 73 11]))
def EV : Stmt := .seq (lst [constant 82 0, copy 69 61, copy 70 62, copy 73 12, copy 66 3, copy 67 3])
  (.seq (rep 67 EA) (lst [emit 82, add 62 62 10]))
def EU : Stmt := .seq (lst [dec 65, copy 64 65, add 62 61 10]) (.seq (rep 64 EV) (lst [add 61 61 10]))
def E2 : Stmt := .seq (lst [constant 61 4, copy 63 1, copy 65 1]) (rep 63 EU)
def epilogue : Stmt := .seq E1 E2
def mainProg (r : ℕ) : Stmt :=
  .seq (prologue r) (.seq (.ins (constant 39 1)) (.seq (.loop 39 body) epilogue))
def LB (x : ℕ) : Bool := decide ((1 ≤ x ∧ x ≤ 15) ∨ x = 41 ∨ x = 47 ∨ x = 48 ∨ x = 49)
def LE (x : ℕ) : Bool := decide ((1 ≤ x ∧ x ≤ 15) ∨ x = 47 ∨ x = 48 ∨ x = 49 ∨ x = 59 ∨
  x = 63 ∨ x = 64 ∨ x = 65 ∨ x = 66 ∨ x = 67 ∨ x = 68)
theorem body_low : LowOK LB body := by
  simp [LowOK, body, DRAW, CHECK, BI, BJ, rep, lst, insLow, LB]
theorem epi_low : LowOK LE epilogue := by
  simp [LowOK, epilogue, E1, E2, EI, EJ, EU, EV, EA, rep, lst, insLow, LE]
section Acc
variable {M : ℕ} {inp adv : List Bool} {coins : ℕ → Bool}
theorem accum_step {P Q : ℕ → DState → Prop} (c a s N A0 S0 : ℕ) (Rest : List (ℕ × ℕ))
    (hW : ∀ x ∈ Rest, Wr x.1 (rep c (lst [add a a s])) = false)
    (hca : c ≠ a) (hcs : c ≠ s) (has : a ≠ s) (hM : A0 + N * S0 < M) (hN : N < M)
    (hP : ∀ t d, P t d → d.reg c = N ∧ d.reg a = A0 ∧ d.reg s = S0 ∧ RegsEq Rest d)
    (hQ : ∀ t d, d.reg c = 0 → d.reg a = A0 + N * S0 → d.reg s = S0 → RegsEq Rest d → Q t d) :
    Spec M inp adv coins P (rep c (lst [add a a s])) Q (N * (1 + 1 + 2) + 1) :=
  Spec.conseq (Spec.keep (spec_accum c a s N A0 S0 hca hcs has hM hN) Rest hW)
    (fun t d h => let ⟨a1, a2, a3, a4⟩ := hP t d h; ⟨⟨a1, a2, a3⟩, a4⟩)
    (fun t d ⟨⟨a1, a2, a3⟩, a4⟩ => hQ t d a1 a2 a3 a4) le_rfl
end Acc
end SMP
end MaoLowDegree.Counterexample
open Classical
noncomputable section
set_option autoImplicit false
namespace MaoLowDegree.Counterexample
namespace SMP
open DSL BitInstr
section NI
variable {M : ℕ} {inp adv : List Bool}
theorem exec_shift {c : ℕ → Bool} {p : Stmt} {t t' : ℕ} {d d' : DState} (k : ℕ)
    (h : Exec M inp adv c p t d t' d') :
    Exec M inp adv (fun s => c (s - k)) p (t + k) d (t' + k) d' := by
  induction h with
  | ins i t d =>
    have := Exec.ins (M := M) (input := inp) (advice := adv) (coins := fun s => c (s - k)) i (t + k) d
    simp only [Nat.add_sub_cancel] at this
    rwa [show t + 1 + k = t + k + 1 by omega]
  | skip t d => exact Exec.skip _ _
  | seq _ _ ih1 ih2 => exact Exec.seq ih1 ih2
  | @iteZ r p q t0 t0' d0 d0' hz _ ih =>
    refine Exec.iteZ hz ?_
    rwa [show t0 + k + 1 = t0 + 1 + k by omega]
  | @iteNZ r p q t0 t0' d0 d0' hz _ ih =>
    rw [show t0' + 1 + k = (t0' + k) + 1 by omega]
    refine Exec.iteNZ hz ?_
    rwa [show t0 + k + 1 = t0 + 1 + k by omega]
  | @loopExit r b t0 d0 hz =>
    rw [show t0 + 1 + k = t0 + k + 1 by omega]
    exact Exec.loopExit hz
  | @loopStep r b t0 t1 t2 d0 d1 d2 hz _ _ ih1 ih2 =>
    refine Exec.loopStep (t₁ := t1 + k) (d₁ := d1) hz ?_ ?_
    · rwa [show t0 + k + 1 = t0 + 1 + k by omega]
    · rwa [show t1 + k + 1 = t1 + 1 + k by omega]
theorem exec_mono {c : ℕ → Bool} {p : Stmt} {t t' : ℕ} {d d' : DState}
    (h : Exec M inp adv c p t d t' d') : t ≤ t' := by
  induction h <;> omega
theorem exec_ni2 (L : ℕ → Bool) {c1 c2 : ℕ → Bool} {p : Stmt} {t s t1 t2 : ℕ}
    {d1 d1' d2 d2' : DState}
    (h1 : Exec M inp adv c1 p t d1 t1 d1') (hL : LowOK L p)
    (h2 : Exec M inp adv c2 p s d2 t2 d2') (hd : LowEq L d1 d2) :
    t1 - t = t2 - s ∧ LowEq L d1' d2' := by
  have e1 := exec_shift s h1
  have e2 := exec_shift t h2
  rw [Nat.add_comm s t] at e2
  obtain ⟨ht, hl⟩ := exec_ni L e1 hL e2 hd
  have := exec_mono h1
  have := exec_mono h2
  exact ⟨by omega, hl⟩
end NI
def bn (b : Bool) : ℕ := if b then 1 else 0
theorem bn_mod {M : ℕ} (hM : 2 ≤ M) (b : Bool) : (if b = true then 1 else 0) % M = bn b := by
  cases b <;> simp [bn, Nat.mod_eq_of_lt (show 1 < M by omega)]
theorem bn_odd (b : Bool) : (bn b % 2 == 1) = b := by cases b <;> rfl
theorem bn_le (b : Bool) : bn b ≤ 1 := by cases b <;> simp [bn]
theorem one_odd : (1 % 2 == 1) = true := rfl
theorem eqUp_succ (f g : ℕ → Bool) (l : ℕ) :
    decide (∀ x < l + 1, f x = g x) = (decide (∀ x < l, f x = g x) && ((f l ^^ g l) ^^ true)) := by
  have key : (∀ x < l + 1, f x = g x) ↔ (∀ x < l, f x = g x) ∧ f l = g l := by
    constructor
    · intro h; exact ⟨fun x hx => h x (by omega), h l (by omega)⟩
    · rintro ⟨h1, h2⟩ x hx
      rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | h
      · exact h1 x h
      · subst h; exact h2
  rw [Bool.eq_iff_iff, decide_eq_true_iff, key, Bool.and_eq_true, decide_eq_true_iff]
  cases f l <;> cases g l <;> simp
end SMP
end MaoLowDegree.Counterexample
open Classical
noncomputable section
set_option autoImplicit false
namespace MaoLowDegree.Counterexample
namespace SMP
open DSL BitInstr
section Body
variable {M : ℕ} {inp adv : List Bool} {coins : ℕ → Bool}
def drawMem (coins : ℕ → Bool) (m0 : ℕ → Bool) (T k : ℕ) (a : ℕ) : Bool :=
  if a % 8 = 3 ∧ a / 8 < k then coins (T + 3 + 6 * (a / 8)) else m0 a
theorem drawMem_succ (m0 : ℕ → Bool) (T k : ℕ) :
    Function.update (drawMem coins m0 T k) (8 * k + 3) (coins (T + 3 + 6 * k)) =
      drawMem coins m0 T (k + 1) := by
  funext a
  rw [Function.update_apply]
  unfold drawMem
  by_cases ha : a = 8 * k + 3
  · subst ha; rw [if_pos rfl, if_pos (by omega)]; congr 2; omega
  · rw [if_neg ha]
    by_cases h : a % 8 = 3 ∧ a / 8 < k
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]
theorem spec_DRAW (T nd : ℕ) (m0 : ℕ → Bool) (hM : 8 * nd + 16 < M) :
    Spec M inp adv coins (fun t d => t = T ∧ d.reg 5 = nd ∧ d.reg 7 = 8 ∧ d.mem = m0) DRAW
      (fun t d => t = T + 3 + 6 * nd ∧ d.reg 41 = 0 ∧ d.reg 5 = nd ∧ d.reg 7 = 8 ∧
        d.mem = drawMem coins m0 T nd)
      (2 + (nd * (3 + 1 + 2) + 1)) := by
  have hM2 : 2 ≤ M := by omega
  unfold DRAW
  apply Spec.seq (Q := fun t d => t = T + 2 + 6 * 0 ∧ d.reg 40 = 8 * 0 + 3 ∧ d.reg 41 = nd - 0 ∧
      d.reg 5 = nd ∧ d.reg 7 = 8 ∧ 0 ≤ nd ∧ d.mem = drawMem coins m0 T 0)
  · apply Spec.lst
    rintro t d ⟨rfl, h5, h7, hm⟩
    simp only [runL, basicEff, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, h5, h7, hm,
      List.length_cons, List.length_nil]
    repeat' apply And.intro
    all_goals first | trivial | omega | (rw [Nat.mod_eq_of_lt (by omega)] <;> omega) |
      (rw [dec_val _ (by omega) (by omega)] <;> omega) | (funext a; simp [drawMem])
  · apply Spec.repL 41 _ nd (fun k t d => t = T + 2 + 6 * k ∧ d.reg 40 = 8 * k + 3 ∧
      d.reg 41 = nd - k ∧ d.reg 5 = nd ∧ d.reg 7 = 8 ∧ k ≤ nd ∧ d.mem = drawMem coins m0 T k)
    · intro k hk t d ⟨ht, h40, h41, h5, h7, _, hm⟩
      refine ⟨by omega, ?_⟩
      simp only [runL, basicEff, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, h40, h41, h5,
        h7, hm, List.length_cons, List.length_nil, bn_mod hM2, bn_odd]
      repeat' apply And.intro
      all_goals first | trivial | omega | (rw [Nat.mod_eq_of_lt (by omega)] <;> omega) |
        (rw [dec_val _ (by omega) (by omega)] <;> omega) | (rw [ht, show T + 2 + 6 * k + 1 = T + 3 + 6 * k by omega]; exact drawMem_succ m0 T k)
    · intro t d ⟨ht, _, h41, h5, h7, _, hm⟩
      exact ⟨by omega, ⟨by omega, by omega, h5, h7, hm⟩⟩
def keyb (m : ℕ → Bool) (kk i l : ℕ) : Bool := m (8 * (i * kk + l) + 3)
def eqK (m : ℕ → Bool) (kk i i' : ℕ) : Bool := decide (∀ l < kk, keyb m kk i l = keyb m kk i' l)
def rowS (m : ℕ → Bool) (kk i N : ℕ) : ℕ := ∑ x ∈ Finset.range N, bn (eqK m kk i x)
def TTv (m : ℕ → Bool) (kk n N : ℕ) : ℕ := ∑ i ∈ Finset.range N, rowS m kk i n
theorem rowS_le (m : ℕ → Bool) (kk i N : ℕ) : rowS m kk i N ≤ N := by
  unfold rowS
  calc _ ≤ ∑ _x ∈ Finset.range N, 1 := Finset.sum_le_sum (fun x _ => bn_le _)
    _ = N := by simp
theorem TTv_le (m : ℕ → Bool) (kk n N : ℕ) : TTv m kk n N ≤ N * n := by
  unfold TTv
  calc _ ≤ ∑ _x ∈ Finset.range N, n := Finset.sum_le_sum (fun x _ => rowS_le _ _ _ _)
    _ = N * n := by simp
theorem spec_BJ (n kk i i' TT0 : ℕ) (m : ℕ → Bool) (hi : i < n) (hi' : i' < n)
    (hM : 8 * ((n + 1) * kk) + 16 < M) (hT : TT0 + 1 < M) :
    Spec M inp adv coins
      (fun _ d => d.reg 43 = 8 * (i * kk) + 3 ∧ d.reg 44 = 8 * (i' * kk) + 3 ∧ d.reg 42 = TT0 ∧
        d.reg 6 = 1 ∧ d.reg 7 = 8 ∧ d.reg 4 = kk ∧ d.reg 9 = kk * 8 ∧ d.mem = m)
      BJ
      (fun _ d => d.reg 43 = 8 * (i * kk) + 3 ∧ d.reg 44 = 8 * ((i' + 1) * kk) + 3 ∧
        d.reg 42 = TT0 + bn (eqK m kk i i') ∧
        d.reg 6 = 1 ∧ d.reg 7 = 8 ∧ d.reg 4 = kk ∧ d.reg 9 = kk * 8 ∧ d.mem = m ∧ d.reg 49 = 0)
      (4 + (kk * (7 + 1 + 2) + 1 + 2)) := by
  have hM2 : 2 ≤ M := by omega
  have hik : i * kk + kk ≤ n * kk := by nlinarith
  have hik' : i' * kk + kk ≤ n * kk := by nlinarith
  have hnk : (n + 1) * kk = n * kk + kk := by ring
  have hsk : (i' + 1) * kk = i' * kk + kk := by ring
  unfold BJ
  let I : ℕ → ℕ → DState → Prop := fun l _ d => d.reg 49 = kk - l ∧
      d.reg 45 = 8 * (i * kk + l) + 3 ∧ d.reg 46 = 8 * (i' * kk + l) + 3 ∧
      d.reg 50 = bn (decide (∀ x < l, keyb m kk i x = keyb m kk i' x)) ∧ l ≤ kk ∧
      d.reg 43 = 8 * (i * kk) + 3 ∧ d.reg 44 = 8 * (i' * kk) + 3 ∧ d.reg 42 = TT0 ∧
      d.reg 6 = 1 ∧ d.reg 7 = 8 ∧ d.reg 4 = kk ∧ d.reg 9 = kk * 8 ∧ d.mem = m
  apply Spec.seq (Q := I 0)
  · apply Spec.lst
    rintro t d ⟨h43, h44, h42, h6, h7, h4, h9, hm⟩
    simp only [I, runL, basicEff, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, h43, h44,
      h42, h6, h7, h4, h9, hm, List.length_cons, List.length_nil]
    repeat' apply And.intro
    all_goals first | trivial | omega | (rw [Nat.mod_eq_of_lt (by omega)] <;> omega) |
      (rw [dec_val _ (by omega) (by omega)] <;> omega) | (rw [Nat.mod_eq_of_lt (by omega)]; simp [bn])
  apply Spec.seq (Q := fun t d => I kk t d ∧ d.reg 49 = 0)
  · apply Spec.repL 49 _ kk I
    · intro l hl t d ⟨h49, h45, h46, h50, _, h43, h44, h42, h6, h7, h4, h9, hm⟩
      refine ⟨by omega, ?_⟩
      simp only [I, runL, basicEff, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, h43, h44,
        h42, h6, h7, h4, h9, hm, h45, h46, h49, h50, List.length_cons, List.length_nil,
        bn_mod hM2, bn_odd, one_odd]
      repeat' apply And.intro
      all_goals first | trivial | omega | (rw [Nat.mod_eq_of_lt (by omega)] <;> omega) |
        (rw [dec_val _ (by omega) (by omega)] <;> omega) | (rw [eqUp_succ]; rfl)
    · intro t d hI
      exact ⟨by have := hI.1; have := hI.2.2.2.2.1; omega, hI, by have := hI.1; have := hI.2.2.2.2.1; omega⟩
  · apply Spec.lst
    rintro t d ⟨⟨_, h45, h46, h50, _, h43, h44, h42, h6, h7, h4, h9, hm⟩, h49⟩
    simp only [runL, basicEff, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, h43, h44,
      h42, h6, h7, h4, h9, hm, h50, h49, List.length_cons, List.length_nil]
    have := bn_le (eqK m kk i i')
    repeat' apply And.intro
    all_goals first | trivial | omega | (rw [Nat.mod_eq_of_lt (by omega)] <;> omega) |
      (rw [dec_val _ (by omega) (by omega)] <;> omega) | (rw [Nat.mod_eq_of_lt (by unfold eqK at this; omega)]; rfl)
def BJB (kk : ℕ) : ℕ := 4 + (kk * (7 + 1 + 2) + 1 + 2)
def BIB (n kk : ℕ) : ℕ := 2 + (n * (BJB kk + 1 + 2) + 1 + 1)
theorem spec_BI (n kk i TT0 : ℕ) (m : ℕ → Bool) (hi : i < n)
    (hM : 8 * ((n + 1) * kk) + 16 < M) (hT : TT0 + n < M) :
    Spec M inp adv coins
      (fun _ d => d.reg 43 = 8 * (i * kk) + 3 ∧ d.reg 42 = TT0 ∧ d.reg 1 = n ∧
        d.reg 6 = 1 ∧ d.reg 7 = 8 ∧ d.reg 4 = kk ∧ d.reg 9 = kk * 8 ∧ d.mem = m ∧ d.reg 49 = 0)
      BI
      (fun _ d => d.reg 43 = 8 * ((i + 1) * kk) + 3 ∧ d.reg 42 = TT0 + rowS m kk i n ∧ d.reg 1 = n ∧
        d.reg 6 = 1 ∧ d.reg 7 = 8 ∧ d.reg 4 = kk ∧ d.reg 9 = kk * 8 ∧ d.mem = m ∧ d.reg 49 = 0 ∧
        d.reg 48 = 0)
      (BIB n kk) := by
  have hM2 : 2 ≤ M := by omega
  have hik : i * kk + kk ≤ n * kk := by nlinarith
  have hnk : (n + 1) * kk = n * kk + kk := by ring
  have hsk : (i + 1) * kk = i * kk + kk := by ring
  unfold BI BIB
  let I : ℕ → ℕ → DState → Prop := fun i' _ d => d.reg 48 = n - i' ∧
      d.reg 44 = 8 * (i' * kk) + 3 ∧ d.reg 42 = TT0 + rowS m kk i i' ∧ i' ≤ n ∧
      d.reg 43 = 8 * (i * kk) + 3 ∧ d.reg 1 = n ∧
      d.reg 6 = 1 ∧ d.reg 7 = 8 ∧ d.reg 4 = kk ∧ d.reg 9 = kk * 8 ∧ d.mem = m ∧ d.reg 49 = 0
  apply Spec.seq (Q := I 0)
  · apply Spec.lst
    rintro t d ⟨h43, h42, h1, h6, h7, h4, h9, hm, h49⟩
    simp only [I, runL, basicEff, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, h43,
      h42, h1, h6, h7, h4, h9, hm, h49, List.length_cons, List.length_nil]
    repeat' apply And.intro
    all_goals first | trivial | omega | (rw [Nat.mod_eq_of_lt (by omega)] <;> omega) |
      (simp [rowS])
  apply Spec.seq (Q := fun t d => I n t d ∧ d.reg 48 = 0)
  · apply Spec.rep 48 BJ n (BJB kk) I
      (fun i' _ d => (d.reg 43 = 8 * (i * kk) + 3 ∧ d.reg 44 = 8 * (i' * kk) + 3 ∧
        d.reg 42 = TT0 + rowS m kk i i' ∧
        d.reg 6 = 1 ∧ d.reg 7 = 8 ∧ d.reg 4 = kk ∧ d.reg 9 = kk * 8 ∧ d.mem = m) ∧
        ∀ x ∈ [(48, n - i'), (1, n)], d.reg x.1 = x.2)
      (fun i' _ d => (d.reg 43 = 8 * (i * kk) + 3 ∧ d.reg 44 = 8 * ((i' + 1) * kk) + 3 ∧
        d.reg 42 = TT0 + rowS m kk i i' + bn (eqK m kk i i') ∧
        d.reg 6 = 1 ∧ d.reg 7 = 8 ∧ d.reg 4 = kk ∧ d.reg 9 = kk * 8 ∧ d.mem = m ∧ d.reg 49 = 0) ∧
        ∀ x ∈ [(48, n - i'), (1, n)], d.reg x.1 = x.2)
    · intro i' hi'
      have := rowS_le m kk i i'
      exact Spec.keep (spec_BJ n kk i i' _ m hi hi' hM (by omega)) _
        (by simp [Wr, wrI, BJ, rep, lst])
    · intro i' hi' t d ⟨h48, h44, h42, _, h43, h1, h6, h7, h4, h9, hm, _⟩
      refine ⟨by omega, ⟨h43, h44, h42, h6, h7, h4, h9, hm⟩, ?_⟩
      simp [h48, h1]
    · intro i' hi' t d ⟨⟨h43, h44, h42, h6, h7, h4, h9, hm, h49⟩, hk⟩
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
        and_true] at hk
      obtain ⟨h48, h1⟩ := hk
      have := rowS_le m kk i i'
      have := bn_le (eqK m kk i i')
      simp only [I, basicEff, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, h43, h44,
        h42, h6, h7, h4, h9, hm, h49, h48, h1]
      repeat' apply And.intro
      all_goals first | trivial | omega | (rw [dec_val _ (by omega) (by omega)] <;> omega) |
        (simp [rowS, Finset.sum_range_succ]; ring)
    · intro t d hI
      exact ⟨by have := hI.1; have := hI.2.2.2.1; omega, hI, by have := hI.1; have := hI.2.2.2.1; omega⟩
  · apply Spec.lst
    rintro t d ⟨⟨_, _, h42, _, h43, h1, h6, h7, h4, h9, hm, h49⟩, h48⟩
    simp only [runL, basicEff, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, h43,
      h42, h6, h7, h4, h9, hm, h49, h48, h1, List.length_cons, List.length_nil]
    repeat' apply And.intro
    all_goals first | trivial | omega | (rw [Nat.mod_eq_of_lt (by omega)] <;> omega)
def CKB (n kk : ℕ) : ℕ := 3 + (n * (BIB n kk + 1 + 2) + 1 + 1)
theorem spec_CHECK (n kk : ℕ) (m : ℕ → Bool)
    (hM : 8 * ((n + 1) * kk) + 16 < M) (hT : n * n + n < M) :
    Spec M inp adv coins
      (fun _ d => d.reg 1 = n ∧ d.reg 6 = 1 ∧ d.reg 7 = 8 ∧ d.reg 4 = kk ∧ d.reg 9 = kk * 8 ∧
        d.mem = m ∧ d.reg 49 = 0 ∧ d.reg 48 = 0)
      CHECK
      (fun _ d => d.reg 39 = (TTv m kk n n + M - n) % M ∧ d.reg 1 = n ∧
        d.reg 6 = 1 ∧ d.reg 7 = 8 ∧ d.reg 4 = kk ∧ d.reg 9 = kk * 8 ∧ d.mem = m ∧ d.reg 49 = 0 ∧
        d.reg 48 = 0 ∧ d.reg 47 = 0)
      (CKB n kk) := by
  have hM2 : 2 ≤ M := by omega
  unfold CHECK CKB
  let I : ℕ → ℕ → DState → Prop := fun i _ d => d.reg 47 = n - i ∧
      d.reg 43 = 8 * (i * kk) + 3 ∧ d.reg 42 = TTv m kk n i ∧ i ≤ n ∧ d.reg 1 = n ∧
      d.reg 6 = 1 ∧ d.reg 7 = 8 ∧ d.reg 4 = kk ∧ d.reg 9 = kk * 8 ∧ d.mem = m ∧ d.reg 49 = 0 ∧
      d.reg 48 = 0
  apply Spec.seq (Q := I 0)
  · apply Spec.lst
    rintro t d ⟨h1, h6, h7, h4, h9, hm, h49, h48⟩
    simp only [I, runL, basicEff, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte,
      h1, h6, h7, h4, h9, hm, h49, h48, List.length_cons, List.length_nil]
    repeat' apply And.intro
    all_goals first | trivial | omega | (rw [Nat.mod_eq_of_lt (by omega)] <;> omega) |
      (simp [TTv])
  apply Spec.seq (Q := fun t d => I n t d ∧ d.reg 47 = 0)
  · apply Spec.rep 47 BI n (BIB n kk) I
      (fun i _ d => (d.reg 43 = 8 * (i * kk) + 3 ∧ d.reg 42 = TTv m kk n i ∧ d.reg 1 = n ∧
        d.reg 6 = 1 ∧ d.reg 7 = 8 ∧ d.reg 4 = kk ∧ d.reg 9 = kk * 8 ∧ d.mem = m ∧ d.reg 49 = 0) ∧
        ∀ x ∈ [(47, n - i)], d.reg x.1 = x.2)
      (fun i _ d => (d.reg 43 = 8 * ((i + 1) * kk) + 3 ∧ d.reg 42 = TTv m kk n i + rowS m kk i n ∧
        d.reg 1 = n ∧
        d.reg 6 = 1 ∧ d.reg 7 = 8 ∧ d.reg 4 = kk ∧ d.reg 9 = kk * 8 ∧ d.mem = m ∧ d.reg 49 = 0 ∧
        d.reg 48 = 0) ∧
        ∀ x ∈ [(47, n - i)], d.reg x.1 = x.2)
    · intro i hi
      have := TTv_le m kk n i
      have : i * n + n ≤ n * n := by nlinarith
      exact Spec.keep (spec_BI n kk i _ m hi hM (by omega)) _
        (by simp [Wr, wrI, BI, BJ, rep, lst])
    · intro i hi t d ⟨h47, h43, h42, _, h1, h6, h7, h4, h9, hm, h49, _⟩
      refine ⟨by omega, ⟨h43, h42, h1, h6, h7, h4, h9, hm, h49⟩, ?_⟩
      simp [h47]
    · intro i hi t d ⟨⟨h43, h42, h1, h6, h7, h4, h9, hm, h49, h48⟩, hk⟩
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
        and_true] at hk
      simp only [I, basicEff, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, h43,
        h42, h6, h7, h4, h9, hm, h49, h48, h1, hk]
      repeat' apply And.intro
      all_goals first | trivial | omega | (rw [dec_val _ (by omega) (by omega)] <;> omega) |
        (simp [TTv, Finset.sum_range_succ]; try ring)
    · intro t d hI
      exact ⟨by have := hI.1; have := hI.2.2.2.1; omega, hI, by have := hI.1; have := hI.2.2.2.1; omega⟩
  · apply Spec.lst
    rintro t d ⟨⟨_, _, h42, _, h1, h6, h7, h4, h9, hm, h49, h48⟩, h47⟩
    simp only [runL, basicEff, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte,
      h42, h6, h7, h4, h9, hm, h49, h48, h1, h47, List.length_cons, List.length_nil]
    repeat' apply And.intro
    all_goals first | trivial | omega
end Body
end SMP
end MaoLowDegree.Counterexample
namespace MaoLowDegree.Counterexample
namespace SMP
open DSL BitInstr
section Body2
variable {M : ℕ} {inp adv : List Bool} {coins : ℕ → Bool}
theorem Spec.timeLB {P Q : ℕ → DState → Prop} {p : Stmt} {B : ℕ} (T0 : ℕ)
    (h : Spec M inp adv coins P p Q B) :
    Spec M inp adv coins (fun t d => P t d ∧ T0 ≤ t) p (fun t d => Q t d ∧ T0 ≤ t) B := by
  intro t d ⟨hp, ht⟩
  obtain ⟨h1, h2⟩ := h t d hp
  exact ⟨h1, fun t' d' e => ⟨⟨(h2 t' d' e).1, le_trans ht (exec_mono e)⟩, (h2 t' d' e).2⟩⟩
def BodyB (n kk nd : ℕ) : ℕ := 2 + (nd * (3 + 1 + 2) + 1) + CKB n kk
theorem spec_body (T n kk nd : ℕ) (m0 : ℕ → Bool)
    (hM : 8 * ((n + 1) * kk) + 8 * nd + 16 < M) (hT : n * n + n < M) :
    Spec M inp adv coins
      (fun t d => t = T ∧ d.reg 1 = n ∧ d.reg 4 = kk ∧ d.reg 5 = nd ∧ d.reg 6 = 1 ∧ d.reg 7 = 8 ∧
        d.reg 9 = kk * 8 ∧ d.mem = m0 ∧ d.reg 49 = 0 ∧ d.reg 48 = 0)
      body
      (fun t d => (d.reg 39 = (TTv (drawMem coins m0 T nd) kk n n + M - n) % M ∧ d.reg 1 = n ∧
        d.reg 6 = 1 ∧ d.reg 7 = 8 ∧ d.reg 4 = kk ∧ d.reg 9 = kk * 8 ∧
        d.mem = drawMem coins m0 T nd ∧ d.reg 49 = 0 ∧ d.reg 48 = 0 ∧ d.reg 47 = 0) ∧
        T + 3 + 6 * nd ≤ t ∧ ∀ x ∈ [(5, nd), (41, 0)], d.reg x.1 = x.2)
      (BodyB n kk nd) := by
  unfold body BodyB
  apply Spec.seq (Q := fun t d => (t = T + 3 + 6 * nd ∧ d.reg 41 = 0 ∧ d.reg 5 = nd ∧ d.reg 7 = 8 ∧
        d.mem = drawMem coins m0 T nd) ∧ ∀ x ∈ [(1, n), (4, kk), (6, 1), (9, kk * 8), (49, 0), (48, 0)],
          d.reg x.1 = x.2)
  · refine Spec.strengthen (Spec.keep (spec_DRAW T nd m0 (by omega)) _
      (by simp [Wr, wrI, DRAW, rep, lst])) ?_
    rintro t d ⟨h0, h1, h4, h5, h6, h7, h9, hm, h49, h48⟩
    exact ⟨⟨h0, h5, h7, hm⟩, by simp [h1, h4, h6, h9, h49, h48]⟩
  · refine Spec.conseq (Spec.timeLB (T + 3 + 6 * nd) (Spec.keep (spec_CHECK n kk
      (drawMem coins m0 T nd) (by omega) hT) [(5, nd), (41, 0)]
      (by simp [Wr, wrI, CHECK, BI, BJ, rep, lst]))) ?_ ?_ le_rfl
    · rintro t d ⟨⟨h0, h41, h5, h7, hm⟩, hk⟩
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
        and_true] at hk
      obtain ⟨h1, h4, h6, h9, h49, h48⟩ := hk
      refine ⟨⟨⟨h1, h6, h7, h4, h9, hm, h49, h48⟩, ?_⟩, by omega⟩
      simp [h5, h41]
    · rintro t d ⟨⟨h, hk⟩, ht⟩
      exact ⟨h, ht, hk⟩
end Body2
end SMP
end MaoLowDegree.Counterexample
open Classical
noncomputable section
set_option autoImplicit false
namespace MaoLowDegree.Counterexample
namespace SMP
open DSL BitInstr
def valN (m : ℕ → Bool) (kk i L : ℕ) : ℕ := ∑ l ∈ Finset.range L, bn (keyb m kk i l) * 2 ^ l
def ltB (m : ℕ → Bool) (kk j i L : ℕ) : Bool := decide (valN m kk j L < valN m kk i L)
def rankP (m : ℕ → Bool) (kk i J : ℕ) : ℕ := ∑ j ∈ Finset.range J, bn (ltB m kk j i kk)
theorem valN_lt (m : ℕ → Bool) (kk i L : ℕ) : valN m kk i L < 2 ^ L := by
  induction L with
  | zero => simp [valN]
  | succ L ih =>
    unfold valN at ih ⊢
    rw [Finset.sum_range_succ, pow_succ]
    have := bn_le (keyb m kk i L)
    have : bn (keyb m kk i L) * 2 ^ L ≤ 2 ^ L :=
      (Nat.mul_le_mul_right _ this).trans (by simp)
    omega
theorem lt_step (X Y L : ℕ) (a b : Bool) (hX : X < 2 ^ L) (hY : Y < 2 ^ L) :
    decide (X + bn b * 2 ^ L < Y + bn a * 2 ^ L) =
      (decide (X < Y) ^^ ((b ^^ a) && (decide (X < Y) ^^ a))) := by
  cases a <;> cases b <;> by_cases h : X < Y <;> simp [bn, h] <;> omega
theorem ltB_succ (m : ℕ → Bool) (kk j i L : ℕ) :
    ltB m kk j i (L + 1) = (ltB m kk j i L ^^
      ((keyb m kk j L ^^ keyb m kk i L) && (ltB m kk j i L ^^ keyb m kk i L))) := by
  have hX := valN_lt m kk j L
  have hY := valN_lt m kk i L
  unfold ltB
  unfold valN at hX hY ⊢
  simp only [Finset.sum_range_succ]
  exact lt_step _ _ L _ _ hX hY
theorem rankP_le (m : ℕ → Bool) (kk i J : ℕ) : rankP m kk i J ≤ J := by
  unfold rankP
  calc _ ≤ ∑ _x ∈ Finset.range J, 1 := Finset.sum_le_sum (fun x _ => bn_le _)
    _ = J := by simp
section E1a
variable {M : ℕ} {inp adv : List Bool} {coins : ℕ → Bool}
def EJB (kk : ℕ) : ℕ := 4 + (kk * (8 + 1 + 2) + 1 + 2)
theorem spec_EJ (n kk i j R0 : ℕ) (m m0 : ℕ → Bool) (hm : ∀ x, x % 8 ≠ 4 → m x = m0 x)
    (hi : i < n) (hj : j < n) (hM : 8 * ((n + 1) * kk) + 16 < M) (hR : R0 + 1 < M) :
    Spec M inp adv coins
      (fun _ d => d.reg 43 = 8 * (i * kk) + 3 ∧ d.reg 44 = 8 * (j * kk) + 3 ∧ d.reg 54 = R0 ∧
        d.reg 4 = kk ∧ d.reg 7 = 8 ∧ d.reg 9 = kk * 8 ∧ d.mem = m)
      EJ
      (fun _ d => d.reg 43 = 8 * (i * kk) + 3 ∧ d.reg 44 = 8 * ((j + 1) * kk) + 3 ∧
        d.reg 54 = R0 + bn (ltB m0 kk j i kk) ∧
        d.reg 4 = kk ∧ d.reg 7 = 8 ∧ d.reg 9 = kk * 8 ∧ d.mem = m ∧ d.reg 49 = 0)
      (EJB kk) := by
  have hM2 : 2 ≤ M := by omega
  have hik : i * kk + kk ≤ n * kk := by nlinarith
  have hjk : j * kk + kk ≤ n * kk := by nlinarith
  have hnk : (n + 1) * kk = n * kk + kk := by ring
  have hsk : (j + 1) * kk = j * kk + kk := by ring
  unfold EJ EJB
  let I : ℕ → ℕ → DState → Prop := fun l _ d => d.reg 49 = kk - l ∧
      d.reg 45 = 8 * (i * kk + l) + 3 ∧ d.reg 46 = 8 * (j * kk + l) + 3 ∧
      d.reg 55 = bn (ltB m0 kk j i l) ∧ l ≤ kk ∧
      d.reg 43 = 8 * (i * kk) + 3 ∧ d.reg 44 = 8 * (j * kk) + 3 ∧ d.reg 54 = R0 ∧
      d.reg 4 = kk ∧ d.reg 7 = 8 ∧ d.reg 9 = kk * 8 ∧ d.mem = m
  apply Spec.seq (Q := I 0)
  · apply Spec.lst
    rintro t d ⟨h43, h44, h54, h4, h7, h9, hmm⟩
    simp only [I, runL, basicEff, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, h43, h44,
      h54, h4, h7, h9, hmm, List.length_cons, List.length_nil]
    repeat' apply And.intro
    all_goals first | trivial | omega | (rw [Nat.mod_eq_of_lt (by omega)] <;> omega) |
      (simp [bn, ltB, valN])
  apply Spec.seq (Q := fun t d => I kk t d ∧ d.reg 49 = 0)
  · apply Spec.repL 49 _ kk I
    · intro l hl t d ⟨h49, h45, h46, h55, _, h43, h44, h54, h4, h7, h9, hmm⟩
      refine ⟨by omega, ?_⟩
      have k1 : m (8 * (i * kk + l) + 3) = keyb m0 kk i l := hm _ (by omega)
      have k2 : m (8 * (j * kk + l) + 3) = keyb m0 kk j l := hm _ (by omega)
      simp only [I, runL, basicEff, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, h43, h44,
        h54, h4, h7, h9, hmm, h45, h46, h49, h55, List.length_cons, List.length_nil,
        bn_mod hM2, bn_odd, k1, k2]
      repeat' apply And.intro
      all_goals first | trivial | omega | (rw [Nat.mod_eq_of_lt (by omega)] <;> omega) |
        (rw [dec_val _ (by omega) (by omega)] <;> omega) | (rw [ltB_succ])
    · intro t d hI
      exact ⟨by have := hI.1; have := hI.2.2.2.2.1; omega, hI, by have := hI.1; have := hI.2.2.2.2.1; omega⟩
  · apply Spec.lst
    rintro t d ⟨⟨_, h45, h46, h55, _, h43, h44, h54, h4, h7, h9, hmm⟩, h49⟩
    simp only [runL, basicEff, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, h43, h44,
      h54, h4, h7, h9, hmm, h55, h49, List.length_cons, List.length_nil]
    have := bn_le (ltB m0 kk j i kk)
    repeat' apply And.intro
    all_goals first | trivial | omega | (rw [Nat.mod_eq_of_lt (by omega)] <;> omega)
end E1a
end SMP
end MaoLowDegree.Counterexample
open Classical
noncomputable section
set_option autoImplicit false
namespace MaoLowDegree.Counterexample
namespace SMP
open DSL BitInstr
def SlotsOK (m0 : ℕ → Bool) (K : ℕ) (rk : ℕ → ℕ) (mem : ℕ → Bool) (i : ℕ) : Prop :=
  ∀ i' < i, ∀ a < K, mem (8 * (rk i' * K + a) + 4) = m0 (8 * (i' * K + a) + 2)
theorem slot_ne (u u' K a a' : ℕ) (ha : a < K) (ha' : a' < K) (h : u ≠ u') :
    8 * (u * K + a) + 4 ≠ 8 * (u' * K + a') + 4 := by
  intro e
  rcases Nat.lt_or_gt_of_ne h with h | h
  · have : (u + 1) * K ≤ u' * K := Nat.mul_le_mul_right _ h
    have : (u + 1) * K = u * K + K := by ring
    omega
  · have : (u' + 1) * K ≤ u * K := Nat.mul_le_mul_right _ h
    have : (u' + 1) * K = u' * K + K := by ring
    omega
theorem dec_val1 (M v : ℕ) (h1 : 1 ≤ v) (h2 : v < M) : (v + M - 1) % M = v - 1 := by
  rw [show v + M - 1 = (v - 1) + M by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
section E1b
variable {M : ℕ} {inp adv : List Bool} {coins : ℕ → Bool}
def EIB (n kk K : ℕ) : ℕ :=
  3 + (n * (EJB kk + 1 + 2) + 1 + (2 + (K * (1 + 1 + 2) + 1 + (5 + (K * (4 + 1 + 2) + 1 + 1)))))
theorem spec_EI_aux (n kk K i : ℕ) (m0 m : ℕ → Bool) (hi : i < n)
    (hrk : ∀ i' < n, rankP m0 kk i' n < n)
    (hinj : ∀ i' < n, ∀ i'' < n, rankP m0 kk i' n = rankP m0 kk i'' n → i' = i'')
    (hM : 8 * ((n + 1) * kk) + 8 * (n * K) + 8 * K + 16 < M) (hn : 2 * n + K + 2 < M)
    (hm : ∀ x, x % 8 ≠ 4 → m x = m0 x) (hs : SlotsOK m0 K (fun i => rankP m0 kk i n) m i) :
    Spec M inp adv coins
      (fun _ d => d.reg 43 = 8 * (i * kk) + 3 ∧ d.reg 60 = 8 * (i * K) + 2 ∧ d.reg 1 = n ∧
        d.reg 3 = K ∧ d.reg 4 = kk ∧ d.reg 7 = 8 ∧ d.reg 9 = kk * 8 ∧ d.reg 13 = 4 ∧ d.mem = m)
      EI
      (fun _ d => d.reg 43 = 8 * ((i + 1) * kk) + 3 ∧ d.reg 60 = 8 * ((i + 1) * K) + 2 ∧
        d.reg 1 = n ∧ d.reg 3 = K ∧ d.reg 4 = kk ∧ d.reg 7 = 8 ∧ d.reg 9 = kk * 8 ∧ d.reg 13 = 4 ∧
        (∀ x, x % 8 ≠ 4 → d.mem x = m0 x) ∧ SlotsOK m0 K (fun i => rankP m0 kk i n) d.mem (i + 1))
      (EIB n kk K) := by
  have hM2 : 2 ≤ M := by omega
  set rk := rankP m0 kk i n with hrkdef
  have hrki : rk < n := hrk i hi
  have hik : i * kk + kk ≤ n * kk := by nlinarith
  have hiK : i * K + K ≤ n * K := by nlinarith
  have hrK : rk * K + K ≤ n * K := by nlinarith
  have hnk : (n + 1) * kk = n * kk + kk := by ring
  have hsk : (i + 1) * kk = i * kk + kk := by ring
  have hsK : (i + 1) * K = i * K + K := by ring
  unfold EI EIB
  let RS : List (ℕ × ℕ) := [(43, 8 * (i * kk) + 3), (60, 8 * (i * K) + 2), (1, n), (3, K), (4, kk),
    (7, 8), (9, kk * 8), (13, 4)]
  let I : ℕ → ℕ → DState → Prop := fun j _ d => d.reg 48 = n - j ∧
      d.reg 44 = 8 * (j * kk) + 3 ∧ d.reg 54 = rankP m0 kk i j ∧ j ≤ n ∧ RegsEq RS d ∧ d.mem = m
  apply Spec.seq (Q := I 0)
  · apply Spec.lst
    rintro t d ⟨h43, h60, h1, h3, h4, h7, h9, h13, hmm⟩
    simp only [I, RS, RegsEq, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, and_true, runL, basicEff, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte,
      h43, h60, h1, h3, h4, h7, h9, h13, hmm, List.length_cons, List.length_nil]
    repeat' apply And.intro
    all_goals first | trivial | omega | (rw [Nat.mod_eq_of_lt (by omega)] <;> omega) |
      (simp [rankP])
  apply Spec.seq (Q := fun t d => d.reg 54 = rk ∧ RegsEq RS d ∧ d.mem = m)
  · apply Spec.rep 48 EJ n (EJB kk) I
      (fun j _ d => (d.reg 43 = 8 * (i * kk) + 3 ∧ d.reg 44 = 8 * (j * kk) + 3 ∧
        d.reg 54 = rankP m0 kk i j ∧ d.reg 4 = kk ∧ d.reg 7 = 8 ∧ d.reg 9 = kk * 8 ∧ d.mem = m) ∧
        ∀ x ∈ [(48, n - j), (60, 8 * (i * K) + 2), (1, n), (3, K), (13, 4)], d.reg x.1 = x.2)
      (fun j _ d => (d.reg 43 = 8 * (i * kk) + 3 ∧ d.reg 44 = 8 * ((j + 1) * kk) + 3 ∧
        d.reg 54 = rankP m0 kk i j + bn (ltB m0 kk j i kk) ∧
        d.reg 4 = kk ∧ d.reg 7 = 8 ∧ d.reg 9 = kk * 8 ∧ d.mem = m ∧ d.reg 49 = 0) ∧
        ∀ x ∈ [(48, n - j), (60, 8 * (i * K) + 2), (1, n), (3, K), (13, 4)], d.reg x.1 = x.2)
    · intro j hj
      have := rankP_le m0 kk i j
      exact Spec.keep (spec_EJ n kk i j _ m m0 hm hi hj (by omega) (by omega)) _
        (by simp [Wr, wrI, EJ, rep, lst])
    · intro j hj t d ⟨h48, h44, h54, _, hrs, hmm⟩
      simp only [RS, RegsEq, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
        implies_true, and_true] at hrs
      obtain ⟨h43, h60, h1, h3, h4, h7, h9, h13⟩ := hrs
      refine ⟨by omega, ⟨h43, h44, h54, h4, h7, h9, hmm⟩, ?_⟩
      simp [h48, h60, h1, h3, h13]
    · intro j hj t d ⟨⟨h43, h44, h54, h4, h7, h9, hmm, _⟩, hk⟩
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
        and_true] at hk
      obtain ⟨h48, h60, h1, h3, h13⟩ := hk
      simp only [I, RS, RegsEq, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
        implies_true, and_true, basicEff, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte,
        h43, h44, h54, h4, h7, h9, hmm, h48, h60, h1, h3, h13]
      repeat' apply And.intro
      all_goals first | trivial | omega | (rw [dec_val _ (by omega) (by omega)] <;> omega) |
        (simp [rankP, Finset.sum_range_succ])
    · intro t d ⟨h48, _, h54, hj, hrs, hmm⟩
      exact ⟨by omega, h54, hrs, hmm⟩
  apply Spec.seq (Q := fun t d => (d.reg 59 = K ∧ d.reg 57 = 0 ∧ d.reg 54 = rk ∧ RegsEq RS d) ∧
      d.mem = m)
  · apply Spec.lst
    rintro t d ⟨h54, hrs, hmm⟩
    have hrs' := hrs
    simp only [RS, RegsEq, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, and_true] at hrs'
    obtain ⟨h43, h60, h1, h3, h4, h7, h9, h13⟩ := hrs'
    simp only [RS, RegsEq, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, and_true, runL, basicEff, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte,
      h43, h60, h1, h3, h4, h7, h9, h13, h54, hmm, List.length_cons, List.length_nil]
    repeat' apply And.intro
    all_goals first | trivial | omega | (rw [Nat.mod_eq_of_lt (by omega)] <;> omega)
  apply Spec.seq (Q := fun t d => (d.reg 59 = 0 ∧ d.reg 57 = 0 + K * rk ∧ d.reg 54 = rk ∧
      RegsEq RS d) ∧ d.mem = m)
  · refine Spec.keepMem (accum_step 59 57 54 K 0 rk RS (by simp [RS, Wr, wrI, rep, lst])
      (by omega) (by omega) (by omega) (by nlinarith) (by omega)
      (fun t d h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩) (fun t d a b c e => ⟨a, b, c, e⟩))
      (fun mem => mem = m) (by simp [AnyI, isStore, rep, lst])
  let Ic : ℕ → ℕ → DState → Prop := fun a _ d => d.reg 59 = K - a ∧
      d.reg 60 = 8 * (i * K + a) + 2 ∧ d.reg 58 = 8 * (rk * K + a) + 4 ∧ a ≤ K ∧
      d.reg 43 = 8 * (i * kk) + 3 ∧ d.reg 1 = n ∧ d.reg 3 = K ∧ d.reg 4 = kk ∧ d.reg 7 = 8 ∧
      d.reg 9 = kk * 8 ∧ d.reg 13 = 4 ∧
      (∀ x, x % 8 ≠ 4 → d.mem x = m0 x) ∧ SlotsOK m0 K (fun i => rankP m0 kk i n) d.mem i ∧
      (∀ a' < a, d.mem (8 * (rk * K + a') + 4) = m0 (8 * (i * K + a') + 2))
  apply Spec.seq (Q := Ic 0)
  · apply Spec.lst
    rintro t d ⟨⟨h59, h57, h54, hrs⟩, hmm⟩
    simp only [RS, RegsEq, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, and_true] at hrs
    obtain ⟨h43, h60, h1, h3, h4, h7, h9, h13⟩ := hrs
    have hKr : K * rk = rk * K := by ring
    have m1 : (K * rk + K * rk) % M = 2 * (rk * K) := Nat.mod_eq_of_lt (by omega) |>.trans (by ring)
    have m2 : (2 * (rk * K) + 2 * (rk * K)) % M = 4 * (rk * K) :=
      Nat.mod_eq_of_lt (by omega) |>.trans (by ring)
    have m3 : (4 * (rk * K) + 4 * (rk * K)) % M = 8 * (rk * K) :=
      Nat.mod_eq_of_lt (by omega) |>.trans (by ring)
    simp only [Ic, runL, basicEff, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte,
      h43, h60, h1, h3, h4, h7, h9, h13, h54, h57, h59, hmm, List.length_cons, List.length_nil,
      zero_add, m1, m2, m3]
    repeat' apply And.intro
    all_goals first | trivial | omega | (intro x hx; exact hm x hx) | exact hs |
      (intro a' ha'; omega) |
      (rw [Nat.mod_eq_of_lt (by omega)] <;> omega)
  apply Spec.seq (Q := fun t d => Ic K t d ∧ d.reg 59 = 0)
  · apply Spec.repL 59 _ K Ic
    · intro a ha t d ⟨h59, h60, h58, _, h43, h1, h3, h4, h7, h9, h13, hfr, hsl, hpa⟩
      refine ⟨by omega, ?_⟩
      have hv : d.mem (8 * (i * K + a) + 2) = m0 (8 * (i * K + a) + 2) := hfr _ (by omega)
      simp only [Ic, runL, basicEff, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte,
        h43, h60, h1, h3, h4, h7, h9, h13, h58, h59, List.length_cons, List.length_nil,
        bn_mod hM2, bn_odd, hv]
      repeat' apply And.intro
      all_goals first | trivial | omega | (rw [Nat.mod_eq_of_lt (by omega)] <;> omega) |
        (rw [dec_val _ (by omega) (by omega)] <;> omega) |
        (intro x hx; (try rw [Function.update_apply]); rw [if_neg (by omega)]; exact hfr x hx) |
        (intro i' hi' a' ha'
         rw [Function.update_apply, if_neg (slot_ne _ _ K a' a ha' ha (fun e =>
           absurd (hinj i' (by omega) i hi e) (by omega)))]
         exact hsl i' hi' a' ha') |
        (intro a' ha'
         try rw [Function.update_apply]
         by_cases e : a' = a
         · subst e; simp
         · rw [if_neg (by omega)]; exact hpa a' (by omega))
    · intro t d hI
      exact ⟨by have := hI.1; have := hI.2.2.2.1; omega, hI, by have := hI.1; have := hI.2.2.2.1; omega⟩
  · apply Spec.lst
    rintro t d ⟨⟨_, h60, _, _, h43, h1, h3, h4, h7, h9, h13, hfr, hsl, hpa⟩, h59⟩
    simp only [runL, basicEff, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte,
      h43, h60, h1, h3, h4, h7, h9, h13, h59, List.length_cons, List.length_nil]
    repeat' apply And.intro
    all_goals first | trivial | omega | (rw [Nat.mod_eq_of_lt (by omega)] <;> omega) | exact hfr |
      (intro i' hi' a' ha'
       rcases Nat.lt_succ_iff_lt_or_eq.1 hi' with h | h
       · exact hsl i' h a' ha'
       · subst h; exact hpa a' ha')
theorem spec_EI (n kk K i : ℕ) (m0 : ℕ → Bool) (hi : i < n)
    (hrk : ∀ i' < n, rankP m0 kk i' n < n)
    (hinj : ∀ i' < n, ∀ i'' < n, rankP m0 kk i' n = rankP m0 kk i'' n → i' = i'')
    (hM : 8 * ((n + 1) * kk) + 8 * (n * K) + 8 * K + 16 < M) (hn : 2 * n + K + 2 < M) :
    Spec M inp adv coins
      (fun _ d => (d.reg 43 = 8 * (i * kk) + 3 ∧ d.reg 60 = 8 * (i * K) + 2 ∧ d.reg 1 = n ∧
        d.reg 3 = K ∧ d.reg 4 = kk ∧ d.reg 7 = 8 ∧ d.reg 9 = kk * 8 ∧ d.reg 13 = 4) ∧
        (∀ x, x % 8 ≠ 4 → d.mem x = m0 x) ∧ SlotsOK m0 K (fun i => rankP m0 kk i n) d.mem i)
      EI
      (fun _ d => (d.reg 43 = 8 * ((i + 1) * kk) + 3 ∧ d.reg 60 = 8 * ((i + 1) * K) + 2 ∧
        d.reg 1 = n ∧ d.reg 3 = K ∧ d.reg 4 = kk ∧ d.reg 7 = 8 ∧ d.reg 9 = kk * 8 ∧ d.reg 13 = 4) ∧
        (∀ x, x % 8 ≠ 4 → d.mem x = m0 x) ∧ SlotsOK m0 K (fun i => rankP m0 kk i n) d.mem (i + 1))
      (EIB n kk K) := by
  intro t d ⟨⟨h43, h60, h1, h3, h4, h7, h9, h13⟩, hfr, hsl⟩
  obtain ⟨hex, hpost⟩ := spec_EI_aux (inp := inp) (adv := adv) (coins := coins) n kk K i m0 d.mem
    hi hrk hinj hM hn hfr hsl t d ⟨h43, h60, h1, h3, h4, h7, h9, h13, rfl⟩
  refine ⟨hex, fun t' d' e => ?_⟩
  obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩, ht⟩ := hpost t' d' e
  exact ⟨⟨⟨a1, a2, a3, a4, a5, a6, a7, a8⟩, a9, a10⟩, ht⟩
def E1B (n kk K : ℕ) : ℕ := 3 + (n * (EIB n kk K + 1 + 2) + 1)
theorem spec_E1 (n kk K : ℕ) (m0 : ℕ → Bool)
    (hrk : ∀ i' < n, rankP m0 kk i' n < n)
    (hinj : ∀ i' < n, ∀ i'' < n, rankP m0 kk i' n = rankP m0 kk i'' n → i' = i'')
    (hM : 8 * ((n + 1) * kk) + 8 * (n * K) + 8 * K + 16 < M) (hn : 2 * n + K + 2 < M) :
    Spec M inp adv coins
      (fun _ d => (d.reg 1 = n ∧ d.reg 3 = K ∧ d.reg 4 = kk ∧ d.reg 7 = 8 ∧ d.reg 9 = kk * 8 ∧
        d.reg 13 = 4) ∧ (∀ x, x % 8 ≠ 4 → d.mem x = m0 x))
      E1
      (fun _ d => (d.reg 1 = n ∧ d.reg 3 = K ∧ d.reg 4 = kk ∧ d.reg 7 = 8 ∧ d.reg 9 = kk * 8 ∧
        d.reg 13 = 4) ∧ (∀ x, x % 8 ≠ 4 → d.mem x = m0 x) ∧
        SlotsOK m0 K (fun i => rankP m0 kk i n) d.mem n)
      (E1B n kk K) := by
  unfold E1 E1B
  let I : ℕ → ℕ → DState → Prop := fun i _ d => d.reg 47 = n - i ∧ i ≤ n ∧
      (d.reg 43 = 8 * (i * kk) + 3 ∧ d.reg 60 = 8 * (i * K) + 2 ∧ d.reg 1 = n ∧
        d.reg 3 = K ∧ d.reg 4 = kk ∧ d.reg 7 = 8 ∧ d.reg 9 = kk * 8 ∧ d.reg 13 = 4) ∧
        (∀ x, x % 8 ≠ 4 → d.mem x = m0 x) ∧ SlotsOK m0 K (fun i => rankP m0 kk i n) d.mem i
  apply Spec.seq (Q := I 0)
  · apply Spec.lst
    rintro t d ⟨⟨h1, h3, h4, h7, h9, h13⟩, hfr⟩
    simp only [I, runL, basicEff, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte,
      h1, h3, h4, h7, h9, h13, List.length_cons, List.length_nil]
    repeat' apply And.intro
    all_goals first | trivial | omega | (rw [Nat.mod_eq_of_lt (by omega)] <;> omega) | exact hfr |
      (intro i' hi'; omega)
  · apply Spec.rep 47 EI n (EIB n kk K) I
      (fun i _ d => ((d.reg 43 = 8 * (i * kk) + 3 ∧ d.reg 60 = 8 * (i * K) + 2 ∧ d.reg 1 = n ∧
        d.reg 3 = K ∧ d.reg 4 = kk ∧ d.reg 7 = 8 ∧ d.reg 9 = kk * 8 ∧ d.reg 13 = 4) ∧
        (∀ x, x % 8 ≠ 4 → d.mem x = m0 x) ∧ SlotsOK m0 K (fun i => rankP m0 kk i n) d.mem i) ∧
        ∀ x ∈ [(47, n - i)], d.reg x.1 = x.2)
      (fun i _ d => ((d.reg 43 = 8 * ((i + 1) * kk) + 3 ∧ d.reg 60 = 8 * ((i + 1) * K) + 2 ∧
        d.reg 1 = n ∧ d.reg 3 = K ∧ d.reg 4 = kk ∧ d.reg 7 = 8 ∧ d.reg 9 = kk * 8 ∧ d.reg 13 = 4) ∧
        (∀ x, x % 8 ≠ 4 → d.mem x = m0 x) ∧
        SlotsOK m0 K (fun i => rankP m0 kk i n) d.mem (i + 1)) ∧
        ∀ x ∈ [(47, n - i)], d.reg x.1 = x.2)
    · intro i hi
      exact Spec.keep (spec_EI n kk K i m0 hi hrk hinj hM hn) _
        (by simp [Wr, wrI, EI, EJ, rep, lst])
    · intro i hi t d ⟨h47, _, hr, hfr, hsl⟩
      exact ⟨by omega, ⟨hr, hfr, hsl⟩, by simp [h47]⟩
    · intro i hi t d ⟨⟨⟨h43, h60, h1, h3, h4, h7, h9, h13⟩, hfr, hsl⟩, hk⟩
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
        and_true] at hk
      simp only [I, basicEff, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte,
        h43, h60, h1, h3, h4, h7, h9, h13, hk]
      refine ⟨?_, by omega, ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial,
        trivial⟩, hfr, hsl⟩
      first | (rw [dec_val _ (by omega) (by omega)]; omega) | (rw [dec_val1 _ _ (by omega) (by omega)])
    · intro t d ⟨h47, _, ⟨_, _, h1, h3, h4, h7, h9, h13⟩, hfr, hsl⟩
      exact ⟨by omega, ⟨h1, h3, h4, h7, h9, h13⟩, hfr, hsl⟩
end E1b
end SMP
end MaoLowDegree.Counterexample
open Classical
noncomputable section
set_option autoImplicit false
namespace MaoLowDegree.Counterexample
namespace SMP
section Enc
variable {r n : ℕ} (D : TData r n)
def ptsAt (x : ℕ) : Bool :=
  if h : x / D.m / r < n ∧ x / D.m % r < r ∧ x % D.m < D.m then
    decide (D.pts ⟨_, h.1⟩ ⟨_, h.2.1⟩ ⟨_, h.2.2⟩ = 1) else false
def coefAt (x : ℕ) : Bool :=
  if h : x / D.m ^ r < D.K ∧ x % D.m ^ r < D.m ^ r then
    decide (D.coef ⟨_, h.1⟩ (finFunctionFinEquiv.symm ⟨_, h.2⟩) = 1) else false
def enc : List Bool :=
  List.replicate D.m true ++ false :: (List.replicate D.K true ++ false ::
    ((List.range (n * (r * D.m))).map (ptsAt D) ++ (List.range (D.K * D.m ^ r)).map (coefAt D)))
theorem enc_length : (enc D).length = D.m + D.K + 2 + n * (r * D.m) + D.K * D.m ^ r := by
  simp [enc]; ring
theorem getD_map_range (N : ℕ) (f : ℕ → Bool) (x : ℕ) :
    ((List.range N).map f).getD x false = if x < N then f x else false := by
  split_ifs with h
  · simp [List.getD_eq_getElem?_getD, h]
  · rw [List.getD_eq_default _ _ (by simp; omega)]
theorem enc_m (x : ℕ) (hx : x < D.m) : (enc D).getD x false = true := by
  rw [enc, List.getD_append _ _ _ _ (by simpa using hx)]
  simp [List.getD_eq_getElem?_getD, hx]
theorem enc_m' : (enc D).getD D.m false = false := by
  have := List.getD_append_right (List.replicate D.m true)
    (false :: (List.replicate D.K true ++ false :: ((List.range (n * (r * D.m))).map (ptsAt D) ++
      (List.range (D.K * D.m ^ r)).map (coefAt D)))) false D.m (by simp)
  simp only [List.length_replicate, Nat.sub_self] at this
  rw [enc, this]; rfl
theorem enc_tail (x : ℕ) : (enc D).getD (D.m + 1 + x) false =
    (List.replicate D.K true ++ false ::
    ((List.range (n * (r * D.m))).map (ptsAt D) ++ (List.range (D.K * D.m ^ r)).map (coefAt D))).getD
      x false := by
  rw [enc, List.getD_append_right _ _ _ _ (by simp; omega)]
  simp only [List.length_replicate, show D.m + 1 + x - D.m = x + 1 by omega]
  rfl
theorem enc_K (x : ℕ) (hx : x < D.K) : (enc D).getD (D.m + 1 + x) false = true := by
  rw [enc_tail, List.getD_append _ _ _ _ (by simpa using hx)]
  simp [List.getD_eq_getElem?_getD, hx]
theorem enc_tail2 (x : ℕ) : (enc D).getD (D.m + 1 + D.K + 1 + x) false =
    ((List.range (n * (r * D.m))).map (ptsAt D) ++ (List.range (D.K * D.m ^ r)).map (coefAt D)).getD
      x false := by
  rw [show D.m + 1 + D.K + 1 + x = D.m + 1 + (D.K + 1 + x) by omega, enc_tail,
    List.getD_append_right _ _ _ _ (by simp; omega)]
  simp only [List.length_replicate, show D.K + 1 + x - D.K = x + 1 by omega]
  rfl
theorem enc_K' : (enc D).getD (D.m + 1 + D.K) false = false := by
  rw [enc_tail, List.getD_append_right _ _ _ _ (by simp)]
  simp
theorem enc_pts (x : ℕ) (hx : x < n * (r * D.m)) :
    (enc D).getD (D.m + 1 + D.K + 1 + x) false = ptsAt D x := by
  rw [enc_tail2, List.getD_append _ _ _ _ (by simpa using hx), getD_map_range, if_pos hx]
theorem enc_coef (x : ℕ) (hx : x < D.K * D.m ^ r) :
    (enc D).getD (D.m + 1 + D.K + 1 + n * (r * D.m) + x) false = coefAt D x := by
  rw [show D.m + 1 + D.K + 1 + n * (r * D.m) + x = D.m + 1 + D.K + 1 + (n * (r * D.m) + x) by omega,
    enc_tail2, List.getD_append_right _ _ _ _ (by simp)]
  simp only [List.length_map, List.length_range, Nat.add_sub_cancel_left]
  rw [getD_map_range, if_pos hx]
theorem ptsAt_eq (i : Fin n) (b : Fin r) (j : Fin D.m) :
    ptsAt D ((i * r + b) * D.m + j) = decide (D.pts i b j = 1) := by
  have hm : 0 < D.m := by have := j.isLt; omega
  have hr : 0 < r := by have := b.isLt; omega
  have h1 : ((i * r + b) * D.m + j) % D.m = j := by
    rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt j.isLt]
  have h2 : ((i * r + b) * D.m + j) / D.m = i * r + b := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt j.isLt, zero_add]
  have h3 : (i * r + b : ℕ) % r = b := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt b.isLt]
  have h4 : (i * r + b : ℕ) / r = i := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hr, Nat.div_eq_of_lt b.isLt, zero_add]
  unfold ptsAt
  rw [dif_pos (by rw [h2, h4, h3, h1]; exact ⟨i.isLt, b.isLt, j.isLt⟩)]
  congr 3
  · ext; simp [h2, h4]
  · ext; simp [h2, h3]
  · ext; simp [h1]
theorem coefAt_eq (k : Fin D.K) (a : ℕ) (ha : a < D.m ^ r) :
    coefAt D (k * D.m ^ r + a) = decide (D.coef k (finFunctionFinEquiv.symm ⟨a, ha⟩) = 1) := by
  have hL : 0 < D.m ^ r := by omega
  have h1 : (k * D.m ^ r + a) % D.m ^ r = a := by
    rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt ha]
  have h2 : (k * D.m ^ r + a) / D.m ^ r = k := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt ha, zero_add]
  unfold coefAt
  rw [dif_pos (by rw [h2, h1]; exact ⟨k.isLt, ha⟩)]
  congr 3
  · ext; simp [h2]
  · ext; simp [h1]
end Enc
theorem unary_getD (n x : ℕ) : (unaryInput n).getD x false = decide (x < n) := by
  unfold unaryInput
  by_cases h : x < n
  · rw [List.getD_append _ _ _ _ (by simpa using h)]
    simp [List.getD_eq_getElem?_getD, h]
  · rw [List.getD_append_right _ _ _ _ (by simp; omega)]
    simp only [List.length_replicate]
    rcases Nat.eq_or_lt_of_le (not_lt.1 h) with h' | h'
    · subst h'; simp
    · simp [List.getD_eq_getElem?_getD, show ¬ x < n by omega,
        List.getElem?_eq_none (show [false].length ≤ x - n by simp; omega)]
end SMP
end MaoLowDegree.Counterexample
namespace MaoLowDegree.Counterexample
namespace SMP
theorem unary_get (n x : ℕ) : ((unaryInput n)[x]?).getD false = decide (x < n) := by
  rw [← List.getD_eq_getElem?_getD]; exact unary_getD n x
end SMP
end MaoLowDegree.Counterexample
namespace MaoLowDegree.Counterexample
namespace SMP
variable {r n : ℕ} (D : TData r n)
theorem encg_m (x : ℕ) (hx : x < D.m) : ((enc D)[x]?).getD false = true := by
  rw [← List.getD_eq_getElem?_getD]; exact enc_m D x hx
theorem encg_m' : ((enc D)[D.m]?).getD false = false := by
  rw [← List.getD_eq_getElem?_getD]; exact enc_m' D
theorem encg_K (x : ℕ) (hx : x < D.K) : ((enc D)[D.m + 1 + x]?).getD false = true := by
  rw [← List.getD_eq_getElem?_getD]; exact enc_K D x hx
theorem encg_K' : ((enc D)[D.m + 1 + D.K]?).getD false = false := by
  rw [← List.getD_eq_getElem?_getD]; exact enc_K' D
theorem encg_pts (x : ℕ) (hx : x < n * (r * D.m)) :
    ((enc D)[D.m + 1 + D.K + 1 + x]?).getD false = ptsAt D x := by
  rw [← List.getD_eq_getElem?_getD]; exact enc_pts D x hx
theorem encg_coef (x : ℕ) (hx : x < D.K * D.m ^ r) :
    ((enc D)[D.m + 1 + D.K + 1 + n * (r * D.m) + x]?).getD false = coefAt D x := by
  rw [← List.getD_eq_getElem?_getD]; exact enc_coef D x hx
def Big : ℕ := 64 * (n * n + D.K * D.K + n * D.K + D.m ^ r + D.m + D.K + n * (r * D.m) +
  D.K * D.m ^ r + n + r + 4)
end SMP
end MaoLowDegree.Counterexample
open Classical
noncomputable section
set_option autoImplicit false
namespace MaoLowDegree.Counterexample
namespace SMP
def fb (z : F₂) : Bool := decide (z = 1)
def bf (b : Bool) : F₂ := if b then 1 else 0
@[simp] theorem bf_fb (z : F₂) : bf (fb z) = z := by
  unfold bf fb; rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) z with h | h <;> simp [h]
@[simp] theorem fb_bf (b : Bool) : fb (bf b) = b := by cases b <;> decide
theorem val_lt2 (z : F₂) : z.val < 2 := ZMod.val_lt z
theorem reg_load (M : ℕ) (hM : 2 ≤ M) (b : Bool) : (if b then 1 else 0) % M = (bf b).val := by
  cases b <;> simp [bf, Nat.mod_eq_of_lt (show 1 < M by omega)] <;> rfl
theorem reg_band (M : ℕ) (hM : 2 ≤ M) (z w : F₂) :
    (if (z.val % 2 == 1 && w.val % 2 == 1) = true then 1 else 0) % M = (z * w).val := by
  rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) z with h | h <;>
  rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) w with h' | h' <;>
  subst h h' <;> simp [show (1 : ZMod 2).val = 1 from rfl, Nat.mod_eq_of_lt (show 1 < M by omega)]
theorem reg_bxor (M : ℕ) (hM : 2 ≤ M) (z w : F₂) :
    (if (z.val % 2 == 1 ^^ w.val % 2 == 1) = true then 1 else 0) % M = (z + w).val := by
  rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) z with h | h <;>
  rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) w with h' | h' <;>
  subst h h' <;> simp [show (1 : ZMod 2).val = 1 from rfl, Nat.mod_eq_of_lt (show 1 < M by omega)] <;> rfl
theorem store_bit (z : F₂) : (z.val % 2 == 1) = fb z := by
  rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) z with h | h <;> subst h <;> rfl
@[simp] theorem fb_and (z w : F₂) : (fb z && fb w) = fb (z * w) := by
  rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) z with h | h <;>
  rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) w with h' | h' <;> subst h h' <;> decide
@[simp] theorem fb_xor (z w : F₂) : (fb z ^^ fb w) = fb (z + w) := by
  rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) z with h | h <;>
  rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) w with h' | h' <;> subst h h' <;> decide
theorem val_mod (M : ℕ) (hM : 2 ≤ M) (z : F₂) : z.val % M = z.val :=
  Nat.mod_eq_of_lt (lt_of_lt_of_le (val_lt2 z) hM)
section Tensor
variable {r n : ℕ} (D : TData r n)
def xd (i : Fin n) (b j : ℕ) : F₂ :=
  if h : b < r ∧ j < D.m then D.pts i ⟨b, h.1⟩ ⟨j, h.2⟩ else 0
def Tb (i : Fin n) (b a : ℕ) : F₂ := ∏ b' ∈ Finset.range b, xd D i b' (a / D.m ^ b' % D.m)
theorem Tb_zero (i : Fin n) (a : ℕ) : Tb D i 0 a = 1 := by simp [Tb]
theorem Tb_succ (i : Fin n) (b a j : ℕ) (ha : a < D.m ^ b) (hj : j < D.m) :
    Tb D i (b + 1) (j * D.m ^ b + a) = Tb D i b a * xd D i b j := by
  have hm : 0 < D.m := by omega
  unfold Tb
  rw [Finset.prod_range_succ]
  congr 1
  · apply Finset.prod_congr rfl
    intro b' hb'
    rw [Finset.mem_range] at hb'
    congr 1
    obtain ⟨c, hc⟩ : ∃ c, b = b' + 1 + c := ⟨b - b' - 1, by omega⟩
    rw [hc, pow_add, pow_succ, show j * (D.m ^ b' * D.m * D.m ^ c) + a =
      a + D.m ^ b' * (D.m * (D.m ^ c * j)) by ring, Nat.add_mul_div_left _ _ (by positivity),
      Nat.add_mul_mod_self_left]
  · congr 1
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt ha, zero_add,
      Nat.mod_eq_of_lt hj]
theorem Tb_full (i : Fin n) (a : ℕ) (ha : a < D.m ^ r) :
    Tb D i r a = tensorMono (D.pts i) (finFunctionFinEquiv.symm ⟨a, ha⟩) := by
  unfold Tb tensorMono
  rw [← Fin.prod_univ_eq_prod_range]
  apply Finset.prod_congr rfl
  intro b _
  have hj : a / D.m ^ (b : ℕ) % D.m < D.m := Nat.mod_lt _ (by
    rcases Nat.eq_zero_or_pos D.m with h | h
    · rw [h, zero_pow (by have := b.isLt; omega)] at ha; omega
    · exact h)
  unfold xd
  rw [dif_pos ⟨b.isLt, hj⟩]
  congr 1
def coefF (k : Fin D.K) (a : ℕ) : F₂ :=
  if h : a < D.m ^ r then D.coef k (finFunctionFinEquiv.symm ⟨a, h⟩) else 0
theorem vecs_eq (i : Fin n) (k : Fin D.K) :
    D.vecs i k = ∑ a ∈ Finset.range (D.m ^ r), coefF D k a * Tb D i r a := by
  unfold TData.vecs tPhi
  rw [← Fin.sum_univ_eq_sum_range, ← finFunctionFinEquiv.symm.sum_comp]
  apply Finset.sum_congr rfl
  intro a _
  rw [coefF, dif_pos a.isLt, Tb_full D i a a.isLt]
theorem coefAt_coefF (k : Fin D.K) (a : ℕ) (ha : a < D.m ^ r) :
    coefAt D (k * D.m ^ r + a) = fb (coefF D k a) := by
  rw [coefAt_eq D k a ha, coefF, dif_pos ha]; rfl
theorem ptsAt_xd (i : Fin n) (b j : ℕ) (hb : b < r) (hj : j < D.m) :
    ptsAt D ((i * r + b) * D.m + j) = fb (xd D i b j) := by
  have := ptsAt_eq D i ⟨b, hb⟩ ⟨j, hj⟩
  simp only at this
  rw [this, xd, dif_pos ⟨hb, hj⟩]; rfl
end Tensor
end SMP
end MaoLowDegree.Counterexample
namespace MaoLowDegree.Counterexample
namespace SMP
def Buf (mem : ℕ → Bool) (g N : ℕ) (f : ℕ → F₂) : Prop := ∀ a < N, mem (8 * a + g) = fb (f a)
theorem Buf_snoc {mem : ℕ → Bool} {g N : ℕ} {f : ℕ → F₂} (h : Buf mem g N f) (hg : g < 8) (v : Bool)
    (hv : v = fb (f N)) : Buf (Function.update mem (8 * N + g) v) g (N + 1) f := by
  intro a ha
  rw [Function.update_apply]
  split_ifs with he
  · have : a = N := by omega
    subst this; exact hv
  · exact h a (by omega)
theorem Buf_frame {mem mem' : ℕ → Bool} {g N : ℕ} {f : ℕ → F₂} (h : Buf mem g N f)
    (hf : ∀ x, x % 8 = g → mem' x = mem x) (hg : g < 8) : Buf mem' g N f := by
  intro a ha; rw [hf _ (by omega)]; exact h a ha
end SMP
end MaoLowDegree.Counterexample
open Classical
noncomputable section
set_option autoImplicit false
namespace MaoLowDegree.Counterexample
namespace SMP
open DSL BitInstr
def sF (m : ℕ → Bool) (K u a : ℕ) : F₂ := bf (m (8 * (u * K + a) + 4))
def cE (m : ℕ → Bool) (base K a b : ℕ) : F₂ := bf (m (8 * (base + a * K + b) + 3))
def termF (m : ℕ → Bool) (base K u u' a b : ℕ) : F₂ :=
  (sF m K u a * sF m K u' b + sF m K u b * sF m K u' a) * cE m base K a b
def rowT (m : ℕ → Bool) (base K u u' a : ℕ) : F₂ :=
  ∑ k ∈ Finset.range (K - 1 - a), termF m base K u u' a (a + 1 + k)
def bitF (m : ℕ → Bool) (base K u u' : ℕ) : F₂ :=
  ∑ a ∈ Finset.range K, rowT m base K u u' a
section E2a
variable {M : ℕ} {inp adv : List Bool} {coins : ℕ → Bool}
def EAB (K a : ℕ) : ℕ := 9 + ((K - 1 - a) * (11 + 1 + 2) + 1 + 3)
theorem spec_EA (n K base u u' a : ℕ) (m : ℕ → Bool) (acc : F₂) (hu : u < n) (hu' : u' < n)
    (ha : a < K) (hM : 8 * (base + K * K + n * K + K) + 32 < M) :
    Spec M inp adv coins
      (fun _ d => d.reg 66 = K - a ∧ d.reg 69 = 8 * (u * K + a) + 4 ∧
        d.reg 70 = 8 * (u' * K + a) + 4 ∧ d.reg 73 = 8 * (base + a * K + a + 1) + 3 ∧
        d.reg 82 = acc.val ∧ d.reg 7 = 8 ∧ d.reg 11 = K * 8 + 8 ∧ d.mem = m)
      EA
      (fun _ d => d.reg 66 = K - (a + 1) ∧ d.reg 69 = 8 * (u * K + (a + 1)) + 4 ∧
        d.reg 70 = 8 * (u' * K + (a + 1)) + 4 ∧
        d.reg 73 = 8 * (base + (a + 1) * K + (a + 1) + 1) + 3 ∧
        d.reg 82 = (acc + rowT m base K u u' a).val ∧ d.reg 7 = 8 ∧ d.reg 11 = K * 8 + 8 ∧
        d.mem = m)
      (EAB K a) := by
  have hM2 : 2 ≤ M := by omega
  have huK : u * K + K ≤ n * K := by nlinarith
  have hu'K : u' * K + K ≤ n * K := by nlinarith
  have haK : a * K + K ≤ K * K := by nlinarith
  have hsK : (a + 1) * K = a * K + K := by ring
  unfold EA EAB
  let I : ℕ → ℕ → DState → Prop := fun k _ d => d.reg 68 = (K - 1 - a) - k ∧
      d.reg 71 = 8 * (u * K + (a + 1 + k)) + 4 ∧ d.reg 72 = 8 * (u' * K + (a + 1 + k)) + 4 ∧
      d.reg 74 = 8 * (base + a * K + (a + 1 + k)) + 3 ∧
      d.reg 82 = (acc + ∑ k' ∈ Finset.range k, termF m base K u u' a (a + 1 + k')).val ∧
      k ≤ K - 1 - a ∧
      d.reg 75 = (sF m K u a).val ∧ d.reg 76 = (sF m K u' a).val ∧
      d.reg 66 = K - (a + 1) ∧ d.reg 69 = 8 * (u * K + a) + 4 ∧
      d.reg 70 = 8 * (u' * K + a) + 4 ∧ d.reg 73 = 8 * (base + a * K + a + 1) + 3 ∧
      d.reg 7 = 8 ∧ d.reg 11 = K * 8 + 8 ∧ d.mem = m
  apply Spec.seq (Q := I 0)
  · apply Spec.lst
    rintro t d ⟨h66, h69, h70, h73, h82, h7, h11, hmm⟩
    have hd : (K - a + M - 1) % M % M = K - 1 - a := by
      rw [dec_val (K - a) (by omega) (by omega)]; omega
    have e69 : (8 * (u * K + a) + 4) % M = 8 * (u * K + a) + 4 := Nat.mod_eq_of_lt (by omega)
    have e70 : (8 * (u' * K + a) + 4) % M = 8 * (u' * K + a) + 4 := Nat.mod_eq_of_lt (by omega)
    have e73 : (8 * (base + a * K + a + 1) + 3) % M = 8 * (base + a * K + a + 1) + 3 :=
      Nat.mod_eq_of_lt (by omega)
    have l1 : (if m (8 * (u * K + a) + 4) = true then 1 else 0) % M = (sF m K u a).val :=
      reg_load M hM2 _
    have l2 : (if m (8 * (u' * K + a) + 4) = true then 1 else 0) % M = (sF m K u' a).val :=
      reg_load M hM2 _
    simp only [I, runL, basicEff, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, h66, h69,
      h70, h73, h82, h7, h11, hmm, List.length_cons, List.length_nil, hd, e69, e70, e73, l1, l2]
    repeat' apply And.intro
    all_goals first | trivial | omega | (rw [Nat.mod_eq_of_lt (by omega)] <;> omega) |
      (rw [dec_val _ (by omega) (by omega)] <;> omega) |
      (simp; done)
  apply Spec.seq (Q := fun t d => I (K - 1 - a) t d ∧ d.reg 68 = 0)
  · apply Spec.repL 68 _ (K - 1 - a) I
    · intro k hk t d ⟨h68, h71, h72, h74, h82, _, h75, h76, h66, h69, h70, h73, h7, h11, hmm⟩
      refine ⟨by omega, ?_⟩
      have l1 : (if m (8 * (u * K + (a + 1 + k)) + 4) = true then 1 else 0) % M =
          (sF m K u (a + 1 + k)).val := reg_load M hM2 _
      have l2 : (if m (8 * (u' * K + (a + 1 + k)) + 4) = true then 1 else 0) % M =
          (sF m K u' (a + 1 + k)).val := reg_load M hM2 _
      have l3 : (if m (8 * (base + a * K + (a + 1 + k)) + 3) = true then 1 else 0) % M =
          (cE m base K a (a + 1 + k)).val := reg_load M hM2 _
      simp only [I, runL, basicEff, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, h66, h69,
        h70, h73, h82, h7, h11, hmm, h68, h71, h72, h74, h75, h76, List.length_cons,
        List.length_nil, l1, l2, l3, reg_band M hM2, reg_bxor M hM2]
      repeat' apply And.intro
      all_goals first | trivial | omega | (rw [Nat.mod_eq_of_lt (by omega)] <;> omega) |
        (rw [dec_val _ (by omega) (by omega)] <;> omega) |
        (rw [dec_val1 _ _ (by omega) (by omega)] <;> omega) |
        (congr 1; rw [Finset.sum_range_succ]; simp only [termF]; ring)
    · intro t d hI
      exact ⟨by have := hI.1; have := hI.2.2.2.2.2.1; omega, hI,
        by have := hI.1; have := hI.2.2.2.2.2.1; omega⟩
  · apply Spec.lst
    rintro t d ⟨⟨_, _, _, _, h82, _, _, _, h66, h69, h70, h73, h7, h11, hmm⟩, _⟩
    simp only [runL, basicEff, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, h66, h69,
      h70, h73, h82, h7, h11, hmm, List.length_cons, List.length_nil]
    repeat' apply And.intro
    all_goals first | trivial | omega | (rw [Nat.mod_eq_of_lt (by omega)] <;> omega) |
      (rw [rowT])
end E2a
end SMP
end MaoLowDegree.Counterexample
open Classical
noncomputable section
set_option autoImplicit false
namespace MaoLowDegree.Counterexample
namespace SMP
open DSL BitInstr
section E2b
variable {M : ℕ} {inp adv : List Bool} {coins : ℕ → Bool}
def EVB (K : ℕ) : ℕ := 6 + (K * (9 + ((K - 1) * (11 + 1 + 2) + 1 + 3) + 1 + 2) + 1 + 2)
theorem EAB_le (K a : ℕ) : EAB K a ≤ 9 + ((K - 1) * (11 + 1 + 2) + 1 + 3) := by
  unfold EAB
  have : (K - 1 - a) * (11 + 1 + 2) ≤ (K - 1) * (11 + 1 + 2) := Nat.mul_le_mul_right _ (by omega)
  omega
theorem spec_EV (n K base u u' : ℕ) (m : ℕ → Bool) (out0 : List Bool) (hu : u < n) (hu' : u' < n)
    (hM : 8 * (base + K * K + n * K + K) + 32 < M) :
    Spec M inp adv coins
      (fun _ d => (d.reg 61 = 8 * (u * K) + 4 ∧ d.reg 62 = 8 * (u' * K) + 4 ∧ d.reg 3 = K ∧
        d.reg 7 = 8 ∧ d.reg 10 = K * 8 ∧ d.reg 11 = K * 8 + 8 ∧ d.reg 12 = 8 * base + 11) ∧
        d.mem = m ∧ d.output = out0)
      EV
      (fun _ d => (d.reg 61 = 8 * (u * K) + 4 ∧ d.reg 62 = 8 * ((u' + 1) * K) + 4 ∧ d.reg 3 = K ∧
        d.reg 7 = 8 ∧ d.reg 10 = K * 8 ∧ d.reg 11 = K * 8 + 8 ∧ d.reg 12 = 8 * base + 11) ∧
        d.mem = m ∧ d.output = out0 ++ [fb (bitF m base K u u')])
      (EVB K) := by
  have hM2 : 2 ≤ M := by omega
  have huK : u * K + K ≤ n * K := by nlinarith
  have hu'K : u' * K + K ≤ n * K := by nlinarith
  have hsK : (u' + 1) * K = u' * K + K := by ring
  unfold EV EVB
  let RS : List (ℕ × ℕ) := [(61, 8 * (u * K) + 4), (62, 8 * (u' * K) + 4), (3, K), (10, K * 8),
    (12, 8 * base + 11)]
  let I : ℕ → ℕ → DState → Prop := fun a _ d => d.reg 67 = K - a ∧ a ≤ K ∧
      ((d.reg 66 = K - a ∧ d.reg 69 = 8 * (u * K + a) + 4 ∧
        d.reg 70 = 8 * (u' * K + a) + 4 ∧ d.reg 73 = 8 * (base + a * K + a + 1) + 3 ∧
        d.reg 82 = (∑ a' ∈ Finset.range a, rowT m base K u u' a').val ∧ d.reg 7 = 8 ∧
        d.reg 11 = K * 8 + 8 ∧ d.mem = m) ∧ RegsEq RS d) ∧ d.output = out0
  apply Spec.seq (Q := I 0)
  · apply Spec.lst
    rintro t d ⟨⟨h61, h62, h3, h7, h10, h11, h12⟩, hmm, hout⟩
    simp only [I, RS, RegsEq, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, and_true, runL, basicEff, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte,
      h61, h62, h3, h7, h10, h11, h12, hmm, hout, List.length_cons, List.length_nil]
    repeat' apply And.intro
    all_goals first | trivial | omega | (rw [Nat.mod_eq_of_lt (by omega)] <;> omega) |
      (rw [Nat.mod_eq_of_lt (by omega)]; ring) | (simp; done)
  apply Spec.seq (Q := fun t d => I K t d ∧ d.reg 67 = 0)
  · apply Spec.rep 67 EA K (9 + ((K - 1) * (11 + 1 + 2) + 1 + 3)) I
      (fun a _ d => ((d.reg 66 = K - a ∧ d.reg 69 = 8 * (u * K + a) + 4 ∧
        d.reg 70 = 8 * (u' * K + a) + 4 ∧ d.reg 73 = 8 * (base + a * K + a + 1) + 3 ∧
        d.reg 82 = (∑ a' ∈ Finset.range a, rowT m base K u u' a').val ∧ d.reg 7 = 8 ∧
        d.reg 11 = K * 8 + 8 ∧ d.mem = m) ∧ ∀ x ∈ (67, K - a) :: RS, d.reg x.1 = x.2) ∧
        d.output = out0)
      (fun a _ d => ((d.reg 66 = K - (a + 1) ∧ d.reg 69 = 8 * (u * K + (a + 1)) + 4 ∧
        d.reg 70 = 8 * (u' * K + (a + 1)) + 4 ∧
        d.reg 73 = 8 * (base + (a + 1) * K + (a + 1) + 1) + 3 ∧
        d.reg 82 = ((∑ a' ∈ Finset.range a, rowT m base K u u' a') + rowT m base K u u' a).val ∧
        d.reg 7 = 8 ∧ d.reg 11 = K * 8 + 8 ∧ d.mem = m) ∧ ∀ x ∈ (67, K - a) :: RS, d.reg x.1 = x.2) ∧
        d.output = out0)
    · intro a ha
      refine Spec.weakenB (Spec.keepOut (Spec.keep (spec_EA n K base u u' a m _ hu hu' ha hM) _
        (by simp [RS, Wr, wrI, EA, rep, lst])) (fun o => o = out0) (by simp [AnyI, isEmit, EA, rep, lst])) (EAB_le K a)
    · intro a ha t d ⟨h67, _, ⟨hp, hrs⟩, hout⟩
      refine ⟨by omega, ⟨hp, ?_⟩, hout⟩
      simp only [List.forall_mem_cons]
      exact ⟨h67, hrs⟩
    · intro a ha t d ⟨⟨hp, hk⟩, hout⟩
      simp only [List.forall_mem_cons] at hk
      obtain ⟨h67, hrs⟩ := hk
      obtain ⟨h66, h69, h70, h73, h82, h7, h11, hmm⟩ := hp
      have hrs' := hrs
      simp only [RS, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
        implies_true, and_true] at hrs'
      obtain ⟨h61, h62, h3, h10, h12⟩ := hrs'
      simp only [I, RS, RegsEq, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
        implies_true, and_true, basicEff, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte,
        h61, h62, h3, h7, h10, h11, h12, hmm, hout, h66, h69, h70, h73, h82, h67]
      repeat' apply And.intro
      all_goals first | trivial | omega | (rw [dec_val _ (by omega) (by omega)] <;> omega) |
        (rw [Finset.sum_range_succ])
    · intro t d hI
      exact ⟨by have := hI.1; have := hI.2.1; omega, hI, by have := hI.1; have := hI.2.1; omega⟩
  · apply Spec.lst
    rintro t d ⟨⟨_, _, ⟨⟨_, _, _, _, h82, h7, h11, hmm⟩, hrs⟩, hout⟩, _⟩
    simp only [RS, RegsEq, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, and_true] at hrs
    obtain ⟨h61, h62, h3, h10, h12⟩ := hrs
    simp only [runL, basicEff, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte,
      h61, h62, h3, h7, h10, h11, h12, hmm, hout, h82, List.length_cons, List.length_nil, store_bit]
    repeat' apply And.intro
    all_goals first | trivial | omega | (rw [Nat.mod_eq_of_lt (by omega)] <;> omega) | rfl
def rowList (m : ℕ → Bool) (base K n u : ℕ) : List Bool :=
  (List.range (n - 1 - u)).map (fun k => fb (bitF m base K u (u + 1 + k)))
def EUB (n K : ℕ) : ℕ := 3 + (n * (EVB K + 1 + 2) + 1 + 1)
theorem spec_EU (n K base u : ℕ) (m : ℕ → Bool) (out0 : List Bool) (hu : u < n)
    (hM : 8 * (base + K * K + n * K + K) + 32 < M) (hn : n + 2 < M) :
    Spec M inp adv coins
      (fun _ d => (d.reg 61 = 8 * (u * K) + 4 ∧ d.reg 65 = n - u ∧ d.reg 3 = K ∧
        d.reg 7 = 8 ∧ d.reg 10 = K * 8 ∧ d.reg 11 = K * 8 + 8 ∧ d.reg 12 = 8 * base + 11) ∧
        d.mem = m ∧ d.output = out0)
      EU
      (fun _ d => (d.reg 61 = 8 * ((u + 1) * K) + 4 ∧ d.reg 65 = n - (u + 1) ∧ d.reg 3 = K ∧
        d.reg 7 = 8 ∧ d.reg 10 = K * 8 ∧ d.reg 11 = K * 8 + 8 ∧ d.reg 12 = 8 * base + 11) ∧
        d.mem = m ∧ d.output = out0 ++ rowList m base K n u)
      (EUB n K) := by
  have hM2 : 2 ≤ M := by omega
  have huK : u * K + K ≤ n * K := by nlinarith
  have hsK : (u + 1) * K = u * K + K := by ring
  have hnK : n * K + K = (n + 1) * K := by ring
  unfold EU EUB
  let I : ℕ → ℕ → DState → Prop := fun k _ d => d.reg 64 = (n - 1 - u) - k ∧ k ≤ n - 1 - u ∧
      ((d.reg 61 = 8 * (u * K) + 4 ∧ d.reg 62 = 8 * ((u + 1 + k) * K) + 4 ∧ d.reg 3 = K ∧
        d.reg 7 = 8 ∧ d.reg 10 = K * 8 ∧ d.reg 11 = K * 8 + 8 ∧ d.reg 12 = 8 * base + 11) ∧
        d.mem = m ∧ d.output = out0 ++ (List.range k).map
          (fun k => fb (bitF m base K u (u + 1 + k)))) ∧ d.reg 65 = n - (u + 1)
  apply Spec.seq (Q := I 0)
  · apply Spec.lst
    rintro t d ⟨⟨h61, h65, h3, h7, h10, h11, h12⟩, hmm, hout⟩
    have hd : (n - u + M - 1) % M % M = n - 1 - u := by
      rw [dec_val (n - u) (by omega) (by omega)]; omega
    simp only [I, runL, basicEff, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte,
      h61, h65, h3, h7, h10, h11, h12, hmm, hout, List.length_cons, List.length_nil, hd]
    repeat' apply And.intro
    all_goals first | trivial | omega | (rw [Nat.mod_eq_of_lt (by omega)] <;> omega) |
      (rw [Nat.mod_eq_of_lt (by omega)]; ring) | (simp; done)
  apply Spec.seq (Q := fun t d => I (n - 1 - u) t d ∧ d.reg 64 = 0)
  · refine Spec.weakenB ?_ (show (n - 1 - u) * (EVB K + 1 + 2) + 1 ≤ n * (EVB K + 1 + 2) + 1 from
      Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _)
    apply Spec.rep 64 EV (n - 1 - u) (EVB K) I
      (fun k _ d => ((d.reg 61 = 8 * (u * K) + 4 ∧ d.reg 62 = 8 * ((u + 1 + k) * K) + 4 ∧
        d.reg 3 = K ∧ d.reg 7 = 8 ∧ d.reg 10 = K * 8 ∧ d.reg 11 = K * 8 + 8 ∧
        d.reg 12 = 8 * base + 11) ∧
        d.mem = m ∧ d.output = out0 ++ (List.range k).map
          (fun k => fb (bitF m base K u (u + 1 + k)))) ∧
        ∀ x ∈ [(64, n - 1 - u - k), (65, n - (u + 1))], d.reg x.1 = x.2)
      (fun k _ d => ((d.reg 61 = 8 * (u * K) + 4 ∧ d.reg 62 = 8 * ((u + 1 + k + 1) * K) + 4 ∧
        d.reg 3 = K ∧ d.reg 7 = 8 ∧ d.reg 10 = K * 8 ∧ d.reg 11 = K * 8 + 8 ∧
        d.reg 12 = 8 * base + 11) ∧
        d.mem = m ∧ d.output = (out0 ++ (List.range k).map
          (fun k => fb (bitF m base K u (u + 1 + k)))) ++ [fb (bitF m base K u (u + 1 + k))]) ∧
        ∀ x ∈ [(64, n - 1 - u - k), (65, n - (u + 1))], d.reg x.1 = x.2)
    · intro k hk
      exact Spec.keep (spec_EV n K base u (u + 1 + k) m _ hu (by omega) hM) _
        (by simp [Wr, wrI, EV, EA, rep, lst])
    · intro k hk t d ⟨h64, _, hp, h65⟩
      exact ⟨by omega, hp, by simp [h64, h65]⟩
    · intro k hk t d ⟨⟨⟨h61, h62, h3, h7, h10, h11, h12⟩, hmm, hout⟩, hkk⟩
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
        and_true] at hkk
      obtain ⟨h64, h65⟩ := hkk
      simp only [I, basicEff, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte,
        h61, h62, h3, h7, h10, h11, h12, hmm, hout, h64, h65]
      repeat' apply And.intro
      all_goals first | trivial | omega | (rw [dec_val _ (by omega) (by omega)] <;> omega) |
        (rw [show u + 1 + (k + 1) = u + 1 + k + 1 by omega]) |
        (simp [List.range_succ])
    · intro t d hI
      exact ⟨by have := hI.1; have := hI.2.1; omega, hI, by have := hI.1; have := hI.2.1; omega⟩
  · apply Spec.lst
    rintro t d ⟨⟨_, _, ⟨⟨h61, _, h3, h7, h10, h11, h12⟩, hmm, hout⟩, h65⟩, _⟩
    simp only [runL, basicEff, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte,
      h61, h3, h7, h10, h11, h12, hmm, hout, h65, List.length_cons, List.length_nil]
    repeat' apply And.intro
    all_goals first | trivial | omega | (rw [Nat.mod_eq_of_lt (by omega)] <;> omega) |
      (rw [Nat.mod_eq_of_lt (by omega)]; ring) | rfl
def allList (m : ℕ → Bool) (base K n : ℕ) : List Bool :=
  (List.range n).flatMap (fun u => rowList m base K n u)
def E2B (n K : ℕ) : ℕ := 3 + (n * (EUB n K + 1 + 2) + 1)
theorem spec_E2 (n K base : ℕ) (m : ℕ → Bool) (out0 : List Bool)
    (hM : 8 * (base + K * K + n * K + K) + 32 < M) (hn : n + 2 < M) :
    Spec M inp adv coins
      (fun _ d => (d.reg 1 = n ∧ d.reg 3 = K ∧
        d.reg 7 = 8 ∧ d.reg 10 = K * 8 ∧ d.reg 11 = K * 8 + 8 ∧ d.reg 12 = 8 * base + 11) ∧
        d.mem = m ∧ d.output = out0)
      E2
      (fun _ d => d.output = out0 ++ allList m base K n)
      (E2B n K) := by
  have hM2 : 2 ≤ M := by omega
  unfold E2 E2B
  let I : ℕ → ℕ → DState → Prop := fun u _ d => d.reg 63 = n - u ∧ u ≤ n ∧
      ((d.reg 61 = 8 * (u * K) + 4 ∧ d.reg 65 = n - u ∧ d.reg 3 = K ∧
        d.reg 7 = 8 ∧ d.reg 10 = K * 8 ∧ d.reg 11 = K * 8 + 8 ∧ d.reg 12 = 8 * base + 11) ∧
        d.mem = m ∧ d.output = out0 ++ (List.range u).flatMap (fun u => rowList m base K n u))
  apply Spec.seq (Q := I 0)
  · apply Spec.lst
    rintro t d ⟨⟨h1, h3, h7, h10, h11, h12⟩, hmm, hout⟩
    simp only [I, runL, basicEff, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte,
      h1, h3, h7, h10, h11, h12, hmm, hout, List.length_cons, List.length_nil]
    repeat' apply And.intro
    all_goals first | trivial | omega | (rw [Nat.mod_eq_of_lt (by omega)] <;> omega) |
      (simp; done)
  · apply Spec.rep 63 EU n (EUB n K) I
      (fun u _ d => ((d.reg 61 = 8 * (u * K) + 4 ∧ d.reg 65 = n - u ∧ d.reg 3 = K ∧
        d.reg 7 = 8 ∧ d.reg 10 = K * 8 ∧ d.reg 11 = K * 8 + 8 ∧ d.reg 12 = 8 * base + 11) ∧
        d.mem = m ∧ d.output = out0 ++ (List.range u).flatMap (fun u => rowList m base K n u)) ∧
        ∀ x ∈ [(63, n - u)], d.reg x.1 = x.2)
      (fun u _ d => ((d.reg 61 = 8 * ((u + 1) * K) + 4 ∧ d.reg 65 = n - (u + 1) ∧ d.reg 3 = K ∧
        d.reg 7 = 8 ∧ d.reg 10 = K * 8 ∧ d.reg 11 = K * 8 + 8 ∧ d.reg 12 = 8 * base + 11) ∧
        d.mem = m ∧ d.output = (out0 ++ (List.range u).flatMap (fun u => rowList m base K n u)) ++
          rowList m base K n u) ∧
        ∀ x ∈ [(63, n - u)], d.reg x.1 = x.2)
    · intro u hu
      exact Spec.keep (spec_EU n K base u m _ hu hM hn) _
        (by simp [Wr, wrI, EU, EV, EA, rep, lst])
    · intro u hu t d ⟨h63, _, hp⟩
      exact ⟨by omega, hp, by simp [h63]⟩
    · intro u hu t d ⟨⟨⟨h61, h65, h3, h7, h10, h11, h12⟩, hmm, hout⟩, hkk⟩
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
        and_true] at hkk
      simp only [I, basicEff, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte,
        h61, h65, h3, h7, h10, h11, h12, hmm, hout, hkk]
      repeat' apply And.intro
      all_goals first | trivial | omega | (rw [dec_val _ (by omega) (by omega)] <;> omega) |
        (simp [List.range_succ])
    · intro t d ⟨h63, _, _, _, hout⟩
      exact ⟨by omega, hout⟩
end E2b
end SMP
end MaoLowDegree.Counterexample
open Classical
noncomputable section
set_option autoImplicit false
namespace MaoLowDegree.Counterexample
namespace SMP
open DSL BitInstr
section Epi
variable {M : ℕ} {inp adv : List Bool} {coins : ℕ → Bool}
def EpiB (n kk K : ℕ) : ℕ := E1B n kk K + E2B n K
theorem spec_epilogue (n kk K base : ℕ) (m0 : ℕ → Bool)
    (hrk : ∀ i' < n, rankP m0 kk i' n < n)
    (hinj : ∀ i' < n, ∀ i'' < n, rankP m0 kk i' n = rankP m0 kk i'' n → i' = i'')
    (hM : 8 * ((n + 1) * kk) + 8 * (n * K) + 8 * K + 16 < M) (hn : 2 * n + K + 2 < M)
    (hM' : 8 * (base + K * K + n * K + K) + 32 < M) :
    Spec M inp adv coins
      (fun _ d => (d.reg 1 = n ∧ d.reg 3 = K ∧ d.reg 4 = kk ∧ d.reg 7 = 8 ∧ d.reg 9 = kk * 8 ∧
        d.reg 13 = 4 ∧ d.reg 10 = K * 8 ∧ d.reg 11 = K * 8 + 8 ∧ d.reg 12 = 8 * base + 11) ∧
        d.mem = m0 ∧ d.output = [])
      epilogue
      (fun _ d => ∃ m1 : ℕ → Bool, (∀ x, x % 8 ≠ 4 → m1 x = m0 x) ∧
        SlotsOK m0 K (fun i => rankP m0 kk i n) m1 n ∧ d.output = allList m1 base K n)
      (EpiB n kk K) := by
  unfold epilogue EpiB
  apply Spec.seq (Q := fun _ d => (((d.reg 1 = n ∧ d.reg 3 = K ∧ d.reg 4 = kk ∧ d.reg 7 = 8 ∧
        d.reg 9 = kk * 8 ∧ d.reg 13 = 4) ∧ (∀ x, x % 8 ≠ 4 → d.mem x = m0 x) ∧
        SlotsOK m0 K (fun i => rankP m0 kk i n) d.mem n) ∧
        ∀ x ∈ [(10, K * 8), (11, K * 8 + 8), (12, 8 * base + 11)], d.reg x.1 = x.2) ∧
        d.output = [])
  · refine Spec.strengthen (Spec.keepOut (Spec.keep (spec_E1 n kk K m0 hrk hinj hM hn) _
      (by simp [Wr, wrI, E1, EI, EJ, rep, lst])) (fun o => o = [])
      (by simp [AnyI, isEmit, E1, EI, EJ, rep, lst])) ?_
    rintro t d ⟨⟨h1, h3, h4, h7, h9, h13, h10, h11, h12⟩, hmm, hout⟩
    refine ⟨⟨⟨⟨h1, h3, h4, h7, h9, h13⟩, fun x _ => by rw [hmm]⟩, by simp [h10, h11, h12]⟩, hout⟩
  · intro t d ⟨⟨⟨⟨h1, h3, h4, h7, h9, h13⟩, hfr, hsl⟩, hk⟩, hout⟩
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hk
    obtain ⟨h10, h11, h12⟩ := hk
    obtain ⟨hex, hpost⟩ := spec_E2 (inp := inp) (adv := adv) (coins := coins) n K base d.mem []
      hM' (by omega) t d ⟨⟨h1, h3, h7, h10, h11, h12⟩, rfl, hout⟩
    refine ⟨hex, fun t' d' e => ?_⟩
    obtain ⟨ho, ht⟩ := hpost t' d' e
    exact ⟨⟨d.mem, hfr, hsl, by simpa using ho⟩, ht⟩
end Epi
end SMP
end MaoLowDegree.Counterexample
open Classical
open scoped ENNReal
noncomputable section
set_option autoImplicit false
namespace MaoLowDegree.Counterexample
namespace SMP
section Rank
variable {n : ℕ} {β : Type} [Fintype β] (val : β → ℕ)
def rankFun (x : Fin n → β) (i : Fin n) : ℕ :=
  (Finset.univ.filter (fun j => val (x j) < val (x i))).card
def KInj (x : Fin n → β) : Prop := Function.Injective (fun i => val (x i))
theorem rankFun_lt (x : Fin n → β) (i : Fin n) : rankFun val x i < n := by
  unfold rankFun
  calc _ < (Finset.univ : Finset (Fin n)).card :=
        Finset.card_lt_card (Finset.filter_ssubset.2 ⟨i, by simp, by simp⟩)
    _ = n := by simp
theorem rankFun_strict (x : Fin n → β) (i i' : Fin n) (h : val (x i) < val (x i')) :
    rankFun val x i < rankFun val x i' := by
  unfold rankFun
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨i, by simp [h], by simp⟩
  · intro j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; intro hj; omega
theorem rankFun_inj (x : Fin n → β) (hx : KInj val x) : Function.Injective (rankFun val x) := by
  intro i i' h
  by_contra hne
  have : val (x i) ≠ val (x i') := fun e => hne (hx e)
  rcases lt_or_gt_of_ne this with h1 | h1
  · have := rankFun_strict val x i i' h1; omega
  · have := rankFun_strict val x i' i h1; omega
def rankPerm (x : Fin n → β) : Equiv.Perm (Fin n) :=
  if hx : KInj val x then Equiv.ofBijective (fun i => ⟨rankFun val x i, rankFun_lt val x i⟩)
    ((Finite.injective_iff_bijective).1 (fun i i' h => rankFun_inj val x hx (congrArg Fin.val h)))
  else 1
theorem rankPerm_apply (x : Fin n → β) (hx : KInj val x) (i : Fin n) :
    (rankPerm val x i : ℕ) = rankFun val x i := by
  simp [rankPerm, hx]
theorem rankFun_comp (x : Fin n → β) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    rankFun val (x ∘ σ) i = rankFun val x (σ i) := by
  unfold rankFun
  apply Finset.card_bij (fun j _ => σ j)
  · intro j hj; simpa using hj
  · intro a _ b _ h; exact σ.injective h
  · intro j' hj'; exact ⟨σ.symm j', by simpa using hj', by simp⟩
theorem KInj_comp (x : Fin n → β) (σ : Equiv.Perm (Fin n)) : KInj val (x ∘ σ) ↔ KInj val x := by
  constructor
  · intro h i i' e
    have := @h (σ.symm i) (σ.symm i') (by simpa using e)
    simpa using this
  · intro h i i' e
    exact σ.injective (h e)
theorem rankPerm_comp (x : Fin n → β) (hx : KInj val x) (σ : Equiv.Perm (Fin n)) :
    rankPerm val (x ∘ σ) = σ.trans (rankPerm val x) := by
  ext i
  rw [rankPerm_apply val _ ((KInj_comp val x σ).2 hx), rankFun_comp, Equiv.trans_apply,
    rankPerm_apply val x hx]
def fiber (π : Equiv.Perm (Fin n)) : Finset (Fin n → β) :=
  Finset.univ.filter (fun x => KInj val x ∧ rankPerm val x = π)
theorem fiber_card_eq (π π' : Equiv.Perm (Fin n)) :
    (fiber val π).card = (fiber val π').card := by
  set σ := π'.trans π.symm
  have hσ : σ.trans π = π' := by ext i; simp [σ]
  unfold fiber
  apply Finset.card_bij' (fun x _ => x ∘ σ) (fun x _ => x ∘ σ.symm)
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact ⟨(KInj_comp val x σ).2 hx.1, by rw [rankPerm_comp val x hx.1, hx.2, hσ]⟩
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    refine ⟨(KInj_comp val x σ.symm).2 hx.1, ?_⟩
    rw [rankPerm_comp val x hx.1, hx.2, ← hσ]; ext i; simp
  · intro x _; funext i; simp
  · intro x _; funext i; simp
theorem fiber_card_mul (π : Equiv.Perm (Fin n)) :
    (fiber val π).card * n.factorial = (Finset.univ.filter (fun x : Fin n → β => KInj val x)).card := by
  symm
  rw [Finset.card_eq_sum_card_fiberwise (f := rankPerm val) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  rw [Finset.sum_congr rfl (g := fun _ => (fiber val π).card)]
  · simp [Fintype.card_perm, mul_comm]
  · intro π' _
    rw [← fiber_card_eq val π' π]
    unfold fiber; rw [Finset.filter_filter]
end Rank
section Law
variable {n K : ℕ} {β : Type} [Fintype β] (val : β → ℕ) (v : Fin n → Vec K)
def cF (c : Edge K → Bool) : FormBits K := fun e => if c e then 1 else 0
theorem cF_bij : Function.Bijective (cF (K := K)) := by
  constructor
  · intro c c' h; funext e; have := congrFun h e; unfold cF at this
    cases hc : c e <;> cases hc' : c' e <;> simp_all
  · intro f; refine ⟨fun e => decide (f e = 1), ?_⟩; funext e; unfold cF
    rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (f e) with h | h <;> simp [h]
theorem law_count (Y : Graph n) (hI : 0 < (Finset.univ.filter (fun x : Fin n → β => KInj val x)).card) :
    ((Finset.univ.filter (fun p : (Fin n → β) × (Edge K → Bool) =>
        KInj val p.1 ∧ relabel (rankPerm val p.1) (vecGraph v (cF p.2)) = Y)).card : ℝ≥0∞) /
      (Finset.univ.filter (fun p : (Fin n → β) × (Edge K → Bool) => KInj val p.1)).card =
    vecLaw v Y := by
  set F := (fiber val (1 : Equiv.Perm (Fin n))).card with hF
  set I := (Finset.univ.filter (fun x : Fin n → β => KInj val x)).card with hIdef
  have hFI : F * n.factorial = I := fiber_card_mul val 1
  have hnum : (Finset.univ.filter (fun p : (Fin n → β) × (Edge K → Bool) =>
        KInj val p.1 ∧ relabel (rankPerm val p.1) (vecGraph v (cF p.2)) = Y)).card =
      ∑ c : Edge K → Bool, ∑ π : Equiv.Perm (Fin n),
        if relabel π (vecGraph v (cF c)) = Y then F else 0 := by
    rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro c _
    rw [← Finset.card_filter, Finset.card_eq_sum_card_fiberwise (f := rankPerm val)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    apply Finset.sum_congr rfl; intro π _
    rw [Finset.filter_filter]
    split_ifs with h
    · rw [hF, fiber_card_eq val π 1 |>.symm]; unfold fiber; congr 1; ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩; exact ⟨⟨h1, by rw [h3]; exact h⟩, h3⟩
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro x _ ⟨⟨_, h2⟩, h3⟩; rw [h3] at h2; exact h h2
  have hden : (Finset.univ.filter (fun p : (Fin n → β) × (Edge K → Bool) => KInj val p.1)).card =
      I * 2 ^ Fintype.card (Edge K) := by
    rw [show (Finset.univ.filter (fun p : (Fin n → β) × (Edge K → Bool) => KInj val p.1)) =
      (Finset.univ.filter (fun x : Fin n → β => KInj val x)) ×ˢ Finset.univ by ext p; simp]
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool]
  have hlaw : vecLaw v Y = ∑ c : Edge K → Bool, ∑ π : Equiv.Perm (Fin n),
      if relabel π (vecGraph v (cF c)) = Y then
        ((2 : ℝ≥0∞) ^ Fintype.card (Edge K))⁻¹ * (n.factorial : ℝ≥0∞)⁻¹ else 0 := by
    unfold vecLaw
    rw [PMF.bind_apply, tsum_fintype]
    rw [← (Equiv.ofBijective _ cF_bij).sum_comp]
    apply Finset.sum_congr rfl; intro c _
    rw [PMF.map_apply, tsum_fintype, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro π _
    simp only [Equiv.ofBijective_apply, PMF.uniformOfFintype_apply, Fintype.card_perm,
      Fintype.card_fin]
    rw [show Fintype.card (FormBits K) = 2 ^ Fintype.card (Edge K) by
      simp [FormBits, Fintype.card_fun]]
    by_cases h : relabel π (vecGraph v (cF c)) = Y
    · rw [if_pos h, if_pos h.symm]; push_cast; ring
    · rw [if_neg h, if_neg (Ne.symm h), mul_zero]
  rw [hnum, hden, hlaw]
  push_cast
  have hFpos : (F : ℝ≥0∞) ≠ 0 := by
    have : 0 < F := by
      rcases Nat.eq_zero_or_pos F with h | h
      · rw [h, zero_mul] at hFI; omega
      · exact h
    exact_mod_cast this.ne'
  rw [← hFI]; push_cast
  rw [div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro c _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro π _
  split_ifs
  · rw [ENNReal.mul_inv (Or.inr (by simp)) (Or.inl (ENNReal.mul_ne_top (by simp) (by simp))), ENNReal.mul_inv (Or.inl hFpos)
      (Or.inl (by simp))]
    rw [show (F : ℝ≥0∞) * ((F : ℝ≥0∞)⁻¹ * (n.factorial : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞) ^ Fintype.card (Edge K))⁻¹)
      = ((F : ℝ≥0∞) * (F : ℝ≥0∞)⁻¹) * ((2 : ℝ≥0∞) ^ Fintype.card (Edge K))⁻¹ * (n.factorial : ℝ≥0∞)⁻¹ by ring]
    rw [ENNReal.mul_inv_cancel hFpos (by simp), one_mul]
  · simp
end Law
end SMP
end MaoLowDegree.Counterexample
open Classical
noncomputable section
set_option autoImplicit false
namespace MaoLowDegree.Counterexample
namespace SMP
theorem graphBits_eq {n : ℕ} (Y : Graph n) (Yf : ℕ → ℕ → Bool)
    (hY : ∀ (i j : Fin n) (h : i < j), Yf i j = Y ⟨(i, j), h⟩) :
    graphBits Y = (List.range n).flatMap
      (fun u => (List.range (n - 1 - u)).map (fun k => Yf u (u + 1 + k))) := by
  unfold graphBits
  have key : ∀ i : Fin n, (List.finRange n).filterMap
      (fun j => if h : i < j then some (Y ⟨(i, j), h⟩) else none) =
      (List.range (n - 1 - i)).map (fun k => Yf i (i + 1 + k)) := by
    intro i
    let g' : ℕ → Option Bool := fun u => if h : u < n then
      (if h' : i < (⟨u, h⟩ : Fin n) then some (Y ⟨(i, ⟨u, h⟩), h'⟩) else none) else none
    have e1 : (List.finRange n).filterMap
        (fun j => if h : i < j then some (Y ⟨(i, j), h⟩) else none) =
        (List.range n).filterMap g' := by
      rw [← List.map_coe_finRange_eq_range, List.filterMap_map]
      congr 1
      funext j
      simp [g', j.isLt]
    rw [e1, show List.range n = List.range ((i : ℕ) + 1) ++ (List.range (n - 1 - (i : ℕ))).map
      (fun x : ℕ => (i : ℕ) + 1 + x) by rw [← List.range_add]; congr 1; omega, List.filterMap_append]
    have e2 : (List.range (i + 1)).filterMap g' = [] := by
      rw [List.filterMap_eq_nil_iff]
      intro u hu
      simp only [List.mem_range] at hu
      simp only [g']
      split_ifs with h1 h2
      · exact absurd h2 (by simp [Fin.lt_def]; omega)
      · rfl
      · rfl
    rw [e2, List.nil_append, List.filterMap_map]
    rw [← List.filterMap_eq_map]
    apply List.filterMap_congr
    intro k hk
    simp only [List.mem_range] at hk
    simp only [Function.comp, g']
    rw [dif_pos (by omega), dif_pos (by simp [Fin.lt_def]; omega)]
    congr 1
    exact (hY i ⟨i + 1 + k, by omega⟩ (by simp [Fin.lt_def]; omega)).symm
  rw [show (fun i : Fin n => (List.finRange n).filterMap
      (fun j => if h : i < j then some (Y ⟨(i, j), h⟩) else none)) =
      (fun i : Fin n => (fun u : ℕ => (List.range (n - 1 - u)).map (fun k => Yf u (u + 1 + k))) i)
      from funext key]
  conv_rhs => rw [← List.map_coe_finRange_eq_range]
  rw [List.flatMap_map]
theorem sum_inner (K a : ℕ) (ha : a < K) (G : ℕ → F₂) :
    (∑ b ∈ Finset.range K, if a < b then G b else 0) =
      ∑ k ∈ Finset.range (K - 1 - a), G (a + 1 + k) := by
  obtain ⟨c, rfl⟩ : ∃ c, K = a + 1 + c := ⟨K - 1 - a, by omega⟩
  rw [Finset.sum_range_add, Finset.sum_eq_zero (fun b hb => by simp at hb; rw [if_neg (by omega)]),
    zero_add, show a + 1 + c - 1 - a = c by omega]
  apply Finset.sum_congr rfl
  intro k _
  rw [if_pos (by omega)]
theorem sum_edge (K : ℕ) (F : ℕ → ℕ → F₂) :
    ∑ e : Edge K, F e.val.1 e.val.2 =
      ∑ a ∈ Finset.range K, ∑ k ∈ Finset.range (K - 1 - a), F a (a + 1 + k) := by
  have h1 : ∑ e : Edge K, F e.val.1 e.val.2 =
      ∑ p ∈ Finset.univ.filter (fun p : Fin K × Fin K => p.1 < p.2), F p.1 p.2 :=
    (Finset.sum_subtype _ (by simp) (fun p : Fin K × Fin K => F p.1 p.2)).symm
  rw [h1, Finset.sum_filter, Fintype.sum_prod_type]
  rw [← Fin.sum_univ_eq_sum_range (fun a => ∑ k ∈ Finset.range (K - 1 - a), F a (a + 1 + k))]
  apply Finset.sum_congr rfl
  intro a _
  rw [← sum_inner K a a.isLt (F a), ← Fin.sum_univ_eq_sum_range (fun b : ℕ => if (a : ℕ) < b then F a b else 0)]
  apply Finset.sum_congr rfl
  intro b _
  rfl
def keysF (m0 : ℕ → Bool) (n kk : ℕ) : Fin n → (Fin kk → Bool) := fun i l => keyb m0 kk i l
def valB (kk : ℕ) (k : Fin kk → Bool) : ℕ := ∑ l : Fin kk, bn (k l) * 2 ^ (l : ℕ)
def edgesF (m0 : ℕ → Bool) (base K : ℕ) : Edge K → Bool := fun e =>
  m0 (8 * (base + e.val.1 * K + e.val.2) + 3)
theorem valB_keys (m0 : ℕ → Bool) (n kk : ℕ) (i : Fin n) :
    valB kk (keysF m0 n kk i) = valN m0 kk i kk := by
  unfold valB keysF valN
  exact Fin.sum_univ_eq_sum_range (fun l => bn (keyb m0 kk i l) * 2 ^ l) kk
theorem rankP_eq (m0 : ℕ → Bool) (n kk : ℕ) (i : Fin n) :
    rankP m0 kk i n = rankFun (valB kk) (keysF m0 n kk) i := by
  unfold rankP rankFun
  rw [Finset.card_filter]
  rw [← Fin.sum_univ_eq_sum_range (fun j => bn (ltB m0 kk j i kk))]
  apply Finset.sum_congr rfl
  intro j _
  simp only [ltB, bn, valB_keys]
  split_ifs <;> simp_all
theorem af_symm {K : ℕ} (c : FormBits K) (p q : Vec K) :
    alternatingForm c p q = alternatingForm c q p := by
  unfold alternatingForm
  apply Finset.sum_congr rfl
  intro e _
  ring
section OutMain
variable {n kk K : ℕ} (m0 m1 : ℕ → Bool) (base : ℕ) (v : Fin n → Vec K)
theorem bit_eq (hKI : KInj (valB kk) (keysF m0 n kk))
    (hfr : ∀ x, x % 8 ≠ 4 → m1 x = m0 x)
    (hsl : SlotsOK m0 K (fun i => rankP m0 kk i n) m1 n)
    (hv : ∀ (i : Fin n) (a : Fin K), m0 (8 * (i * K + a) + 2) = fb (v i a))
    (i j : Fin n) :
    bitF m1 base K i j = alternatingForm (cF (edgesF m0 base K))
      (v ((rankPerm (valB kk) (keysF m0 n kk)).symm i))
      (v ((rankPerm (valB kk) (keysF m0 n kk)).symm j)) := by
  set τ := rankPerm (valB kk) (keysF m0 n kk) with hτ
  have hslot : ∀ (u : Fin n) (a : Fin K), sF m1 K u a = v (τ.symm u) a := by
    intro u a
    have h1 : rankP m0 kk (τ.symm u) n = u := by
      rw [rankP_eq, ← rankPerm_apply _ _ hKI, ← hτ, Equiv.apply_symm_apply]
    unfold sF
    have := hsl (τ.symm u) (τ.symm u).isLt a a.isLt
    simp only at this
    rw [h1] at this
    rw [this, hv, bf_fb]
  unfold bitF rowT alternatingForm
  rw [← sum_edge K (fun a b => termF m1 base K i j a b)]
  apply Finset.sum_congr rfl
  intro e _
  unfold termF
  rw [hslot i e.val.1, hslot j e.val.2, hslot i e.val.2, hslot j e.val.1]
  have hc : cE m1 base K e.val.1 e.val.2 = cF (edgesF m0 base K) e := by
    unfold cE cF edgesF bf
    rw [hfr _ (by omega)]
  rw [hc]
  ring
theorem allList_eq (hKI : KInj (valB kk) (keysF m0 n kk))
    (hfr : ∀ x, x % 8 ≠ 4 → m1 x = m0 x)
    (hsl : SlotsOK m0 K (fun i => rankP m0 kk i n) m1 n)
    (hv : ∀ (i : Fin n) (a : Fin K), m0 (8 * (i * K + a) + 2) = fb (v i a)) :
    allList m1 base K n = graphBits (relabel (rankPerm (valB kk) (keysF m0 n kk))
      (vecGraph v (cF (edgesF m0 base K)))) := by
  rw [graphBits_eq _ (fun u u' => fb (bitF m1 base K u u'))]
  · rfl
  · intro i j h
    rw [bit_eq m0 m1 base v hKI hfr hsl hv i j]
    unfold relabel vecGraph orderedEdge fb
    split_ifs with hlt
    · rfl
    · rw [af_symm]
end OutMain
end SMP
end MaoLowDegree.Counterexample
open Classical
noncomputable section
set_option autoImplicit false
namespace MaoLowDegree.Counterexample
namespace SMP
def binv (f : ℕ → Bool) (L : ℕ) : ℕ := ∑ l ∈ Finset.range L, bn (f l) * 2 ^ l
theorem binv_lt (f : ℕ → Bool) (L : ℕ) : binv f L < 2 ^ L := by
  induction L with
  | zero => simp [binv]
  | succ L ih =>
    unfold binv at ih ⊢
    rw [Finset.sum_range_succ, pow_succ]
    have := bn_le (f L)
    have : bn (f L) * 2 ^ L ≤ 2 ^ L := (Nat.mul_le_mul_right _ this).trans (by simp)
    omega
theorem binv_inj (f g : ℕ → Bool) (L : ℕ) (h : binv f L = binv g L) : ∀ l < L, f l = g l := by
  induction L with
  | zero => intro l hl; omega
  | succ L ih =>
    have hf := binv_lt f L
    have hg := binv_lt g L
    have h' : binv f L + bn (f L) * 2 ^ L = binv g L + bn (g L) * 2 ^ L := by
      unfold binv at h ⊢
      rw [← Finset.sum_range_succ (fun l => bn (f l) * 2 ^ l),
        ← Finset.sum_range_succ (fun l => bn (g l) * 2 ^ l)]
      exact h
    have hfg : f L = g L ∧ binv f L = binv g L := by
      generalize binv f L = X at hf h' ⊢
      generalize binv g L = Y at hg h' ⊢
      cases hfL : f L <;> cases hgL : g L <;> simp only [bn, hfL, hgL] at h' ⊢ <;> simp at h' ⊢ <;>
        omega
    intro l hl
    rcases Nat.lt_succ_iff_lt_or_eq.1 hl with h' | h'
    · exact ih hfg.2 l h'
    · subst h'; exact hfg.1
theorem valB_inj (kk : ℕ) : Function.Injective (valB kk) := by
  intro k1 k2 h
  let f1 : ℕ → Bool := fun l => if hl : l < kk then k1 ⟨l, hl⟩ else false
  let f2 : ℕ → Bool := fun l => if hl : l < kk then k2 ⟨l, hl⟩ else false
  have e1 : valB kk k1 = binv f1 kk := by
    unfold valB binv
    rw [← Fin.sum_univ_eq_sum_range (fun l => bn (f1 l) * 2 ^ l)]
    apply Finset.sum_congr rfl; intro l _; simp [f1, l.isLt]
  have e2 : valB kk k2 = binv f2 kk := by
    unfold valB binv
    rw [← Fin.sum_univ_eq_sum_range (fun l => bn (f2 l) * 2 ^ l)]
    apply Finset.sum_congr rfl; intro l _; simp [f2, l.isLt]
  have := binv_inj f1 f2 kk (by rw [← e1, ← e2, h])
  funext l
  have := this l l.isLt
  simpa [f1, f2, l.isLt] using this
theorem rowS_split (m : ℕ → Bool) (kk i n : ℕ) (hi : i < n) :
    rowS m kk i n = 1 + ∑ x ∈ (Finset.range n).erase i, bn (eqK m kk i x) := by
  unfold rowS
  rw [← Finset.add_sum_erase _ _ (Finset.mem_range.2 hi)]
  congr 1
  simp [bn, eqK]
theorem TTv_split (m : ℕ → Bool) (kk n : ℕ) :
    TTv m kk n n = n + ∑ i ∈ Finset.range n, ∑ x ∈ (Finset.range n).erase i, bn (eqK m kk i x) := by
  unfold TTv
  rw [Finset.sum_congr rfl (fun i hi => rowS_split m kk i n (Finset.mem_range.1 hi)),
    Finset.sum_add_distrib]
  simp
theorem TTv_eq_iff (m : ℕ → Bool) (kk n : ℕ) :
    TTv m kk n n = n ↔ ∀ i < n, ∀ j < n, eqK m kk i j = true → i = j := by
  rw [TTv_split]
  constructor
  · intro h i hi j hj he
    by_contra hne
    have h0 : ∑ i ∈ Finset.range n, ∑ x ∈ (Finset.range n).erase i, bn (eqK m kk i x) = 0 := by
      omega
    rw [Finset.sum_eq_zero_iff] at h0
    have h1 := h0 i (Finset.mem_range.2 hi)
    rw [Finset.sum_eq_zero_iff] at h1
    have := h1 j (by simp [Finset.mem_erase]; omega)
    simp [bn, he] at this
  · intro h
    suffices ∑ i ∈ Finset.range n, ∑ x ∈ (Finset.range n).erase i, bn (eqK m kk i x) = 0 by omega
    apply Finset.sum_eq_zero
    intro i hi
    apply Finset.sum_eq_zero
    intro x hx
    simp only [Finset.mem_erase, Finset.mem_range] at hx hi
    cases he : eqK m kk i x
    · rfl
    · exact absurd (h i hi x hx.2 he) (Ne.symm hx.1)
theorem TTv_ge (m : ℕ → Bool) (kk n : ℕ) : n ≤ TTv m kk n n := by
  rw [TTv_split]; omega
theorem flag_zero_iff (m : ℕ → Bool) (kk n M : ℕ) (hM : n * n < M) :
    (TTv m kk n n + M - n) % M = 0 ↔ ∀ i < n, ∀ j < n, eqK m kk i j = true → i = j := by
  have h1 := TTv_ge m kk n
  have h2 := TTv_le m kk n n
  rw [← TTv_eq_iff, show TTv m kk n n + M - n = (TTv m kk n n - n) + M by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  omega
theorem KInj_iff (m : ℕ → Bool) (n kk : ℕ) :
    KInj (valB kk) (keysF m n kk) ↔ ∀ i < n, ∀ j < n, eqK m kk i j = true → i = j := by
  unfold KInj
  constructor
  · intro h i hi j hj he
    have := @h ⟨i, hi⟩ ⟨j, hj⟩ (by
      simp only
      congr 1
      funext l
      simp only [eqK, decide_eq_true_eq] at he
      exact he l l.isLt)
    simpa using this
  · intro h i j hij
    have hk := valB_inj kk hij
    have := h i i.isLt j j.isLt (by
      simp only [eqK, decide_eq_true_eq]
      intro l hl
      exact congrFun hk ⟨l, hl⟩)
    exact Fin.ext this
end SMP
end MaoLowDegree.Counterexample
open Classical
open scoped ENNReal
noncomputable section
set_option autoImplicit false
namespace MaoLowDegree.Counterexample
namespace SMP
theorem two_sq_le_four_pow (n : ℕ) : 2 * n * n ≤ 2 ^ (2 * n) := by
  rcases n with _ | m
  · simp
  · have h1 : m + 1 ≤ 2 ^ m := Nat.lt_two_pow_self
    have h2 : (m + 1) * (m + 1) ≤ 2 ^ m * 2 ^ m := Nat.mul_le_mul h1 h1
    have h3 : 2 ^ (2 * (m + 1)) = 4 * (2 ^ m * 2 ^ m) := by
      rw [show 2 * (m + 1) = m + m + 2 by ring, pow_add, pow_add]; ring
    rw [h3]; nlinarith
section Count
variable {n kk : ℕ}
theorem pair_count (i j : Fin n) (hij : i ≠ j) :
    (Finset.univ.filter (fun x : Fin n → Fin kk → Bool => x i = x j)).card * 2 ^ kk ≤
      Fintype.card (Fin n → Fin kk → Bool) := by
  have hc : Fintype.card (Fin kk → Bool) = 2 ^ kk := by simp
  rw [← hc, ← Finset.card_univ (α := Fin kk → Bool), ← Finset.card_product]
  rw [← Finset.card_univ]
  apply Finset.card_le_card_of_injOn (fun p => Function.update p.1 j p.2)
  · intro p _; simp
  · rintro ⟨x, w⟩ hx ⟨x', w'⟩ hx' heq
    simp only [Finset.coe_product, Set.mem_prod, Finset.coe_filter, Finset.mem_univ, true_and,
      Set.mem_setOf_eq, Finset.coe_univ, Set.mem_univ, and_true] at hx hx'
    simp only at heq
    have hw : w = w' := by
      have := congrFun heq j; simpa using this
    subst hw
    have hxx : x = x' := by
      funext k
      by_cases hk : k = j
      · subst hk
        have := congrFun heq i
        simp only [Function.update_apply, if_neg hij] at this
        rw [← hx, ← hx', this]
      · have := congrFun heq k
        simpa [Function.update_apply, hk] using this
    rw [hxx]
theorem keys_count (hkk : 2 * n * n ≤ 2 ^ kk) :
    Fintype.card (Fin n → Fin kk → Bool) ≤
      2 * (Finset.univ.filter (fun x : Fin n → Fin kk → Bool => KInj (valB kk) x)).card := by
  set G := Finset.univ.filter (fun x : Fin n → Fin kk → Bool => KInj (valB kk) x)
  set Bd := Finset.univ.filter (fun x : Fin n → Fin kk → Bool => ¬ KInj (valB kk) x)
  have hGB : G.card + Bd.card = Fintype.card (Fin n → Fin kk → Bool) := by
    rw [← Finset.card_univ]
    exact Finset.card_filter_add_card_filter_not _
  set P := Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2)
  have hsub : Bd ⊆ P.biUnion (fun p => Finset.univ.filter (fun x : Fin n → Fin kk → Bool =>
      x p.1 = x p.2)) := by
    intro x hx
    have hx' : ¬ KInj (valB kk) x := by simpa [Bd] using hx
    unfold KInj at hx'
    rw [Function.not_injective_iff] at hx'
    obtain ⟨a, b, hab, hne⟩ := hx'
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, P]
    exact ⟨(a, b), hne, valB_inj kk hab⟩
  have h1 : Bd.card * 2 ^ kk ≤ n * n * Fintype.card (Fin n → Fin kk → Bool) := by
    calc Bd.card * 2 ^ kk
        ≤ (∑ p ∈ P, (Finset.univ.filter (fun x : Fin n → Fin kk → Bool => x p.1 = x p.2)).card) *
          2 ^ kk := Nat.mul_le_mul_right _ ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)
      _ = ∑ p ∈ P, (Finset.univ.filter (fun x : Fin n → Fin kk → Bool => x p.1 = x p.2)).card *
          2 ^ kk := Finset.sum_mul _ _ _
      _ ≤ ∑ _p ∈ P, Fintype.card (Fin n → Fin kk → Bool) := Finset.sum_le_sum (fun p hp =>
          pair_count p.1 p.2 (by simpa [P] using hp))
      _ = P.card * Fintype.card (Fin n → Fin kk → Bool) := by simp
      _ ≤ n * n * Fintype.card (Fin n → Fin kk → Bool) := by
          apply Nat.mul_le_mul_right
          calc P.card ≤ (Finset.univ : Finset (Fin n × Fin n)).card := Finset.card_filter_le _ _
            _ = n * n := by simp
  have h2 : 2 * Bd.card * 2 ^ kk ≤ 2 ^ kk * Fintype.card (Fin n → Fin kk → Bool) := by
    calc 2 * Bd.card * 2 ^ kk = 2 * (Bd.card * 2 ^ kk) := by ring
      _ ≤ 2 * (n * n * Fintype.card (Fin n → Fin kk → Bool)) := Nat.mul_le_mul_left _ h1
      _ = 2 * n * n * Fintype.card (Fin n → Fin kk → Bool) := by ring
      _ ≤ 2 ^ kk * Fintype.card (Fin n → Fin kk → Bool) := Nat.mul_le_mul_right _ hkk
  have h3 : 2 * Bd.card ≤ Fintype.card (Fin n → Fin kk → Bool) := by
    have hp : 0 < 2 ^ kk := by positivity
    rw [Nat.mul_comm (2 ^ kk)] at h2
    exact Nat.le_of_mul_le_mul_right h2 hp
  omega
end Count
theorem graphBits_inj {n : ℕ} (Y1 Y2 : Graph n) (h : graphBits Y1 = graphBits Y2) : Y1 = Y2 := by
  let L : List (Edge n) := (List.finRange n).flatMap (fun i => (List.finRange n).filterMap
    (fun j => if h : i < j then some ⟨(i, j), h⟩ else none))
  have hm : ∀ Y : Graph n, graphBits Y = L.map Y := by
    intro Y
    simp only [graphBits, L, List.map_flatMap, List.map_filterMap]
    congr 1; funext i; congr 1; funext j
    split_ifs <;> rfl
  rw [hm, hm, List.map_inj_left] at h
  funext e
  apply h
  simp only [L, List.mem_flatMap, List.mem_finRange, List.mem_filterMap, true_and]
  refine ⟨e.val.1, e.val.2, ?_⟩
  rw [dif_pos e.property]
section Glue
variable {n kk K : ℕ}
abbrev ιT (n kk K : ℕ) := (Fin n × Fin kk) ⊕ Edge K
def keysB (b : ιT n kk K → Bool) : Fin n → Fin kk → Bool := fun i l => b (Sum.inl (i, l))
def edgesB (b : ιT n kk K → Bool) : Edge K → Bool := fun e => b (Sum.inr e)
def accB (b : ιT n kk K → Bool) : Bool := decide (KInj (valB kk) (keysB b))
def outvB (v : Fin n → Vec K) (b : ιT n kk K → Bool) : List Bool :=
  graphBits (relabel (rankPerm (valB kk) (keysB b)) (vecGraph v (cF (edgesB b))))
def equivB : (ιT n kk K → Bool) ≃ (Fin n → Fin kk → Bool) × (Edge K → Bool) :=
  (Equiv.sumArrowEquivProdArrow _ _ _).trans (Equiv.prodCongr (Equiv.curry _ _ _) (Equiv.refl _))
theorem equivB_apply (b : ιT n kk K → Bool) : equivB b = (keysB b, edgesB b) := rfl
theorem accB_card :
    (Finset.univ.filter (fun b : ιT n kk K → Bool => accB b = true)).card =
      (Finset.univ.filter (fun x : Fin n → Fin kk → Bool => KInj (valB kk) x)).card *
        Fintype.card (Edge K → Bool) := by
  rw [Finset.card_equiv (t := (Finset.univ.filter (fun x : Fin n → Fin kk → Bool =>
    KInj (valB kk) x)) ×ˢ (Finset.univ : Finset (Edge K → Bool))) equivB, Finset.card_product,
    Finset.card_univ]
  intro b
  simp [equivB_apply, accB]
theorem acc_bound (hkk : 2 * n * n ≤ 2 ^ kk) :
    Fintype.card (ιT n kk K → Bool) ≤
      2 * (Finset.univ.filter (fun b : ιT n kk K → Bool => accB b = true)).card := by
  rw [accB_card, Fintype.card_congr equivB, Fintype.card_prod]
  have := keys_count (n := n) (kk := kk) hkk
  calc _ ≤ 2 * (Finset.univ.filter (fun x : Fin n → Fin kk → Bool => KInj (valB kk) x)).card *
        Fintype.card (Edge K → Bool) := Nat.mul_le_mul_right _ this
    _ = _ := by ring
theorem law_glue (v : Fin n → Vec K) (hkk : 2 * n * n ≤ 2 ^ kk) (Y : Graph n) :
    ((Finset.univ.filter (fun b : ιT n kk K → Bool =>
        accB b = true ∧ outvB v b = graphBits Y)).card : ℝ≥0∞) /
      (Finset.univ.filter (fun b : ιT n kk K → Bool => accB b = true)).card = vecLaw v Y := by
  have hI : 0 < (Finset.univ.filter (fun x : Fin n → Fin kk → Bool => KInj (valB kk) x)).card := by
    have := keys_count (n := n) (kk := kk) hkk
    have : 0 < Fintype.card (Fin n → Fin kk → Bool) := Fintype.card_pos
    omega
  rw [← law_count (valB kk) v Y hI]
  congr 2
  · apply Finset.card_equiv equivB
    intro b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, equivB_apply, accB, outvB,
      decide_eq_true_eq]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, graphBits_inj _ _ h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [h2]⟩
  · apply Finset.card_equiv equivB
    intro b
    simp [equivB_apply, accB]
end Glue
end SMP
end MaoLowDegree.Counterexample
open Classical
noncomputable section
set_option autoImplicit false
namespace MaoLowDegree.Counterexample
namespace SMP
open DSL BitInstr
section P0
variable {r n : ℕ} (D : TData r n) (M : ℕ) (coins : ℕ → Bool)
theorem spec_readN (hM : n + 2 < M) :
    Spec M (unaryInput n) (enc D) coins (fun _ _ => True) readN (fun _ d => d.reg 1 = n)
      (3 + (n * (3 + 2) + 1)) := by
  unfold readN
  apply Spec.seq (Q := fun _ d => d.reg 1 = 0 ∧ d.reg 20 = 0 ∧ d.reg 21 = if 0 < n then 1 else 0)
  · apply Spec.lst
    intro t d _
    simp [runL, basicEff, unary_get]
    split_ifs <;> simp [Nat.mod_eq_of_lt (show 1 < M by omega)]
  · apply Spec.loop 21 _ n 3 (fun k _ d => d.reg 1 = k ∧ d.reg 20 = k ∧ d.reg 21 = if k < n then 1 else 0)
      (fun k _ d => d.reg 1 = k ∧ d.reg 20 = k ∧ k < n)
      (fun k _ d => d.reg 1 = k + 1 ∧ d.reg 20 = k + 1 ∧ d.reg 21 = if k + 1 < n then 1 else 0)
    · intro k hk
      apply Spec.lst
      intro t d ⟨h1, h2, h3⟩
      simp [runL, basicEff, unary_get, h1, h2, Nat.mod_eq_of_lt (show k + 1 < M by omega)]
      split_ifs <;> simp [Nat.mod_eq_of_lt (show 1 < M by omega)]
    · intro k hk t d ⟨h1, h2, h3⟩
      exact ⟨by simp [h3, hk], h1, h2, hk⟩
    · intro k hk t d h; exact h
    · intro t d ⟨h1, _, h3⟩; exact ⟨by simp [h3], h1⟩
theorem spec_readM (hB : Big D < M) :
    Spec M (unaryInput n) (enc D) coins (fun _ _ => True) readM
      (fun _ d => d.reg 2 = D.m ∧ d.reg 20 = D.m) (3 + (D.m * (3 + 2) + 1)) := by
  unfold readM
  have hM : D.m + 2 < M := by unfold Big at hB; omega
  apply Spec.seq (Q := fun _ d => d.reg 2 = 0 ∧ d.reg 20 = 0 ∧ d.reg 21 = if 0 < D.m then 1 else 0)
  · apply Spec.lst
    intro t d _
    simp only [runL, basicEff, Function.update_apply]
    simp only [List.length_cons, List.length_nil, zero_add, Nat.reduceAdd, ↓reduceIte, Nat.zero_mod,
      Nat.reduceEqDiff, true_and]
    by_cases h : 0 < D.m
    · simp [h, encg_m D 0 h, Nat.mod_eq_of_lt (show 1 < M by omega)]
    · have : D.m = 0 := by omega
      have h2 := encg_m' D
      rw [this] at h2
      simp [h, h2]
  · apply Spec.loop 21 _ D.m 3
      (fun k _ d => d.reg 2 = k ∧ d.reg 20 = k ∧ d.reg 21 = if k < D.m then 1 else 0)
      (fun k _ d => d.reg 2 = k ∧ d.reg 20 = k ∧ k < D.m)
      (fun k _ d => d.reg 2 = k + 1 ∧ d.reg 20 = k + 1 ∧ d.reg 21 = if k + 1 < D.m then 1 else 0)
    · intro k hk
      apply Spec.lst
      intro t d ⟨h1, h2, h3⟩
      simp only [runL, basicEff, Function.update_apply]
      simp only [Nat.reduceEqDiff, ↓reduceIte, h1, h2, Nat.mod_eq_of_lt (show k + 1 < M by omega),
        true_and]
      by_cases h : k + 1 < D.m
      · simp [h, encg_m D _ h, Nat.mod_eq_of_lt (show 1 < M by omega)]
      · have : k + 1 = D.m := by omega
        simp [h, this, encg_m' D]
    · intro k hk t d ⟨h1, h2, h3⟩
      exact ⟨by simp [h3, hk], h1, h2, hk⟩
    · intro k hk t d h; exact h
    · intro t d ⟨h1, h2, h3⟩; exact ⟨by simp [h3], h1, h2⟩
theorem spec_readK (hB : Big D < M) :
    Spec M (unaryInput n) (enc D) coins (fun _ d => d.reg 20 = D.m) readK
      (fun _ d => d.reg 3 = D.K ∧ d.reg 14 = D.m + D.K + 2) (3 + ((D.K * (3 + 2) + 1) + 2)) := by
  unfold readK
  have hM : D.m + D.K + 3 < M := by unfold Big at hB; omega
  apply Spec.seq (Q := fun _ d => d.reg 3 = 0 ∧ d.reg 20 = D.m + 1 + 0 ∧
    d.reg 21 = if 0 < D.K then 1 else 0)
  · apply Spec.lst
    intro t d h0
    simp only [runL, basicEff, Function.update_apply]
    simp only [Nat.reduceEqDiff, ↓reduceIte, h0, Nat.mod_eq_of_lt (show D.m + 1 < M by omega),
      Nat.zero_mod, true_and, add_zero]
    by_cases h : 0 < D.K
    · have := encg_K D 0 h; rw [add_zero] at this
      simp [h, this, Nat.mod_eq_of_lt (show 1 < M by omega)]
    · have : D.K = 0 := by omega
      have h2 := encg_K' D
      rw [this, add_zero] at h2
      simp [h, h2]
  · apply Spec.seq (Q := fun _ d => d.reg 20 = D.m + 1 + D.K ∧ d.reg 3 = D.K)
    · apply Spec.loop 21 _ D.K 3
        (fun k _ d => d.reg 3 = k ∧ d.reg 20 = D.m + 1 + k ∧ d.reg 21 = if k < D.K then 1 else 0)
        (fun k _ d => d.reg 3 = k ∧ d.reg 20 = D.m + 1 + k ∧ k < D.K)
        (fun k _ d => d.reg 3 = k + 1 ∧ d.reg 20 = D.m + 1 + (k + 1) ∧
          d.reg 21 = if k + 1 < D.K then 1 else 0)
      · intro k hk
        apply Spec.lst
        intro t d ⟨h1, h2, h3⟩
        simp only [runL, basicEff, Function.update_apply]
        simp only [Nat.reduceEqDiff, ↓reduceIte, h1, h2, Nat.mod_eq_of_lt (show k + 1 < M by omega),
          Nat.mod_eq_of_lt (show D.m + 1 + k + 1 < M by omega), true_and]
        refine ⟨by omega, ?_⟩
        by_cases h : k + 1 < D.K
        · have := encg_K D _ h
          rw [← add_assoc] at this
          simp [h, this, Nat.mod_eq_of_lt (show 1 < M by omega)]
        · have : k + 1 = D.K := by omega
          have h2 := encg_K' D
          rw [← this, ← add_assoc] at h2
          simp [h, h2]
      · intro k hk t d ⟨h1, h2, h3⟩
        exact ⟨by simp [h3, hk], h1, h2, hk⟩
      · intro k hk t d h; exact h
      · intro t d ⟨h1, h2, h3⟩; exact ⟨by simp [h3], h2, h1⟩
    · apply Spec.lst
      intro t d ⟨h1, h2⟩
      simp only [runL, basicEff, Function.update_apply]
      simp only [Nat.reduceEqDiff, ↓reduceIte, h1, h2,
        Nat.mod_eq_of_lt (show D.m + 1 + D.K + 1 < M by omega)]
      exact ⟨trivial, by omega⟩
def parList : List (ℕ × ℕ) :=
  [(1, n), (2, D.m), (3, D.K), (4, 2 * n), (5, n * (2 * n) + D.K * D.K), (6, 1), (7, 8), (8, r),
   (9, 2 * n * 8), (10, D.K * 8), (11, D.K * 8 + 8), (12, n * (2 * n * 8) + 11), (13, 4),
   (14, D.m + D.K + 2), (15, D.m + D.K + 2 + n * (r * D.m))]
theorem spec_consts (hB : Big D < M) :
    Spec M (unaryInput n) (enc D) coins
      (fun _ d => d.reg 1 = n ∧ d.reg 2 = D.m ∧ d.reg 3 = D.K ∧ d.reg 14 = D.m + D.K + 2)
      (mkConsts r) (fun _ d => RegsEq (parList D) d)
      (7 + ((n * (1 + 1 + 2) + 1) + (1 + ((D.K * (1 + 1 + 2) + 1) + (2 + ((2 * n * (1 + 1 + 2) + 1) + (2 + ((D.K * (1 + 1 + 2) + 1) + (3 + ((n * (1 + 1 + 2) + 1) + (6 + (n * (1 + (r * (1 + 1 + 2) + 1) + 1 + 2) + 1)))))))))))) := by
  · have e1 : n * (2 * n) = 2 * (n * n) := by ring
    have e2 : n * (2 * n * 8) = 16 * (n * n) := by ring
    unfold Big at hB
    unfold mkConsts
    apply Spec.strengthen (P := fun _ d => RegsEq [(1, n), (2, D.m), (3, D.K), (14, D.m + D.K + 2)] d)
    rotate_left
    · intro t d ⟨h1, h2, h3, h4⟩
      simp only [RegsEq, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
        and_true]; exact ⟨h1, h2, h3, h4⟩
    apply Spec.seq (Q := fun _ d => RegsEq [(1, n), (2, D.m), (3, D.K), (14, D.m + D.K + 2), (6, 1), (7, 8), (13, 4), (8, r), (4, 2 * n), (5, 0), (22, n)] d)
    · apply Spec.lst
      intro t d h
      simp only [RegsEq, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
        and_true] at h ⊢
      obtain ⟨h1, h2, h3, h14⟩ := h
      simp only [runL, basicEff, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, h1, h2, h3, h14]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        first | trivial | rfl | omega | (simp (disch := omega) only [Nat.mod_eq_of_lt]; try omega)
    apply Spec.seq (Q := fun _ d => RegsEq [(1, n), (2, D.m), (3, D.K), (14, D.m + D.K + 2), (6, 1), (7, 8), (13, 4), (8, r), (4, 2 * n), (5, n * (2 * n)), (22, 0)] d)
    · refine accum_step 22 5 4 (n) (0) (2 * n) [(1, n), (2, D.m), (3, D.K), (14, D.m + D.K + 2), (6, 1), (7, 8), (13, 4), (8, r), (4, 2 * n)] (by simp [Wr, wrI, rep, lst]) (by decide) (by decide) (by decide)
        (by omega) (by omega) ?_ ?_
      · intro t d h; simp only [RegsEq, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at h ⊢; tauto
      · intro t d a1 a2 a3 a4; simp only [RegsEq, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at a4 ⊢
        try simp only [zero_add] at a2
        tauto
    apply Spec.seq (Q := fun _ d => RegsEq [(1, n), (2, D.m), (3, D.K), (14, D.m + D.K + 2), (6, 1), (7, 8), (13, 4), (8, r), (4, 2 * n), (5, n * (2 * n)), (22, D.K)] d)
    · apply Spec.lst
      intro t d h
      simp only [RegsEq, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
        and_true] at h ⊢
      obtain ⟨h1, h2, h3, h14, h6, h7, h13, h8, h4, h5, h22⟩ := h
      simp only [runL, basicEff, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, h1, h2, h3, h14, h6, h7, h13, h8, h4, h5, h22]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        first | trivial | rfl | omega | (simp (disch := omega) only [Nat.mod_eq_of_lt]; try omega)
    apply Spec.seq (Q := fun _ d => RegsEq [(1, n), (2, D.m), (3, D.K), (14, D.m + D.K + 2), (6, 1), (7, 8), (13, 4), (8, r), (4, 2 * n), (5, n * (2 * n) + D.K * D.K), (22, 0)] d)
    · refine accum_step 22 5 3 (D.K) (n * (2 * n)) (D.K) [(1, n), (2, D.m), (3, D.K), (14, D.m + D.K + 2), (6, 1), (7, 8), (13, 4), (8, r), (4, 2 * n)] (by simp [Wr, wrI, rep, lst]) (by decide) (by decide) (by decide)
        (by omega) (by omega) ?_ ?_
      · intro t d h; simp only [RegsEq, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at h ⊢; tauto
      · intro t d a1 a2 a3 a4; simp only [RegsEq, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at a4 ⊢
        try simp only [zero_add] at a2
        tauto
    apply Spec.seq (Q := fun _ d => RegsEq [(1, n), (2, D.m), (3, D.K), (14, D.m + D.K + 2), (6, 1), (7, 8), (13, 4), (8, r), (4, 2 * n), (5, n * (2 * n) + D.K * D.K), (22, 2 * n), (9, 0)] d)
    · apply Spec.lst
      intro t d h
      simp only [RegsEq, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
        and_true] at h ⊢
      obtain ⟨h1, h2, h3, h14, h6, h7, h13, h8, h4, h5, h22⟩ := h
      simp only [runL, basicEff, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, h1, h2, h3, h14, h6, h7, h13, h8, h4, h5, h22]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        first | trivial | rfl | omega | (simp (disch := omega) only [Nat.mod_eq_of_lt]; try omega)
    apply Spec.seq (Q := fun _ d => RegsEq [(1, n), (2, D.m), (3, D.K), (14, D.m + D.K + 2), (6, 1), (7, 8), (13, 4), (8, r), (4, 2 * n), (5, n * (2 * n) + D.K * D.K), (22, 0), (9, 2 * n * 8)] d)
    · refine accum_step 22 9 7 (2 * n) (0) (8) [(1, n), (2, D.m), (3, D.K), (14, D.m + D.K + 2), (6, 1), (7, 8), (13, 4), (8, r), (4, 2 * n), (5, n * (2 * n) + D.K * D.K)] (by simp [Wr, wrI, rep, lst]) (by decide) (by decide) (by decide)
        (by omega) (by omega) ?_ ?_
      · intro t d h; simp only [RegsEq, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at h ⊢; tauto
      · intro t d a1 a2 a3 a4; simp only [RegsEq, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at a4 ⊢
        try simp only [zero_add] at a2
        tauto
    apply Spec.seq (Q := fun _ d => RegsEq [(1, n), (2, D.m), (3, D.K), (14, D.m + D.K + 2), (6, 1), (7, 8), (13, 4), (8, r), (4, 2 * n), (5, n * (2 * n) + D.K * D.K), (22, D.K), (9, 2 * n * 8), (10, 0)] d)
    · apply Spec.lst
      intro t d h
      simp only [RegsEq, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
        and_true] at h ⊢
      obtain ⟨h1, h2, h3, h14, h6, h7, h13, h8, h4, h5, h22, h9⟩ := h
      simp only [runL, basicEff, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, h1, h2, h3, h14, h6, h7, h13, h8, h4, h5, h22, h9]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        first | trivial | rfl | omega | (simp (disch := omega) only [Nat.mod_eq_of_lt]; try omega)
    apply Spec.seq (Q := fun _ d => RegsEq [(1, n), (2, D.m), (3, D.K), (14, D.m + D.K + 2), (6, 1), (7, 8), (13, 4), (8, r), (4, 2 * n), (5, n * (2 * n) + D.K * D.K), (22, 0), (9, 2 * n * 8), (10, D.K * 8)] d)
    · refine accum_step 22 10 7 (D.K) (0) (8) [(1, n), (2, D.m), (3, D.K), (14, D.m + D.K + 2), (6, 1), (7, 8), (13, 4), (8, r), (4, 2 * n), (5, n * (2 * n) + D.K * D.K), (9, 2 * n * 8)] (by simp [Wr, wrI, rep, lst]) (by decide) (by decide) (by decide)
        (by omega) (by omega) ?_ ?_
      · intro t d h; simp only [RegsEq, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at h ⊢; tauto
      · intro t d a1 a2 a3 a4; simp only [RegsEq, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at a4 ⊢
        try simp only [zero_add] at a2
        tauto
    apply Spec.seq (Q := fun _ d => RegsEq [(1, n), (2, D.m), (3, D.K), (14, D.m + D.K + 2), (6, 1), (7, 8), (13, 4), (8, r), (4, 2 * n), (5, n * (2 * n) + D.K * D.K), (22, n), (9, 2 * n * 8), (10, D.K * 8), (11, D.K * 8 + 8), (12, 0)] d)
    · apply Spec.lst
      intro t d h
      simp only [RegsEq, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
        and_true] at h ⊢
      obtain ⟨h1, h2, h3, h14, h6, h7, h13, h8, h4, h5, h22, h9, h10⟩ := h
      simp only [runL, basicEff, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, h1, h2, h3, h14, h6, h7, h13, h8, h4, h5, h22, h9, h10]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        first | trivial | rfl | omega | (simp (disch := omega) only [Nat.mod_eq_of_lt]; try omega)
    apply Spec.seq (Q := fun _ d => RegsEq [(1, n), (2, D.m), (3, D.K), (14, D.m + D.K + 2), (6, 1), (7, 8), (13, 4), (8, r), (4, 2 * n), (5, n * (2 * n) + D.K * D.K), (22, 0), (9, 2 * n * 8), (10, D.K * 8), (11, D.K * 8 + 8), (12, n * (2 * n * 8))] d)
    · refine accum_step 22 12 9 (n) (0) (2 * n * 8) [(1, n), (2, D.m), (3, D.K), (14, D.m + D.K + 2), (6, 1), (7, 8), (13, 4), (8, r), (4, 2 * n), (5, n * (2 * n) + D.K * D.K), (9, 2 * n * 8), (10, D.K * 8), (11, D.K * 8 + 8)] (by simp [Wr, wrI, rep, lst]) (by decide) (by decide) (by decide)
        (by omega) (by omega) ?_ ?_
      · intro t d h; simp only [RegsEq, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at h ⊢; tauto
      · intro t d a1 a2 a3 a4; simp only [RegsEq, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at a4 ⊢
        try simp only [zero_add] at a2
        tauto
    apply Spec.seq (Q := fun _ d => RegsEq [(1, n), (2, D.m), (3, D.K), (14, D.m + D.K + 2), (6, 1), (7, 8), (13, 4), (8, r), (4, 2 * n), (5, n * (2 * n) + D.K * D.K), (22, n), (9, 2 * n * 8), (10, D.K * 8), (11, D.K * 8 + 8), (12, n * (2 * n * 8) + 11), (15, D.m + D.K + 2)] d)
    · apply Spec.lst
      intro t d h
      simp only [RegsEq, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
        and_true] at h ⊢
      obtain ⟨h1, h2, h3, h14, h6, h7, h13, h8, h4, h5, h22, h9, h10, h11, h12⟩ := h
      simp only [runL, basicEff, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, h1, h2, h3, h14, h6, h7, h13, h8, h4, h5, h22, h9, h10, h11, h12]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        first | trivial | rfl | omega | (simp (disch := omega) only [Nat.mod_eq_of_lt]; try omega)
    refine Spec.strengthen (Spec.rep 22 _ n (1 + (r * (1 + 1 + 2) + 1))
      (fun k _ d => d.reg 22 = n - k ∧ d.reg 15 = D.m + D.K + 2 + k * (r * D.m) ∧ k ≤ n ∧
        RegsEq [(1, n), (2, D.m), (3, D.K), (14, D.m + D.K + 2), (6, 1), (7, 8), (13, 4), (8, r), (4, 2 * n), (5, n * (2 * n) + D.K * D.K), (9, 2 * n * 8), (10, D.K * 8), (11, D.K * 8 + 8), (12, n * (2 * n * 8) + 11)] d)
      (fun k _ d => d.reg 22 = n - k ∧ d.reg 15 = D.m + D.K + 2 + k * (r * D.m) ∧ k < n ∧
        RegsEq [(1, n), (2, D.m), (3, D.K), (14, D.m + D.K + 2), (6, 1), (7, 8), (13, 4), (8, r), (4, 2 * n), (5, n * (2 * n) + D.K * D.K), (9, 2 * n * 8), (10, D.K * 8), (11, D.K * 8 + 8), (12, n * (2 * n * 8) + 11)] d)
      (fun k _ d => d.reg 22 = n - k ∧ d.reg 15 = D.m + D.K + 2 + (k + 1) * (r * D.m) ∧ k < n ∧
        RegsEq [(1, n), (2, D.m), (3, D.K), (14, D.m + D.K + 2), (6, 1), (7, 8), (13, 4), (8, r), (4, 2 * n), (5, n * (2 * n) + D.K * D.K), (9, 2 * n * 8), (10, D.K * 8), (11, D.K * 8 + 8), (12, n * (2 * n * 8) + 11)] d) _ ?_ ?_ ?_ ?_) ?_
    · intro k hk
      have hk1 : (k + 1) * (r * D.m) ≤ n * (r * D.m) := Nat.mul_le_mul_right _ (by omega)
      have hk2 : k * (r * D.m) + r * D.m = (k + 1) * (r * D.m) := by ring
      apply Spec.seq (Q := fun _ d => d.reg 23 = r ∧ d.reg 22 = n - k ∧
        d.reg 15 = D.m + D.K + 2 + k * (r * D.m) ∧ k < n ∧ RegsEq [(1, n), (2, D.m), (3, D.K), (14, D.m + D.K + 2), (6, 1), (7, 8), (13, 4), (8, r), (4, 2 * n), (5, n * (2 * n) + D.K * D.K), (9, 2 * n * 8), (10, D.K * 8), (11, D.K * 8 + 8), (12, n * (2 * n * 8) + 11)] d)
      · apply Spec.lst
        intro t d ⟨h1, h2, h3, h4⟩
        simp only [RegsEq, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
          and_true] at h4 ⊢
        obtain ⟨h_1, h_2, h_3, h_14, h_6, h_7, h_13, h_8, h_4, h_5, h_9, h_10, h_11, h_12⟩ := h4
        simp only [runL, basicEff, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, h1, h2, h_1, h_2, h_3, h_14, h_6, h_7, h_13, h_8, h_4, h_5, h_9, h_10, h_11, h_12]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          first | trivial | rfl | omega | (simp (disch := omega) only [Nat.mod_eq_of_lt]; try omega)
      · refine Spec.conseq (accum_step 23 15 2 r (D.m + D.K + 2 + k * (r * D.m)) D.m
          ((22, n - k) :: [(1, n), (2, D.m), (3, D.K), (14, D.m + D.K + 2), (6, 1), (7, 8), (13, 4), (8, r), (4, 2 * n), (5, n * (2 * n) + D.K * D.K), (9, 2 * n * 8), (10, D.K * 8), (11, D.K * 8 + 8), (12, n * (2 * n * 8) + 11)]) (by simp [Wr, wrI, rep, lst]) (by decide) (by decide) (by decide)
          (by omega) (by omega)
          (P := fun _ d => d.reg 23 = r ∧ d.reg 22 = n - k ∧
            d.reg 15 = D.m + D.K + 2 + k * (r * D.m) ∧ k < n ∧ RegsEq [(1, n), (2, D.m), (3, D.K), (14, D.m + D.K + 2), (6, 1), (7, 8), (13, 4), (8, r), (4, 2 * n), (5, n * (2 * n) + D.K * D.K), (9, 2 * n * 8), (10, D.K * 8), (11, D.K * 8 + 8), (12, n * (2 * n * 8) + 11)] d)
          (Q := fun _ d => d.reg 22 = n - k ∧ d.reg 15 = D.m + D.K + 2 + (k + 1) * (r * D.m) ∧ k < n ∧
            RegsEq [(1, n), (2, D.m), (3, D.K), (14, D.m + D.K + 2), (6, 1), (7, 8), (13, 4), (8, r), (4, 2 * n), (5, n * (2 * n) + D.K * D.K), (9, 2 * n * 8), (10, D.K * 8), (11, D.K * 8 + 8), (12, n * (2 * n * 8) + 11)] d) ?_ ?_) (fun _ _ h => h) (fun _ _ h => h) le_rfl
        · intro t d ⟨h1, h2, h3, h4, h5⟩
          simp only [RegsEq, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
            and_true] at h5 ⊢
          tauto
        · intro t d a1 a2 a3 a4
          simp only [RegsEq, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
            and_true] at a4 ⊢
          refine ⟨a4.1, by rw [a2]; omega, hk, a4.2⟩
    · intro k hk t d ⟨h1, h2, h3, h4⟩
      exact ⟨by omega, h1, h2, hk, h4⟩
    · intro k hk t d ⟨h1, h2, h3, h4⟩
      simp only [RegsEq, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
        and_true] at h4 ⊢
      simp only [basicEff, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte]
      rw [h1, dec_val _ (by omega) (by omega)]
      refine ⟨by omega, h2, by omega, h4⟩
    · intro t d ⟨h1, h2, h3, h4⟩
      refine ⟨by omega, ?_⟩
      simp only [RegsEq, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
        and_true, parList] at h4 ⊢
      tauto
    · intro t d h
      simp only [RegsEq, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
        and_true] at h ⊢
      refine ⟨by omega, by omega, Nat.zero_le _, ?_⟩
      tauto
end P0
end SMP
end MaoLowDegree.Counterexample
open Classical
noncomputable section
set_option autoImplicit false
namespace MaoLowDegree.Counterexample
namespace SMP
open DSL BitInstr
section Vec
variable {r n : ℕ} (D : TData r n) (M : ℕ) (coins : ℕ → Bool)
theorem spec_kron_a (i : Fin n) (b j g : ℕ) (hg : g < 2) (m0 : ℕ → Bool) (hb : b < r) (hj : j < D.m)
    (hbig : 8 * D.m ^ r + 16 < M) (hm0 : Buf m0 g (D.m ^ b) (Tb D i b)) :
    Spec M (unaryInput n) (enc D) coins
      (fun _ d => d.reg 25 = D.m ^ b ∧ d.reg 33 = 8 * 0 + g ∧ d.reg 32 = 8 * (j * D.m ^ b + 0) + (1 - g) ∧
        d.reg 31 = j * D.m ^ b + 0 ∧ d.reg 34 = (xd D i b j).val ∧ d.reg 7 = 8 ∧
        Buf d.mem (1 - g) (j * D.m ^ b + 0) (Tb D i (b + 1)) ∧ (∀ x, x % 8 ≠ 1 - g → d.mem x = m0 x))
      (rep 25 (lst [load 35 33, band 35 35 34, store 32 35, add 32 32 7, add 33 33 7, inc 31]))
      (fun _ d => d.reg 25 = 0 ∧ d.reg 33 = 8 * D.m ^ b + g ∧
        d.reg 32 = 8 * (j * D.m ^ b + D.m ^ b) + (1 - g) ∧
        d.reg 31 = j * D.m ^ b + D.m ^ b ∧ d.reg 34 = (xd D i b j).val ∧ d.reg 7 = 8 ∧
        Buf d.mem (1 - g) (j * D.m ^ b + D.m ^ b) (Tb D i (b + 1)) ∧
        (∀ x, x % 8 ≠ 1 - g → d.mem x = m0 x))
      (D.m ^ b * (6 + 1 + 2) + 1) := by
  have hm : 0 < D.m := by omega
  have hL : D.m ^ (b + 1) ≤ D.m ^ r := Nat.pow_le_pow_right hm (by omega)
  have hjL : j * D.m ^ b + D.m ^ b ≤ D.m ^ (b + 1) := by
    rw [pow_succ, ← Nat.succ_mul, Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
  have hM2 : 2 ≤ M := by omega
  refine Spec.conseq (Spec.repL 25 _ (D.m ^ b)
    (fun a _ d => d.reg 25 = D.m ^ b - a ∧ d.reg 33 = 8 * a + g ∧
      d.reg 32 = 8 * (j * D.m ^ b + a) + (1 - g) ∧
      d.reg 31 = j * D.m ^ b + a ∧ d.reg 34 = (xd D i b j).val ∧ d.reg 7 = 8 ∧ a ≤ D.m ^ b ∧
      Buf d.mem (1 - g) (j * D.m ^ b + a) (Tb D i (b + 1)) ∧ (∀ x, x % 8 ≠ 1 - g → d.mem x = m0 x))
    _ ?_ ?_) (fun t d ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ => ⟨by simpa using h1, h2, h3, h4, h5, h6,
      Nat.zero_le _, h7, h8⟩) (fun _ _ h => h) le_rfl
  · intro a ha t d ⟨h25, h33, h32, h31, h34, h7, _, hbuf, hfr⟩
    refine ⟨by omega, ?_⟩
    have hld : d.mem (8 * a + g) = fb (Tb D i b a) := by
      rw [hfr _ (by omega)]; exact hm0 a ha
    simp only [runL, basicEff, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, h33, h32, h31,
      h34, h7, h25, hld, reg_load M hM2, bf_fb, store_bit, fb_and]
    refine ⟨dec_val _ (by omega) (by omega) |>.trans (by omega), ?_, ?_, ?_, trivial, trivial, by omega, ?_, ?_⟩
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
    · rw [show j * D.m ^ b + (a + 1) = (j * D.m ^ b + a) + 1 by omega]
      apply Buf_snoc hbuf (by omega)
      rw [Tb_succ D i b a j ha hj]
    · intro x hx
      rw [if_neg (by omega)]
      exact hfr x hx
  · intro t d ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    exact ⟨by omega, by omega, h2, h3, h4, h5, h6, h8, h9⟩
theorem pts_index_lt (i b j : ℕ) (hi : i < n) (hb : b < r) (hj : j < D.m) :
    (i * r + b) * D.m + j + 1 ≤ n * (r * D.m) := by
  have h1 : i * r + b + 1 ≤ n * r := by nlinarith
  have h2 : (i * r + b + 1) * D.m ≤ n * r * D.m := Nat.mul_le_mul_right _ h1
  nlinarith
theorem spec_KJ (i : Fin n) (b j g : ℕ) (hg : g < 2) (m0 : ℕ → Bool) (hb : b < r) (hj : j < D.m)
    (hB : Big D < M) (hm0 : Buf m0 g (D.m ^ b) (Tb D i b)) :
    Spec M (unaryInput n) (enc D) coins
      (fun _ d => d.reg 26 = D.m + D.K + 2 + ((i * r + b) * D.m + j) ∧ d.reg 28 = g ∧
        d.reg 29 = 1 - g ∧ d.reg 30 = D.m ^ b ∧
        d.reg 32 = 8 * (j * D.m ^ b) + (1 - g) ∧ d.reg 31 = j * D.m ^ b ∧ d.reg 7 = 8 ∧
        Buf d.mem (1 - g) (j * D.m ^ b) (Tb D i (b + 1)) ∧ (∀ x, x % 8 ≠ 1 - g → d.mem x = m0 x))
      KJ
      (fun _ d => d.reg 26 = D.m + D.K + 2 + ((i * r + b) * D.m + j) + 1 ∧ d.reg 28 = g ∧
        d.reg 29 = 1 - g ∧ d.reg 30 = D.m ^ b ∧
        d.reg 32 = 8 * (j * D.m ^ b + D.m ^ b) + (1 - g) ∧ d.reg 31 = j * D.m ^ b + D.m ^ b ∧
        d.reg 7 = 8 ∧
        Buf d.mem (1 - g) (j * D.m ^ b + D.m ^ b) (Tb D i (b + 1)) ∧
        (∀ x, x % 8 ≠ 1 - g → d.mem x = m0 x))
      (4 + (D.m ^ b * (6 + 1 + 2) + 1)) := by
  have hidx := pts_index_lt D i b j i.isLt hb hj
  have hbig : 8 * D.m ^ r + 16 < M := by unfold Big at hB; omega
  have hM2 : 2 ≤ M := by omega
  have hM' : D.m + D.K + 2 + n * (r * D.m) < M := by unfold Big at hB; omega
  unfold KJ
  apply Spec.seq (Q := fun _ d => (d.reg 25 = D.m ^ b ∧ d.reg 33 = 8 * 0 + g ∧
      d.reg 32 = 8 * (j * D.m ^ b + 0) + (1 - g) ∧
      d.reg 31 = j * D.m ^ b + 0 ∧ d.reg 34 = (xd D i b j).val ∧ d.reg 7 = 8 ∧
      Buf d.mem (1 - g) (j * D.m ^ b + 0) (Tb D i (b + 1)) ∧ (∀ x, x % 8 ≠ 1 - g → d.mem x = m0 x)) ∧
      ∀ x ∈ [(26, D.m + D.K + 2 + ((i * r + b) * D.m + j) + 1), (28, g), (29, 1 - g), (30, D.m ^ b)],
        d.reg x.1 = x.2)
  · apply Spec.lst
    intro t d ⟨h26, h28, h29, h30, h32, h31, h7, hbuf, hfr⟩
    have hadv : (enc D).getD (D.m + D.K + 2 + ((i * r + b) * D.m + j)) false = fb (xd D i b j) := by
      rw [show D.m + D.K + 2 + ((i * r + b) * D.m + j) = D.m + 1 + D.K + 1 + ((i * r + b) * D.m + j)
        by omega, enc_pts D _ (by omega), ptsAt_xd D i b j hb hj]
    have hLr : D.m ^ b ≤ D.m ^ r := Nat.pow_le_pow_right (by omega) (by omega)
    simp only [runL, basicEff, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, h26, h28, h29,
      h30, h32, h31, h7, hadv, reg_load M hM2, bf_fb, List.forall_mem_cons, List.not_mem_nil,
      IsEmpty.forall_iff, implies_true, and_true, add_zero, mul_zero, zero_add]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    all_goals first | trivial | rfl | exact hbuf | exact hfr | (apply Nat.mod_eq_of_lt; omega)
  · refine Spec.conseq (Spec.keep (spec_kron_a D M coins i b j g hg m0 hb hj hbig hm0)
      [(26, D.m + D.K + 2 + ((i * r + b) * D.m + j) + 1), (28, g), (29, 1 - g), (30, D.m ^ b)]
      (by simp [Wr, wrI, rep, lst])) (fun _ _ h => h) ?_ le_rfl
    intro t d ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, h9⟩
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at h9
    exact ⟨h9.1, h9.2.1, h9.2.2.1, h9.2.2.2, h3, h4, h6, h7, h8⟩
theorem spec_KR (i : Fin n) (b g : ℕ) (hg : g < 2) (m0 : ℕ → Bool) (hb : b < r)
    (hB : Big D < M) (hm0 : Buf m0 g (D.m ^ b) (Tb D i b)) :
    Spec M (unaryInput n) (enc D) coins
      (fun _ d => d.reg 26 = D.m + D.K + 2 + (i * r + b) * D.m ∧ d.reg 28 = g ∧
        d.reg 29 = 1 - g ∧ d.reg 30 = D.m ^ b ∧ d.reg 2 = D.m ∧ d.reg 7 = 8 ∧ d.mem = m0)
      KR
      (fun _ d => d.reg 26 = D.m + D.K + 2 + (i * r + (b + 1)) * D.m ∧ d.reg 28 = 1 - g ∧
        d.reg 29 = 1 - (1 - g) ∧ d.reg 30 = D.m ^ (b + 1) ∧ d.reg 2 = D.m ∧ d.reg 7 = 8 ∧
        Buf d.mem (1 - g) (D.m ^ (b + 1)) (Tb D i (b + 1)) ∧
        (∀ x, x % 8 ≠ 1 - g → d.mem x = m0 x))
      (3 + (D.m * ((4 + (D.m ^ b * (6 + 1 + 2) + 1)) + 1 + 2) + 1 + 4)) := by
  have hM2 : 2 ≤ M := by unfold Big at hB; omega
  have hLr : D.m ^ (b + 1) ≤ D.m ^ r ∨ D.m = 0 := by
    rcases Nat.eq_zero_or_pos D.m with h | h
    · exact Or.inr h
    · exact Or.inl (Nat.pow_le_pow_right h (by omega))
  have hbig : D.m ^ r + D.m < M := by unfold Big at hB; omega
  unfold KR
  apply Spec.seq (Q := fun _ d => (d.reg 26 = D.m + D.K + 2 + ((i * r + b) * D.m + 0) ∧ d.reg 28 = g ∧
      d.reg 29 = 1 - g ∧ d.reg 30 = D.m ^ b ∧
      d.reg 32 = 8 * (0 * D.m ^ b) + (1 - g) ∧ d.reg 31 = 0 * D.m ^ b ∧ d.reg 7 = 8 ∧
      Buf d.mem (1 - g) (0 * D.m ^ b) (Tb D i (b + 1)) ∧ (∀ x, x % 8 ≠ 1 - g → d.mem x = m0 x)) ∧
      d.reg 24 = D.m - 0 ∧ d.reg 2 = D.m)
  · apply Spec.lst
    intro t d ⟨h26, h28, h29, h30, h2, h7, hm⟩
    simp only [runL, basicEff, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, h26, h28, h29,
      h30, h2, h7, hm, add_zero, zero_mul, mul_zero, zero_add, Nat.sub_zero]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    all_goals first | trivial | rfl | (apply Nat.mod_eq_of_lt; omega) |
      (intro x hx; trivial) | (intro a ha; simp at ha; done)
  apply Spec.seq (Q := fun _ d => d.reg 26 = D.m + D.K + 2 + ((i * r + b) * D.m + D.m) ∧ d.reg 28 = g ∧
      d.reg 29 = 1 - g ∧ d.reg 30 = D.m ^ b ∧ d.reg 31 = D.m * D.m ^ b ∧ d.reg 7 = 8 ∧
      Buf d.mem (1 - g) (D.m * D.m ^ b) (Tb D i (b + 1)) ∧ (∀ x, x % 8 ≠ 1 - g → d.mem x = m0 x) ∧
      d.reg 2 = D.m)
  · refine Spec.rep 24 KJ D.m (4 + (D.m ^ b * (6 + 1 + 2) + 1))
      (fun j _ d => (d.reg 26 = D.m + D.K + 2 + ((i * r + b) * D.m + j) ∧ d.reg 28 = g ∧
        d.reg 29 = 1 - g ∧ d.reg 30 = D.m ^ b ∧
        d.reg 32 = 8 * (j * D.m ^ b) + (1 - g) ∧ d.reg 31 = j * D.m ^ b ∧ d.reg 7 = 8 ∧
        Buf d.mem (1 - g) (j * D.m ^ b) (Tb D i (b + 1)) ∧ (∀ x, x % 8 ≠ 1 - g → d.mem x = m0 x)) ∧
        d.reg 24 = D.m - j ∧ d.reg 2 = D.m)
      (fun j _ d => (d.reg 26 = D.m + D.K + 2 + ((i * r + b) * D.m + j) ∧ d.reg 28 = g ∧
        d.reg 29 = 1 - g ∧ d.reg 30 = D.m ^ b ∧
        d.reg 32 = 8 * (j * D.m ^ b) + (1 - g) ∧ d.reg 31 = j * D.m ^ b ∧ d.reg 7 = 8 ∧
        Buf d.mem (1 - g) (j * D.m ^ b) (Tb D i (b + 1)) ∧ (∀ x, x % 8 ≠ 1 - g → d.mem x = m0 x)) ∧
        ∀ x ∈ [(24, D.m - j), (2, D.m)], d.reg x.1 = x.2)
      (fun j _ d => (d.reg 26 = D.m + D.K + 2 + ((i * r + b) * D.m + j) + 1 ∧ d.reg 28 = g ∧
        d.reg 29 = 1 - g ∧ d.reg 30 = D.m ^ b ∧
        d.reg 32 = 8 * (j * D.m ^ b + D.m ^ b) + (1 - g) ∧ d.reg 31 = j * D.m ^ b + D.m ^ b ∧
        d.reg 7 = 8 ∧
        Buf d.mem (1 - g) (j * D.m ^ b + D.m ^ b) (Tb D i (b + 1)) ∧
        (∀ x, x % 8 ≠ 1 - g → d.mem x = m0 x)) ∧
        ∀ x ∈ [(24, D.m - j), (2, D.m)], d.reg x.1 = x.2) _ ?_ ?_ ?_ ?_
    · intro j hj
      exact Spec.keep (spec_KJ D M coins i b j g hg m0 hb hj hB hm0) _ (by simp [Wr, wrI, rep, lst, KJ])
    · intro j hj t d ⟨h1, h2, h3⟩
      exact ⟨by omega, h1, by simp [h2, h3]⟩
    · intro j hj t d ⟨⟨h26, h28, h29, h30, h32, h31, h7, hbuf, hfr⟩, h9⟩
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
        and_true] at h9
      simp only [basicEff, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, h26, h28, h29, h30,
        h32, h31, h7, h9.1, h9.2]
      refine ⟨⟨by omega, trivial, trivial, trivial, by rw [add_mul, one_mul]; try omega,
        by rw [Nat.succ_mul], trivial, by rw [Nat.succ_mul]; exact hbuf, hfr⟩, ?_, trivial⟩
      rw [dec_val _ (by omega) (by omega)]; omega
    · intro t d ⟨⟨h26, h28, h29, h30, h32, h31, h7, hbuf, hfr⟩, h24, h2⟩
      exact ⟨by omega, h26, h28, h29, h30, h31, h7, hbuf, hfr, h2⟩
  · apply Spec.lst
    intro t d ⟨h26, h28, h29, h30, h31, h7, hbuf, hfr, h2⟩
    simp only [runL, basicEff, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, h26, h28, h29,
      h30, h31, h7, h2]
    have e1 : D.m * D.m ^ b = D.m ^ (b + 1) := by ring
    rw [e1] at hbuf ⊢
    have hL' : D.m ^ (b + 1) < M := by
      rcases hLr with h | h
      · omega
      · rw [h, zero_pow (by omega)]; omega
    refine ⟨by ring, Nat.mod_eq_of_lt (by omega), by rw [Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]; omega,
      Nat.mod_eq_of_lt hL', trivial, trivial, hbuf, hfr⟩
def vecsX (x : ℕ) : F₂ :=
  if h : x / D.K < n ∧ x % D.K < D.K then D.vecs ⟨x / D.K, h.1⟩ ⟨x % D.K, h.2⟩ else 0
theorem vecsX_eq (i : Fin n) (k : Fin D.K) : vecsX D (i * D.K + k) = D.vecs i k := by
  have hK : 0 < D.K := by have := k.isLt; omega
  have h1 : (i * D.K + k : ℕ) % D.K = k := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt k.isLt]
  have h2 : (i * D.K + k : ℕ) / D.K = i := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hK, Nat.div_eq_of_lt k.isLt, zero_add]
  unfold vecsX
  rw [dif_pos (by rw [h1, h2]; exact ⟨i.isLt, k.isLt⟩)]
  congr 1 <;> ext <;> simp [h1, h2]
theorem coef_index_lt (k a : ℕ) (hk : k < D.K) (ha : a < D.m ^ r) :
    k * D.m ^ r + a + 1 ≤ D.K * D.m ^ r := by
  have : (k + 1) * D.m ^ r ≤ D.K * D.m ^ r := Nat.mul_le_mul_right _ hk
  rw [add_mul, one_mul] at this; omega
theorem spec_VKa (i : Fin n) (k : Fin D.K) (g : ℕ) (hg : g < 2) (hB : Big D < M) :
    Spec M (unaryInput n) (enc D) coins
      (fun _ d => d.reg 25 = D.m ^ r ∧ d.reg 36 = D.m + D.K + 2 + n * (r * D.m) + (k * D.m ^ r + 0) ∧
        d.reg 33 = 8 * 0 + g ∧ d.reg 37 = (∑ a ∈ Finset.range 0, coefF D k a * Tb D i r a).val ∧
        d.reg 7 = 8 ∧ Buf d.mem g (D.m ^ r) (Tb D i r))
      (rep 25 (lst [advice 19 36, inc 36, load 35 33, band 35 35 19, bxor 37 37 35, add 33 33 7]))
      (fun _ d => d.reg 25 = 0 ∧
        d.reg 36 = D.m + D.K + 2 + n * (r * D.m) + (k * D.m ^ r + D.m ^ r) ∧
        d.reg 33 = 8 * D.m ^ r + g ∧
        d.reg 37 = (∑ a ∈ Finset.range (D.m ^ r), coefF D k a * Tb D i r a).val ∧
        d.reg 7 = 8 ∧ Buf d.mem g (D.m ^ r) (Tb D i r))
      (D.m ^ r * (6 + 1 + 2) + 1) := by
  have hM2 : 2 ≤ M := by unfold Big at hB; omega
  have hbig : D.m + D.K + 2 + n * (r * D.m) + D.K * D.m ^ r + 8 * D.m ^ r + 8 < M := by
    unfold Big at hB; omega
  refine Spec.conseq (Spec.repL 25 _ (D.m ^ r)
    (fun a _ d => d.reg 25 = D.m ^ r - a ∧
      d.reg 36 = D.m + D.K + 2 + n * (r * D.m) + (k * D.m ^ r + a) ∧
      d.reg 33 = 8 * a + g ∧ d.reg 37 = (∑ a' ∈ Finset.range a, coefF D k a' * Tb D i r a').val ∧
      d.reg 7 = 8 ∧ a ≤ D.m ^ r ∧ Buf d.mem g (D.m ^ r) (Tb D i r)) _ ?_ ?_)
    (fun t d ⟨h1, h2, h3, h4, h5, h6⟩ => ⟨by simpa using h1, h2, h3, h4, h5, Nat.zero_le _, h6⟩)
    (fun _ _ h => h) le_rfl
  · intro a ha t d ⟨h25, h36, h33, h37, h7, _, hbuf⟩
    refine ⟨by omega, ?_⟩
    have hidx := coef_index_lt D k a k.isLt ha
    have hadv : (enc D).getD (D.m + D.K + 2 + n * (r * D.m) + (k * D.m ^ r + a)) false =
        fb (coefF D k a) := by
      rw [show D.m + D.K + 2 + n * (r * D.m) + (k * D.m ^ r + a) =
        D.m + 1 + D.K + 1 + n * (r * D.m) + (k * D.m ^ r + a) by omega, enc_coef D _ (by omega),
        coefAt_coefF D k a ha]
    have hld : d.mem (8 * a + g) = fb (Tb D i r a) := hbuf a ha
    simp only [runL, basicEff, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, h36, h33, h37,
      h7, h25, hadv, hld, reg_load M hM2, bf_fb, store_bit, fb_and, fb_xor,
      Nat.mod_eq_of_lt (show D.m + D.K + 2 + n * (r * D.m) + (k * D.m ^ r + a) + 1 < M by omega)]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals first | trivial | exact hbuf | omega |
      (rw [dec_val _ (by omega) (by omega)]; omega) |
      (rw [Nat.mod_eq_of_lt (by omega)]; omega) |
      (rw [Finset.sum_range_succ, mul_comm (Tb D i r a)])
  · intro t d ⟨h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨by omega, by omega, h2, h3, h4, h5, h7⟩
theorem spec_VK (i : Fin n) (k : Fin D.K) (g : ℕ) (hg : g < 2) (hB : Big D < M) :
    Spec M (unaryInput n) (enc D) coins
      (fun _ d => d.reg 28 = g ∧ d.reg 30 = D.m ^ r ∧
        d.reg 36 = D.m + D.K + 2 + n * (r * D.m) + k * D.m ^ r ∧
        d.reg 27 = 8 * (i * D.K + k) + 2 ∧ d.reg 7 = 8 ∧ Buf d.mem g (D.m ^ r) (Tb D i r) ∧
        Buf d.mem 2 (i * D.K + k) (vecsX D))
      VK
      (fun _ d => d.reg 28 = g ∧ d.reg 30 = D.m ^ r ∧
        d.reg 36 = D.m + D.K + 2 + n * (r * D.m) + (k + 1) * D.m ^ r ∧
        d.reg 27 = 8 * (i * D.K + (k + 1)) + 2 ∧ d.reg 7 = 8 ∧ Buf d.mem g (D.m ^ r) (Tb D i r) ∧
        Buf d.mem 2 (i * D.K + (k + 1)) (vecsX D))
      (3 + ((D.m ^ r * (6 + 1 + 2) + 1) + 2)) := by
  have hM2 : 2 ≤ M := by unfold Big at hB; omega
  have hiK : i * D.K + k + 1 ≤ n * D.K := by
    have : (i + 1) * D.K ≤ n * D.K := Nat.mul_le_mul_right _ i.isLt
    rw [add_mul, one_mul] at this; have := k.isLt; omega
  have hidx := coef_index_lt D k 0 k.isLt
  have hbig : D.m + D.K + 2 + n * (r * D.m) + D.K * D.m ^ r + 8 * (n * D.K) + 8 * D.m ^ r + 16 < M := by
    unfold Big at hB; omega
  unfold VK
  apply Spec.seq (Q := fun _ d => ((d.reg 25 = D.m ^ r ∧
      d.reg 36 = D.m + D.K + 2 + n * (r * D.m) + (k * D.m ^ r + 0) ∧
      d.reg 33 = 8 * 0 + g ∧ d.reg 37 = (∑ a ∈ Finset.range 0, coefF D k a * Tb D i r a).val ∧
      d.reg 7 = 8 ∧ Buf d.mem g (D.m ^ r) (Tb D i r)) ∧
      ∀ x ∈ [(28, g), (30, D.m ^ r), (27, 8 * (i * D.K + k) + 2)], d.reg x.1 = x.2) ∧
      Buf d.mem 2 (i * D.K + k) (vecsX D))
  · apply Spec.lst
    intro t d ⟨h28, h30, h36, h27, h7, hb1, hb2⟩
    simp only [runL, basicEff, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, h28, h30, h36,
      h27, h7, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true,
      Finset.range_zero, Finset.sum_empty, ZMod.val_zero, add_zero, mul_zero, zero_add]
    repeat' apply And.intro
    all_goals first | trivial | exact hb1 | exact hb2 | (apply Nat.mod_eq_of_lt; omega)
  apply Spec.seq (Q := fun _ d => ((d.reg 25 = 0 ∧
        d.reg 36 = D.m + D.K + 2 + n * (r * D.m) + (k * D.m ^ r + D.m ^ r) ∧
        d.reg 33 = 8 * D.m ^ r + g ∧
        d.reg 37 = (∑ a ∈ Finset.range (D.m ^ r), coefF D k a * Tb D i r a).val ∧
        d.reg 7 = 8 ∧ Buf d.mem g (D.m ^ r) (Tb D i r)) ∧
      ∀ x ∈ [(28, g), (30, D.m ^ r), (27, 8 * (i * D.K + k) + 2)], d.reg x.1 = x.2) ∧
      Buf d.mem 2 (i * D.K + k) (vecsX D))
  · exact Spec.keepMem (Spec.keep (spec_VKa D M coins i k g hg hB)
      [(28, g), (30, D.m ^ r), (27, 8 * (i * D.K + k) + 2)] (by simp [Wr, wrI, rep, lst]))
      (fun mem => Buf mem 2 (i * D.K + k) (vecsX D)) (by simp [AnyI, isStore, rep, lst])
  · apply Spec.lst
    intro t d ⟨⟨⟨h25, h36, h33, h37, h7, hb1⟩, h9⟩, hb2⟩
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at h9
    obtain ⟨h28, h30, h27⟩ := h9
    simp only [runL, basicEff, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, h28, h30, h36,
      h27, h7, h37, store_bit]
    repeat' apply And.intro
    all_goals first | trivial | ring1 |
      (rw [Nat.mod_eq_of_lt (by omega)]; ring1) | (rw [Nat.mod_eq_of_lt (by omega)]; omega) |
      (exact Buf_frame hb1 (fun x hx => by rw [Function.update_apply, if_neg (by omega)]) (by omega)) |
      (rw [show (i : ℕ) * D.K + (k + 1) = (i * D.K + k) + 1 by ring]
       exact Buf_snoc hb2 (by omega) _ (by rw [vecsX_eq D i k, vecs_eq D i k]))
theorem pow_le_succ (b : ℕ) (hb : b ≤ r) : D.m ^ b ≤ D.m ^ r + 1 := by
  rcases Nat.eq_zero_or_pos D.m with h | h
  · rw [h]; rcases Nat.eq_zero_or_pos b with hb0 | hb0
    · subst hb0; simp
    · rw [zero_pow (by omega)]; exact Nat.zero_le _
  · have := Nat.pow_le_pow_right h hb; omega
def KRB : ℕ := 3 + (D.m * ((4 + ((D.m ^ r + 1) * (6 + 1 + 2) + 1)) + 1 + 2) + 1 + 4)
theorem spec_KR' (i : Fin n) (b : ℕ) (hb : b < r) (hB : Big D < M) (m0 : ℕ → Bool) :
    Spec M (unaryInput n) (enc D) coins
      (fun _ d => (d.reg 26 = D.m + D.K + 2 + (i * r + b) * D.m ∧ d.reg 28 = b % 2 ∧
        d.reg 29 = 1 - b % 2 ∧ d.reg 30 = D.m ^ b ∧ d.reg 2 = D.m ∧ d.reg 7 = 8 ∧
        Buf d.mem (b % 2) (D.m ^ b) (Tb D i b)) ∧ d.mem = m0)
      KR
      (fun _ d => d.reg 26 = D.m + D.K + 2 + (i * r + (b + 1)) * D.m ∧ d.reg 28 = 1 - b % 2 ∧
        d.reg 29 = 1 - (1 - b % 2) ∧ d.reg 30 = D.m ^ (b + 1) ∧ d.reg 2 = D.m ∧ d.reg 7 = 8 ∧
        Buf d.mem (1 - b % 2) (D.m ^ (b + 1)) (Tb D i (b + 1)) ∧
        (∀ x, x % 8 ≠ 1 - b % 2 → d.mem x = m0 x))
      (KRB D) := by
  by_cases hm0 : Buf m0 (b % 2) (D.m ^ b) (Tb D i b)
  · have hle := pow_le_succ D b hb.le
    refine Spec.conseq (spec_KR D M coins i b (b % 2) (Nat.mod_lt _ (by omega)) m0 hb hB hm0)
      (fun t d ⟨⟨h1, h2, h3, h4, h5, h6, _⟩, h8⟩ => ⟨h1, h2, h3, h4, h5, h6, h8⟩)
      (fun _ _ h => h) ?_
    unfold KRB
    have : D.m ^ b * (6 + 1 + 2) ≤ (D.m ^ r + 1) * (6 + 1 + 2) := Nat.mul_le_mul_right _ hle
    have : D.m * ((4 + (D.m ^ b * (6 + 1 + 2) + 1)) + 1 + 2) ≤
      D.m * ((4 + ((D.m ^ r + 1) * (6 + 1 + 2) + 1)) + 1 + 2) := Nat.mul_le_mul_left _ (by omega)
    omega
  · exact Spec.of_false (fun t d ⟨⟨_, _, _, _, _, _, h7⟩, h8⟩ => hm0 (h8 ▸ h7))
def VKB : ℕ := 3 + ((D.m ^ r * (6 + 1 + 2) + 1) + 2)
theorem spec_VI (i : Fin n) (hB : Big D < M) :
    Spec M (unaryInput n) (enc D) coins
      (fun _ d => d.reg 26 = D.m + D.K + 2 + (i * r + 0) * D.m ∧ d.reg 27 = 8 * (i * D.K + 0) + 2 ∧
        RegsEq [(2, D.m), (3, D.K), (6, 1), (7, 8), (8, r), (15, D.m + D.K + 2 + n * (r * D.m))] d ∧ Buf d.mem 2 (i * D.K + 0) (vecsX D))
      VI
      (fun _ d => d.reg 26 = D.m + D.K + 2 + (i * r + r) * D.m ∧ d.reg 27 = 8 * (i * D.K + D.K) + 2 ∧
        RegsEq [(2, D.m), (3, D.K), (6, 1), (7, 8), (8, r), (15, D.m + D.K + 2 + n * (r * D.m))] d ∧ Buf d.mem 2 (i * D.K + D.K) (vecsX D))
      (5 + (r * (KRB D + 1 + 2) + 1 + (2 + (D.K * (VKB D + 1 + 2) + 1)))) := by
  have hM2 : 2 ≤ M := by unfold Big at hB; omega
  have hbig : D.m + D.K + 2 + n * (r * D.m) + D.m ^ r + r + 8 * (n * D.K) + 16 < M := by
    unfold Big at hB; omega
  unfold VI
  apply Spec.seq (Q := fun _ d => d.reg 23 = r - 0 ∧ d.reg 26 = D.m + D.K + 2 + (i * r + 0) * D.m ∧
      d.reg 28 = 0 % 2 ∧ d.reg 29 = 1 - 0 % 2 ∧ d.reg 30 = D.m ^ 0 ∧
      Buf d.mem (0 % 2) (D.m ^ 0) (Tb D i 0) ∧ Buf d.mem 2 (i * D.K + 0) (vecsX D) ∧
      d.reg 27 = 8 * (i * D.K + 0) + 2 ∧ RegsEq [(2, D.m), (3, D.K), (6, 1), (7, 8), (8, r), (15, D.m + D.K + 2 + n * (r * D.m))] d ∧ 0 ≤ r)
  · apply Spec.lst
    intro t d ⟨h26, h27, hps, hvb⟩
    simp only [RegsEq, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hps ⊢
    obtain ⟨h2, h3, h6, h7, h8, h15⟩ := hps
    simp only [runL, basicEff, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, h26, h27, h2, h3,
      h6, h7, h8, h15]
    repeat' apply And.intro
    all_goals first | trivial | rfl | omega | (apply Nat.mod_eq_of_lt; omega) |
      (intro a ha; simp at ha; subst ha; simp [Tb_zero, fb]; done) |
      (exact Buf_frame hvb (fun x hx => by rw [Function.update_apply, if_neg (by omega)]) (by omega))
  apply Spec.seq (Q := fun _ d => d.reg 26 = D.m + D.K + 2 + (i * r + r) * D.m ∧
      d.reg 28 = r % 2 ∧ d.reg 30 = D.m ^ r ∧
      Buf d.mem (r % 2) (D.m ^ r) (Tb D i r) ∧ Buf d.mem 2 (i * D.K + 0) (vecsX D) ∧
      d.reg 27 = 8 * (i * D.K + 0) + 2 ∧ RegsEq [(2, D.m), (3, D.K), (6, 1), (7, 8), (8, r), (15, D.m + D.K + 2 + n * (r * D.m))] d)
  · refine Spec.rep 23 KR r (KRB D)
      (fun b _ d => d.reg 23 = r - b ∧ d.reg 26 = D.m + D.K + 2 + (i * r + b) * D.m ∧
        d.reg 28 = b % 2 ∧ d.reg 29 = 1 - b % 2 ∧ d.reg 30 = D.m ^ b ∧
        Buf d.mem (b % 2) (D.m ^ b) (Tb D i b) ∧ Buf d.mem 2 (i * D.K + 0) (vecsX D) ∧
        d.reg 27 = 8 * (i * D.K + 0) + 2 ∧ RegsEq [(2, D.m), (3, D.K), (6, 1), (7, 8), (8, r), (15, D.m + D.K + 2 + n * (r * D.m))] d ∧ b ≤ r)
      (fun b _ d => ((d.reg 26 = D.m + D.K + 2 + (i * r + b) * D.m ∧ d.reg 28 = b % 2 ∧
        d.reg 29 = 1 - b % 2 ∧ d.reg 30 = D.m ^ b ∧ d.reg 2 = D.m ∧ d.reg 7 = 8 ∧
        Buf d.mem (b % 2) (D.m ^ b) (Tb D i b)) ∧ ∀ x ∈ [(23, r - b), (27, 8 * (i * D.K + 0) + 2), (3, D.K), (6, 1), (8, r), (15, D.m + D.K + 2 + n * (r * D.m))], d.reg x.1 = x.2) ∧
        Buf d.mem 2 (i * D.K + 0) (vecsX D))
      (fun b t d => ∃ m0, (∃ (t0 : ℕ) (d0 : DState), (((d0.reg 26 = D.m + D.K + 2 + (i * r + b) * D.m ∧ d0.reg 28 = b % 2 ∧
        d0.reg 29 = 1 - b % 2 ∧ d0.reg 30 = D.m ^ b ∧ d0.reg 2 = D.m ∧ d0.reg 7 = 8 ∧
        Buf d0.mem (b % 2) (D.m ^ b) (Tb D i b)) ∧ ∀ x ∈ [(23, r - b), (27, 8 * (i * D.K + 0) + 2), (3, D.K), (6, 1), (8, r), (15, D.m + D.K + 2 + n * (r * D.m))], d0.reg x.1 = x.2) ∧
        Buf d0.mem 2 (i * D.K + 0) (vecsX D)) ∧ d0.mem = m0) ∧
        ((d.reg 26 = D.m + D.K + 2 + (i * r + (b + 1)) * D.m ∧ d.reg 28 = 1 - b % 2 ∧
        d.reg 29 = 1 - (1 - b % 2) ∧ d.reg 30 = D.m ^ (b + 1) ∧ d.reg 2 = D.m ∧ d.reg 7 = 8 ∧
        Buf d.mem (1 - b % 2) (D.m ^ (b + 1)) (Tb D i (b + 1)) ∧
        (∀ x, x % 8 ≠ 1 - b % 2 → d.mem x = m0 x)) ∧ ∀ x ∈ [(23, r - b), (27, 8 * (i * D.K + 0) + 2), (3, D.K), (6, 1), (8, r), (15, D.m + D.K + 2 + n * (r * D.m))], d.reg x.1 = x.2)) _ ?_ ?_ ?_ ?_
    · intro b hb
      apply Spec.ghost
      intro m0
      exact Spec.strengthen (Spec.keep (spec_KR' D M coins i b hb hB m0) [(23, r - b), (27, 8 * (i * D.K + 0) + 2), (3, D.K), (6, 1), (8, r), (15, D.m + D.K + 2 + n * (r * D.m))]
        (by simp [Wr, wrI, rep, lst, KR, KJ]))
        (fun t d ⟨⟨⟨h1, h2⟩, _⟩, h4⟩ => ⟨⟨h1, h4⟩, h2⟩)
    · intro b hb t d ⟨h23, h26, h28, h29, h30, hbuf, hvb, h27, hps, _⟩
      simp only [RegsEq, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
        and_true] at hps ⊢
      obtain ⟨h2, h3, h6, h7, h8, h15⟩ := hps
      exact ⟨by omega, ⟨⟨h26, h28, h29, h30, h2, h7, hbuf⟩, h23, h27, h3, h6, h8, h15⟩, hvb⟩
    · intro b hb t d ⟨m0, ⟨t0, d0, ⟨_, hvb0⟩, hm0⟩, ⟨h26, h28, h29, h30, h2, h7, hbuf, hfr⟩, hk⟩
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
        and_true] at hk
      obtain ⟨h23, h27, h3, h6, h8, h15⟩ := hk
      have hpar : (b + 1) % 2 = 1 - b % 2 := by omega
      simp only [basicEff, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, RegsEq,
        List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, h23,
        h26, h28, h29, h30, h2, h7, h27, h3, h6, h8, h15, hpar]
      repeat' apply And.intro
      all_goals first | trivial | exact hbuf | omega |
        (rw [dec_val _ (by omega) (by omega)]; omega) |
        (exact Buf_frame (hm0 ▸ hvb0) (fun x hx => hfr x (by omega)) (by omega))
    · intro t d ⟨h23, h26, h28, h29, h30, hbuf, hvb, h27, hps, _⟩
      exact ⟨by omega, h26, h28, h30, hbuf, hvb, h27, hps⟩
  apply Spec.seq (Q := fun _ d => d.reg 24 = D.K - 0 ∧ d.reg 28 = r % 2 ∧ d.reg 30 = D.m ^ r ∧
      d.reg 36 = D.m + D.K + 2 + n * (r * D.m) + 0 * D.m ^ r ∧ d.reg 27 = 8 * (i * D.K + 0) + 2 ∧ d.reg 7 = 8 ∧
      Buf d.mem (r % 2) (D.m ^ r) (Tb D i r) ∧ Buf d.mem 2 (i * D.K + 0) (vecsX D) ∧
      d.reg 26 = D.m + D.K + 2 + (i * r + r) * D.m ∧ RegsEq [(2, D.m), (3, D.K), (6, 1), (7, 8), (8, r), (15, D.m + D.K + 2 + n * (r * D.m))] d ∧ 0 ≤ D.K)
  · apply Spec.lst
    intro t d ⟨h26, h28, h30, hbuf, hvb, h27, hps⟩
    simp only [RegsEq, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hps ⊢
    obtain ⟨h2, h3, h6, h7, h8, h15⟩ := hps
    simp only [runL, basicEff, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, h26, h27, h2, h3,
      h6, h7, h8, h15, h28, h30]
    repeat' apply And.intro
    all_goals first | trivial | exact hbuf | exact hvb | omega | (apply Nat.mod_eq_of_lt; omega) |
      (rw [Nat.mod_eq_of_lt (by omega)]; simp)
  · refine Spec.rep 24 VK D.K (VKB D)
      (fun k _ d => d.reg 24 = D.K - k ∧ d.reg 28 = r % 2 ∧ d.reg 30 = D.m ^ r ∧
        d.reg 36 = D.m + D.K + 2 + n * (r * D.m) + k * D.m ^ r ∧ d.reg 27 = 8 * (i * D.K + k) + 2 ∧ d.reg 7 = 8 ∧
        Buf d.mem (r % 2) (D.m ^ r) (Tb D i r) ∧ Buf d.mem 2 (i * D.K + k) (vecsX D) ∧
        d.reg 26 = D.m + D.K + 2 + (i * r + r) * D.m ∧ RegsEq [(2, D.m), (3, D.K), (6, 1), (7, 8), (8, r), (15, D.m + D.K + 2 + n * (r * D.m))] d ∧ k ≤ D.K)
      (fun k _ d => (d.reg 28 = r % 2 ∧ d.reg 30 = D.m ^ r ∧
        d.reg 36 = D.m + D.K + 2 + n * (r * D.m) + k * D.m ^ r ∧
        d.reg 27 = 8 * (i * D.K + k) + 2 ∧ d.reg 7 = 8 ∧ Buf d.mem (r % 2) (D.m ^ r) (Tb D i r) ∧
        Buf d.mem 2 (i * D.K + k) (vecsX D)) ∧ ∀ x ∈ [(24, D.K - k), (26, D.m + D.K + 2 + (i * r + r) * D.m), (2, D.m), (3, D.K), (6, 1), (8, r), (15, D.m + D.K + 2 + n * (r * D.m))], d.reg x.1 = x.2)
      (fun k _ d => (d.reg 28 = r % 2 ∧ d.reg 30 = D.m ^ r ∧
        d.reg 36 = D.m + D.K + 2 + n * (r * D.m) + (k + 1) * D.m ^ r ∧
        d.reg 27 = 8 * (i * D.K + (k + 1)) + 2 ∧ d.reg 7 = 8 ∧
        Buf d.mem (r % 2) (D.m ^ r) (Tb D i r) ∧
        Buf d.mem 2 (i * D.K + (k + 1)) (vecsX D)) ∧ ∀ x ∈ [(24, D.K - k), (26, D.m + D.K + 2 + (i * r + r) * D.m), (2, D.m), (3, D.K), (6, 1), (8, r), (15, D.m + D.K + 2 + n * (r * D.m))], d.reg x.1 = x.2) _ ?_ ?_ ?_ ?_
    · intro k hk
      exact Spec.keep (spec_VK D M coins i ⟨k, hk⟩ (r % 2) (Nat.mod_lt _ (by omega)) hB) [(24, D.K - k), (26, D.m + D.K + 2 + (i * r + r) * D.m), (2, D.m), (3, D.K), (6, 1), (8, r), (15, D.m + D.K + 2 + n * (r * D.m))]
        (by simp [Wr, wrI, rep, lst, VK])
    · intro k hk t d ⟨h24, h28, h30, h36, h27, h7, hbuf, hvb, h26, hps, _⟩
      simp only [RegsEq, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
        and_true] at hps ⊢
      obtain ⟨h2, h3, h6, h7', h8, h15⟩ := hps
      exact ⟨by omega, ⟨h28, h30, h36, h27, h7, hbuf, hvb⟩, h24, h26, h2, h3, h6, h8, h15⟩
    · intro k hk t d ⟨⟨h28, h30, h36, h27, h7, hbuf, hvb⟩, hkp⟩
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
        and_true] at hkp
      obtain ⟨h24, h26, h2, h3, h6, h8, h15⟩ := hkp
      simp only [basicEff, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, RegsEq,
        List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, h24,
        h26, h28, h30, h2, h7, h27, h3, h6, h8, h15, h36]
      repeat' apply And.intro
      all_goals first | trivial | exact hbuf | exact hvb | omega |
        (rw [dec_val _ (by omega) (by omega)]; omega)
    · intro t d ⟨h24, h28, h30, h36, h27, h7, hbuf, hvb, h26, hps, _⟩
      exact ⟨by omega, h26, h27, hps, hvb⟩
def VIB : ℕ := 5 + (r * (KRB D + 1 + 2) + 1 + (2 + (D.K * (VKB D + 1 + 2) + 1)))
theorem spec_VEC (hB : Big D < M) :
    Spec M (unaryInput n) (enc D) coins (fun _ d => RegsEq (parList D) d) VEC
      (fun _ d => RegsEq (parList D) d ∧ Buf d.mem 2 (n * D.K) (vecsX D))
      (3 + (n * (VIB D + 1 + 2) + 1)) := by
  have hbig : D.m + D.K + 2 + n * (r * D.m) + 8 * (n * D.K) + 16 < M := by
    unfold Big at hB; omega
  have hn : n < M := by unfold Big at hB; omega
  unfold VEC
  apply Spec.seq (Q := fun _ d => d.reg 22 = n - 0 ∧ d.reg 26 = D.m + D.K + 2 + 0 * (r * D.m) ∧
      d.reg 27 = 8 * (0 * D.K) + 2 ∧ RegsEq (parList D) d ∧ Buf d.mem 2 (0 * D.K) (vecsX D) ∧ 0 ≤ n)
  · apply Spec.lst
    intro t d hps
    simp only [RegsEq, parList, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, and_true] at hps ⊢
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := hps
    simp only [runL, basicEff, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, h1, h2, h3, h4,
      h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
    repeat' apply And.intro
    all_goals first | trivial | omega | (rw [Nat.mod_eq_of_lt (by omega)]; omega) | (intro a ha; simp at ha)
  · refine Spec.rep 22 VI n (VIB D)
      (fun i _ d => d.reg 22 = n - i ∧ d.reg 26 = D.m + D.K + 2 + i * (r * D.m) ∧
        d.reg 27 = 8 * (i * D.K) + 2 ∧ RegsEq (parList D) d ∧ Buf d.mem 2 (i * D.K) (vecsX D) ∧ i ≤ n)
      (fun i _ d => (d.reg 26 = D.m + D.K + 2 + (i * r + 0) * D.m ∧ d.reg 27 = 8 * (i * D.K + 0) + 2 ∧
        RegsEq [(2, D.m), (3, D.K), (6, 1), (7, 8), (8, r), (15, D.m + D.K + 2 + n * (r * D.m))] d ∧ Buf d.mem 2 (i * D.K + 0) (vecsX D)) ∧
        ∀ x ∈ (22, n - i) :: parList D, d.reg x.1 = x.2)
      (fun i _ d => (d.reg 26 = D.m + D.K + 2 + (i * r + r) * D.m ∧ d.reg 27 = 8 * (i * D.K + D.K) + 2 ∧
        RegsEq [(2, D.m), (3, D.K), (6, 1), (7, 8), (8, r), (15, D.m + D.K + 2 + n * (r * D.m))] d ∧ Buf d.mem 2 (i * D.K + D.K) (vecsX D)) ∧
        ∀ x ∈ (22, n - i) :: parList D, d.reg x.1 = x.2) _ ?_ ?_ ?_ ?_
    · intro i hi
      exact Spec.keep (spec_VI D M coins ⟨i, hi⟩ hB) _ (by simp [Wr, wrI, rep, lst, VI, KR, KJ, VK, parList])
    · intro i hi t d ⟨h22, h26, h27, hps, hvb, _⟩
      refine ⟨by omega, ⟨by rw [h26]; ring, by rw [h27]; simp, ?_, by simpa using hvb⟩, ?_⟩
      · simp only [RegsEq, parList, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
          implies_true, and_true] at hps ⊢
        tauto
      · simp only [RegsEq, parList, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
          implies_true, and_true] at hps ⊢
        exact ⟨h22, hps⟩
    · intro i hi t d ⟨⟨h26, h27, _, hvb⟩, hk⟩
      simp only [parList, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
        and_true] at hk
      obtain ⟨h22, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := hk
      simp only [basicEff, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, RegsEq, parList,
        List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, h22,
        h26, h27, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
      repeat' apply And.intro
      all_goals first | trivial | omega | (rw [dec_val _ (by omega) (by omega)]; omega) | ring1 |
        (rw [show (i + 1) * D.K = i * D.K + D.K by ring]; exact hvb)
    · intro t d ⟨h22, _, _, hps, hvb, _⟩
      exact ⟨by omega, hps, hvb⟩
end Vec
end SMP
end MaoLowDegree.Counterexample
open Classical
noncomputable section
set_option autoImplicit false
namespace MaoLowDegree.Counterexample
namespace SMP
open DSL BitInstr
section Pro
variable {r n : ℕ} (D : TData r n) (M : ℕ) (coins : ℕ → Bool)
def CSB : ℕ := 7 + ((n * (1 + 1 + 2) + 1) + (1 + ((D.K * (1 + 1 + 2) + 1) + (2 + ((2 * n * (1 + 1 + 2) + 1) + (2 + ((D.K * (1 + 1 + 2) + 1) + (3 + ((n * (1 + 1 + 2) + 1) + (6 + (n * (1 + (r * (1 + 1 + 2) + 1) + 1 + 2) + 1)))))))))))
def ProB : ℕ := (3 + (n * (3 + 2) + 1)) + ((3 + (D.m * (3 + 2) + 1)) +
  ((3 + ((D.K * (3 + 2) + 1) + 2)) + (CSB D + (3 + (n * (VIB D + 1 + 2) + 1)))))
theorem spec_prologue (hB : Big D < M) :
    Spec M (unaryInput n) (enc D) coins (fun _ _ => True) (prologue r)
      (fun _ d => RegsEq (parList D) d ∧ Buf d.mem 2 (n * D.K) (vecsX D)) (ProB D) := by
  have hn : n + 2 < M := by unfold Big at hB; omega
  unfold prologue ProB
  refine Spec.seq (spec_readN D M coins hn) ?_
  apply Spec.seq (Q := fun _ d => (d.reg 2 = D.m ∧ d.reg 20 = D.m) ∧ ∀ x ∈ [(1, n)], d.reg x.1 = x.2)
  · exact Spec.strengthen (Spec.keep (spec_readM D M coins hB) _ (by simp [Wr, wrI, readM, lst]))
      (fun t d h => ⟨trivial, by simpa using h⟩)
  apply Spec.seq (Q := fun _ d => (d.reg 3 = D.K ∧ d.reg 14 = D.m + D.K + 2) ∧
      ∀ x ∈ [(1, n), (2, D.m)], d.reg x.1 = x.2)
  · exact Spec.strengthen (Spec.keep (spec_readK D M coins hB) _ (by simp [Wr, wrI, readK, lst]))
      (fun t d h => ⟨h.1.2, by simpa [h.1.1] using h.2⟩)
  apply Spec.seq
  · exact Spec.strengthen (spec_consts D M coins hB)
      (fun t d h => by simp at h; exact ⟨h.2.1, h.2.2, h.1.1, h.1.2⟩)
  · exact spec_VEC D M coins hB
end Pro
end SMP
end MaoLowDegree.Counterexample
open Classical
open scoped ENNReal
noncomputable section
set_option autoImplicit false
namespace MaoLowDegree.Counterexample
namespace SMP
section Basic
variable (A : BitProgram) (n : ℕ) (inp adv : List Bool)
theorem rb_absorb (ω : ℕ → Bool) (t : ℕ) (h : (runBits A n inp adv ω t).halted = true) :
    ∀ k, runBits A n inp adv ω (t + k) = runBits A n inp adv ω t := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← add_assoc]; simp only [runBits]; rw [ih]; simp [bitStep, h]
theorem rb_halted_le (ω : ℕ → Bool) (t t' : ℕ) (hle : t ≤ t')
    (h : (runBits A n inp adv ω t).halted = true) : (runBits A n inp adv ω t').halted = true := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [rb_absorb A n inp adv ω t h k]; exact h
theorem rb_causal (ω ω' : ℕ → Bool) : ∀ t, (∀ s < t, ω s = ω' s) →
    runBits A n inp adv ω t = runBits A n inp adv ω' t := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro h
    simp only [runBits]
    rw [ih (fun s hs => h s (by omega)), h t (by omega)]
end Basic
theorem probE_proj {κ : Type} [Fintype κ] (t : ℕ) (P : κ → ℕ) (hP : Function.Injective P)
    (hPt : ∀ k, P k < t) (S : Finset (κ → Bool)) :
    probE (PMF.uniformOfFintype (Fin t → Bool)) (fun c => (fun k => extendCoins c (P k)) ∈ S)
      = (S.card : ℝ≥0∞) / 2 ^ Fintype.card κ := by
  set P' : κ → Fin t := fun k => ⟨P k, hPt k⟩ with hP'
  have hinj : Function.Injective P' := by
    intro a b h; apply hP; simpa [hP'] using congrArg Fin.val h
  have hext : ∀ c : Fin t → Bool, (fun k => extendCoins c (P k)) = fun k => c (P' k) := by
    intro c; funext k; simp [extendCoins, hPt k, hP']
  let e1 := Equiv.piEquivPiSubtypeProd (fun x : Fin t => x ∈ Set.range P') (fun _ => Bool)
  let e2 : {x // x ∈ Set.range P'} ≃ κ := (Equiv.ofInjective P' hinj).symm
  let E : (Fin t → Bool) ≃ (κ → Bool) × ({x // x ∉ Set.range P'} → Bool) :=
    e1.trans (Equiv.prodCongr (Equiv.arrowCongr e2 (Equiv.refl Bool)) (Equiv.refl _))
  have hE : ∀ c, (E c).1 = fun k => c (P' k) := by
    intro c; funext k
    simp only [E, e1, e2, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map,
      Equiv.arrowCongr_apply, Equiv.refl_apply, Function.comp, Equiv.symm_symm,
      Equiv.piEquivPiSubtypeProd_apply]
    rfl
  have hcard : (Finset.univ.filter (fun c : Fin t → Bool => (fun k => c (P' k)) ∈ S)).card =
      S.card * 2 ^ (t - Fintype.card κ) := by
    have h1 : (Finset.univ.filter (fun c : Fin t → Bool => (fun k => c (P' k)) ∈ S)).card =
        (Finset.univ.filter (fun z : (κ → Bool) × ({x // x ∉ Set.range P'} → Bool) =>
          z.1 ∈ S)).card := by
      apply Finset.card_bij (fun c _ => E c)
      · intro c hc; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
        rw [hE]; exact hc
      · intro a _ b _ h; exact E.injective h
      · intro z hz
        refine ⟨E.symm z, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        rw [← hE, Equiv.apply_symm_apply]; exact hz
    rw [h1]
    have h2 : (Finset.univ.filter (fun z : (κ → Bool) × ({x // x ∉ Set.range P'} → Bool) =>
          z.1 ∈ S)) = S ×ˢ Finset.univ := by
      ext z; simp
    rw [h2, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool]
    congr 2
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Set.card_range_of_injective hinj]
  have hle : Fintype.card κ ≤ t := by
    simpa using Fintype.card_le_of_injective P' hinj
  unfold probE
  simp only [hext, PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool]
  rw [← Finset.sum_filter, Finset.sum_const, hcard, nsmul_eq_mul]
  push_cast
  rw [show (2 : ℝ≥0∞) ^ t = 2 ^ (t - Fintype.card κ) * 2 ^ Fintype.card κ by
    rw [← pow_add]; congr 1; omega]
  rw [ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (by simp)), div_eq_mul_inv]
  rw [show (S.card : ℝ≥0∞) * 2 ^ (t - Fintype.card κ) *
      ((2 ^ (t - Fintype.card κ))⁻¹ * (2 ^ Fintype.card κ)⁻¹) =
      S.card * (2 ^ (t - Fintype.card κ) * (2 ^ (t - Fintype.card κ))⁻¹) * (2 ^ Fintype.card κ)⁻¹
      by ring]
  rw [ENNReal.mul_inv_cancel (by positivity) (by simp), mul_one]
section Rejection
variable (A : BitProgram) (n : ℕ) (inp adv : List Bool)
variable {ι : Type} [Fintype ι]
variable (t0 D Tp : ℕ) (off : ι → ℕ) (acc : (ι → Bool) → Bool) (outv : (ι → Bool) → List Bool)
def bits (ω : ℕ → Bool) (i : ℕ) : ι → Bool := fun l => ω (t0 + i * D + off l)
def F1 : Prop := ∀ (ω : ℕ → Bool) (j : ℕ),
  (∀ i < j, acc (bits t0 D off ω i) = false) → acc (bits t0 D off ω j) = true →
    (runBits A n inp adv ω (t0 + (j + 1) * D + Tp)).halted = true ∧
    (runBits A n inp adv ω (t0 + (j + 1) * D + Tp)).output = outv (bits t0 D off ω j) ∧
    (runBits A n inp adv ω (t0 + (j + 1) * D + Tp - 1)).halted = false
variable {A n inp adv t0 D Tp off acc outv}
theorem F2_of_F1 (hF : F1 A n inp adv t0 D Tp off acc outv) (hD : 1 ≤ D) (hTp : 1 ≤ Tp)
    (hoff : Function.Injective off) (hoffD : ∀ l, off l < D)
    (bstar : ι → Bool) (hb : acc bstar = true)
    (ω : ℕ → Bool) (j : ℕ) (hrej : ∀ i ≤ j, acc (bits t0 D off ω i) = false) :
    (runBits A n inp adv ω (t0 + (j + 1) * D)).halted = false := by
  set L := t0 + (j + 1) * D with hL
  let ω' : ℕ → Bool := fun s => if s < L then ω s else
    if h : ∃ l, s = L + off l then bstar (Classical.choose h) else false
  have hagree : ∀ s < L, ω s = ω' s := by intro s hs; simp [ω', hs]
  have hbits_lt : ∀ i ≤ j, bits t0 D off ω' i = bits t0 D off ω i := by
    intro i hi; funext l
    have : t0 + i * D + off l < L := by
      have := hoffD l
      have : i * D + D ≤ (j + 1) * D := by nlinarith
      omega
    simp [bits, ω', this]
  have hbits_j1 : bits t0 D off ω' (j + 1) = bstar := by
    funext l
    have hge : ¬ (t0 + (j + 1) * D + off l < L) := by omega
    have hex : ∃ l', t0 + (j + 1) * D + off l = L + off l' := ⟨l, by omega⟩
    simp only [bits, ω', hge, if_false, dif_pos hex]
    have := Classical.choose_spec hex
    have : off (Classical.choose hex) = off l := by omega
    rw [hoff this]
  have h1 := hF ω' (j + 1) (by
      intro i hi; rw [hbits_lt i (by omega)]; exact hrej i (by omega)) (by rw [hbits_j1]; exact hb)
  have hnh := h1.2.2
  have : (runBits A n inp adv ω' L).halted = false := by
    by_contra hc
    simp only [Bool.not_eq_false] at hc
    have := rb_halted_le A n inp adv ω' L (t0 + (j + 1 + 1) * D + Tp - 1) (by
      have : (j + 1 + 1) * D = (j + 1) * D + D := by ring
      omega) hc
    rw [this] at hnh; exact absurd hnh (by simp)
  rw [rb_causal A n inp adv ω ω' L hagree]; exact this
theorem firstHalt (hF : F1 A n inp adv t0 D Tp off acc outv) (hD : 1 ≤ D) (hTp : 1 ≤ Tp)
    (hoff : Function.Injective off) (hoffD : ∀ l, off l < D)
    (bstar : ι → Bool) (hb : acc bstar = true) (ω : ℕ → Bool) (t : ℕ) (y : List Bool) :
    ((runBits A n inp adv ω t).halted = true ∧ (runBits A n inp adv ω t).output = y ∧
      (t = 0 ∨ (runBits A n inp adv ω (t - 1)).halted = false)) ↔
    ∃ j, (∀ i < j, acc (bits t0 D off ω i) = false) ∧ acc (bits t0 D off ω j) = true ∧
      t = t0 + (j + 1) * D + Tp ∧ outv (bits t0 D off ω j) = y := by
  constructor
  · rintro ⟨hh, hout, h0⟩
    have hex : ∃ i, acc (bits t0 D off ω i) = true := by
      by_contra hne
      push Not at hne
      have h2 := F2_of_F1 hF hD hTp hoff hoffD bstar hb ω t (fun i _ => by simpa using hne i)
      have : (runBits A n inp adv ω (t0 + (t + 1) * D)).halted = true :=
        rb_halted_le A n inp adv ω t _ (by nlinarith) hh
      rw [this] at h2; exact absurd h2 (by simp)
    let J := Nat.find hex
    have hJ : acc (bits t0 D off ω J) = true := Nat.find_spec hex
    have hJmin : ∀ i < J, acc (bits t0 D off ω i) = false := by
      intro i hi; have := Nat.find_min hex hi; simpa using this
    obtain ⟨h1, h2, h3⟩ := hF ω J hJmin hJ
    have ht : t = t0 + (J + 1) * D + Tp := by
      rcases lt_trichotomy t (t0 + (J + 1) * D + Tp) with hlt | heq | hgt
      · have := rb_halted_le A n inp adv ω t (t0 + (J + 1) * D + Tp - 1) (by omega) hh
        rw [this] at h3; exact absurd h3 (by simp)
      · exact heq
      · rcases h0 with h0 | h0
        · omega
        · have := rb_halted_le A n inp adv ω (t0 + (J + 1) * D + Tp) (t - 1) (by omega) h1
          rw [this] at h0; exact absurd h0 (by simp)
    refine ⟨J, hJmin, hJ, ht, ?_⟩
    rw [← h2, ← ht, hout]
  · rintro ⟨j, hrej, hacc, rfl, hy⟩
    obtain ⟨h1, h2, h3⟩ := hF ω j hrej hacc
    exact ⟨h1, by rw [h2, hy], Or.inr h3⟩
theorem probE_blocks (hoff : Function.Injective off) (hoffD : ∀ l, off l < D)
    (j t : ℕ) (ht : t0 + (j + 1) * D ≤ t) (T : Fin (j + 1) → Finset (ι → Bool)) :
    probE (PMF.uniformOfFintype (Fin t → Bool))
      (fun c => ∀ i : Fin (j + 1), bits t0 D off (extendCoins c) i.val ∈ T i)
      = (∏ i, ((T i).card : ℝ≥0∞)) / (2 ^ Fintype.card ι) ^ (j + 1) := by
  let P : Fin (j + 1) × ι → ℕ := fun p => t0 + p.1.val * D + off p.2
  have hPinj : Function.Injective P := by
    rintro ⟨a, l⟩ ⟨b, l'⟩ h
    simp only [P] at h
    have hl := hoffD l; have hl' := hoffD l'
    have hab : a.val = b.val := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · have : a.val * D + D ≤ b.val * D := by nlinarith
        omega
      · have : b.val * D + D ≤ a.val * D := by nlinarith
        omega
    have hab' : a = b := Fin.ext hab
    subst hab'
    have : off l = off l' := by omega
    rw [hoff this]
  have hPt : ∀ p, P p < t := by
    rintro ⟨a, l⟩
    simp only [P]
    have := hoffD l
    have : a.val * D + D ≤ (j + 1) * D := by
      have := a.isLt; nlinarith
    omega
  let S : Finset (Fin (j + 1) × ι → Bool) :=
    Finset.univ.filter (fun b => ∀ i, (fun l => b (i, l)) ∈ T i)
  have hev : (fun c : Fin t → Bool => ∀ i : Fin (j + 1), bits t0 D off (extendCoins c) i.val ∈ T i) =
      (fun c => (fun p => extendCoins c (P p)) ∈ S) := by
    funext c; simp only [S, P, Finset.mem_filter, Finset.mem_univ, true_and]; rfl
  rw [hev, probE_proj t P hPinj hPt S]
  have hS : S.card = ∏ i, (T i).card := by
    rw [← Fintype.card_piFinset]
    apply Finset.card_bij (fun b _ => fun i l => b (i, l))
    · intro b hb; simp only [S, Finset.mem_filter] at hb; simpa [Fintype.mem_piFinset] using hb.2
    · intro a _ b _ h; funext p; exact congrFun (congrFun h p.1) p.2
    · intro g hg
      refine ⟨fun p => g p.1 p.2, ?_, rfl⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      simpa [Fintype.mem_piFinset] using hg
  rw [hS]; push_cast
  congr 1
  rw [Fintype.card_prod, Fintype.card_fin, ← pow_mul, mul_comm]
theorem probE_congr {α : Type} [Fintype α] (p : PMF α) (E E' : α → Prop) (h : ∀ x, E x ↔ E' x) :
    probE p E = probE p E' := by
  unfold probE; congr 1; funext x; simp [h x]
theorem probE_mono {α : Type} [Fintype α] (p : PMF α) (E E' : α → Prop) (h : ∀ x, E x → E' x) :
    probE p E ≤ probE p E' := by
  unfold probE; apply Finset.sum_le_sum; intro x _
  by_cases hx : E x
  · simp [hx, h x hx]
  · simp [hx]
theorem probE_le_one {α : Type} [Fintype α] (p : PMF α) (E : α → Prop) : probE p E ≤ 1 := by
  calc probE p E ≤ ∑ x, p x := by
        unfold probE; apply Finset.sum_le_sum; intro x _; split_ifs <;> simp
    _ = 1 := by have := p.tsum_coe; rwa [tsum_fintype] at this
theorem rej_of_not_halted (hF : F1 A n inp adv t0 D Tp off acc outv) (ω : ℕ → Bool) (t j : ℕ)
    (ht : t0 + (j + 1) * D + Tp ≤ t) (hnh : (runBits A n inp adv ω t).halted = false) :
    ∀ i ≤ j, acc (bits t0 D off ω i) = false := by
  by_contra hc
  push Not at hc
  have hex : ∃ i, acc (bits t0 D off ω i) = true := by
    obtain ⟨i, _, hi⟩ := hc; exact ⟨i, by simpa using hi⟩
  obtain ⟨i, hij, hi⟩ := hc
  have hle : Nat.find hex ≤ i := Nat.find_min' hex (by simpa using hi)
  have h0 := (hF ω (Nat.find hex) (fun k hk => by
    have := Nat.find_min hex hk; simpa using this) (Nat.find_spec hex)).1
  have h1 := rb_halted_le A n inp adv ω _ t (by
    have : (Nat.find hex + 1) * D ≤ (j + 1) * D := Nat.mul_le_mul_right _ (by omega)
    omega) h0
  rw [h1] at hnh; exact absurd hnh (by simp)
theorem rejection_main (hF : F1 A n inp adv t0 D Tp off acc outv) (hD : 1 ≤ D) (hTp : 1 ≤ Tp)
    (hoff : Function.Injective off) (hoffD : ∀ l, off l < D)
    (hacc : Fintype.card (ι → Bool) ≤ 2 * (Finset.univ.filter (fun b => acc b = true)).card) :
    (∀ y, outputMass A n inp adv y =
      ((Finset.univ.filter (fun b => acc b = true ∧ outv b = y)).card : ℝ≥0∞) /
        (Finset.univ.filter (fun b => acc b = true)).card) ∧
    expectedSteps A n inp adv ≤ ((t0 + 2 * D + Tp : ℕ) : ℝ≥0∞) := by
  set Aset := Finset.univ.filter (fun b : ι → Bool => acc b = true) with hAset
  set Rset := Finset.univ.filter (fun b : ι → Bool => acc b = false) with hRset
  set W : ℕ := Fintype.card (ι → Bool) with hW
  have hW' : W = 2 ^ Fintype.card ι := by rw [hW, Fintype.card_fun, Fintype.card_bool]
  have hAR : Aset.card + Rset.card = W := by
    rw [hAset, hRset, hW, ← Finset.card_union_of_disjoint]
    · congr 1; ext b; cases acc b <;> simp
    · rw [Finset.disjoint_filter]; intro b _ h; simp [h]
  have hApos : 0 < Aset.card := by
    have : 0 < W := Fintype.card_pos
    omega
  obtain ⟨bstar, hbstar⟩ : ∃ b, acc b = true := by
    obtain ⟨b, hb⟩ := Finset.card_pos.1 hApos
    exact ⟨b, (Finset.mem_filter.1 hb).2⟩
  let g : ℕ → ℕ := fun j => t0 + (j + 1) * D + Tp
  have hg : Function.Injective g := by
    intro a b h
    simp only [g] at h
    have : (a + 1) * D = (b + 1) * D := by omega
    have := Nat.eq_of_mul_eq_mul_right (by omega) this
    omega
  have hblk : ∀ (j t : ℕ), t0 + (j + 1) * D ≤ t → ∀ Q : Finset (ι → Bool),
      probE (PMF.uniformOfFintype (Fin t → Bool))
        (fun c => (∀ i < j, acc (bits t0 D off (extendCoins c) i) = false) ∧
          bits t0 D off (extendCoins c) j ∈ Q)
      = (Rset.card : ℝ≥0∞) ^ j * Q.card / (2 ^ Fintype.card ι) ^ (j + 1) := by
    intro j t ht Q
    rw [probE_congr _ _ (fun c => ∀ i : Fin (j + 1), bits t0 D off (extendCoins c) i.val ∈
        (if i.val < j then Rset else Q))]
    · rw [probE_blocks hoff hoffD j t ht, Fin.prod_univ_castSucc]
      simp
    · intro c
      constructor
      · rintro ⟨h1, h2⟩ i
        by_cases hi : i.val < j
        · simp [hi, hRset, h1 i.val hi]
        · have : i.val = j := by have := i.isLt; omega
          simp [hi, this, h2]
      · intro h
        refine ⟨fun i hi => ?_, ?_⟩
        · have := h ⟨i, by omega⟩; simpa [hi, hRset] using this
        · have := h ⟨j, by omega⟩; simpa using this
  refine ⟨?_, ?_⟩
  · intro y
    set Qy := Finset.univ.filter (fun b : ι → Bool => acc b = true ∧ outv b = y)
    have hFt : ∀ t, probE (PMF.uniformOfFintype (Fin t → Bool)) (fun c =>
        let coins := extendCoins c
        let s := runBits A n inp adv coins t
        s.halted = true ∧ s.output = y ∧
          (t = 0 ∨ (runBits A n inp adv coins (t - 1)).halted = false)) =
        if h : ∃ j, t = g j then (Rset.card : ℝ≥0∞) ^ (Classical.choose h) * Qy.card /
          (2 ^ Fintype.card ι) ^ (Classical.choose h + 1) else 0 := by
      intro t
      split_ifs with h
      · obtain hj := Classical.choose_spec h
        set j := Classical.choose h
        rw [← hblk j t (by simp only [g] at hj; omega) Qy]
        apply probE_congr
        intro c
        simp only []
        rw [firstHalt hF hD hTp hoff hoffD bstar hbstar]
        constructor
        · rintro ⟨j', h1, h2, h3, h4⟩
          have : j' = j := hg (by simp only [g] at hj ⊢; omega)
          subst this
          exact ⟨h1, by simp [Qy, h2, h4]⟩
        · rintro ⟨h1, h2⟩
          simp only [Qy, Finset.mem_filter, Finset.mem_univ, true_and] at h2
          exact ⟨j, h1, h2.1, hj, h2.2⟩
      · unfold probE
        apply Finset.sum_eq_zero
        intro c _
        rw [if_neg]
        simp only []
        rw [firstHalt hF hD hTp hoff hoffD bstar hbstar]
        rintro ⟨j, _, _, h3, _⟩
        exact h ⟨j, h3⟩
    unfold outputMass
    rw [show (fun t => probE (PMF.uniformOfFintype (Fin t → Bool)) (fun c =>
        let coins := extendCoins c
        let s := runBits A n inp adv coins t
        s.halted = true ∧ s.output = y ∧
          (t = 0 ∨ (runBits A n inp adv coins (t - 1)).halted = false))) = _ from funext hFt]
    rw [← hg.tsum_eq]
    · have hgj : ∀ j, (if h : ∃ j', g j = g j' then (Rset.card : ℝ≥0∞) ^ (Classical.choose h) *
          Qy.card / (2 ^ Fintype.card ι) ^ (Classical.choose h + 1) else 0) =
          ((Rset.card : ℝ≥0∞) / W) ^ j * (Qy.card / W) := by
        intro j
        have h : ∃ j', g j = g j' := ⟨j, rfl⟩
        rw [dif_pos h]
        have : Classical.choose h = j := (hg (Classical.choose_spec h)).symm
        rw [this, hW', pow_succ, div_eq_mul_inv, ENNReal.mul_inv (Or.inl (by simp))
          (Or.inl (by simp)), div_eq_mul_inv, div_eq_mul_inv, mul_pow, ENNReal.inv_pow]
        push_cast; ring
      simp only [hgj]
      rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
      have hWpos : (W : ℝ≥0∞) ≠ 0 := by simp; omega
      have hWtop : (W : ℝ≥0∞) ≠ ⊤ := by simp
      have h1 : 1 - (Rset.card : ℝ≥0∞) / W = Aset.card / W := by
        apply ENNReal.sub_eq_of_eq_add
        · exact ENNReal.div_ne_top (by simp) hWpos
        · rw [ENNReal.div_add_div_same, ← Nat.cast_add, hAR, ENNReal.div_self hWpos hWtop]
      rw [h1, ENNReal.inv_div (Or.inl hWtop) (Or.inl hWpos)]
      rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
      rw [show (W : ℝ≥0∞) * (Aset.card : ℝ≥0∞)⁻¹ * ((Qy.card : ℝ≥0∞) * (W : ℝ≥0∞)⁻¹) =
        Qy.card * (Aset.card : ℝ≥0∞)⁻¹ * ((W : ℝ≥0∞) * (W : ℝ≥0∞)⁻¹) by ring]
      rw [ENNReal.mul_inv_cancel hWpos hWtop, mul_one]
    · intro t ht
      by_contra hne
      apply ht
      simp only [Set.mem_range, not_exists] at hne
      dsimp only
      rw [dif_neg]
      rintro ⟨j, hj⟩; exact hne j hj.symm
  ·
    unfold expectedSteps
    set G : ℕ → ℝ≥0∞ := fun t => probE (PMF.uniformOfFintype (Fin t → Bool)) (fun c =>
      (runBits A n inp adv (extendCoins c) t).halted = false) with hG
    set t1 := t0 + D + Tp
    have hsplit := (ENNReal.summable (f := fun u => G (u + t1))).sum_add_tsum_nat_add'
    rw [← hsplit]
    have hfirst : ∑ i ∈ Finset.range t1, G i ≤ t1 := by
      calc ∑ i ∈ Finset.range t1, G i ≤ ∑ i ∈ Finset.range t1, (1 : ℝ≥0∞) :=
            Finset.sum_le_sum (fun i _ => probE_le_one _ _)
        _ = t1 := by simp
    have hWpos : (W : ℝ≥0∞) ≠ 0 := by simp; omega
    have hWtop : (W : ℝ≥0∞) ≠ ⊤ := by simp
    have hWc : (2 : ℝ≥0∞) ^ Fintype.card ι = (W : ℝ≥0∞) := by rw [hW']; push_cast; rfl
    have hR : (Rset.card : ℝ≥0∞) / (2 ^ Fintype.card ι) ≤ 2⁻¹ := by
      rw [hWc, ENNReal.div_le_iff hWpos hWtop]
      have h2 : 2 * Rset.card ≤ W := by omega
      calc (Rset.card : ℝ≥0∞) = 2⁻¹ * (2 * Rset.card) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
        _ ≤ 2⁻¹ * W := by gcongr; exact_mod_cast h2
    have htail : ∀ u, G (u + t1) ≤ (2⁻¹ : ℝ≥0∞) ^ (u / D + 1) := by
      intro u
      set j := u / D
      have hjD : j * D ≤ u := Nat.div_mul_le_self u D
      calc G (u + t1) ≤ probE (PMF.uniformOfFintype (Fin (u + t1) → Bool))
            (fun c => (∀ i < j, acc (bits t0 D off (extendCoins c) i) = false) ∧
              bits t0 D off (extendCoins c) j ∈ Rset) := by
            apply probE_mono
            intro c hc
            have := rej_of_not_halted hF (extendCoins c) (u + t1) j (by
              simp only [t1]; rw [Nat.add_mul, one_mul]; omega) hc
            refine ⟨fun i hi => this i hi.le, ?_⟩
            simp [hRset, this j le_rfl]
        _ = (Rset.card : ℝ≥0∞) ^ j * Rset.card / (2 ^ Fintype.card ι) ^ (j + 1) :=
            hblk j (u + t1) (by simp only [t1]; rw [Nat.add_mul, one_mul]; omega) Rset
        _ = ((Rset.card : ℝ≥0∞) / (2 ^ Fintype.card ι)) ^ (j + 1) := by
            rw [← pow_succ, div_eq_mul_inv, div_eq_mul_inv, mul_pow, ENNReal.inv_pow]
        _ ≤ _ := by gcongr
    have hD0 : NeZero D := ⟨by omega⟩
    have hsum : ∑' u, (2⁻¹ : ℝ≥0∞) ^ (u / D + 1) = D := by
      have e := (Nat.divModEquiv D).tsum_eq (fun p : ℕ × Fin D => (2⁻¹ : ℝ≥0∞) ^ (p.1 + 1))
      simp only [Nat.divModEquiv_apply] at e
      rw [e, ENNReal.tsum_prod (f := fun (a : ℕ) (_ : Fin D) => (2⁻¹ : ℝ≥0∞) ^ (a + 1))]
      simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [ENNReal.tsum_mul_left]
      have : ∑' j : ℕ, (2⁻¹ : ℝ≥0∞) ^ (j + 1) = 1 := by
        simp only [pow_succ]
        rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two,
          inv_inv, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]
      rw [this, mul_one]
    calc ∑ i ∈ Finset.range t1, G i + ∑' u, G (u + t1) ≤ t1 + D := by
          gcongr
          calc ∑' u, G (u + t1) ≤ ∑' u, (2⁻¹ : ℝ≥0∞) ^ (u / D + 1) := ENNReal.tsum_le_tsum htail
            _ = D := hsum
      _ = ((t0 + 2 * D + Tp : ℕ) : ℝ≥0∞) := by simp only [t1]; push_cast; ring
end Rejection
end SMP
end MaoLowDegree.Counterexample
open Classical
noncomputable section
set_option autoImplicit false
namespace MaoLowDegree.Counterexample
namespace SMP
open DSL BitInstr
def ZL : List (ℕ × ℕ) := [(41, 0), (47, 0), (48, 0), (49, 0), (59, 0), (63, 0), (64, 0), (65, 0),
  (66, 0), (67, 0), (68, 0)]
section Main1
variable {r n : ℕ} (D : TData r n) (q : ℕ)
def Good (d : DState) : Prop :=
  RegsEq (parList D) d ∧ Buf d.mem 2 (n * D.K) (vecsX D) ∧ RegsEq ZL d ∧ d.output = []
theorem prologue_nocoin : NoCoin (prologue r) := by
  simp [NoCoin, prologue, readN, readM, readK, mkConsts, VEC, VI, KR, KJ, VK, rep, lst]
theorem spec_pro_full (hB : Big D < modQ q n) (c : ℕ → Bool) :
    Spec (modQ q n) (unaryInput n) (enc D) c (fun _ d => d = DState.init) (prologue r)
      (fun _ d => Good D d) (ProB D) := by
  refine Spec.conseq (Spec.keepOut (Spec.keep (spec_prologue D (modQ q n) c hB) ZL
    (by simp [ZL, Wr, wrI, prologue, readN, readM, readK, mkConsts, VEC, VI, KR, KJ, VK, rep, lst]))
    (fun o => o = []) (by simp [AnyI, isEmit, prologue, readN, readM, readK, mkConsts, VEC, VI, KR,
      KJ, VK, rep, lst])) ?_ ?_ le_rfl
  · rintro t d rfl
    exact ⟨⟨trivial, by simp [ZL, DState.init]⟩, rfl⟩
  · rintro t d ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    exact ⟨h1, h2, h3, h4⟩
def proP : ℕ × DState :=
  if h : ∃ p : ℕ × DState, Exec (modQ q n) (unaryInput n) (enc D) (fun _ => false) (prologue r) 0
    DState.init p.1 p.2 then Classical.choose h else (0, DState.init)
theorem proP_spec (hB : Big D < modQ q n) :
    Exec (modQ q n) (unaryInput n) (enc D) (fun _ => false) (prologue r) 0 DState.init
      (proP D q).1 (proP D q).2 ∧ Good D (proP D q).2 ∧ (proP D q).1 ≤ ProB D := by
  have hs := spec_pro_full D q hB (fun _ => false) 0 DState.init rfl
  have hex : ∃ p : ℕ × DState, Exec (modQ q n) (unaryInput n) (enc D) (fun _ => false)
      (prologue r) 0 DState.init p.1 p.2 := by
    obtain ⟨t', d', e⟩ := hs.1; exact ⟨(t', d'), e⟩
  have he : Exec (modQ q n) (unaryInput n) (enc D) (fun _ => false) (prologue r) 0 DState.init
      (proP D q).1 (proP D q).2 := by
    unfold proP; rw [dif_pos hex]; exact Classical.choose_spec hex
  obtain ⟨hg, ht⟩ := hs.2 _ _ he
  exact ⟨he, hg, by omega⟩
theorem proP_exec (hB : Big D < modQ q n) (ω : ℕ → Bool) :
    Exec (modQ q n) (unaryInput n) (enc D) ω (prologue r) 0 DState.init
      (proP D q).1 (proP D q).2 :=
  exec_nocoin (proP_spec D q hB).1 prologue_nocoin
def d1 : DState := { (proP D q).2 with reg := Function.update (proP D q).2.reg 39 (1 % modQ q n) }
def t0 : ℕ := (proP D q).1 + 1
theorem d1_eq (c : Bool) : basicEff (modQ q n) (unaryInput n) (enc D) c (proP D q).2
    (constant 39 1) = d1 D q := rfl
theorem good_d1 (hB : Big D < modQ q n) : Good D (d1 D q) := by
  obtain ⟨_, ⟨hp, hb, hz, ho⟩, _⟩ := proP_spec D q hB
  refine ⟨?_, hb, ?_, ho⟩
  · intro x hx
    have : x.1 ≠ 39 := by
      simp only [parList] at hx; fin_cases hx <;> simp
    simp only [d1, Function.update_apply, if_neg this]; exact hp x hx
  · intro x hx
    have : x.1 ≠ 39 := by
      simp only [ZL] at hx; fin_cases hx <;> simp
    simp only [d1, Function.update_apply, if_neg this]; exact hz x hx
theorem d1_39 (hB : Big D < modQ q n) : (d1 D q).reg 39 ≠ 0 := by
  have : 2 ≤ modQ q n := by unfold Big at hB; omega
  simp [d1, Nat.mod_eq_of_lt (show 1 < modQ q n by omega)]
def ndv : ℕ := n * (2 * n) + D.K * D.K
theorem spec_body_good (hB : Big D < modQ q n) (T : ℕ) (m0 : ℕ → Bool) (c : ℕ → Bool)
    (hm0 : Buf m0 2 (n * D.K) (vecsX D)) :
    Spec (modQ q n) (unaryInput n) (enc D) c (fun t d => t = T ∧ Good D d ∧ d.mem = m0) body
      (fun t d => Good D d ∧ d.mem = drawMem c m0 T (ndv D) ∧
        d.reg 39 = (TTv (drawMem c m0 T (ndv D)) (2 * n) n n + modQ q n - n) % modQ q n ∧
        T + 3 + 6 * ndv D ≤ t)
      (BodyB n (2 * n) (ndv D)) := by
  have hM1 : 8 * ((n + 1) * (2 * n)) + 8 * ndv D + 16 < modQ q n := by
    unfold Big at hB; unfold ndv
    have : (n + 1) * (2 * n) = 2 * (n * n) + 2 * n := by ring
    have : n * (2 * n) = 2 * (n * n) := by ring
    omega
  have hM2 : n * n + n < modQ q n := by unfold Big at hB; omega
  let KB : List (ℕ × ℕ) := [(2, D.m), (3, D.K), (8, r), (10, D.K * 8), (11, D.K * 8 + 8),
    (12, n * (2 * n * 8) + 11), (13, 4), (14, D.m + D.K + 2), (15, D.m + D.K + 2 + n * (r * D.m)),
    (59, 0), (63, 0), (64, 0), (65, 0), (66, 0), (67, 0), (68, 0)]
  refine Spec.conseq (Spec.keepOut (Spec.keep (spec_body T n (2 * n) (ndv D) m0 hM1 hM2) KB
    (by simp [KB, Wr, wrI, body, DRAW, CHECK, BI, BJ, rep, lst]))
    (fun o => o = []) (by simp [AnyI, isEmit, body, DRAW, CHECK, BI, BJ, rep, lst])) ?_ ?_ le_rfl
  · rintro t d ⟨rfl, ⟨hp, hb, hz, ho⟩, hm⟩
    simp only [RegsEq, parList, ZL, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, and_true] at hp hz
    refine ⟨⟨⟨rfl, ?_⟩, ?_⟩, ho⟩
    · refine ⟨hp.1, hp.2.2.2.1, ?_, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1, ?_, hm, hz.2.2.2.1, hz.2.2.1⟩
      · rw [hp.2.2.2.2.1]; rfl
      · rw [hp.2.2.2.2.2.2.2.2.1] <;> ring1
    · simp only [KB, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
        and_true]
      tauto
  · rintro t d ⟨⟨⟨⟨h39, h1, h6, h7, h4, h9, hm, h49, h48, h47⟩, ht, hk⟩, hkb⟩, ho⟩
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hk
    simp only [KB, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hkb
    obtain ⟨h5, h41⟩ := hk
    obtain ⟨h2, h3, h8, h10, h11, h12, h13, h14, h15, h59, h63, h64, h65, h66, h67, h68⟩ := hkb
    refine ⟨⟨?_, ?_, ?_, ho⟩, hm, h39, ht⟩
    · simp only [RegsEq, parList, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
        implies_true, and_true]
      refine ⟨h1, h2, h3, h4, ?_, h6, h7, h8, ?_, h10, h11, h12, h13, h14, h15⟩
      · rw [h5]; rfl
      · rw [h9] <;> ring1
    · refine Buf_frame hm0 (fun x hx => ?_) (by norm_num)
      rw [hm]; unfold drawMem; rw [if_neg (by omega)]
    · simp only [RegsEq, ZL, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
        implies_true, and_true]
      exact ⟨h41, h47, h48, h49, h59, h63, h64, h65, h66, h67, h68⟩
def bodyP : ℕ × DState :=
  if h : ∃ p : ℕ × DState, Exec (modQ q n) (unaryInput n) (enc D) (fun _ => false) body
    (t0 D q + 1) (d1 D q) p.1 p.2 then Classical.choose h else (0, DState.init)
def Db : ℕ := (bodyP D q).1 - (t0 D q + 1)
def DD : ℕ := Db D q + 2
theorem bodyP_spec (hB : Big D < modQ q n) :
    Exec (modQ q n) (unaryInput n) (enc D) (fun _ => false) body (t0 D q + 1) (d1 D q)
      (bodyP D q).1 (bodyP D q).2 ∧ t0 D q + 1 + 3 + 6 * ndv D ≤ (bodyP D q).1 ∧
      (bodyP D q).1 ≤ t0 D q + 1 + BodyB n (2 * n) (ndv D) := by
  have hg := good_d1 D q hB
  have hs := spec_body_good D q hB (t0 D q + 1) (d1 D q).mem (fun _ => false) hg.2.1
    (t0 D q + 1) (d1 D q) ⟨rfl, hg, rfl⟩
  have hex : ∃ p : ℕ × DState, Exec (modQ q n) (unaryInput n) (enc D) (fun _ => false) body
      (t0 D q + 1) (d1 D q) p.1 p.2 := by
    obtain ⟨t', d', e⟩ := hs.1; exact ⟨(t', d'), e⟩
  have he : Exec (modQ q n) (unaryInput n) (enc D) (fun _ => false) body (t0 D q + 1) (d1 D q)
      (bodyP D q).1 (bodyP D q).2 := by
    unfold bodyP; rw [dif_pos hex]; exact Classical.choose_spec hex
  obtain ⟨⟨_, _, _, ht⟩, ht'⟩ := hs.2 _ _ he
  exact ⟨he, ht, ht'⟩
theorem lowEq_good (d d' : DState) (h : Good D d) (h' : Good D d') :
    LowEq LB d d' ∧ LowEq LE d d' := by
  obtain ⟨hp, _, hz, _⟩ := h
  obtain ⟨hp', _, hz', _⟩ := h'
  simp only [RegsEq, parList, ZL, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true] at hp hp' hz hz'
  have key : ∀ x, (1 ≤ x ∧ x ≤ 15) ∨ x = 41 ∨ x = 47 ∨ x = 48 ∨ x = 49 ∨ x = 59 ∨ x = 63 ∨
      x = 64 ∨ x = 65 ∨ x = 66 ∨ x = 67 ∨ x = 68 → d.reg x = d'.reg x := by
    intro x hx
    rcases hx with ⟨h1, h2⟩ | hx
    · interval_cases x <;> omega
    · rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  constructor
  · intro x hx; apply key; simp [LB] at hx; omega
  · intro x hx; apply key; simp [LE] at hx; omega
theorem body_step (hB : Big D < modQ q n) (ω : ℕ → Bool) (T : ℕ) (d : DState) (hG : Good D d) :
    ∃ d', Exec (modQ q n) (unaryInput n) (enc D) ω body T d (T + Db D q) d' ∧ Good D d' ∧
      d'.mem = drawMem ω d.mem T (ndv D) ∧
      d'.reg 39 = (TTv d'.mem (2 * n) n n + modQ q n - n) % modQ q n := by
  obtain ⟨⟨t', d', e⟩, hpost⟩ := spec_body_good D q hB T d.mem ω hG.2.1 T d ⟨rfl, hG, rfl⟩
  obtain ⟨⟨hg, hm, h39, _⟩, _⟩ := hpost t' d' e
  have hdur := (exec_ni2 LB e body_low (bodyP_spec D q hB).1
    (lowEq_good D d (d1 D q) hG (good_d1 D q hB)).1).1
  have hmono := exec_mono e
  have ht' : t' = T + Db D q := by unfold Db; omega
  rw [ht'] at e
  exact ⟨d', e, hg, hm, by rw [h39, hm]⟩
def offF : ιT n (2 * n) D.K → ℕ :=
  Sum.elim (fun p => 4 + 6 * (p.1 * (2 * n) + p.2))
    (fun e => 4 + 6 * (n * (2 * n) + e.val.1 * D.K + e.val.2))
theorem offF_idx (l : ιT n (2 * n) D.K) : ∃ x, x < ndv D ∧ offF D l = 4 + 6 * x := by
  rcases l with ⟨a, b⟩ | e
  · refine ⟨a * (2 * n) + b, ?_, rfl⟩
    have : a * (2 * n) + 2 * n ≤ n * (2 * n) := by
      have := a.isLt; nlinarith
    have := b.isLt; unfold ndv; omega
  · refine ⟨n * (2 * n) + e.val.1 * D.K + e.val.2, ?_, rfl⟩
    have h1 := e.property
    have h2 := e.val.2.isLt
    have : (e.val.1 : ℕ) * D.K + D.K ≤ D.K * D.K := by
      have : (e.val.1 : ℕ) + 1 ≤ D.K := by
        have : (e.val.1 : ℕ) < e.val.2 := h1
        omega
      nlinarith
    unfold ndv; omega
theorem offF_inj : Function.Injective (offF D) := by
  have hdm : ∀ (a a' b b' N : ℕ), b < N → b' < N → a * N + b = a' * N + b' → a = a' ∧ b = b' := by
    intro a a' b b' N hb hb' h
    have hN : 0 < N := by omega
    have e1 : (a * N + b) / N = a := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt hb, zero_add]
    have e2 : (a' * N + b') / N = a' := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt hb', zero_add]
    have ha : a = a' := by rw [← e1, ← e2, h]
    subst ha; exact ⟨rfl, by omega⟩
  rintro (⟨a, b⟩ | e) (⟨a', b'⟩ | e') h <;> simp only [offF, Sum.elim_inl, Sum.elim_inr] at h
  · have := hdm a a' b b' (2 * n) b.isLt b'.isLt (by omega)
    simp [Fin.ext_iff, this.1, this.2]
  · exfalso
    have : (a : ℕ) * (2 * n) + 2 * n ≤ n * (2 * n) := by have := a.isLt; nlinarith
    have := b.isLt; omega
  · exfalso
    have : (a' : ℕ) * (2 * n) + 2 * n ≤ n * (2 * n) := by have := a'.isLt; nlinarith
    have := b'.isLt; omega
  · have := hdm e.val.1 e'.val.1 e.val.2 e'.val.2 D.K e.val.2.isLt e'.val.2.isLt (by omega)
    congr 1
    apply Subtype.ext
    apply Prod.ext
    · exact Fin.ext this.1
    · exact Fin.ext this.2
theorem offF_lt (hB : Big D < modQ q n) (l : ιT n (2 * n) D.K) : offF D l < DD D q := by
  obtain ⟨x, hx, he⟩ := offF_idx D l
  have := (bodyP_spec D q hB).2.1
  unfold DD Db; omega
theorem drawMem_at (c m : ℕ → Bool) (T N x : ℕ) (hx : x < N) :
    drawMem c m T N (8 * x + 3) = c (T + 3 + 6 * x) := by
  unfold drawMem
  rw [if_pos (by omega), show (8 * x + 3) / 8 = x by omega]
theorem keys_bits (ω : ℕ → Bool) (i : ℕ) (m : ℕ → Bool) :
    keysB (bits (t0 D q) (DD D q) (offF D) ω i) =
      keysF (drawMem ω m (t0 D q + i * DD D q + 1) (ndv D)) n (2 * n) := by
  funext a l
  have hx : (a : ℕ) * (2 * n) + l < ndv D := by
    have : (a : ℕ) * (2 * n) + 2 * n ≤ n * (2 * n) := by have := a.isLt; nlinarith
    have := l.isLt; unfold ndv; omega
  simp only [keysB, bits, keysF, keyb, offF, Sum.elim_inl]
  rw [drawMem_at _ _ _ _ _ hx]
  congr 1; omega
theorem edges_bits (ω : ℕ → Bool) (i : ℕ) (m : ℕ → Bool) :
    edgesB (bits (t0 D q) (DD D q) (offF D) ω i) =
      edgesF (drawMem ω m (t0 D q + i * DD D q + 1) (ndv D)) (n * (2 * n)) D.K := by
  funext e
  obtain ⟨x, hx, he⟩ := offF_idx D (Sum.inr e)
  simp only [offF, Sum.elim_inr] at he
  have hx' : n * (2 * n) + e.val.1 * D.K + e.val.2 < ndv D := by omega
  simp only [edgesB, bits, edgesF, offF, Sum.elim_inr]
  rw [drawMem_at _ _ _ _ _ hx']
  congr 1; omega
theorem acc_iff (hB : Big D < modQ q n) (ω : ℕ → Bool) (i : ℕ) (m : ℕ → Bool) :
    accB (bits (t0 D q) (DD D q) (offF D) ω i) = true ↔
      (TTv (drawMem ω m (t0 D q + i * DD D q + 1) (ndv D)) (2 * n) n n + modQ q n - n) %
        modQ q n = 0 := by
  have hM : n * n < modQ q n := by unfold Big at hB; omega
  rw [flag_zero_iff _ _ _ _ hM, ← KInj_iff, accB, keys_bits, decide_eq_true_iff]
end Main1
end SMP
end MaoLowDegree.Counterexample
open Classical
noncomputable section
set_option autoImplicit false
namespace MaoLowDegree.Counterexample
namespace SMP
open DSL BitInstr
section Main2
variable {r n : ℕ} (D : TData r n) (q : ℕ)
theorem loop_run (hB : Big D < modQ q n) (ω : ℕ → Bool) (j : ℕ)
    (hrej : ∀ i < j, accB (bits (t0 D q) (DD D q) (offF D) ω i) = false)
    (hacc : accB (bits (t0 D q) (DD D q) (offF D) ω j) = true) :
    ∀ k i, i + k = j → ∀ d, Good D d → d.reg 39 ≠ 0 →
      ∃ dF, Exec (modQ q n) (unaryInput n) (enc D) ω (.loop 39 body) (t0 D q + i * DD D q) d
        (t0 D q + (j + 1) * DD D q + 1) dF ∧ Good D dF ∧
        ∃ m, dF.mem = drawMem ω m (t0 D q + j * DD D q + 1) (ndv D) := by
  intro k
  induction k with
  | zero =>
    intro i hi d hG h39
    simp only [add_zero] at hi
    subst hi
    obtain ⟨d', e, hg, hm, h39'⟩ := body_step D q hB ω (t0 D q + i * DD D q + 1) d hG
    have hz : d'.reg 39 = 0 := by
      rw [h39', hm]; exact (acc_iff D q hB ω i d.mem).1 hacc
    refine ⟨d', ?_, hg, d.mem, hm⟩
    have hx := Exec.loopExit (M := modQ q n) (input := unaryInput n) (advice := enc D)
      (coins := ω) (b := body) (t := t0 D q + i * DD D q + 1 + Db D q + 1) hz
    rw [show t0 D q + (i + 1) * DD D q + 1 = t0 D q + i * DD D q + 1 + Db D q + 1 + 1 by
      unfold DD; ring]
    exact Exec.loopStep h39 e hx
  | succ k ih =>
    intro i hi d hG h39
    obtain ⟨d', e, hg, hm, h39'⟩ := body_step D q hB ω (t0 D q + i * DD D q + 1) d hG
    have hnz : d'.reg 39 ≠ 0 := by
      rw [h39', hm]
      intro h
      have := (acc_iff D q hB ω i d.mem).2 h
      rw [hrej i (by omega)] at this
      exact Bool.false_ne_true this
    obtain ⟨dF, eF, hgF, hmF⟩ := ih (i + 1) (by omega) d' hg hnz
    refine ⟨dF, ?_, hgF, hmF⟩
    rw [show t0 D q + (i + 1) * DD D q = t0 D q + i * DD D q + 1 + Db D q + 1 by
      unfold DD; ring] at eF
    exact Exec.loopStep h39 e eF
def EpiOK (p : (ℕ × ℕ × DState × DState) × (ℕ → Bool)) : Prop :=
  Good D p.1.2.2.1 ∧ KInj (valB (2 * n)) (keysF p.1.2.2.1.mem n (2 * n)) ∧
    Exec (modQ q n) (unaryInput n) (enc D) p.2 epilogue p.1.1 p.1.2.2.1 p.1.2.1 p.1.2.2.2
def epiP : (ℕ × ℕ × DState × DState) × (ℕ → Bool) :=
  if h : ∃ p, EpiOK D q p then Classical.choose h else ((0, 0, DState.init, DState.init), fun _ => false)
def Te : ℕ := (epiP D q).1.2.1 - (epiP D q).1.1
theorem spec_epi_good (hB : Big D < modQ q n) (c : ℕ → Bool) (m0 : ℕ → Bool)
    (hK : KInj (valB (2 * n)) (keysF m0 n (2 * n))) :
    Spec (modQ q n) (unaryInput n) (enc D) c (fun _ d => Good D d ∧ d.mem = m0) epilogue
      (fun _ d => ∃ m1 : ℕ → Bool, (∀ x, x % 8 ≠ 4 → m1 x = m0 x) ∧
        SlotsOK m0 D.K (fun i => rankP m0 (2 * n) i n) m1 n ∧
        d.output = allList m1 (n * (2 * n)) D.K n)
      (EpiB n (2 * n) D.K) := by
  have hrk : ∀ i' < n, rankP m0 (2 * n) i' n < n := by
    intro i' hi'
    rw [rankP_eq m0 n (2 * n) ⟨i', hi'⟩]
    exact rankFun_lt _ _ _
  have hinj : ∀ i' < n, ∀ i'' < n, rankP m0 (2 * n) i' n = rankP m0 (2 * n) i'' n → i' = i'' := by
    intro i' hi' i'' hi'' h
    rw [rankP_eq m0 n (2 * n) ⟨i', hi'⟩, rankP_eq m0 n (2 * n) ⟨i'', hi''⟩] at h
    have := rankFun_inj _ _ hK h
    simpa using this
  have hM1 : 8 * ((n + 1) * (2 * n)) + 8 * (n * D.K) + 8 * D.K + 16 < modQ q n := by
    unfold Big at hB
    have : (n + 1) * (2 * n) = 2 * (n * n) + 2 * n := by ring
    omega
  have hM2 : 2 * n + D.K + 2 < modQ q n := by unfold Big at hB; omega
  have hM3 : 8 * (n * (2 * n) + D.K * D.K + n * D.K + D.K) + 32 < modQ q n := by
    unfold Big at hB
    have : n * (2 * n) = 2 * (n * n) := by ring
    omega
  refine Spec.strengthen (spec_epilogue n (2 * n) D.K (n * (2 * n)) m0 hrk hinj hM1 hM2 hM3) ?_
  rintro t d ⟨⟨hp, _, _, ho⟩, hm⟩
  simp only [RegsEq, parList, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true] at hp
  refine ⟨⟨hp.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.2.2.1, ?_, hp.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hp.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.1, ?_⟩, hm, ho⟩
  · rw [hp.2.2.2.2.2.2.2.2.1] <;> ring1
  · rw [hp.2.2.2.2.2.2.2.2.2.2.2.1] <;> ring1
theorem epi_run (hB : Big D < modQ q n) (ω : ℕ → Bool) (T : ℕ) (d : DState) (hG : Good D d)
    (hK : KInj (valB (2 * n)) (keysF d.mem n (2 * n))) :
    ∃ d', Exec (modQ q n) (unaryInput n) (enc D) ω epilogue T d (T + Te D q) d' ∧
      d'.output = graphBits (relabel (rankPerm (valB (2 * n)) (keysF d.mem n (2 * n)))
        (vecGraph D.vecs (cF (edgesF d.mem (n * (2 * n)) D.K)))) := by
  obtain ⟨⟨t', d', e⟩, hpost⟩ := spec_epi_good D q hB ω d.mem hK T d ⟨hG, rfl⟩
  obtain ⟨⟨m1, hfr, hsl, hout⟩, _⟩ := hpost t' d' e
  have hex : ∃ p, EpiOK D q p := ⟨((T, t', d, d'), ω), hG, hK, e⟩
  have hP : EpiOK D q (epiP D q) := by
    unfold epiP; rw [dif_pos hex]; exact Classical.choose_spec hex
  obtain ⟨hG', _, e'⟩ := hP
  have hdur := (exec_ni2 LE e epi_low e' (lowEq_good D d _ hG hG').2).1
  have hmono := exec_mono e
  have ht' : t' = T + Te D q := by unfold Te; omega
  rw [ht'] at e
  refine ⟨d', e, ?_⟩
  rw [hout]
  apply allList_eq
  · exact hK
  · exact hfr
  · exact hsl
  · intro i a
    have hx : (i : ℕ) * D.K + a < n * D.K := by
      have : (i : ℕ) * D.K + D.K ≤ n * D.K := by have := i.isLt; nlinarith
      have := a.isLt; omega
    rw [hG.2.1 _ hx, vecsX_eq]
theorem Te_le (hB : Big D < modQ q n) : Te D q ≤ EpiB n (2 * n) D.K := by
  by_cases hex : ∃ p, EpiOK D q p
  · have hP : EpiOK D q (epiP D q) := by
      unfold epiP; rw [dif_pos hex]; exact Classical.choose_spec hex
    obtain ⟨hG, hK, e⟩ := hP
    have := ((spec_epi_good D q hB (epiP D q).2 _ hK) _ _ ⟨hG, rfl⟩).2 _ _ e
    unfold Te; omega
  · unfold Te epiP; rw [dif_neg hex]; simp
end Main2
end SMP
end MaoLowDegree.Counterexample
open Classical
noncomputable section
set_option autoImplicit false
namespace MaoLowDegree.Counterexample
namespace SMP
open DSL BitInstr
theorem mainProg_wf (r : ℕ) : (mainProg r).WF := by
  simp [Stmt.WF, mainProg, prologue, readN, readM, readK, mkConsts, VEC, VI, KR, KJ, VK, body, DRAW,
    CHECK, BI, BJ, epilogue, E1, E2, EI, EJ, EU, EV, EA, rep, lst, isBasic]
section Main3
variable {r n : ℕ} (D : TData r n) (q : ℕ)
theorem F1_main (hB : Big D < modQ q n) :
    F1 (mkProgram q (mainProg r)) n (unaryInput n) (enc D) (t0 D q) (DD D q) (Te D q + 2)
      (offF D) accB (outvB D.vecs) := by
  intro ω j hrej hacc
  obtain ⟨dF, eL, hgF, m, hmF⟩ := loop_run D q hB ω j hrej hacc j 0 (by simp) (d1 D q)
    (good_d1 D q hB) (d1_39 D q hB)
  have hK : KInj (valB (2 * n)) (keysF dF.mem n (2 * n)) := by
    have := hacc
    simp only [accB, decide_eq_true_eq] at this
    rw [keys_bits D q ω j m, ← hmF] at this
    exact this
  obtain ⟨dE, eE, hout⟩ := epi_run D q hB ω (t0 D q + (j + 1) * DD D q + 1) dF hgF hK
  have eP := proP_exec D q hB ω
  have eI := Exec.ins (M := modQ q n) (input := unaryInput n) (advice := enc D) (coins := ω)
    (constant 39 1) (proP D q).1 (proP D q).2
  rw [d1_eq] at eI
  rw [zero_mul, add_zero] at eL
  have eAll : Exec (modQ q n) (unaryInput n) (enc D) ω (mainProg r) 0 DState.init
      (t0 D q + (j + 1) * DD D q + 1 + Te D q) dE :=
    Exec.seq eP (Exec.seq eI (Exec.seq eL eE))
  obtain ⟨hh, ho, hnh⟩ := tl_dsl_top q (mainProg r) (mainProg_wf r) n (unaryInput n) (enc D) ω _ dE
    eAll
  have ht : t0 D q + (j + 1) * DD D q + (Te D q + 2) = t0 D q + (j + 1) * DD D q + 1 + Te D q + 1 := by
    omega
  refine ⟨by rw [ht]; exact hh, ?_, ?_⟩
  · rw [ht, ho, hout, outvB, keys_bits D q ω j m, edges_bits D q ω j m, ← hmF]
  · exact hnh _ (by omega)
end Main3
end SMP
end MaoLowDegree.Counterexample
open Classical
open scoped ENNReal
noncomputable section
set_option autoImplicit false
namespace MaoLowDegree.Counterexample
namespace SMP
open DSL BitInstr
section Main4
variable {r n : ℕ} (D : TData r n) (q : ℕ)
def TotB : ℕ := (ProB D + 1) + 2 * (BodyB n (2 * n) (ndv D) + 2) + (EpiB n (2 * n) D.K + 2)
theorem instance_main (hB : Big D < modQ q n) :
    (∀ Y : Graph n, outputMass (mkProgram q (mainProg r)) n (unaryInput n) (enc D) (graphBits Y) =
      vecLaw D.vecs Y) ∧
    expectedSteps (mkProgram q (mainProg r)) n (unaryInput n) (enc D) ≤ ((TotB D : ℕ) : ℝ≥0∞) := by
  have hF := F1_main D q hB
  have hD : 1 ≤ DD D q := by unfold DD; omega
  have hTp : 1 ≤ Te D q + 2 := by omega
  have hoff := offF_inj D
  have hoffD := offF_lt D q hB
  have hacc := acc_bound (n := n) (kk := 2 * n) (K := D.K) (two_sq_le_four_pow n)
  have hrm := rejection_main (ι := ιT n (2 * n) D.K) (A := mkProgram q (mainProg r)) (n := n)
    (inp := unaryInput n) (adv := enc D) (t0 := t0 D q) (D := DD D q) (Tp := Te D q + 2)
    (off := offF D) (acc := accB) (outv := outvB D.vecs) hF hD hTp hoff hoffD (by convert hacc)
  refine ⟨fun Y => by rw [hrm.1]; convert law_glue D.vecs (two_sq_le_four_pow n) Y, ?_⟩
  refine hrm.2.trans ?_
  gcongr
  have h1 := (proP_spec D q hB).2.2
  have h2 := (bodyP_spec D q hB).2.2
  have h3 := Te_le D q hB
  unfold TotB DD Db
  unfold t0 at h2 ⊢
  omega
end Main4
end SMP
end MaoLowDegree.Counterexample
open Classical
noncomputable section
set_option autoImplicit false
namespace MaoLowDegree.Counterexample
namespace SMP
open DSL
section Main5
variable {r n : ℕ} (D : TData r n)
theorem TotB_le (N : ℕ) (hn : n ≤ N) (hm : D.m ≤ N) (hK : D.K ≤ N) (hmr : D.m ^ r ≤ N)
    (hr : r ≤ N) (hK1 : D.K - 1 ≤ N) :
    TotB D ≤ ((((3 + (N * (3 + 2) + 1)) + ((3 + (N * (3 + 2) + 1)) + ((3 + ((N * (3 + 2) + 1) + 2)) + ((7 + ((N * (1 + 1 + 2) + 1) + (1 + ((N * (1 + 1 + 2) + 1) + (2 + ((2 * N * (1 + 1 + 2) + 1) + (2 + ((N * (1 + 1 + 2) + 1) + (3 + ((N * (1 + 1 + 2) + 1) + (6 + (N * (1 + (N * (1 + 1 + 2) + 1) + 1 + 2) + 1)))))))))))) + (3 + (N * ((5 + (N * ((3 + (N * ((4 + ((N + 1) * (6 + 1 + 2) + 1)) + 1 + 2) + 1 + 4)) + 1 + 2) + 1 + (2 + (N * ((3 + ((N * (6 + 1 + 2) + 1) + 2)) + 1 + 2) + 1)))) + 1 + 2) + 1)))))) + 1) + 2 * ((2 + ((N * (2 * N) + N * N) * (3 + 1 + 2) + 1) + (3 + (N * ((2 + (N * ((4 + ((2 * N) * (7 + 1 + 2) + 1 + 2)) + 1 + 2) + 1 + 1)) + 1 + 2) + 1 + 1))) + 2) + (((3 + (N * ((3 + (N * ((4 + ((2 * N) * (8 + 1 + 2) + 1 + 2)) + 1 + 2) + 1 + (2 + (N * (1 + 1 + 2) + 1 + (5 + (N * (4 + 1 + 2) + 1 + 1)))))) + 1 + 2) + 1)) + (3 + (N * ((3 + (N * ((6 + (N * (9 + (N * (11 + 1 + 2) + 1 + 3) + 1 + 2) + 1 + 2)) + 1 + 2) + 1 + 1)) + 1 + 2) + 1))) + 2)) := by
  unfold TotB ProB CSB VIB KRB VKB BodyB CKB BIB BJB ndv EpiB E1B EIB EJB E2B EUB EVB
  gcongr
theorem rhs_le (N : ℕ) (hN : 1 ≤ N) :
    ((((3 + (N * (3 + 2) + 1)) + ((3 + (N * (3 + 2) + 1)) + ((3 + ((N * (3 + 2) + 1) + 2)) + ((7 + ((N * (1 + 1 + 2) + 1) + (1 + ((N * (1 + 1 + 2) + 1) + (2 + ((2 * N * (1 + 1 + 2) + 1) + (2 + ((N * (1 + 1 + 2) + 1) + (3 + ((N * (1 + 1 + 2) + 1) + (6 + (N * (1 + (N * (1 + 1 + 2) + 1) + 1 + 2) + 1)))))))))))) + (3 + (N * ((5 + (N * ((3 + (N * ((4 + ((N + 1) * (6 + 1 + 2) + 1)) + 1 + 2) + 1 + 4)) + 1 + 2) + 1 + (2 + (N * ((3 + ((N * (6 + 1 + 2) + 1) + 2)) + 1 + 2) + 1)))) + 1 + 2) + 1)))))) + 1) + 2 * ((2 + ((N * (2 * N) + N * N) * (3 + 1 + 2) + 1) + (3 + (N * ((2 + (N * ((4 + ((2 * N) * (7 + 1 + 2) + 1 + 2)) + 1 + 2) + 1 + 1)) + 1 + 2) + 1 + 1))) + 2) + (((3 + (N * ((3 + (N * ((4 + ((2 * N) * (8 + 1 + 2) + 1 + 2)) + 1 + 2) + 1 + (2 + (N * (1 + 1 + 2) + 1 + (5 + (N * (4 + 1 + 2) + 1 + 1)))))) + 1 + 2) + 1)) + (3 + (N * ((3 + (N * ((6 + (N * (9 + (N * (11 + 1 + 2) + 1 + 3) + 1 + 2) + 1 + 2)) + 1 + 2) + 1 + 1)) + 1 + 2) + 1))) + 2)) ≤ 411 * N ^ 4 := by
  have p1 : N ≤ N ^ 4 := by
    calc N = N ^ 1 := (pow_one N).symm
      _ ≤ N ^ 4 := Nat.pow_le_pow_right hN (by norm_num)
  have p2 : N ^ 2 ≤ N ^ 4 := Nat.pow_le_pow_right hN (by norm_num)
  have p3 : N ^ 3 ≤ N ^ 4 := Nat.pow_le_pow_right hN (by norm_num)
  have p0 : 1 ≤ N ^ 4 := Nat.one_le_pow _ _ hN
  ring_nf
  omega
end Main5
end SMP
end MaoLowDegree.Counterexample
open Classical
open scoped ENNReal
noncomputable section
set_option autoImplicit false
namespace MaoLowDegree.Counterexample
namespace SMP
open DSL
theorem modQ_ge (q n : ℕ) : (n + 2) ^ q ≤ modQ q n := by
  unfold modQ
  rw [Nat.mul_comm, pow_mul]
  exact Nat.pow_le_pow_left (le_of_lt Nat.lt_log2_self) q
theorem big_lt {r n : ℕ} (D : TData r n) (hm : D.m ≤ n + 1) (hK : D.K ≤ (n + 1) ^ r) :
    Big D < modQ (6 * (r + 1) + 10) n := by
  set A := n + 1 with hA
  set P := A ^ r with hP
  have hA1 : 1 ≤ A := by omega
  have hP1 : 1 ≤ P := Nat.one_le_pow _ _ hA1
  have hmr : D.m ^ r ≤ P := Nat.pow_le_pow_left hm r
  set W := (r + 1) * (A * A) * (P * P) with hW
  have hAA : A * A ≤ W := by
    calc A * A = 1 * (A * A) * 1 := by ring
      _ ≤ (r + 1) * (A * A) * (P * P) := by gcongr <;> nlinarith
  have hPP : P * P ≤ W := by
    calc P * P = 1 * 1 * (P * P) := by ring
      _ ≤ (r + 1) * (A * A) * (P * P) := by gcongr <;> nlinarith
  have hAP : A * P ≤ W := by
    calc A * P ≤ A * A * (P * P) := Nat.mul_le_mul (Nat.le_mul_self A) (Nat.le_mul_self P)
      _ = 1 * (A * A * (P * P)) := by ring
      _ ≤ (r + 1) * (A * A * (P * P)) := Nat.mul_le_mul_right _ (by omega)
      _ = W := by rw [hW]; ring
  have hPP1 : 1 ≤ P * P := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hrA : (r + 1) * (A * A) ≤ W := Nat.le_mul_of_pos_right _ hPP1
  have hAA1 : 1 ≤ A * A := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hW1 : 1 ≤ W := le_trans hAA1 hAA
  have t1 : n * n ≤ W := le_trans (Nat.mul_le_mul (by omega) (by omega)) hAA
  have t2 : D.K * D.K ≤ W := le_trans (Nat.mul_le_mul hK hK) hPP
  have t3 : n * D.K ≤ W := le_trans (Nat.mul_le_mul (by omega) hK) hAP
  have t4 : n * (r * D.m) ≤ W := by
    calc n * (r * D.m) ≤ A * ((r + 1) * A) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) hm)
      _ = (r + 1) * (A * A) := by ring
      _ ≤ W := hrA
  have t5 : D.K * D.m ^ r ≤ W := le_trans (Nat.mul_le_mul hK hmr) hPP
  have t6 : r + 1 ≤ W := le_trans (Nat.le_mul_of_pos_right _ hAA1) hrA
  have t7 : n ≤ W := le_trans (le_trans (show n ≤ A by omega) (Nat.le_mul_self A)) hAA
  have hBig : Big D ≤ 1024 * W - 1 := by
    unfold Big
    have : D.m ≤ W := le_trans (le_trans hm (Nat.le_mul_self A)) hAA
    have : D.K ≤ W := le_trans hK (le_trans (Nat.le_mul_self P) hPP)
    have : D.m ^ r ≤ W := le_trans hmr (le_trans (Nat.le_mul_self P) hPP)
    omega
  have h2 : 1024 * W ≤ (n + 2) ^ (6 * (r + 1) + 10) := by
    have e : (n + 2) ^ (6 * (r + 1) + 10) =
        (n + 2) ^ 10 * ((n + 2) ^ (4 * (r + 1)) * ((n + 2) ^ 2 * ((n + 2) ^ r) ^ 2)) := by
      rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]; congr 1; ring
    rw [e, hW]
    have a1 : 1024 ≤ (n + 2) ^ 10 := by
      calc 1024 = 2 ^ 10 := by norm_num
        _ ≤ (n + 2) ^ 10 := Nat.pow_le_pow_left (by omega) 10
    have a2 : r + 1 ≤ (n + 2) ^ (4 * (r + 1)) := by
      calc r + 1 ≤ 2 ^ (r + 1) := le_of_lt Nat.lt_two_pow_self
        _ ≤ 2 ^ (4 * (r + 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ ≤ (n + 2) ^ (4 * (r + 1)) := Nat.pow_le_pow_left (by omega) _
    have a3 : A * A ≤ (n + 2) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
    have a4 : P * P ≤ ((n + 2) ^ r) ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) r) (Nat.pow_le_pow_left (by omega) r)
    calc 1024 * ((r + 1) * (A * A) * (P * P)) = 1024 * ((r + 1) * ((A * A) * (P * P))) := by ring
      _ ≤ (n + 2) ^ 10 * ((n + 2) ^ (4 * (r + 1)) * ((n + 2) ^ 2 * ((n + 2) ^ r) ^ 2)) := by
        gcongr
  have := modQ_ge (6 * (r + 1) + 10) n
  omega
theorem time_bound {r n : ℕ} (D : TData r n) (hm : D.m ≤ n + 1) (hK : D.K ≤ (n + 1) ^ r) :
    TotB D ≤ 411 * (r + 1) ^ 4 * (n + 1) ^ (4 * (r + 1)) := by
  set N := (r + 1) * (n + 1) ^ (r + 1) with hN
  have hA : 1 ≤ (n + 1) ^ r := Nat.one_le_pow _ _ (by omega)
  have hP : (n + 1) ^ (r + 1) = (n + 1) ^ r * (n + 1) := pow_succ _ _
  have hX1 : (n + 1) ^ r ≤ (n + 1) ^ r * (n + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hX2 : n + 1 ≤ (n + 1) ^ r * (n + 1) := Nat.le_mul_of_pos_left _ hA
  have hX3 : (n + 1) ^ r * (n + 1) ≤ (r + 1) * ((n + 1) ^ r * (n + 1)) :=
    Nat.le_mul_of_pos_left _ (by omega)
  have hNP : (n + 1) ^ r ≤ N := by rw [hN, hP]; omega
  have hNA : n + 1 ≤ N := by rw [hN, hP]; omega
  have hNr : r ≤ N := by
    rw [hN, hP]
    have : r + 1 ≤ (r + 1) * ((n + 1) ^ r * (n + 1)) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hmr : D.m ^ r ≤ (n + 1) ^ r := Nat.pow_le_pow_left hm r
  have h1 := TotB_le D N (by omega) (by omega) (by omega) (by omega) hNr (by omega)
  have h2 := rhs_le N (by omega)
  have e : 411 * N ^ 4 = 411 * (r + 1) ^ 4 * (n + 1) ^ (4 * (r + 1)) := by
    rw [hN, mul_pow, ← pow_mul]; ring
  omega
end SMP
end MaoLowDegree.Counterexample
open MaoLowDegree.Counterexample in
theorem solution (r : ℕ) (hr : 1 ≤ r) :
    ∃ S : BitProgram, 0 < S.wordFactor ∧ ∃ enc : (n : ℕ) → TData r n → List Bool,
      (∃ C : ℕ, ∀ n : ℕ, ∀ D : TData r n,
        (enc n D).length ≤ C * (n * D.m + D.K * D.m ^ r + D.K + D.m + 1)) ∧
      (∃ C p : ℕ, 0 < C ∧ ∀ n : ℕ, ∀ D : TData r n, D.m ≤ n + 1 → D.K ≤ (n + 1) ^ r →
        expectedSteps S n (unaryInput n) (enc n D) ≤ ((C * (n + 1) ^ p : ℕ) : ℝ≥0∞)) ∧
      ∀ n : ℕ, ∀ D : TData r n, D.m ≤ n + 1 → D.K ≤ (n + 1) ^ r → ∀ Y : Graph n,
        outputMass S n (unaryInput n) (enc n D) (graphBits Y) = vecLaw D.vecs Y := by
  refine ⟨DSL.mkProgram (6 * (r + 1) + 10) (SMP.mainProg r), by simp [DSL.mkProgram],
    fun n D => SMP.enc D, ⟨r + 2, fun n D => ?_⟩,
    ⟨411 * (r + 1) ^ 4, 4 * (r + 1), by positivity, fun n D hm hK => ?_⟩,
    fun n D hm hK Y => (SMP.instance_main D _ (SMP.big_lt D hm hK)).1 Y⟩
  · rw [SMP.enc_length]
    have e1 : n * (r * D.m) = r * (n * D.m) := by ring
    have e2 : (r + 2) * (n * D.m + D.K * D.m ^ r + D.K + D.m + 1) = r * (n * D.m) + 2 * (n * D.m) +
        (r + 2) * (D.K * D.m ^ r) + (r + 2) * D.K + (r + 2) * D.m + (r + 2) := by ring
    have h1 : D.K * D.m ^ r ≤ (r + 2) * (D.K * D.m ^ r) := Nat.le_mul_of_pos_left _ (by omega)
    have h2 : D.K ≤ (r + 2) * D.K := Nat.le_mul_of_pos_left _ (by omega)
    have h3 : D.m ≤ (r + 2) * D.m := Nat.le_mul_of_pos_left _ (by omega)
    omega
  · refine (SMP.instance_main D _ (SMP.big_lt D hm hK)).2.trans ?_
    exact_mod_cast SMP.time_bound D hm hK
