-- Prove2me | Definitions.hex_bd.hex_96.Def_WSR_PPRE1
-- name    : WSR_PPRE1
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T22:51:35.60281+00:00
-- url     : https://prove2.me/theorems/bd963a85-127f-521e-bf5b-79ba373d6b82
-- title:
--   Two-master roommates program verification unit WSR_PPRE1
-- statement:
--   Verification unit of the formalized decision-and-construction program for Theorem 1.1 (weakly stable roommates with two master lists and personal caps).
--
--   The unit contains `Light`-language procedure bodies together with their Hoare-style correctness and step-budget proofs against the frozen specifications of the library unit `WSR_Base`: the kernel decision procedures (Appendix A), the explicit batch test and successor enumeration (Appendix B), the layered reachability sweep of the batch graph, the dense compression of an embedded residual instance, and the self-reduction loop that constructs a solution.
--
--   This unit is a support library for the main theorem; it states no new open problem.
-- source:
--   STOC 2027 #225 (Weakly stable roommates with two master lists), Theorem 1.1 / B.1, Appendices A-B

import Definitions.hex_bb.hex_cc.Def_WSR_Base
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace WSR.PRE
open Light
def evs : Expr → List ℕ
  | .const _ => []
  | .var x => [x]
  | .op _ a b => evs a ++ evs b
  | .load a => evs a
def cvs : Cond → List ℕ
  | .lt a b => evs a ++ evs b
  | .eq a b => evs a ++ evs b
theorem evs_congr {σ σ' : State} (hm : σ.mem = σ'.mem) :
    ∀ (e : Expr), (∀ k ∈ evs e, σ.loc k = σ'.loc k) → e.val σ = e.val σ'
  | .const _, _ => rfl
  | .var x, h => by simpa [evs] using h x (by simp [evs])
  | .op o a b, h => by
      simp only [Expr.val]
      rw [evs_congr hm a (fun k hk => h k (by simp [evs, hk])),
        evs_congr hm b (fun k hk => h k (by simp [evs, hk]))]
  | .load a, h => by
      simp only [Expr.val]
      rw [evs_congr hm a (fun k hk => h k (by simpa [evs] using hk)), hm]
theorem esafe_congr {lim : Limits} {σ σ' : State} (hm : σ.mem = σ'.mem) :
    ∀ (e : Expr), (∀ k ∈ evs e, σ.loc k = σ'.loc k) → (e.Safe lim σ ↔ e.Safe lim σ')
  | .const _, _ => Iff.rfl
  | .var _, _ => Iff.rfl
  | .op o a b, h => by
      have ha : ∀ k ∈ evs a, σ.loc k = σ'.loc k := fun k hk => h k (by simp [evs, hk])
      have hb : ∀ k ∈ evs b, σ.loc k = σ'.loc k := fun k hk => h k (by simp [evs, hk])
      simp only [Expr.Safe]
      rw [esafe_congr hm a ha, esafe_congr hm b hb, evs_congr hm a ha, evs_congr hm b hb]
  | .load a, h => by
      have ha : ∀ k ∈ evs a, σ.loc k = σ'.loc k := fun k hk => h k (by simpa [evs] using hk)
      simp only [Expr.Safe]
      rw [esafe_congr hm a ha, evs_congr hm a ha]
theorem cholds_congr {σ σ' : State} (hm : σ.mem = σ'.mem) (c : Cond)
    (h : ∀ k ∈ cvs c, σ.loc k = σ'.loc k) : (c.Holds σ ↔ c.Holds σ') := by
  cases c with
  | lt a b =>
    simp only [Cond.Holds]
    rw [evs_congr hm a (fun k hk => h k (by simp [cvs, hk])),
      evs_congr hm b (fun k hk => h k (by simp [cvs, hk]))]
  | eq a b =>
    simp only [Cond.Holds]
    rw [evs_congr hm a (fun k hk => h k (by simp [cvs, hk])),
      evs_congr hm b (fun k hk => h k (by simp [cvs, hk]))]
theorem csafe_congr {lim : Limits} {σ σ' : State} (hm : σ.mem = σ'.mem) (c : Cond)
    (h : ∀ k ∈ cvs c, σ.loc k = σ'.loc k) : (c.Safe lim σ ↔ c.Safe lim σ') := by
  cases c with
  | lt a b =>
    simp only [Cond.Safe]
    rw [esafe_congr hm a (fun k hk => h k (by simp [cvs, hk])),
      esafe_congr hm b (fun k hk => h k (by simp [cvs, hk]))]
  | eq a b =>
    simp only [Cond.Safe]
    rw [esafe_congr hm a (fun k hk => h k (by simp [cvs, hk])),
      esafe_congr hm b (fun k hk => h k (by simp [cvs, hk]))]
inductive BF where
  | atom (c : Cond)
  | and (p q : BF)
  | or (p q : BF)
  | not (p : BF)
def BF.Holds (σ : State) : BF → Prop
  | .atom c => c.Holds σ
  | .and p q => p.Holds σ ∧ q.Holds σ
  | .or p q => p.Holds σ ∨ q.Holds σ
  | .not p => ¬ p.Holds σ
def BF.Safe (lim : Limits) (σ : State) : BF → Prop
  | .atom c => c.Safe lim σ
  | .and p q => p.Safe lim σ ∧ q.Safe lim σ
  | .or p q => p.Safe lim σ ∧ q.Safe lim σ
  | .not p => p.Safe lim σ
def BF.vs : BF → List ℕ
  | .atom c => cvs c
  | .and p q => p.vs ++ q.vs
  | .or p q => p.vs ++ q.vs
  | .not p => p.vs
def BF.cost : BF → ℕ
  | .atom c => c.cost + 3
  | .and p q => p.cost + q.cost + 4
  | .or p q => p.cost + q.cost + 4
  | .not p => p.cost + 4
def BF.code (t : ℕ) : BF → Stmt
  | .atom c => .ite c (.set t (.const 1)) (.set t (.const 0))
  | .and p q => .seq (p.code t) (.ite (.eq (.var t) (.const 1)) (q.code t) .skip)
  | .or p q => .seq (p.code t) (.ite (.eq (.var t) (.const 1)) .skip (q.code t))
  | .not p => .seq (p.code t) (.set t (.op .sub (.const 1) (.var t)))
theorem BF.holds_congr {σ σ' : State} (hm : σ.mem = σ'.mem) :
    ∀ (p : BF), (∀ k ∈ p.vs, σ.loc k = σ'.loc k) → (p.Holds σ ↔ p.Holds σ')
  | .atom c, h => cholds_congr hm c h
  | .and p q, h => by
      simp only [BF.Holds]
      rw [BF.holds_congr hm p (fun k hk => h k (by simp [BF.vs, hk])),
        BF.holds_congr hm q (fun k hk => h k (by simp [BF.vs, hk]))]
  | .or p q, h => by
      simp only [BF.Holds]
      rw [BF.holds_congr hm p (fun k hk => h k (by simp [BF.vs, hk])),
        BF.holds_congr hm q (fun k hk => h k (by simp [BF.vs, hk]))]
  | .not p, h => by
      simp only [BF.Holds]
      rw [BF.holds_congr hm p (fun k hk => h k (by simpa [BF.vs] using hk))]
theorem BF.safe_congr {lim : Limits} {σ σ' : State} (hm : σ.mem = σ'.mem) :
    ∀ (p : BF), (∀ k ∈ p.vs, σ.loc k = σ'.loc k) → (p.Safe lim σ ↔ p.Safe lim σ')
  | .atom c, h => csafe_congr hm c h
  | .and p q, h => by
      simp only [BF.Safe]
      rw [BF.safe_congr hm p (fun k hk => h k (by simp [BF.vs, hk])),
        BF.safe_congr hm q (fun k hk => h k (by simp [BF.vs, hk]))]
  | .or p q, h => by
      simp only [BF.Safe]
      rw [BF.safe_congr hm p (fun k hk => h k (by simp [BF.vs, hk])),
        BF.safe_congr hm q (fun k hk => h k (by simp [BF.vs, hk]))]
  | .not p, h => by
      simp only [BF.Safe]
      rw [BF.safe_congr hm p (fun k hk => h k (by simpa [BF.vs] using hk))]
noncomputable def bval (p : Prop) : ℤ := @ite _ p (Classical.dec p) 1 0
theorem bval_pos {p : Prop} (h : p) : bval p = 1 := by simp [bval, h]
theorem bval_neg {p : Prop} (h : ¬ p) : bval p = 0 := by simp [bval, h]
theorem bval_eq_one {p : Prop} : bval p = 1 ↔ p := by
  by_cases h : p <;> simp [bval, h]
theorem bval_eq_zero {p : Prop} : bval p = 0 ↔ ¬ p := by
  by_cases h : p <;> simp [bval, h]
noncomputable def cl0 (p : Prop) (a : ℤ) : ℤ := @ite _ p (Classical.dec p) a 0
theorem cl0_pos {p : Prop} (h : p) (a : ℤ) : cl0 p a = a := by simp [cl0, h]
theorem cl0_neg {p : Prop} (h : ¬ p) (a : ℤ) : cl0 p a = 0 := by simp [cl0, h]
theorem cl0_cl0 (p q : Prop) (a : ℤ) : cl0 q (cl0 p a) = cl0 (p ∧ q) a := by
  by_cases hp : p <;> by_cases hq : q <;> simp [cl0, hp, hq]
theorem cl0_congr {p q : Prop} (h : p ↔ q) (a : ℤ) : cl0 p a = cl0 q a := by
  by_cases hp : p
  · rw [cl0_pos hp, cl0_pos (h.1 hp)]
  · rw [cl0_neg hp, cl0_neg (fun hq => hp (h.2 hq))]
theorem setv_setv (σ : State) (x : ℕ) (a b : ℤ) : (σ.setv x a).setv x b = σ.setv x b := by
  cases σ; simp [State.setv, Function.update_idem]
theorem State.ext' {σ σ' : State} (hl : σ.loc = σ'.loc) (hm : σ.mem = σ'.mem) : σ = σ' := by
  cases σ; cases σ'; simp_all
section
variable {lim : Limits} {P : Program} {d : ℕ}
theorem BF.code_ends (t : ℕ) (hw : (1 : ℤ) ≤ lim.word) :
    ∀ (p : BF) (σ : State), t ∉ p.vs → p.Safe lim σ →
      Ends lim P d (p.code t) σ p.cost (fun σ' => σ' = σ.setv t (bval (p.Holds σ)))
  | .atom c, σ, _, hs => by
      simp only [BF.code, BF.cost]
      refine Ends.mono (Ends.ite' (T := 2) hs ?_ ?_) (by omega) (fun _ h => h)
      · intro hc
        refine Ends.setL (by simpa using hw) (by simp) ?_
        simp [bval_pos (show BF.Holds σ (.atom c) from hc)]
      · intro hc
        refine Ends.setL (by simp; linarith) (by simp) ?_
        simp [bval_neg (show ¬ BF.Holds σ (.atom c) from hc)]
  | .and p q, σ, ht, hs => by
      have htp : t ∉ p.vs := fun h => ht (by simp [BF.vs, h])
      have htq : t ∉ q.vs := fun h => ht (by simp [BF.vs, h])
      simp only [BF.code, BF.cost, BF.Safe] at hs ⊢
      have e : p.cost + q.cost + 4 = p.cost + (3 + 1 + q.cost) := by omega
      rw [e]
      refine Ends.seq' (Ends.mono (BF.code_ends t hw p σ htp hs.1) le_rfl ?_)
      rintro σ' rfl
      have hcongr : ∀ (a : ℤ), ∀ k ∈ q.vs, (σ.setv t a).loc k = σ.loc k := by
        intro a k hk
        have : k ≠ t := fun h => htq (h ▸ hk)
        simp [this]
      refine Ends.ite' (by simpa using hw) ?_ ?_
      · intro hc
        have h1 : bval (p.Holds σ) = 1 := by simpa using hc
        have hp : p.Holds σ := bval_eq_one.1 h1
        have hsq : q.Safe lim (σ.setv t (bval (p.Holds σ))) :=
          (BF.safe_congr (σ := σ.setv t (bval (p.Holds σ))) (σ' := σ) rfl q (hcongr _)).2 hs.2
        refine Ends.mono (BF.code_ends t hw q _ htq hsq) le_rfl ?_
        rintro σ'' rfl
        rw [setv_setv]
        congr 1
        have := BF.holds_congr (σ := σ.setv t (bval (p.Holds σ))) (σ' := σ) rfl q (hcongr _)
        simp only [BF.Holds]
        rw [this]
        by_cases hq : q.Holds σ
        · rw [bval_pos hq, bval_pos ⟨hp, hq⟩]
        · rw [bval_neg hq, bval_neg (fun h => hq h.2)]
      · intro hc
        have h1 : bval (p.Holds σ) ≠ 1 := by simpa using hc
        have hp : ¬ p.Holds σ := fun h => h1 (bval_pos h)
        refine Ends.skip' ?_
        rw [bval_neg hp]
        simp only [BF.Holds]
        rw [bval_neg (fun h => hp h.1)]
  | .or p q, σ, ht, hs => by
      have htp : t ∉ p.vs := fun h => ht (by simp [BF.vs, h])
      have htq : t ∉ q.vs := fun h => ht (by simp [BF.vs, h])
      simp only [BF.code, BF.cost, BF.Safe] at hs ⊢
      have e : p.cost + q.cost + 4 = p.cost + (3 + 1 + q.cost) := by omega
      rw [e]
      refine Ends.seq' (Ends.mono (BF.code_ends t hw p σ htp hs.1) le_rfl ?_)
      rintro σ' rfl
      have hcongr : ∀ (a : ℤ), ∀ k ∈ q.vs, (σ.setv t a).loc k = σ.loc k := by
        intro a k hk
        have : k ≠ t := fun h => htq (h ▸ hk)
        simp [this]
      refine Ends.ite' (by simpa using hw) ?_ ?_
      · intro hc
        have h1 : bval (p.Holds σ) = 1 := by simpa using hc
        have hp : p.Holds σ := bval_eq_one.1 h1
        refine Ends.skip' ?_
        rw [h1]
        simp only [BF.Holds]
        rw [bval_pos (Or.inl hp)]
      · intro hc
        have h1 : bval (p.Holds σ) ≠ 1 := by simpa using hc
        have hp : ¬ p.Holds σ := fun h => h1 (bval_pos h)
        have hsq : q.Safe lim (σ.setv t (bval (p.Holds σ))) :=
          (BF.safe_congr (σ := σ.setv t (bval (p.Holds σ))) (σ' := σ) rfl q (hcongr _)).2 hs.2
        refine Ends.mono (BF.code_ends t hw q _ htq hsq) le_rfl ?_
        rintro σ'' rfl
        rw [setv_setv]
        congr 1
        have := BF.holds_congr (σ := σ.setv t (bval (p.Holds σ))) (σ' := σ) rfl q (hcongr _)
        simp only [BF.Holds]
        rw [this]
        by_cases hq : q.Holds σ
        · rw [bval_pos hq, bval_pos (Or.inr hq)]
        · rw [bval_neg hq, bval_neg (fun h => h.elim hp hq)]
  | .not p, σ, ht, hs => by
      have htp : t ∉ p.vs := by simpa [BF.vs] using ht
      simp only [BF.code, BF.cost, BF.Safe] at hs ⊢
      have e : p.cost + 4 = p.cost + 4 := rfl
      refine Ends.mono (Ends.seq' (T₂ := 4) (Ends.mono (BF.code_ends t hw p σ htp hs) le_rfl ?_))
        (by omega) (fun _ h => h)
      rintro σ' rfl
      refine Ends.setL ?_ (by simp) ?_
      · simp only [Expr.Safe, Op.eval, Expr.val]
        refine ⟨by simpa using hw, trivial, ?_⟩
        by_cases hp : p.Holds σ
        · simp [bval_pos hp]; linarith
        · simp [bval_neg hp]; linarith
      · rw [setv_setv]
        congr 1
        simp only [BF.Holds]
        by_cases hp : p.Holds σ
        · simp [bval_pos hp, bval_neg (not_not_intro hp)]
        · simp [bval_neg hp, bval_pos hp]
def FChk (lim : Limits) (P : Program) (d : ℕ) (W : ℕ → Prop) (r : ℕ) (S : Stmt)
    (φ ψ : State → Prop) (c : ℕ) : Prop :=
  ∀ σ, ψ σ → Ends lim P d S σ c (fun σ' => σ'.mem = σ.mem ∧ (∀ k, ¬ W k → σ'.loc k = σ.loc k) ∧
    σ'.loc r = cl0 (φ σ) (σ.loc r))
def InvW (A : ℕ → Prop) (φ : State → Prop) : Prop :=
  ∀ σ σ', σ.mem = σ'.mem → (∀ k, ¬ A k → σ.loc k = σ'.loc k) → (φ σ ↔ φ σ')
theorem FChk.weaken {W W' : ℕ → Prop} {r : ℕ} {S : Stmt} {φ ψ : State → Prop} {c c' : ℕ}
    (h : FChk lim P d W r S φ ψ c) (hW : ∀ k, W k → W' k) (hc : c ≤ c') :
    FChk lim P d W' r S φ ψ c' := by
  intro σ hψ
  refine Ends.mono (h σ hψ) hc ?_
  rintro σ' ⟨h1, h2, h3⟩
  exact ⟨h1, fun k hk => h2 k (fun hw => hk (hW k hw)), h3⟩
theorem FChk.pre {W : ℕ → Prop} {r : ℕ} {S : Stmt} {φ φ' ψ ψ' : State → Prop} {c : ℕ}
    (h : FChk lim P d W r S φ ψ c) (hψ : ∀ σ, ψ' σ → ψ σ) (hφ : ∀ σ, ψ' σ → (φ σ ↔ φ' σ)) :
    FChk lim P d W r S φ' ψ' c := by
  intro σ hs
  refine Ends.mono (h σ (hψ σ hs)) le_rfl ?_
  rintro σ' ⟨h1, h2, h3⟩
  exact ⟨h1, h2, by rw [h3, cl0_congr (hφ σ hs)]⟩
def chkS (r t : ℕ) (p : BF) : Stmt :=
  .seq (p.code t) (.ite (.eq (.var t) (.const 0)) (.set r (.const 0)) .skip)
theorem chkS_fchk {W : ℕ → Prop} (r t : ℕ) (p : BF) (hr : W r) (htW : W t) (hrt : r ≠ t)
    (ht : t ∉ p.vs) :
    FChk lim P d W r (chkS r t p) p.Holds (fun σ => p.Safe lim σ ∧ (1 : ℤ) ≤ lim.word)
      (p.cost + 6) := by
  intro σ ⟨hs, hw⟩
  unfold chkS
  refine Ends.seq' (T₂ := 6) (Ends.mono (BF.code_ends t hw p σ ht hs) le_rfl ?_)
  rintro σ' rfl
  refine Ends.mono (Ends.ite' (T := 2) (by simp; linarith) ?_ ?_) (by simp) (fun _ h => h)
  · intro hc
    have h0 : bval (p.Holds σ) = 0 := by simpa using hc
    have hp : ¬ p.Holds σ := bval_eq_zero.1 h0
    refine Ends.setL (by simp; linarith) (by simp) ?_
    refine ⟨rfl, fun k hk => ?_, ?_⟩
    · have h1 : k ≠ r := fun h => hk (h ▸ hr)
      have h2 : k ≠ t := fun h => hk (h ▸ htW)
      simp [h1, h2]
    · simp [cl0_neg hp]
  · intro hc
    have h0 : bval (p.Holds σ) ≠ 0 := by simpa using hc
    have hp : p.Holds σ := by
      by_contra hp; exact h0 (bval_neg hp)
    refine Ends.skip' ⟨rfl, fun k hk => ?_, ?_⟩
    · have h2 : k ≠ t := fun h => hk (h ▸ htW)
      simp [h2]
    · simp [cl0_pos hp, hrt]
theorem FChk.seq {W : ℕ → Prop} {r : ℕ} {S₁ S₂ : Stmt} {φ₁ φ₂ ψ₁ ψ₂ : State → Prop} {c₁ c₂ : ℕ}
    (h₁ : FChk lim P d W r S₁ φ₁ ψ₁ c₁) (h₂ : FChk lim P d W r S₂ φ₂ ψ₂ c₂)
    (hφ : InvW W φ₂) (hψ : InvW W ψ₂) :
    FChk lim P d W r (.seq S₁ S₂) (fun σ => φ₁ σ ∧ φ₂ σ) (fun σ => ψ₁ σ ∧ ψ₂ σ) (c₁ + c₂) := by
  intro σ ⟨hs1, hs2⟩
  refine Ends.seq' (Ends.mono (h₁ σ hs1) le_rfl ?_)
  rintro σ' ⟨m1, l1, r1⟩
  have hψ2 : ψ₂ σ' := (hψ σ σ' m1.symm (fun k hk => (l1 k hk).symm)).1 hs2
  refine Ends.mono (h₂ σ' hψ2) le_rfl ?_
  rintro σ'' ⟨m2, l2, r2⟩
  refine ⟨m2.trans m1, fun k hk => (l2 k hk).trans (l1 k hk), ?_⟩
  rw [r2, r1, cl0_cl0]
  exact cl0_congr (and_congr Iff.rfl (hφ σ' σ m1 (fun k hk => l1 k hk))) _
def allS (x : ℕ) (S : Stmt) : Stmt := forL x (.const 0) (.var 0) S
theorem allS_fchk {W : ℕ → Prop} {r : ℕ} {S : Stmt} {φ ψ : State → Prop} {c : ℕ} (x N : ℕ)
    (h : FChk lim P d W r S φ ψ c) (hxW : ¬ W x) (hx0 : x ≠ 0) (h0W : ¬ W 0) (hrW : W r)
    (hφ : InvW W φ) (hψ : InvW W ψ) :
    FChk lim P d (fun k => W k ∨ k = x) r (allS x S)
      (fun σ => ∀ j < N, φ (σ.setv x j))
      (fun σ => σ.loc 0 = N ∧ (N : ℤ) + 1 ≤ lim.word ∧ ∀ j < N, ψ (σ.setv x j))
      (N * (8 + c) + 6) := by
  intro σ ⟨hN, hw, hs⟩
  have hrx : r ≠ x := fun h => hxW (h ▸ hrW)
  let I : ℕ → State → Prop := fun j σ' => σ'.mem = σ.mem ∧
    (∀ k, ¬ (W k ∨ k = x) → σ'.loc k = σ.loc k) ∧ σ'.loc x = j ∧
    σ'.loc r = cl0 (∀ j' < j, φ (σ.setv x j')) (σ.loc r)
  have agree : ∀ j σ', I j σ' → j < N → ∀ k, ¬ W k → σ'.loc k = (σ.setv x j).loc k := by
    intro j σ' hI hj k hk
    by_cases hkx : k = x
    · subst hkx; simp [hI.2.2.1]
    · simp [hkx, hI.2.1 k (by tauto)]
  have hw0 : (0 : ℤ) ≤ lim.word := by linarith
  refine Ends.forL' 0 N c I (by simpa using hw0) (by simp) (Nat.zero_le _) hw ?_ ?_ ?_ ?_ ?_
  · refine ⟨rfl, fun k hk => ?_, by simp, ?_⟩
    · have : k ≠ x := fun h => hk (Or.inr h)
      simp [this]
    · simp only [State.setv_loc, Function.update_of_ne hrx]
      rw [cl0_pos (fun j' hj' => absurd hj' (Nat.not_lt_zero _))]
  · intro j σ' _ _ hI
    refine ⟨hI.2.2.1, trivial, ?_⟩
    simp only [Expr.val]
    rw [hI.2.1 0 (by rintro (h | h); exact h0W h; exact hx0 h.symm), hN]
  · intro j σ' _ hj hI
    have hψ' : ψ σ' := (hψ (σ.setv x j) σ' (by simp [hI.1]) (fun k hk =>
      (agree j σ' hI hj k hk).symm)).1 (hs j hj)
    refine Ends.mono (h σ' hψ') le_rfl ?_
    rintro σ'' ⟨m2, l2, r2⟩
    have hx'' : σ''.loc x = j := by rw [l2 x hxW, hI.2.2.1]
    refine ⟨hx'', ?_, ?_, ?_, ?_⟩
    · simp [m2, hI.1]
    · intro k hk
      have hkx : k ≠ x := fun h => hk (Or.inr h)
      simp only [State.setv_loc, Function.update_of_ne hkx]
      rw [l2 k (fun h => hk (Or.inl h)), hI.2.1 k hk]
    · simp
    · simp only [State.setv_loc, Function.update_of_ne hrx]
      rw [r2, hI.2.2.2, cl0_cl0]
      refine cl0_congr ?_ _
      have hφ' : φ σ' ↔ φ (σ.setv x j) := hφ σ' (σ.setv x j) (by simp [hI.1])
        (fun k hk => agree j σ' hI hj k hk)
      constructor
      · rintro ⟨h1, h2⟩ j' hj'
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with h3 | h3
        · exact h1 j' h3
        · subst h3; exact hφ'.1 h2
      · intro h1
        exact ⟨fun j' hj' => h1 j' (Nat.lt_succ_of_lt hj'), hφ'.2 (h1 j (Nat.lt_succ_self j))⟩
  · simp [forOv]; omega
  · intro σ' hI
    exact ⟨hI.1, hI.2.1, hI.2.2.2⟩
theorem allS_inv {A : ℕ → Prop} {φ : State → Prop} (x N : ℕ) (h : InvW A φ) :
    InvW (fun k => A k ∨ k = x) (fun σ => ∀ j < N, φ (σ.setv x j)) := by
  intro σ σ' hm hl
  refine forall_congr' fun j => imp_congr_right fun _ => h _ _ (by simp [hm]) ?_
  intro k hk
  by_cases hkx : k = x
  · subst hkx; simp
  · simp [hkx, hl k (by tauto)]
theorem allS_invψ {A : ℕ → Prop} {ψ : State → Prop} (x N : ℕ) (h : InvW A ψ) (hA0 : ¬ A 0)
    (hx0 : x ≠ 0) (lim' : Limits) :
    InvW (fun k => A k ∨ k = x)
      (fun σ => σ.loc 0 = N ∧ (N : ℤ) + 1 ≤ lim'.word ∧ ∀ j < N, ψ (σ.setv x j)) := by
  intro σ σ' hm hl
  have h0 : σ.loc 0 = σ'.loc 0 := hl 0 (by rintro (h | h); exact hA0 h; exact hx0 h.symm)
  show (σ.loc 0 = N ∧ _) ↔ (σ'.loc 0 = N ∧ _)
  rw [h0]
  exact and_congr Iff.rfl (and_congr Iff.rfl (allS_inv x N h σ σ' hm hl))
theorem InvW.mono {A B : ℕ → Prop} {φ : State → Prop} (h : InvW A φ) (hBA : ∀ k, B k → A k) :
    InvW B φ :=
  fun σ σ' hm hl => h σ σ' hm (fun k hk => hl k (fun hb => hk (hBA k hb)))
end
end WSR.PRE
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace WSR.PRE
open Light
noncomputable def cntP (N : ℕ) (f : ℕ → Prop) : ℕ := by
  classical exact ((Finset.range N).filter f).card
theorem cntP_zero (f : ℕ → Prop) : cntP 0 f = 0 := by simp [cntP]
theorem cntP_succ (N : ℕ) (f : ℕ → Prop) : (cntP (N + 1) f : ℤ) = cntP N f + bval (f N) := by
  classical
  simp only [cntP, Finset.range_add_one, Finset.filter_insert]
  by_cases h : f N
  · rw [if_pos h, Finset.card_insert_of_notMem (by simp), bval_pos h]; push_cast; ring
  · rw [if_neg h, bval_neg h]; simp
def minChar (N : ℕ) (f : ℕ → Prop) (j : ℕ) (v : ℤ) : Prop :=
  (v = N ∧ ∀ j' < j, ¬ f j') ∨ (∃ m : ℕ, v = m ∧ m < j ∧ f m ∧ ∀ j' < m, ¬ f j')
def maxChar (N : ℕ) (f : ℕ → Prop) (j : ℕ) (v : ℤ) : Prop :=
  (v = N ∧ ∀ j' < j, ¬ f j') ∨ (∃ m : ℕ, v = m ∧ m < j ∧ f m ∧ ∀ j', m < j' → j' < j → ¬ f j')
section
variable {lim : Limits} {P : Program} {d : ℕ}
def cntS (x c t : ℕ) (p : BF) : Stmt :=
  forL x (.const 0) (.var 0) (.seq (p.code t) (.set c (.op .add (.var c) (.var t))))
theorem setv_comm (σ : State) {x y : ℕ} (a b : ℤ) (h : x ≠ y) :
    (σ.setv x a).setv y b = (σ.setv y b).setv x a := by
  cases σ; simp [State.setv, Function.update_comm h]
theorem setv_same (σ : State) (x : ℕ) (a : ℤ) (h : σ.loc x = a) : σ.setv x a = σ := by
  cases σ; simp only [State.setv] at h ⊢; subst h; simp
theorem cntS_ends (x c t N : ℕ) (p : BF) (σ : State) (hN : σ.loc 0 = N)
    (hw : (N : ℤ) + 1 + σ.loc c ≤ lim.word) (hc0 : 0 ≤ σ.loc c)
    (hxc : x ≠ c) (hxt : x ≠ t) (hct : c ≠ t) (hx0 : x ≠ 0) (hc0' : c ≠ 0) (ht0 : t ≠ 0)
    (htp : t ∉ p.vs) (hcp : c ∉ p.vs) (hs : ∀ j < N, p.Safe lim (σ.setv x j)) :
    Ends lim P d (cntS x c t p) σ (N * (8 + (p.cost + 4)) + 6) (fun σ' => σ'.mem = σ.mem ∧
      (∀ k, k ≠ x → k ≠ c → k ≠ t → σ'.loc k = σ.loc k) ∧
      σ'.loc c = σ.loc c + cntP N (fun j => p.Holds (σ.setv x j))) := by
  have hw1 : (1 : ℤ) ≤ lim.word := by linarith
  let I : ℕ → State → Prop := fun j σ' => σ'.mem = σ.mem ∧
    (∀ k, k ≠ x → k ≠ c → k ≠ t → σ'.loc k = σ.loc k) ∧ σ'.loc x = j ∧
    σ'.loc c = σ.loc c + cntP j (fun j => p.Holds (σ.setv x j))
  have agree : ∀ j σ', I j σ' → ∀ k ∈ p.vs, σ'.loc k = (σ.setv x j).loc k := by
    intro j σ' hI k hk
    by_cases hkx : k = x
    · subst hkx; simp [hI.2.2.1]
    · have hkc : k ≠ c := fun h => hcp (h ▸ hk)
      have hkt : k ≠ t := fun h => htp (h ▸ hk)
      simp [hkx, hI.2.1 k hkx hkc hkt]
  refine Ends.forL' 0 N (p.cost + 4) I (by simp; linarith) (by simp) (Nat.zero_le _) (by linarith)
    ?_ ?_ ?_ (by simp [forOv]; omega) (fun σ' hI => ⟨hI.1, hI.2.1, hI.2.2.2⟩)
  · refine ⟨rfl, fun k hk _ _ => by simp [hk], by simp, ?_⟩
    simp [Ne.symm hxc, cntP_zero]
  · intro j σ' _ _ hI
    refine ⟨hI.2.2.1, trivial, ?_⟩
    simp only [Expr.val]
    rw [hI.2.1 0 (Ne.symm hx0) (Ne.symm hc0') (Ne.symm ht0), hN]
  · intro j σ' _ hj hI
    have hsafe : p.Safe lim σ' :=
      (BF.safe_congr (σ := σ') (σ' := σ.setv x j) (by simp [hI.1]) p (agree j σ' hI)).2 (hs j hj)
    have hhold : p.Holds σ' ↔ p.Holds (σ.setv x j) :=
      BF.holds_congr (by simp [hI.1]) p (agree j σ' hI)
    refine Ends.seq' (T₂ := 4) (Ends.mono (BF.code_ends t hw1 p σ' htp hsafe) le_rfl ?_)
    rintro σ'' rfl
    have hcnt : (cntP j (fun j => p.Holds (σ.setv x j)) : ℤ) ≤ j := by
      have : cntP j (fun j => p.Holds (σ.setv x j)) ≤ j := by
        classical
        simp only [cntP]
        exact (Finset.card_filter_le _ _).trans (by simp)
      exact_mod_cast this
    have hb : 0 ≤ bval (p.Holds σ') ∧ bval (p.Holds σ') ≤ 1 := by
      by_cases h : p.Holds σ' <;> simp [bval, h]
    refine Ends.setL ?_ (by simp) ?_
    · simp only [Expr.Safe, Op.eval, Expr.val, State.setv_loc, Function.update_self,
        Function.update_of_ne hct]
      refine ⟨trivial, trivial, ?_⟩
      rw [hI.2.2.2, abs_le]
      have : (j : ℤ) < N := by exact_mod_cast hj
      constructor <;> linarith
    · refine ⟨?_, ?_, ?_, ?_⟩
      · simp [hI.2.2.1, hxc, hxt]
      · simp [hI.1]
      · intro k hkx hkc hkt
        simp [Function.update_of_ne hkx, hkc, hkt, hI.2.1 k hkx hkc hkt]
      · refine ⟨by simp, ?_⟩
        simp only [State.setv_loc, Function.update_self, Function.update_of_ne (Ne.symm hxc),
          Expr.val, Op.eval, Function.update_of_ne hct]
        rw [hI.2.2.2, hhold]
        rw [cntP_succ]
        ring
def minS (x c1 t : ℕ) (p : BF) : Stmt :=
  forL x (.const 0) (.var 0) (.seq (p.code t)
    (.ite (.eq (.var t) (.const 1)) (.ite (.eq (.var c1) (.var 0)) (.set c1 (.var x)) .skip) .skip))
def maxS (x c2 t : ℕ) (p : BF) : Stmt :=
  forL x (.const 0) (.var 0) (.seq (p.code t)
    (.ite (.eq (.var t) (.const 1)) (.set c2 (.var x)) .skip))
theorem minS_ends (x c t N : ℕ) (p : BF) (σ : State) (hN : σ.loc 0 = N)
    (hw : (N : ℤ) + 1 ≤ lim.word) (hcN : σ.loc c = N)
    (hxc : x ≠ c) (hxt : x ≠ t) (hct : c ≠ t) (hx0 : x ≠ 0) (hc0' : c ≠ 0) (ht0 : t ≠ 0)
    (htp : t ∉ p.vs) (hcp : c ∉ p.vs) (hs : ∀ j < N, p.Safe lim (σ.setv x j)) :
    Ends lim P d (minS x c t p) σ (N * (8 + (p.cost + 10)) + 6) (fun σ' => σ'.mem = σ.mem ∧
      (∀ k, k ≠ x → k ≠ c → k ≠ t → σ'.loc k = σ.loc k) ∧
      minChar N (fun j => p.Holds (σ.setv x j)) N (σ'.loc c)) := by
  have hw1 : (1 : ℤ) ≤ lim.word := by linarith
  let I : ℕ → State → Prop := fun j σ' => σ'.mem = σ.mem ∧
    (∀ k, k ≠ x → k ≠ c → k ≠ t → σ'.loc k = σ.loc k) ∧ σ'.loc x = j ∧
    minChar N (fun j => p.Holds (σ.setv x j)) j (σ'.loc c)
  have agree : ∀ j σ', I j σ' → ∀ k ∈ p.vs, σ'.loc k = (σ.setv x j).loc k := by
    intro j σ' hI k hk
    by_cases hkx : k = x
    · subst hkx; simp [hI.2.2.1]
    · have hkc : k ≠ c := fun h => hcp (h ▸ hk)
      have hkt : k ≠ t := fun h => htp (h ▸ hk)
      simp [hkx, hI.2.1 k hkx hkc hkt]
  refine Ends.forL' 0 N (p.cost + 10) I (by simp; linarith) (by simp) (Nat.zero_le _) hw
    ?_ ?_ ?_ (by simp [forOv]; omega) (fun σ' hI => ⟨hI.1, hI.2.1, hI.2.2.2⟩)
  · refine ⟨rfl, fun k hk _ _ => by simp [hk], by simp, ?_⟩
    left; simp [Ne.symm hxc, hcN]
  · intro j σ' _ _ hI
    refine ⟨hI.2.2.1, trivial, ?_⟩
    simp only [Expr.val]
    rw [hI.2.1 0 (Ne.symm hx0) (Ne.symm hc0') (Ne.symm ht0), hN]
  · intro j σ' _ hj hI
    have hsafe : p.Safe lim σ' :=
      (BF.safe_congr (σ := σ') (σ' := σ.setv x j) (by simp [hI.1]) p (agree j σ' hI)).2 (hs j hj)
    have hhold : p.Holds σ' ↔ p.Holds (σ.setv x j) :=
      BF.holds_congr (by simp [hI.1]) p (agree j σ' hI)
    have h0 : σ'.loc 0 = N := by rw [hI.2.1 0 (Ne.symm hx0) (Ne.symm hc0') (Ne.symm ht0), hN]
    refine Ends.seq' (T₂ := 10) (Ends.mono (BF.code_ends t hw1 p σ' htp hsafe) le_rfl ?_)
    rintro σ'' rfl
    have post : ∀ (vc : ℤ), minChar N (fun j => p.Holds (σ.setv x j)) (j + 1) vc →
        I (j + 1) (((σ'.setv t (bval (p.Holds σ'))).setv c vc).setv x (↑j + 1)) := by
      intro vc hv
      refine ⟨by simp [hI.1], fun k hkx hkc hkt => ?_, by simp, ?_⟩
      · simp [hkx, hkc, hkt, hI.2.1 k hkx hkc hkt]
      · simpa [Ne.symm hxc] using hv
    have hjN : (j : ℤ) < N := by exact_mod_cast hj
    refine Ends.mono (Ends.ite' (T := 6) (c := .eq (.var t) (.const 1))
      ⟨trivial, by exact_mod_cast hw1⟩ ?_ ?_) (by simp) (fun _ h => h)
    · intro hc
      have hp : p.Holds σ' := bval_eq_one.1 (by simpa using hc)
      have hp' := hhold.1 hp
      refine Ends.mono (Ends.ite' (T := 2) (by simp) ?_ ?_) (by simp) (fun _ h => h)
      · intro hc2
        have hcv : σ'.loc c = N := by simpa [Function.update_of_ne hct, Function.update_of_ne (Ne.symm ht0), h0] using hc2
        have hx1 : (Expr.var x).val (σ'.setv t (bval (p.Holds σ'))) = j := by
          simp [hxt, hI.2.2.1]
        refine Ends.setL trivial (by simp) ⟨by simp [hxc, hxt, hI.2.2.1], ?_⟩
        rw [hx1]
        refine post j ?_
        right; refine ⟨j, rfl, Nat.lt_succ_self j, hp', ?_⟩
        rcases hI.2.2.2 with h | ⟨m, hm, hmj, -⟩
        · exact h.2
        · exfalso; rw [hcv] at hm
          have : (m : ℤ) < N := by exact_mod_cast (lt_trans hmj hj)
          omega
      · intro hc2
        have hcv : σ'.loc c ≠ N := by simpa [Function.update_of_ne hct, Function.update_of_ne (Ne.symm ht0), h0] using hc2
        refine Ends.skip' ⟨by simp [hxt, hI.2.2.1], ?_⟩
        have := post (σ'.loc c) ?_
        · rwa [setv_same (σ'.setv t (bval (p.Holds σ'))) c (σ'.loc c) (by simp [hct])] at this
        rcases hI.2.2.2 with h | ⟨m, hm, hmj, hfm, hmin⟩
        · exact absurd h.1 hcv
        · right; exact ⟨m, hm, Nat.lt_succ_of_lt hmj, hfm, hmin⟩
    · intro hc
      have hp : ¬ p.Holds σ' := fun h => hc (by simp [bval_pos h])
      have hp' : ¬ p.Holds (σ.setv x j) := fun h => hp (hhold.2 h)
      refine Ends.skip' ⟨by simp [hxt, hI.2.2.1], ?_⟩
      have := post (σ'.loc c) ?_
      · rwa [setv_same (σ'.setv t (bval (p.Holds σ'))) c (σ'.loc c) (by simp [hct])] at this
      rcases hI.2.2.2 with ⟨h1, h2⟩ | ⟨m, hm, hmj, hfm, hmin⟩
      · left; refine ⟨h1, fun j' hj' => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with h | h
        · exact h2 j' h
        · subst h; exact hp'
      · right; exact ⟨m, hm, Nat.lt_succ_of_lt hmj, hfm, hmin⟩
theorem maxS_ends (x c t N : ℕ) (p : BF) (σ : State) (hN : σ.loc 0 = N)
    (hw : (N : ℤ) + 1 ≤ lim.word) (hcN : σ.loc c = N)
    (hxc : x ≠ c) (hxt : x ≠ t) (hct : c ≠ t) (hx0 : x ≠ 0) (hc0' : c ≠ 0) (ht0 : t ≠ 0)
    (htp : t ∉ p.vs) (hcp : c ∉ p.vs) (hs : ∀ j < N, p.Safe lim (σ.setv x j)) :
    Ends lim P d (maxS x c t p) σ (N * (8 + (p.cost + 10)) + 6) (fun σ' => σ'.mem = σ.mem ∧
      (∀ k, k ≠ x → k ≠ c → k ≠ t → σ'.loc k = σ.loc k) ∧
      maxChar N (fun j => p.Holds (σ.setv x j)) N (σ'.loc c)) := by
  have hw1 : (1 : ℤ) ≤ lim.word := by linarith
  let I : ℕ → State → Prop := fun j σ' => σ'.mem = σ.mem ∧
    (∀ k, k ≠ x → k ≠ c → k ≠ t → σ'.loc k = σ.loc k) ∧ σ'.loc x = j ∧
    maxChar N (fun j => p.Holds (σ.setv x j)) j (σ'.loc c)
  have agree : ∀ j σ', I j σ' → ∀ k ∈ p.vs, σ'.loc k = (σ.setv x j).loc k := by
    intro j σ' hI k hk
    by_cases hkx : k = x
    · subst hkx; simp [hI.2.2.1]
    · have hkc : k ≠ c := fun h => hcp (h ▸ hk)
      have hkt : k ≠ t := fun h => htp (h ▸ hk)
      simp [hkx, hI.2.1 k hkx hkc hkt]
  refine Ends.forL' 0 N (p.cost + 10) I (by simp; linarith) (by simp) (Nat.zero_le _) hw
    ?_ ?_ ?_ (by simp [forOv]; omega) (fun σ' hI => ⟨hI.1, hI.2.1, hI.2.2.2⟩)
  · refine ⟨rfl, fun k hk _ _ => by simp [hk], by simp, ?_⟩
    left; simp [Ne.symm hxc, hcN]
  · intro j σ' _ _ hI
    refine ⟨hI.2.2.1, trivial, ?_⟩
    simp only [Expr.val]
    rw [hI.2.1 0 (Ne.symm hx0) (Ne.symm hc0') (Ne.symm ht0), hN]
  · intro j σ' _ hj hI
    have hsafe : p.Safe lim σ' :=
      (BF.safe_congr (σ := σ') (σ' := σ.setv x j) (by simp [hI.1]) p (agree j σ' hI)).2 (hs j hj)
    have hhold : p.Holds σ' ↔ p.Holds (σ.setv x j) :=
      BF.holds_congr (by simp [hI.1]) p (agree j σ' hI)
    refine Ends.seq' (T₂ := 10) (Ends.mono (BF.code_ends t hw1 p σ' htp hsafe) le_rfl ?_)
    rintro σ'' rfl
    have post : ∀ (vc : ℤ), maxChar N (fun j => p.Holds (σ.setv x j)) (j + 1) vc →
        I (j + 1) (((σ'.setv t (bval (p.Holds σ'))).setv c vc).setv x (↑j + 1)) := by
      intro vc hv
      refine ⟨by simp [hI.1], fun k hkx hkc hkt => ?_, by simp, ?_⟩
      · simp [hkx, hkc, hkt, hI.2.1 k hkx hkc hkt]
      · simpa [Ne.symm hxc] using hv
    refine Ends.mono (Ends.ite' (T := 2) ⟨trivial, by exact_mod_cast hw1⟩ ?_ ?_) (by simp) (fun _ h => h)
    · intro hc
      have hp : p.Holds σ' := bval_eq_one.1 (by simpa using hc)
      have hp' := hhold.1 hp
      refine Ends.setL trivial (by simp) ⟨by simp [hxc, hxt, hI.2.2.1], ?_⟩
      have hx : (σ'.setv t (bval (p.Holds σ'))).loc x = j := by simp [hxt, hI.2.2.1]
      simp only [Expr.val]
      rw [hx]
      refine post j ?_
      right; exact ⟨j, rfl, Nat.lt_succ_self j, hp', fun j' h1 h2 => by omega⟩
    · intro hc
      have hp : ¬ p.Holds σ' := fun h => hc (by simp [bval_pos h])
      have hp' : ¬ p.Holds (σ.setv x j) := fun h => hp (hhold.2 h)
      refine Ends.skip' ⟨by simp [hxt, hI.2.2.1], ?_⟩
      have := post (σ'.loc c) ?_
      · rwa [setv_same (σ'.setv t (bval (p.Holds σ'))) c (σ'.loc c) (by simp [hct])] at this
      rcases hI.2.2.2 with ⟨h1, h2⟩ | ⟨m, hm, hmj, hfm, hmax⟩
      · left; refine ⟨h1, fun j' hj' => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with h | h
        · exact h2 j' h
        · subst h; exact hp'
      · right; refine ⟨m, hm, Nat.lt_succ_of_lt hmj, hfm, fun j' h1 h2 => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h | h
        · exact hmax j' h1 h
        · subst h; exact hp'
def mxS (x m : ℕ) (e : Expr) : Stmt :=
  forL x (.const 0) (.var 0) (.ite (.lt (.var m) e) (.set m e) .skip)
theorem mxS_ends (x m N : ℕ) (e : Expr) (σ : State) (hN : σ.loc 0 = N)
    (hw : (N : ℤ) + 1 ≤ lim.word) (hxm : x ≠ m) (hx0 : x ≠ 0) (hm0 : m ≠ 0)
    (hme : m ∉ evs e) (hs : ∀ j < N, e.Safe lim (σ.setv x j)) (B : ℕ) (hB : e.cost ≤ B) :
    Ends lim P d (mxS x m e) σ (N * (8 + (2 * B + 4)) + 6) (fun σ' => σ'.mem = σ.mem ∧
      (∀ k, k ≠ x → k ≠ m → σ'.loc k = σ.loc k) ∧
      ∀ c : ℤ, c ≤ σ'.loc m ↔ c ≤ σ.loc m ∨ ∃ j < N, c ≤ e.val (σ.setv x j)) := by
  let I : ℕ → State → Prop := fun j σ' => σ'.mem = σ.mem ∧
    (∀ k, k ≠ x → k ≠ m → σ'.loc k = σ.loc k) ∧ σ'.loc x = j ∧
    ∀ c : ℤ, c ≤ σ'.loc m ↔ c ≤ σ.loc m ∨ ∃ j' < j, c ≤ e.val (σ.setv x j')
  have agree : ∀ j σ', I j σ' → ∀ k ∈ evs e, σ'.loc k = (σ.setv x j).loc k := by
    intro j σ' hI k hk
    by_cases hkx : k = x
    · subst hkx; simp [hI.2.2.1]
    · have hkm : k ≠ m := fun h => hme (h ▸ hk)
      simp [hkx, hI.2.1 k hkx hkm]
  refine Ends.forL' 0 N (2 * B + 4) I (by simp; linarith) (by simp) (Nat.zero_le _) hw
    ?_ ?_ ?_ (by simp [forOv]; omega) (fun σ' hI => ⟨hI.1, hI.2.1, hI.2.2.2⟩)
  · refine ⟨rfl, fun k hk _ => by simp [hk], by simp, ?_⟩
    intro c; simp [Ne.symm hxm]
  · intro j σ' _ _ hI
    refine ⟨hI.2.2.1, trivial, ?_⟩
    simp only [Expr.val]
    rw [hI.2.1 0 (Ne.symm hx0) (Ne.symm hm0), hN]
  · intro j σ' _ hj hI
    have hsafe : e.Safe lim σ' :=
      (esafe_congr (σ := σ') (σ' := σ.setv x j) (by simp [hI.1]) e (agree j σ' hI)).2 (hs j hj)
    have hval : e.val σ' = e.val (σ.setv x j) := evs_congr (by simp [hI.1]) e (agree j σ' hI)
    have step : ∀ (v : ℤ), (∀ c : ℤ, c ≤ v ↔ c ≤ σ'.loc m ∨ c ≤ e.val σ') →
        I (j + 1) ((σ'.setv m v).setv x (↑j + 1)) := by
      intro v hv
      refine ⟨by simp [hI.1], fun k hkx hkm => ?_, by simp, ?_⟩
      · simp [hkx, hkm, hI.2.1 k hkx hkm]
      · intro c
        simp only [State.setv_loc, Function.update_of_ne (Ne.symm hxm), Function.update_self]
        rw [hv, hI.2.2.2, hval]
        constructor
        · rintro ((h | ⟨j', hj', h⟩) | h)
          · exact Or.inl h
          · exact Or.inr ⟨j', Nat.lt_succ_of_lt hj', h⟩
          · exact Or.inr ⟨j, Nat.lt_succ_self j, h⟩
        · rintro (h | ⟨j', hj', h⟩)
          · exact Or.inl (Or.inl h)
          · rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with h' | h'
            · exact Or.inl (Or.inr ⟨j', h', h⟩)
            · subst h'; exact Or.inr h
    refine Ends.mono (Ends.ite' (T := B + 1) ⟨trivial, hsafe⟩ ?_ ?_) (by simp; omega) (fun _ h => h)
    · intro hc
      refine Ends.setL hsafe (by omega) ⟨by simp [hxm, hI.2.2.1], ?_⟩
      refine step _ (fun c => ?_)
      have : σ'.loc m < e.val σ' := hc
      constructor
      · exact fun h => Or.inr h
      · rintro (h | h)
        · exact le_trans h this.le
        · exact h
    · intro hc
      refine Ends.skip' ⟨hI.2.2.1, ?_⟩
      have := step (σ'.loc m) (fun c => ?_)
      · rwa [setv_same σ' m (σ'.loc m) rfl] at this
      have : ¬ σ'.loc m < e.val σ' := hc
      constructor
      · exact fun h => Or.inl h
      · rintro (h | h)
        · exact h
        · exact le_trans h (not_lt.1 this)
end
end WSR.PRE
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace WSR.PRE
open Light
def ld (k : ℕ) (e : Expr) : Expr :=
  .load (.op .add (.op .add (.op .mul (.const (20 + k)) (.var 0)) (.const 10)) e)
def ldK (e : Expr) : Expr :=
  .load (.op .add (.op .add (.op .mul (.const 15) (.var 0)) (.const 8)) e)
inductive T where
  | v (x : ℕ)
  | c (n : ℕ)
  | isA (x : ℕ)
  | a (x : ℕ)
  | b (x : ℕ)
  | mt (x : ℕ)
  | am (x : ℕ)
  | bm (x : ℕ)
  | kap (x : ℕ)
  | q (x : ℕ)
  | r (x y : ℕ)
def T.expr : T → Expr
  | .v x => .var x
  | .c n => .const n
  | .isA x => ld 0 (.var x)
  | .a x => ld 1 (.var x)
  | .b x => ld 2 (.var x)
  | .mt x => ld 3 (.var x)
  | .am x => ld 1 (ld 3 (.var x))
  | .bm x => ld 2 (ld 3 (.var x))
  | .kap x => ldK (.var x)
  | .q x => .op .add (.op .mul (ld 0 (.var x)) (ld 1 (ld 3 (.var x))))
      (.op .mul (.op .sub (.const 1) (ld 0 (.var x))) (ld 2 (ld 3 (.var x))))
  | .r x y => .op .add (.op .mul (ld 0 (.var x)) (ld 1 (.var y)))
      (.op .mul (.op .sub (.const 1) (ld 0 (.var x))) (ld 2 (.var y)))
def T.sem (N : ℕ) (ρ : ℕ → ℤ) (sc kf : ℕ → ℤ) : T → ℤ
  | .v x => ρ x
  | .c n => n
  | .isA x => sc (ρ x).toNat
  | .a x => sc (N + (ρ x).toNat)
  | .b x => sc (2 * N + (ρ x).toNat)
  | .mt x => sc (3 * N + (ρ x).toNat)
  | .am x => sc (N + (sc (3 * N + (ρ x).toNat)).toNat)
  | .bm x => sc (2 * N + (sc (3 * N + (ρ x).toNat)).toNat)
  | .kap x => kf (ρ x).toNat
  | .q x => sc (ρ x).toNat * sc (N + (sc (3 * N + (ρ x).toNat)).toNat) +
      (1 - sc (ρ x).toNat) * sc (2 * N + (sc (3 * N + (ρ x).toNat)).toNat)
  | .r x y => sc (ρ x).toNat * sc (N + (ρ y).toNat) + (1 - sc (ρ x).toNat) * sc (2 * N + (ρ y).toNat)
def T.Rng (N : ℕ) (ρ : ℕ → ℤ) : T → Prop
  | .v _ => True
  | .c n => n ≤ 2
  | .isA x => 0 ≤ ρ x ∧ ρ x ≤ N
  | .a x => 0 ≤ ρ x ∧ ρ x ≤ N
  | .b x => 0 ≤ ρ x ∧ ρ x ≤ N
  | .mt x => 0 ≤ ρ x ∧ ρ x ≤ N
  | .am x => 0 ≤ ρ x ∧ ρ x ≤ N
  | .bm x => 0 ≤ ρ x ∧ ρ x ≤ N
  | .kap x => 0 ≤ ρ x ∧ ρ x < N
  | .q x => 0 ≤ ρ x ∧ ρ x ≤ N
  | .r x y => (0 ≤ ρ x ∧ ρ x ≤ N) ∧ (0 ≤ ρ y ∧ ρ y ≤ N)
section
variable {lim : Limits} {N : ℕ} {σ : State}
theorem ld_val (k : ℕ) (e : Expr) (h0 : σ.loc 0 = N) (he : 0 ≤ e.val σ) :
    (ld k e).val σ = σ.mem ((20 + k) * N + 10 + (e.val σ).toNat) := by
  simp only [ld, Expr.val, Op.eval, h0]
  congr 1
  omega
theorem ldK_val (e : Expr) (h0 : σ.loc 0 = N) (he : 0 ≤ e.val σ) :
    (ldK e).val σ = σ.mem (15 * N + 8 + (e.val σ).toNat) := by
  simp only [ldK, Expr.val, Op.eval, h0]
  congr 1
  omega
structure Num (lim : Limits) (N : ℕ) : Prop where
  word : (1000 * ((N : ℤ) + 20) ^ 2) ≤ lim.word
  space : 30 * N + 20 ≤ lim.space
theorem ld_safe (k : ℕ) (hk : k ≤ 3) (e : Expr) (hn : Num lim N) (h0 : σ.loc 0 = N)
    (hs : e.Safe lim σ) (he : 0 ≤ e.val σ) (he' : e.val σ ≤ 4 * N - k * N) :
    (ld k e).Safe lim σ := by
  have hw := hn.word
  have hsp := hn.space
  have hN : (0 : ℤ) ≤ N := by positivity
  have hkN : ((k : ℤ) * N) ≤ 3 * N := by
    have : (k : ℤ) ≤ 3 := by exact_mod_cast hk
    nlinarith
  have hsq : (N : ℤ) + 20 ≤ ((N : ℤ) + 20) ^ 2 := by nlinarith
  simp only [ld, Expr.Safe, Op.eval, Expr.val, h0, Limits.Addr]
  refine ⟨⟨⟨⟨?_, trivial, ?_⟩, ?_, ?_⟩, hs, ?_⟩, ?_, ?_⟩
  · push_cast; nlinarith
  · push_cast; rw [abs_le]; constructor <;> nlinarith
  · push_cast; nlinarith
  · push_cast; rw [abs_le]; constructor <;> nlinarith
  · push_cast; rw [abs_le]; constructor <;> nlinarith
  · push_cast; nlinarith
  · have : ((30 * N + 20 : ℕ) : ℤ) ≤ (lim.space : ℤ) := by exact_mod_cast hsp
    push_cast at this ⊢; nlinarith
theorem ldK_safe (e : Expr) (hn : Num lim N) (h0 : σ.loc 0 = N)
    (hs : e.Safe lim σ) (he : 0 ≤ e.val σ) (he' : e.val σ < N) :
    (ldK e).Safe lim σ := by
  have hw := hn.word
  have hsp := hn.space
  have hN : (0 : ℤ) ≤ N := by positivity
  have hsq : (N : ℤ) + 20 ≤ ((N : ℤ) + 20) ^ 2 := by nlinarith
  simp only [ldK, Expr.Safe, Op.eval, Expr.val, h0, Limits.Addr]
  refine ⟨⟨⟨⟨?_, trivial, ?_⟩, ?_, ?_⟩, hs, ?_⟩, ?_, ?_⟩
  · push_cast; nlinarith
  · push_cast; rw [abs_le]; constructor <;> nlinarith
  · push_cast; nlinarith
  · push_cast; rw [abs_le]; constructor <;> nlinarith
  · push_cast; rw [abs_le]; constructor <;> nlinarith
  · push_cast; nlinarith
  · have : ((30 * N + 20 : ℕ) : ℤ) ≤ (lim.space : ℤ) := by exact_mod_cast hsp
    push_cast at this ⊢; nlinarith
def MemB (N : ℕ) (m : ℕ → ℤ) : Prop :=
  (∀ j ≤ 4 * N, 0 ≤ m (20 * N + 10 + j) ∧ m (20 * N + 10 + j) ≤ N) ∧
  ∀ j < N, -1 ≤ m (15 * N + 8 + j) ∧ m (15 * N + 8 + j) ≤ 4 * N + 16
theorem ldv_ok (k : ℕ) (hk : k ≤ 3) (x : ℕ) (hn : Num lim N) (h0 : σ.loc 0 = N)
    (hm : MemB N σ.mem) (hx : 0 ≤ σ.loc x) (hx' : σ.loc x ≤ N) :
    (ld k (.var x)).Safe lim σ ∧ 0 ≤ (ld k (.var x)).val σ ∧ (ld k (.var x)).val σ ≤ N := by
  have hkN : k * N ≤ 3 * N := Nat.mul_le_mul_right _ hk
  refine ⟨ld_safe k hk _ hn h0 trivial hx ?_, ?_⟩
  · simp only [Expr.val]
    have : ((k * N : ℕ) : ℤ) ≤ 3 * N := by exact_mod_cast hkN
    push_cast at this; nlinarith
  · rw [ld_val k (.var x) h0 hx]
    simp only [Expr.val]
    have hj : k * N + (σ.loc x).toNat ≤ 4 * N := by omega
    have := hm.1 _ hj
    have e : (20 + k) * N + 10 + (σ.loc x).toNat = 20 * N + 10 + (k * N + (σ.loc x).toNat) := by ring
    rw [e]; exact this
theorem ldm_ok (k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ 2) (x : ℕ) (hn : Num lim N) (h0 : σ.loc 0 = N)
    (hm : MemB N σ.mem) (hx : 0 ≤ σ.loc x) (hx' : σ.loc x ≤ N) :
    (ld k (ld 3 (.var x))).Safe lim σ ∧ 0 ≤ (ld k (ld 3 (.var x))).val σ ∧
      (ld k (ld 3 (.var x))).val σ ≤ N := by
  obtain ⟨s3, l3, u3⟩ := ldv_ok 3 le_rfl x hn h0 hm hx hx'
  have hkN : k * N ≤ 2 * N := Nat.mul_le_mul_right _ hk
  refine ⟨ld_safe k (by omega) _ hn h0 s3 l3 ?_, ?_⟩
  · have : ((k * N : ℕ) : ℤ) ≤ 2 * N := by exact_mod_cast hkN
    push_cast at this; nlinarith
  · rw [ld_val k _ h0 l3]
    have hj : k * N + ((ld 3 (.var x)).val σ).toNat ≤ 4 * N := by omega
    have := hm.1 _ hj
    have e : (20 + k) * N + 10 + ((ld 3 (.var x)).val σ).toNat =
        20 * N + 10 + (k * N + ((ld 3 (.var x)).val σ).toNat) := by ring
    rw [e]; exact this
theorem T.safe (t : T) (hn : Num lim N) (h0 : σ.loc 0 = N) (hm : MemB N σ.mem)
    (hr : t.Rng N σ.loc) : t.expr.Safe lim σ := by
  have hw := hn.word
  have hN : (0 : ℤ) ≤ N := by positivity
  have hsq : (N : ℤ) + 20 ≤ ((N : ℤ) + 20) ^ 2 := by nlinarith
  cases t with
  | v x => trivial
  | c n =>
    have : (n : ℤ) ≤ 2 := by exact_mod_cast (show n ≤ 2 from hr)
    show (n : ℤ) ≤ lim.word
    nlinarith
  | isA x => exact (ldv_ok 0 (by norm_num) x hn h0 hm hr.1 hr.2).1
  | a x => exact (ldv_ok 1 (by norm_num) x hn h0 hm hr.1 hr.2).1
  | b x => exact (ldv_ok 2 (by norm_num) x hn h0 hm hr.1 hr.2).1
  | mt x => exact (ldv_ok 3 (by norm_num) x hn h0 hm hr.1 hr.2).1
  | am x => exact (ldm_ok 1 le_rfl (by norm_num) x hn h0 hm hr.1 hr.2).1
  | bm x => exact (ldm_ok 2 (by norm_num) le_rfl x hn h0 hm hr.1 hr.2).1
  | kap x => exact ldK_safe _ hn h0 trivial hr.1 hr.2
  | q x =>
    obtain ⟨s0, l0, u0⟩ := ldv_ok 0 (by norm_num) x hn h0 hm hr.1 hr.2
    obtain ⟨s1, l1, u1⟩ := ldm_ok 1 le_rfl (by norm_num) x hn h0 hm hr.1 hr.2
    obtain ⟨s2, l2, u2⟩ := ldm_ok 2 (by norm_num) le_rfl x hn h0 hm hr.1 hr.2
    simp only [T.expr, Expr.Safe, Op.eval, Expr.val] at s0 s1 s2 l0 l1 l2 u0 u1 u2 ⊢
    refine ⟨⟨s0, s1, ?_⟩, ⟨⟨?_, s0, ?_⟩, s2, ?_⟩, ?_⟩ <;> (try push_cast) <;>
      (try rw [abs_le]) <;> (try constructor) <;> nlinarith
  | r x y =>
    obtain ⟨s0, l0, u0⟩ := ldv_ok 0 (by norm_num) x hn h0 hm hr.1.1 hr.1.2
    obtain ⟨s1, l1, u1⟩ := ldv_ok 1 (by norm_num) y hn h0 hm hr.2.1 hr.2.2
    obtain ⟨s2, l2, u2⟩ := ldv_ok 2 (by norm_num) y hn h0 hm hr.2.1 hr.2.2
    simp only [T.expr, Expr.Safe, Op.eval, Expr.val] at s0 s1 s2 l0 l1 l2 u0 u1 u2 ⊢
    refine ⟨⟨s0, s1, ?_⟩, ⟨⟨?_, s0, ?_⟩, s2, ?_⟩, ?_⟩ <;> (try push_cast) <;>
      (try rw [abs_le]) <;> (try constructor) <;> nlinarith
end
end WSR.PRE
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace WSR.PRE
open Light
section
variable {lim : Limits} {N : ℕ} {σ : State}
def MemS (N : ℕ) (m : ℕ → ℤ) (sc kf : ℕ → ℤ) : Prop :=
  (∀ j ≤ 4 * N, m (20 * N + 10 + j) = sc j) ∧ ∀ j < N, m (15 * N + 8 + j) = kf j
def ScB (N : ℕ) (sc : ℕ → ℤ) : Prop := ∀ j ≤ 4 * N, 0 ≤ sc j ∧ sc j ≤ N
theorem ldv_val (k : ℕ) (hk : k ≤ 3) (x : ℕ) {sc kf : ℕ → ℤ} (h0 : σ.loc 0 = N)
    (hm : MemS N σ.mem sc kf) (hx : 0 ≤ σ.loc x) (hx' : σ.loc x ≤ N) :
    (ld k (.var x)).val σ = sc (k * N + (σ.loc x).toNat) := by
  rw [ld_val k (.var x) h0 hx]
  simp only [Expr.val]
  have hkN : k * N ≤ 3 * N := Nat.mul_le_mul_right _ hk
  have hj : k * N + (σ.loc x).toNat ≤ 4 * N := by omega
  rw [← hm.1 _ hj]
  congr 1; ring
theorem ldm_val (k : ℕ) (hk : k ≤ 2) (x : ℕ) {sc kf : ℕ → ℤ} (h0 : σ.loc 0 = N)
    (hm : MemS N σ.mem sc kf) (hb : ScB N sc) (hx : 0 ≤ σ.loc x) (hx' : σ.loc x ≤ N) :
    (ld k (ld 3 (.var x))).val σ = sc (k * N + (sc (3 * N + (σ.loc x).toNat)).toNat) := by
  have h3 := ldv_val 3 le_rfl x h0 hm hx hx'
  have hj3 : 3 * N + (σ.loc x).toNat ≤ 4 * N := by omega
  obtain ⟨l3, u3⟩ := hb _ hj3
  rw [ld_val k _ h0 (by rw [h3]; exact l3), h3]
  have hkN : k * N ≤ 2 * N := Nat.mul_le_mul_right _ hk
  have hj : k * N + (sc (3 * N + (σ.loc x).toNat)).toNat ≤ 4 * N := by omega
  rw [← hm.1 _ hj]
  congr 1; ring
theorem T.val (t : T) {sc kf : ℕ → ℤ} (h0 : σ.loc 0 = N) (hm : MemS N σ.mem sc kf)
    (hb : ScB N sc) (hr : t.Rng N σ.loc) : t.expr.val σ = t.sem N σ.loc sc kf := by
  cases t with
  | v x => rfl
  | c n => rfl
  | isA x =>
    simp only [T.expr, T.sem]; rw [ldv_val 0 (by norm_num) x h0 hm hr.1 hr.2]; simp
  | a x => simp only [T.expr, T.sem]; rw [ldv_val 1 (by norm_num) x h0 hm hr.1 hr.2]; simp
  | b x => simp only [T.expr, T.sem]; rw [ldv_val 2 (by norm_num) x h0 hm hr.1 hr.2]
  | mt x => simp only [T.expr, T.sem]; rw [ldv_val 3 (by norm_num) x h0 hm hr.1 hr.2]
  | am x => simp only [T.expr, T.sem]; rw [ldm_val 1 (by norm_num) x h0 hm hb hr.1 hr.2]; simp
  | bm x => simp only [T.expr, T.sem]; rw [ldm_val 2 (by norm_num) x h0 hm hb hr.1 hr.2]
  | kap x =>
    simp only [T.expr, T.sem]
    rw [ldK_val (.var x) h0 hr.1]
    simp only [Expr.val]
    have h2 : 0 ≤ σ.loc x ∧ σ.loc x < N := hr
    exact hm.2 _ (by omega)
  | q x =>
    simp only [T.expr, T.sem, Expr.val, Op.eval]
    rw [ldv_val 0 (by norm_num) x h0 hm hr.1 hr.2, ldm_val 1 (by norm_num) x h0 hm hb hr.1 hr.2,
      ldm_val 2 (by norm_num) x h0 hm hb hr.1 hr.2]
    simp
  | r x y =>
    simp only [T.expr, T.sem, Expr.val, Op.eval]
    rw [ldv_val 0 (by norm_num) x h0 hm hr.1.1 hr.1.2, ldv_val 1 (by norm_num) y h0 hm hr.2.1 hr.2.2,
      ldv_val 2 (by norm_num) y h0 hm hr.2.1 hr.2.2]
    simp
end
inductive SB where
  | lt (a b : T)
  | eq (a b : T)
  | and (p q : SB)
  | or (p q : SB)
  | not (p : SB)
def SB.bf : SB → BF
  | .lt a b => .atom (.lt a.expr b.expr)
  | .eq a b => .atom (.eq a.expr b.expr)
  | .and p q => .and p.bf q.bf
  | .or p q => .or p.bf q.bf
  | .not p => .not p.bf
def SB.sem (N : ℕ) (ρ : ℕ → ℤ) (sc kf : ℕ → ℤ) : SB → Prop
  | .lt a b => a.sem N ρ sc kf < b.sem N ρ sc kf
  | .eq a b => a.sem N ρ sc kf = b.sem N ρ sc kf
  | .and p q => p.sem N ρ sc kf ∧ q.sem N ρ sc kf
  | .or p q => p.sem N ρ sc kf ∨ q.sem N ρ sc kf
  | .not p => ¬ p.sem N ρ sc kf
def SB.Rng (N : ℕ) (ρ : ℕ → ℤ) : SB → Prop
  | .lt a b => a.Rng N ρ ∧ b.Rng N ρ
  | .eq a b => a.Rng N ρ ∧ b.Rng N ρ
  | .and p q => p.Rng N ρ ∧ q.Rng N ρ
  | .or p q => p.Rng N ρ ∧ q.Rng N ρ
  | .not p => p.Rng N ρ
section
variable {lim : Limits} {N : ℕ} {σ : State}
theorem SB.holds (p : SB) {sc kf : ℕ → ℤ} (h0 : σ.loc 0 = N) (hm : MemS N σ.mem sc kf)
    (hb : ScB N sc) (hr : p.Rng N σ.loc) : p.bf.Holds σ ↔ p.sem N σ.loc sc kf := by
  induction p with
  | lt a b =>
    simp only [SB.bf, BF.Holds, Cond.Holds, SB.sem]
    rw [T.val a h0 hm hb hr.1, T.val b h0 hm hb hr.2]
  | eq a b =>
    simp only [SB.bf, BF.Holds, Cond.Holds, SB.sem]
    rw [T.val a h0 hm hb hr.1, T.val b h0 hm hb hr.2]
  | and p q ihp ihq => simp only [SB.bf, BF.Holds, SB.sem]; rw [ihp hr.1, ihq hr.2]
  | or p q ihp ihq => simp only [SB.bf, BF.Holds, SB.sem]; rw [ihp hr.1, ihq hr.2]
  | not p ihp => simp only [SB.bf, BF.Holds, SB.sem]; rw [ihp hr]
theorem SB.safe (p : SB) (hn : Num lim N) (h0 : σ.loc 0 = N) (hm : MemB N σ.mem)
    (hr : p.Rng N σ.loc) : p.bf.Safe lim σ := by
  induction p with
  | lt a b => exact ⟨T.safe a hn h0 hm hr.1, T.safe b hn h0 hm hr.2⟩
  | eq a b => exact ⟨T.safe a hn h0 hm hr.1, T.safe b hn h0 hm hr.2⟩
  | and p q ihp ihq => exact ⟨ihp hr.1, ihq hr.2⟩
  | or p q ihp ihq => exact ⟨ihp hr.1, ihq hr.2⟩
  | not p ihp => exact ihp hr
end
def T.okv (S K : List ℕ) : T → Bool
  | .v _ => true
  | .c n => decide (n ≤ 2)
  | .isA x => decide (x ∈ S)
  | .a x => decide (x ∈ S)
  | .b x => decide (x ∈ S)
  | .mt x => decide (x ∈ S)
  | .am x => decide (x ∈ S)
  | .bm x => decide (x ∈ S)
  | .kap x => decide (x ∈ K)
  | .q x => decide (x ∈ S)
  | .r x y => decide (x ∈ S) && decide (y ∈ S)
def SB.okv (S K : List ℕ) : SB → Bool
  | .lt a b => a.okv S K && b.okv S K
  | .eq a b => a.okv S K && b.okv S K
  | .and p q => p.okv S K && q.okv S K
  | .or p q => p.okv S K && q.okv S K
  | .not p => p.okv S K
theorem T.rng_of (t : T) (S K : List ℕ) (ρ : ℕ → ℤ) {N : ℕ} (h : t.okv S K = true)
    (hS : ∀ x ∈ S, 0 ≤ ρ x ∧ ρ x ≤ N) (hK : ∀ x ∈ K, 0 ≤ ρ x ∧ ρ x < N) : t.Rng N ρ := by
  cases t <;> simp_all [T.okv, T.Rng]
theorem SB.rng_of (p : SB) (S K : List ℕ) (ρ : ℕ → ℤ) {N : ℕ} (h : p.okv S K = true)
    (hS : ∀ x ∈ S, 0 ≤ ρ x ∧ ρ x ≤ N) (hK : ∀ x ∈ K, 0 ≤ ρ x ∧ ρ x < N) : p.Rng N ρ := by
  induction p with
  | lt a b => simp only [SB.okv, Bool.and_eq_true] at h; exact ⟨a.rng_of S K ρ h.1 hS hK, b.rng_of S K ρ h.2 hS hK⟩
  | eq a b => simp only [SB.okv, Bool.and_eq_true] at h; exact ⟨a.rng_of S K ρ h.1 hS hK, b.rng_of S K ρ h.2 hS hK⟩
  | and p q ihp ihq => simp only [SB.okv, Bool.and_eq_true] at h; exact ⟨ihp h.1, ihq h.2⟩
  | or p q ihp ihq => simp only [SB.okv, Bool.and_eq_true] at h; exact ⟨ihp h.1, ihq h.2⟩
  | not p ihp => exact ihp h
def W0 (k : ℕ) : Prop := k = 23 ∨ k = 24 ∨ k = 25 ∨ k = 26
section
variable {lim : Limits} {P : Program} {d : ℕ}
def Ck (lim : Limits) (P : Program) (d : ℕ) (S : Stmt) (φ ψ : State → Prop) (c : ℕ) : Prop :=
  FChk lim P d W0 23 S φ ψ c ∧ InvW W0 φ ∧ InvW W0 ψ
theorem Ck.seq {S₁ S₂ : Stmt} {φ₁ φ₂ ψ₁ ψ₂ : State → Prop} {c₁ c₂ : ℕ}
    (h₁ : Ck lim P d S₁ φ₁ ψ₁ c₁) (h₂ : Ck lim P d S₂ φ₂ ψ₂ c₂) :
    Ck lim P d (.seq S₁ S₂) (fun σ => φ₁ σ ∧ φ₂ σ) (fun σ => ψ₁ σ ∧ ψ₂ σ) (c₁ + c₂) := by
  refine ⟨FChk.seq h₁.1 h₂.1 h₂.2.1 h₂.2.2, ?_, ?_⟩
  · intro σ σ' hm hl
    exact and_congr (h₁.2.1 σ σ' hm hl) (h₂.2.1 σ σ' hm hl)
  · intro σ σ' hm hl
    exact and_congr (h₁.2.2 σ σ' hm hl) (h₂.2.2 σ σ' hm hl)
theorem bf_inv (p : BF) (A : ℕ → Prop) (h : ∀ k, A k → k ∉ p.vs) : InvW A p.Holds := by
  intro σ σ' hm hl
  exact BF.holds_congr hm p (fun k hk => hl k (fun hA => h k hA hk))
theorem bf_invS (p : BF) (A : ℕ → Prop) (h : ∀ k, A k → k ∉ p.vs) :
    InvW A (fun σ => p.Safe lim σ ∧ (1 : ℤ) ≤ lim.word) := by
  intro σ σ' hm hl
  show (p.Safe lim σ ∧ _) ↔ (p.Safe lim σ' ∧ _)
  rw [BF.safe_congr hm p (fun k hk => hl k (fun hA => h k hA hk))]
def chk0 (p : SB) : Stmt := chkS 23 26 p.bf
def chk1 (p : SB) : Stmt := allS 24 (chkS 23 26 p.bf)
def chk2 (p : SB) : Stmt := allS 24 (allS 25 (chkS 23 26 p.bf))
theorem chk0_ck (p : SB) (hv : ∀ k, W0 k → k ∉ p.bf.vs) :
    Ck lim P d (chk0 p) p.bf.Holds (fun σ => p.bf.Safe lim σ ∧ (1 : ℤ) ≤ lim.word)
      (p.bf.cost + 6) := by
  refine ⟨?_, bf_inv _ _ hv, bf_invS _ _ hv⟩
  refine (chkS_fchk 23 26 p.bf (by simp [W0]) (by simp [W0]) (by norm_num)
    (hv 26 (by simp [W0]))).weaken (fun k hk => hk) le_rfl
theorem chk1_ck (p : SB) (N : ℕ) (hv : ∀ k, (k = 23 ∨ k = 25 ∨ k = 26) → k ∉ p.bf.vs) :
    Ck lim P d (chk1 p) (fun σ => ∀ j < N, p.bf.Holds (σ.setv 24 j))
      (fun σ => σ.loc 0 = N ∧ (N : ℤ) + 1 ≤ lim.word ∧
        ∀ j < N, (p.bf.Safe lim (σ.setv 24 j) ∧ (1 : ℤ) ≤ lim.word))
      (N * (8 + (p.bf.cost + 6)) + 6) := by
  have hA : ∀ k, (k = 23 ∨ k = 25 ∨ k = 26) → k ∉ p.bf.vs := hv
  have h1 := chkS_fchk (lim := lim) (P := P) (d := d) (W := fun k => k = 23 ∨ k = 26) 23 26 p.bf
    (by simp) (by simp) (by norm_num) (hv 26 (by simp))
  have hφ : InvW (fun k => k = 23 ∨ k = 25 ∨ k = 26) p.bf.Holds := bf_inv _ _ hA
  have hψ : InvW (fun k => k = 23 ∨ k = 25 ∨ k = 26)
      (fun σ => p.bf.Safe lim σ ∧ (1 : ℤ) ≤ lim.word) := bf_invS _ _ hA
  have h2 := allS_fchk 24 N h1 (by norm_num) (by norm_num) (by norm_num) (by simp)
    (hφ.mono (fun k hk => by omega)) (hψ.mono (fun k hk => by omega))
  refine ⟨h2.weaken (fun k hk => by simp only [W0]; omega) le_rfl, ?_, ?_⟩
  · exact (allS_inv 24 N hφ).mono (fun k hk => by simp only [W0] at hk; omega)
  · exact (allS_invψ 24 N hψ (by norm_num) (by norm_num) lim).mono
      (fun k hk => by simp only [W0] at hk; omega)
theorem chk2_ck (p : SB) (N : ℕ) (hv : ∀ k, (k = 23 ∨ k = 26) → k ∉ p.bf.vs) :
    Ck lim P d (chk2 p) (fun σ => ∀ j < N, ∀ j' < N, p.bf.Holds ((σ.setv 24 j).setv 25 j'))
      (fun σ => σ.loc 0 = N ∧ (N : ℤ) + 1 ≤ lim.word ∧ ∀ j < N,
        ((σ.setv 24 j).loc 0 = N ∧ (N : ℤ) + 1 ≤ lim.word ∧ ∀ j' < N,
          (p.bf.Safe lim ((σ.setv 24 j).setv 25 j') ∧ (1 : ℤ) ≤ lim.word)))
      (N * (8 + (N * (8 + (p.bf.cost + 6)) + 6)) + 6) := by
  have h1 := chkS_fchk (lim := lim) (P := P) (d := d) (W := fun k => k = 23 ∨ k = 26) 23 26 p.bf
    (by simp) (by simp) (by norm_num) (hv 26 (by simp))
  have hφ : InvW (fun k => k = 23 ∨ k = 26) p.bf.Holds := bf_inv _ _ hv
  have hψ : InvW (fun k => k = 23 ∨ k = 26)
      (fun σ => p.bf.Safe lim σ ∧ (1 : ℤ) ≤ lim.word) := bf_invS _ _ hv
  have h2 := allS_fchk 25 N h1 (by norm_num) (by norm_num) (by norm_num) (by simp) hφ hψ
  have hφ2 := allS_inv 25 N hφ
  have hψ2 := allS_invψ 25 N hψ (by norm_num) (by norm_num) lim
  have h3 := allS_fchk 24 N h2 (by norm_num) (by norm_num) (by norm_num) (by simp) hφ2 hψ2
  refine ⟨h3.weaken (fun k hk => by simp only [W0]; omega) le_rfl, ?_, ?_⟩
  · exact (allS_inv 24 N hφ2).mono (fun k hk => by simp only [W0] at hk; omega)
  · exact (allS_invψ 24 N hψ2 (by omega) (by norm_num) lim).mono
      (fun k hk => by simp only [W0] at hk; omega)
end
end WSR.PRE
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace WSR.PRE
open Light
inductive Item where
  | s0 (p : SB)
  | s1 (p : SB)
  | s2 (p : SB)
def Item.code : Item → Stmt
  | .s0 p => chk0 p
  | .s1 p => chk1 p
  | .s2 p => chk2 p
def Item.φ (N : ℕ) : Item → State → Prop
  | .s0 p => p.bf.Holds
  | .s1 p => fun σ => ∀ j < N, p.bf.Holds (σ.setv 24 j)
  | .s2 p => fun σ => ∀ j < N, ∀ j' < N, p.bf.Holds ((σ.setv 24 j).setv 25 j')
def Item.ψ (lim : Limits) (N : ℕ) : Item → State → Prop
  | .s0 p => fun σ => p.bf.Safe lim σ ∧ (1 : ℤ) ≤ lim.word
  | .s1 p => fun σ => σ.loc 0 = N ∧ (N : ℤ) + 1 ≤ lim.word ∧
        ∀ j < N, (p.bf.Safe lim (σ.setv 24 j) ∧ (1 : ℤ) ≤ lim.word)
  | .s2 p => fun σ => σ.loc 0 = N ∧ (N : ℤ) + 1 ≤ lim.word ∧ ∀ j < N,
        ((σ.setv 24 j).loc 0 = N ∧ (N : ℤ) + 1 ≤ lim.word ∧ ∀ j' < N,
          (p.bf.Safe lim ((σ.setv 24 j).setv 25 j') ∧ (1 : ℤ) ≤ lim.word))
def Item.cost (N : ℕ) : Item → ℕ
  | .s0 p => p.bf.cost + 6
  | .s1 p => N * (8 + (p.bf.cost + 6)) + 6
  | .s2 p => N * (8 + (N * (8 + (p.bf.cost + 6)) + 6)) + 6
def Item.vok : Item → Bool
  | .s0 p => decide (23 ∉ p.bf.vs ∧ 24 ∉ p.bf.vs ∧ 25 ∉ p.bf.vs ∧ 26 ∉ p.bf.vs)
  | .s1 p => decide (23 ∉ p.bf.vs ∧ 25 ∉ p.bf.vs ∧ 26 ∉ p.bf.vs)
  | .s2 p => decide (23 ∉ p.bf.vs ∧ 26 ∉ p.bf.vs)
def S0 : List ℕ := [0, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21]
def Item.okv : Item → Bool
  | .s0 p => p.okv S0 []
  | .s1 p => p.okv (24 :: S0) [24]
  | .s2 p => p.okv (24 :: 25 :: S0) [24, 25]
def Item.cb : Item → Bool
  | .s0 p => decide (p.bf.cost ≤ 2000)
  | .s1 p => decide (p.bf.cost ≤ 2000)
  | .s2 p => decide (p.bf.cost ≤ 2000)
section
variable {lim : Limits} {P : Program} {d : ℕ}
theorem Item.ck (it : Item) (N : ℕ) (h : it.vok = true) :
    Ck lim P d it.code (it.φ N) (it.ψ lim N) (it.cost N) := by
  cases it with
  | s0 p =>
    simp only [Item.vok, decide_eq_true_eq] at h
    exact chk0_ck p (fun k hk => by rcases hk with rfl | rfl | rfl | rfl <;> tauto)
  | s1 p =>
    simp only [Item.vok, decide_eq_true_eq] at h
    exact chk1_ck p N (fun k hk => by rcases hk with rfl | rfl | rfl <;> tauto)
  | s2 p =>
    simp only [Item.vok, decide_eq_true_eq] at h
    exact chk2_ck p N (fun k hk => by rcases hk with rfl | rfl <;> tauto)
def runL : List Item → Stmt
  | [] => .skip
  | it :: l => .seq it.code (runL l)
def allφ (N : ℕ) (l : List Item) (σ : State) : Prop := ∀ it ∈ l, it.φ N σ
def allψ (lim : Limits) (N : ℕ) (l : List Item) (σ : State) : Prop := ∀ it ∈ l, it.ψ lim N σ
def costL (N : ℕ) : List Item → ℕ
  | [] => 0
  | it :: l => it.cost N + costL N l
theorem runL_ck (N : ℕ) : ∀ (l : List Item), l.all Item.vok = true →
    Ck lim P d (runL l) (allφ N l) (allψ lim N l) (costL N l)
  | [], _ => by
    refine ⟨?_, fun _ _ _ _ => by simp [allφ], fun _ _ _ _ => by simp [allψ]⟩
    intro σ _
    refine Ends.skip' ⟨rfl, fun _ _ => rfl, ?_⟩
    simp [allφ, cl0]
  | it :: l, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    have h1 := Item.ck (lim := lim) (P := P) (d := d) it N h.1
    have h2 := runL_ck N l h.2
    have e1 : allφ N (it :: l) = fun σ => it.φ N σ ∧ allφ N l σ := by
      funext σ; simp [allφ]
    have e2 : allψ lim N (it :: l) = fun σ => it.ψ lim N σ ∧ allψ lim N l σ := by
      funext σ; simp [allψ]
    rw [e1, e2]
    exact Ck.seq h1 h2
theorem Item.ψ_of (it : Item) {N : ℕ} {σ : State} (hok : it.okv = true) (hn : Num lim N)
    (h0 : σ.loc 0 = N) (hm : MemB N σ.mem) (hS : ∀ x ∈ S0, 0 ≤ σ.loc x ∧ σ.loc x ≤ N) :
    it.ψ lim N σ := by
  have hw := hn.word
  have hN : (0 : ℤ) ≤ N := by positivity
  have hsq : (N : ℤ) + 20 ≤ ((N : ℤ) + 20) ^ 2 := by nlinarith
  have hw1 : (N : ℤ) + 1 ≤ lim.word := by nlinarith
  have hw0 : (1 : ℤ) ≤ lim.word := by nlinarith
  have h24 : ∀ x ∈ S0, x ≠ 24 := by decide
  have h25 : ∀ x ∈ S0, x ≠ 25 := by decide
  cases it with
  | s0 p =>
    refine ⟨SB.safe p hn h0 hm (SB.rng_of p S0 [] σ.loc hok hS (by simp)), hw0⟩
  | s1 p =>
    refine ⟨h0, hw1, fun j hj => ⟨SB.safe p hn (by simp [h0]) hm
      (SB.rng_of p (24 :: S0) [24] _ hok ?_ ?_), hw0⟩⟩
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · simp; omega
      · simp [h24 x hx]; exact hS x hx
    · intro x hx; simp at hx; subst hx; simp; omega
  | s2 p =>
    refine ⟨h0, hw1, fun j hj => ⟨by simp [h0], hw1, fun j' hj' => ⟨SB.safe p hn (by simp [h0]) hm
      (SB.rng_of p (24 :: 25 :: S0) [24, 25] _ hok ?_ ?_), hw0⟩⟩⟩
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | rfl | hx
      · simp; omega
      · simp; omega
      · simp [h24 x hx, h25 x hx]; exact hS x hx
    · intro x hx; simp at hx; rcases hx with rfl | rfl <;> simp <;> omega
theorem allψ_of (l : List Item) {N : ℕ} {σ : State} (hok : l.all Item.okv = true) (hn : Num lim N)
    (h0 : σ.loc 0 = N) (hm : MemB N σ.mem) (hS : ∀ x ∈ S0, 0 ≤ σ.loc x ∧ σ.loc x ≤ N) :
    allψ lim N l σ := by
  intro it hit
  rw [List.all_eq_true] at hok
  exact it.ψ_of (hok it hit) hn h0 hm hS
theorem Item.cost_le (it : Item) (N : ℕ) (h : it.cb = true) : it.cost N ≤ 4096 * (N + 1) ^ 2 := by
  cases it with
  | s0 p =>
    simp only [Item.cb, decide_eq_true_eq] at h
    simp only [Item.cost]
    have : 1 ≤ (N + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    nlinarith
  | s1 p =>
    simp only [Item.cb, decide_eq_true_eq] at h
    simp only [Item.cost]; nlinarith
  | s2 p =>
    simp only [Item.cb, decide_eq_true_eq] at h
    simp only [Item.cost]
    have : N * (8 + (p.bf.cost + 6)) ≤ N * 2014 := Nat.mul_le_mul_left _ (by omega)
    have : N * (8 + (N * (8 + (p.bf.cost + 6)) + 6)) ≤ N * (14 + N * 2014) :=
      Nat.mul_le_mul_left _ (by omega)
    nlinarith
theorem costL_le (N : ℕ) : ∀ (l : List Item), l.all Item.cb = true →
    costL N l ≤ l.length * (4096 * (N + 1) ^ 2)
  | [], _ => by simp [costL]
  | it :: l, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    have := Item.cost_le it N h.1
    have := costL_le N l h.2
    simp only [costL, List.length_cons]
    nlinarith
end
end WSR.PRE
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace WSR.PRE
open Light
def eN (k : ℕ) (c : ℕ) : Expr := .op .add (.op .mul (.const k) (.var 0)) (.const c)
def adr (k : ℕ) (e : Expr) : Expr := .op .add (eN (20 + k) 10) e
def ldD (k : ℕ) (e : Expr) : Expr := .load (.op .add (eN k 8) e)
def mone : Expr := .op .sub (.const 0) (.const 1)
def vx (x : ℕ) : Expr := .var x
def sel (u w : Expr) : Expr :=
  .op .add (.op .mul (.var 1) u) (.op .mul (.op .sub (.const 1) (.var 1)) w)
def setupBody : Stmt :=
  .seq (.store (adr 0 (vx 24)) (sel (ldD 12 (vx 24)) (.op .sub (.const 1) (ldD 12 (vx 24)))))
  (.seq (.store (adr 1 (vx 24)) (sel (ldD 13 (vx 24)) (ldD 14 (vx 24))))
  (.seq (.store (adr 2 (vx 24)) (sel (ldD 14 (vx 24)) (ldD 13 (vx 24))))
        (.store (adr 3 (vx 24)) (vx 0))))
def setupS : Stmt :=
  .seq (.set 23 (.const 1))
  (.seq (forL 24 (.const 0) (.var 0) setupBody)
        (.store (adr 4 (.const 0)) (.const 0)))
def mxStage : Stmt :=
  .seq (.set 27 mone) (.seq (mxS 24 27 (ld 1 (vx 24)))
  (.seq (.set 28 mone) (mxS 24 28 (ld 2 (vx 24)))))
def insS (u : ℕ) : Stmt :=
  .ite (.eq (vx u) (vx 0)) .skip
    (.ite (.lt (vx u) (vx (u + 1)))
      (.ite (.eq (ld 3 (vx u)) (vx 0))
        (.ite (.eq (ld 3 (vx (u + 1))) (vx 0))
          (.seq (.store (adr 3 (vx u)) (vx (u + 1))) (.store (adr 3 (vx (u + 1))) (vx u)))
          (.set 23 (.const 0)))
        (.ite (.eq (ld 3 (vx u)) (vx (u + 1))) .skip (.set 23 (.const 0))))
      (.set 23 (.const 0)))
def slotVars : List ℕ := [5, 7, 9, 14, 16, 18, 20]
def insAll : List ℕ → Stmt
  | [] => .skip
  | u :: l => .seq (insS u) (insAll l)
namespace F
def imp (p q : SB) : SB := .or (.not p) q
def le (a b : T) : SB := .not (.lt b a)
def ne (a b : T) : SB := .not (.eq a b)
def inV (y : ℕ) : SB := ne (.mt y) (.v 0)
def isAp (y : ℕ) : SB := .eq (.isA y) (.c 1)
def notA (y : ℕ) : SB := .eq (.isA y) (.c 0)
def onS (y u : ℕ) : SB := .or (.eq (.v y) (.v u)) (.eq (.v y) (.v (u + 1)))
def inH (y : ℕ) : SB := .or (.eq (.v y) (.v 11)) (.eq (.v y) (.v 12))
def inLin (y : ℕ) : SB := .or (onS y 5) (.or (onS y 7) (onS y 9))
def inOut (y : ℕ) : SB := .or (onS y 14) (.or (onS y 7) (onS y 16))
def frB (y : ℕ) : SB :=
  .and (.or (.and (.eq (.b y) (.v 3)) (.lt (.v 2) (.a y))) (.and (.lt (.v 2) (.a y)) (.lt (.v 3) (.b y))))
    (.and (.not (inH y)) (.not (inLin y)))
def inLA (y : ℕ) : SB := .and (isAp y) (.and (.eq (.a y) (.v 13)) (.lt (.v 3) (.b y)))
def inJ (y : ℕ) : SB :=
  .and (notA y) (.and (.eq (.b y) (.v 3)) (.and (.lt (.v 2) (.a y)) (.and (.not (inH y)) (.not (inV y)))))
def inD (y : ℕ) : SB :=
  .and (notA y) (.and (.lt (.v 2) (.a y)) (.and (.lt (.a y) (.v 13)) (.and (.lt (.v 3) (.b y))
    (.not (inV y)))))
def sameS (u w : ℕ) : SB := .and (.eq (.v u) (.v w)) (.eq (.v (u + 1)) (.v (w + 1)))
def inLinS (u : ℕ) : SB := .or (sameS u 5) (.or (sameS u 7) (sameS u 9))
def isNone (u : ℕ) : SB := .eq (.v u) (.v 0)
def avail (u : ℕ) : SB := .or (isNone u) (.or (inLinS u) (.and (frB u) (frB (u + 1))))
def shp (P : ℕ → ℕ → SB) (u : ℕ) : SB := .or (isNone u) (.or (P u (u + 1)) (P (u + 1) u))
def P1 (x y : ℕ) : SB := .and (isAp x) (.and (le (.a x) (.v 13)) (.lt (.v 13) (.a y)))
def P2 (x y : ℕ) : SB :=
  .and (isAp x) (.and (notA y) (.and (.lt (.a x) (.v 13)) (.and (.eq (.a y) (.v 13)) (.lt (.v 3) (.b y)))))
def P3 (x y : ℕ) : SB := .and (frB x) (.and (isAp x) (.and (.lt (.a x) (.v 13)) (inLA y)))
def P4 (x y : ℕ) : SB :=
  .and (frB x) (.and (isAp x) (.and (.eq (.a x) (.v 13)) (.and (.eq (.b x) (.v 3)) (inLA y))))
def K0 : SB := .and (le (.v 2) (.v 27)) (.and (le (.v 3) (.v 28)) (.and (.lt (.v 2) (.v 13)) (le (.v 13) (.v 27))))
def K1 : SB := imp (inH 24) (.and (notA 24) (.and (.eq (.b 24) (.v 3)) (.lt (.v 2) (.a 24))))
def K2 : SB := .and (avail 14) (.and (avail 16) (.and (avail 18) (avail 20)))
def K3 : SB := .and (.or (isNone 18) (.not (inLinS 18))) (.or (isNone 20) (.not (inLinS 20)))
def K4 : SB := .and (shp P1 14) (.and (shp P2 16) (.and (shp P3 18) (shp P4 20)))
def K5 : SB := imp (inV 24) (le (.q 24) (.kap 24))
def K6 : SB := imp (inV 24) (imp (frB 24) (imp (notA 24) (imp (.eq (.b 24) (.v 3)) (.eq (.q 24) (.v 3)))))
def K7 : SB := imp (inV 24) (imp (isAp 24) (imp (le (.a 24) (.v 13)) (imp (.lt (.v 13) (.q 24)) (onS 24 14))))
def K8 : SB := imp (inV 24) (imp (notA 24) (imp (le (.b 24) (.v 3)) (imp (.lt (.v 3) (.q 24)) (onS 24 7))))
def K9 : SB := imp (inV 24) (imp (isAp 24) (imp (.lt (.v 13) (.a 24)) (imp (le (.b 24) (.v 3)) (le (.q 24) (.v 13)))))
def K10 : SB := imp (inV 24) (imp (notA 24) (imp (.lt (.v 3) (.b 24)) (imp (le (.a 24) (.v 13))
  (imp (.lt (.v 3) (.q 24)) (.and (.eq (.a 24) (.v 13)) (onS 24 16))))))
def K11 : SB := imp (inV 24) (imp (.lt (.v 13) (.a 24)) (imp (.lt (.v 3) (.b 24)) (.or (onS 24 14) (onS 24 7))))
def K12 : SB := imp (inV 24) (imp (notA 24) (imp (.eq (.a 24) (.v 13)) (imp (.lt (.v 3) (.b 24)) (inOut 24))))
def K13 : SB := imp (inV 24) (.or (inOut 24) (.and (imp (isAp 24) (le (.q 24) (.v 13)))
  (imp (notA 24) (le (.q 24) (.v 3)))))
def K14 : SB := imp (.or (inJ 24) (inD 24)) (le (.v 3) (.kap 24))
def K15 : SB := imp (inLA 24) (.or (inV 24) (le (.v 13) (.kap 24)))
def K16 : SB := imp (inV 24) (imp (inV 25) (imp (ne (.v 24) (.v 25))
  (.not (.and (.lt (.r 24 25) (.q 24)) (.lt (.r 25 24) (.q 25))))))
def K17 : SB := imp (.or (inJ 24) (inD 24)) (imp (inV 25)
  (.not (.and (.lt (.r 24 25) (.v 3)) (.lt (.r 25 24) (.q 25)))))
def K18 : SB := imp (inLA 24) (imp (.not (inV 24)) (imp (inV 25)
  (.not (.and (.lt (.r 24 25) (.v 13)) (.lt (.r 25 24) (.q 25))))))
def K19 : SB := imp (.lt (.c 0) (.v 22)) (imp (inV 24) (imp (isAp 24)
  (.not (.and (.lt (.v 13) (.q 24)) (.lt (.b 24) (.v 3))))))
def pTh : SB := .and (inLA 24) (.and (inV 24) (.not (inOut 24)))
def pNB : SB := .and (notA 24) (.and (.eq (.a 24) (.v 13)) (.and (.lt (.v 3) (.b 24)) (.not (inV 24))))
def K20 : SB := .and (le (.v 29) (.c 2)) (le (.v 22) (.v 32))
end F
open F in
def items : List Item :=
  [.s0 K0, .s1 K1, .s0 K2, .s0 K3, .s0 K4, .s1 K5, .s1 K6, .s1 K7, .s1 K8, .s1 K9, .s1 K10,
   .s1 K11, .s1 K12, .s1 K13, .s1 K14, .s1 K15, .s2 K16, .s2 K17, .s2 K18, .s1 K19]
theorem items_vok : items.all Item.vok = true := by decide
theorem items_okv : items.all Item.okv = true := by decide
theorem items_cb : items.all Item.cb = true := by decide
def cntStage : Stmt :=
  .seq (.set 29 (.const 0)) (.seq (cntS 24 29 26 F.pTh.bf)
  (.seq (.set 30 (.var 0)) (.seq (minS 24 30 26 F.pTh.bf)
  (.seq (.set 31 (.var 0)) (.seq (maxS 24 31 26 F.pTh.bf)
  (.seq (.set 32 (.const 0)) (cntS 24 32 26 F.pNB.bf)))))))
def outStage : Stmt :=
  .seq (chk0 F.K20)
  (.seq (.store (eN 20 8) (vx 30))
  (.seq (.ite (.eq (vx 29) (.const 2)) (.store (eN 20 9) (vx 31)) (.store (eN 20 9) (vx 0)))
        (.set 0 (vx 23))))
def bodyPre : Stmt :=
  .seq setupS (.seq mxStage (.seq (insAll slotVars) (.seq (runL items) (.seq cntStage outStage))))
end WSR.PRE
namespace WSR
def progPre : List (ℕ × Light.Stmt) := [(31, PRE.bodyPre)]
end WSR
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace WSR.PRE
open TwoMasterRoommates.Capped
section
variable {N : ℕ}
theorem inVB_nil (x : Fin N) : inVB [] x = false := rfl
theorem inVB_cons (o : Option (ActualEdge N)) (L : List (Option (ActualEdge N))) (x : Fin N) :
    inVB (o :: L) x = (onO x o || inVB L x) := by
  simp [inVB, List.any_cons]
theorem inVB_append (L L' : List (Option (ActualEdge N))) (x : Fin N) :
    inVB (L ++ L') x = (inVB L x || inVB L' x) := by
  simp [inVB, List.any_append]
theorem mateL_append (L L' : List (Option (ActualEdge N))) (x : Fin N) :
    mateL (L ++ L') x = if inVB L x then mateL L x else mateL L' x := by
  induction L with
  | nil => simp [inVB_nil]
  | cons o L ih =>
    cases o with
    | none => simp [mateL, inVB_cons, onO, ih]
    | some e =>
      by_cases h1 : x = e.1
      · simp [mateL, inVB_cons, onO, h1]
      · by_cases h2 : x = e.2
        · simp [mateL, inVB_cons, onO, h2]
        · simp [mateL, inVB_cons, onO, h1, h2, ih]
theorem mateL_not (L : List (Option (ActualEdge N))) (x : Fin N) (h : inVB L x = false) :
    mateL L x = x := by
  induction L with
  | nil => rfl
  | cons o L ih =>
    rw [inVB_cons, Bool.or_eq_false_iff] at h
    cases o with
    | none => simp [mateL, ih h.2]
    | some e =>
      simp only [onO, decide_eq_false_iff_not, not_or] at h
      simp [mateL, h.1.1, h.1.2, ih h.2]
theorem mateL_spec (L : List (Option (ActualEdge N))) (x : Fin N) (h : inVB L x = true) :
    ∃ e, some e ∈ L ∧ ((x = e.1 ∧ mateL L x = e.2) ∨ (x = e.2 ∧ x ≠ e.1 ∧ mateL L x = e.1)) := by
  induction L with
  | nil => simp [inVB_nil] at h
  | cons o L ih =>
    rw [inVB_cons] at h
    cases o with
    | none =>
      obtain ⟨e, he, h'⟩ := ih (by simpa [onO] using h)
      exact ⟨e, by simp [he], by simpa [mateL] using h'⟩
    | some e =>
      by_cases h1 : x = e.1
      · exact ⟨e, by simp, Or.inl ⟨h1, by simp [mateL, h1]⟩⟩
      · by_cases h2 : x = e.2
        · exact ⟨e, by simp, Or.inr ⟨h2, h1, by simp [mateL, h1, h2]⟩⟩
        · have h' : inVB L x = true := by simpa [onO, h1, h2] using h
          obtain ⟨e', he', h''⟩ := ih h'
          exact ⟨e', by simp [he'], by simpa [mateL, h1, h2] using h''⟩
theorem inVB_iff (L : List (Option (ActualEdge N))) (x : Fin N) :
    inVB L x = true ↔ ∃ e, some e ∈ L ∧ (x = e.1 ∨ x = e.2) := by
  simp only [inVB, List.any_eq_true]
  constructor
  · rintro ⟨o, ho, h⟩
    cases o with
    | none => simp [onO] at h
    | some e => exact ⟨e, ho, by simpa [onO] using h⟩
  · rintro ⟨e, he, h⟩
    exact ⟨some e, he, by simpa [onO] using h⟩
def GoodL (L : List (Option (ActualEdge N))) : Prop :=
  (∀ e, some e ∈ L → e.1 < e.2) ∧
  (∀ e e', some e ∈ L → some e' ∈ L → e ≠ e' →
      e.1 ≠ e'.1 ∧ e.1 ≠ e'.2 ∧ e.2 ≠ e'.1 ∧ e.2 ≠ e'.2)
theorem GoodL_nil : GoodL ([] : List (Option (ActualEdge N))) := by simp [GoodL]
theorem GoodL_none (L : List (Option (ActualEdge N))) : GoodL (L ++ [none]) ↔ GoodL L := by
  simp [GoodL]
theorem GoodL_prefix (L L' : List (Option (ActualEdge N))) (h : GoodL (L ++ L')) : GoodL L :=
  ⟨fun e he => h.1 e (by simp [he]), fun e e' he he' hne => h.2 e e' (by simp [he]) (by simp [he']) hne⟩
theorem good_mate {L : List (Option (ActualEdge N))} (hL : GoodL L) {e : ActualEdge N}
    (he : some e ∈ L) : mateL L e.1 = e.2 ∧ mateL L e.2 = e.1 := by
  have hlt := hL.1 e he
  have h1 : inVB L e.1 = true := (inVB_iff L e.1).2 ⟨e, he, Or.inl rfl⟩
  have h2 : inVB L e.2 = true := (inVB_iff L e.2).2 ⟨e, he, Or.inr rfl⟩
  constructor
  · obtain ⟨e', he', h⟩ := mateL_spec L e.1 h1
    by_cases hee : e = e'
    · subst hee
      rcases h with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · exact absurd h (ne_of_lt hlt)
    · have := hL.2 e e' he he' hee
      rcases h with ⟨h, _⟩ | ⟨h, _⟩
      · exact absurd h this.1
      · exact absurd h this.2.1
  · obtain ⟨e', he', h⟩ := mateL_spec L e.2 h2
    by_cases hee : e = e'
    · subst hee
      rcases h with ⟨h, _⟩ | ⟨_, _, h⟩
      · exact absurd h.symm (ne_of_lt hlt)
      · exact h
    · have := hL.2 e e' he he' hee
      rcases h with ⟨h, _⟩ | ⟨h, _⟩
      · exact absurd h this.2.2.1
      · exact absurd h this.2.2.2
def fM (L : List (Option (ActualEdge N))) (j : ℕ) : ℤ :=
  if h : j < N then (if inVB L ⟨j, h⟩ then ((mateL L ⟨j, h⟩ : ℕ) : ℤ) else N) else 0
theorem fM_fin (L : List (Option (ActualEdge N))) (x : Fin N) :
    fM L x = if inVB L x then ((mateL L x : ℕ) : ℤ) else N := by
  simp [fM, x.isLt]
theorem fM_bnd (L : List (Option (ActualEdge N))) (j : ℕ) : 0 ≤ fM L j ∧ fM L j ≤ N := by
  unfold fM
  split_ifs <;> simp <;> omega
theorem fM_eq_N (L : List (Option (ActualEdge N))) (x : Fin N) :
    fM L x = N ↔ inVB L x = false := by
  rw [fM_fin]
  split_ifs with h
  · simp [h]; have := (mateL L x).isLt; omega
  · simp_all
theorem GoodL_snoc {L : List (Option (ActualEdge N))} (hL : GoodL L) (e : ActualEdge N) :
    GoodL (L ++ [some e]) ↔ e.1 < e.2 ∧
      ((fM L e.1 = N ∧ fM L e.2 = N) ∨ fM L e.1 = (e.2 : ℕ)) := by
  rw [fM_eq_N, fM_eq_N]
  constructor
  · intro h
    have hlt := h.1 e (by simp)
    refine ⟨hlt, ?_⟩
    by_cases hin : some e ∈ L
    · right
      rw [fM_fin, if_pos ((inVB_iff L e.1).2 ⟨e, hin, Or.inl rfl⟩), (good_mate hL hin).1]
    · left
      constructor
      · by_contra hc
        rw [Bool.not_eq_false] at hc
        obtain ⟨e', he', hx⟩ := (inVB_iff L e.1).1 hc
        have hne : e ≠ e' := fun h' => hin (h' ▸ he')
        have := h.2 e e' (by simp) (by simp [he']) hne
        rcases hx with hx | hx
        · exact this.1 hx
        · exact this.2.1 hx
      · by_contra hc
        rw [Bool.not_eq_false] at hc
        obtain ⟨e', he', hx⟩ := (inVB_iff L e.2).1 hc
        have hne : e ≠ e' := fun h' => hin (h' ▸ he')
        have := h.2 e e' (by simp) (by simp [he']) hne
        rcases hx with hx | hx
        · exact this.2.2.1 hx
        · exact this.2.2.2 hx
  · rintro ⟨hlt, h | h⟩
    · refine ⟨fun e' he' => ?_, fun e1 e2 he1 he2 hne => ?_⟩
      · simp at he'; rcases he' with he' | he'
        · exact hL.1 e' he'
        · subst he'; exact hlt
      · have key : ∀ e', some e' ∈ L → e.1 ≠ e'.1 ∧ e.1 ≠ e'.2 ∧ e.2 ≠ e'.1 ∧ e.2 ≠ e'.2 := by
          intro e' he'
          have a1 : inVB L e'.1 = true := (inVB_iff L _).2 ⟨e', he', Or.inl rfl⟩
          have a2 : inVB L e'.2 = true := (inVB_iff L _).2 ⟨e', he', Or.inr rfl⟩
          refine ⟨?_, ?_, ?_, ?_⟩ <;> intro hc
          · rw [hc] at h; simp_all
          · rw [hc] at h; simp_all
          · rw [hc] at h; simp_all
          · rw [hc] at h; simp_all
        simp at he1 he2
        rcases he1 with he1 | he1 <;> rcases he2 with he2 | he2
        · exact hL.2 e1 e2 he1 he2 hne
        · subst he2; have := key e1 he1; exact ⟨Ne.symm this.1, Ne.symm this.2.2.1,
            Ne.symm this.2.1, Ne.symm this.2.2.2⟩
        · subst he1; exact key e2 he2
        · subst he1 he2; exact absurd rfl hne
    · 
      have hin1 : inVB L e.1 = true := by
        by_contra hc; rw [Bool.not_eq_true] at hc; rw [fM_fin, if_neg (by simp [hc])] at h
        have := e.2.isLt; omega
      rw [fM_fin, if_pos hin1] at h
      have hm : mateL L e.1 = e.2 := Fin.ext (by exact_mod_cast h)
      obtain ⟨e', he', hx⟩ := mateL_spec L e.1 hin1
      have hee : e' = e := by
        rcases hx with ⟨h1, h2⟩ | ⟨h1, _, h2⟩
        · exact Prod.ext h1.symm (h2.symm.trans hm)
        · exfalso
          have := hL.1 e' he'
          rw [hm] at h2
          rw [← h1, ← h2] at this
          exact lt_asymm hlt this
      subst hee
      refine ⟨fun e1 he1 => ?_, fun e1 e2 he1 he2 hne => ?_⟩
      · simp at he1; rcases he1 with he1 | he1
        · exact hL.1 e1 he1
        · subst he1; exact hlt
      · simp at he1 he2
        have h1' : some e1 ∈ L := by rcases he1 with h | h; exact h; subst h; exact he'
        have h2' : some e2 ∈ L := by rcases he2 with h | h; exact h; subst h; exact he'
        exact hL.2 e1 e2 h1' h2' hne
theorem fM_snoc_none (L : List (Option (ActualEdge N))) : fM (L ++ [none]) = fM L := by
  funext j
  unfold fM
  by_cases hj : j < N
  · have h0 : inVB [none] (⟨j, hj⟩ : Fin N) = false := rfl
    simp only [hj, dite_true, inVB_append, h0, Bool.or_false, mateL_append]
    by_cases hb : inVB L ⟨j, hj⟩ = true <;> simp [hb]
  · simp [hj]
theorem fM_snoc_old {L : List (Option (ActualEdge N))} {e : ActualEdge N}
    (h1 : inVB L e.1 = true) (h2 : inVB L e.2 = true) : fM (L ++ [some e]) = fM L := by
  funext j
  unfold fM
  by_cases hj : j < N
  · simp only [hj, dite_true, inVB_append, mateL_append]
    by_cases hb : inVB L ⟨j, hj⟩ = true
    · simp [hb]
    · have h0 : inVB [some e] (⟨j, hj⟩ : Fin N) = false := by
        simp only [inVB_cons, inVB_nil, Bool.or_false, onO, decide_eq_false_iff_not, not_or]
        exact ⟨fun h => hb (h ▸ h1), fun h => hb (h ▸ h2)⟩
      simp [hb, h0]
  · simp [hj]
theorem fM_snoc_new {L : List (Option (ActualEdge N))} {e : ActualEdge N} (hlt : e.1 < e.2)
    (h1 : inVB L e.1 = false) (h2 : inVB L e.2 = false) (j : ℕ) :
    fM (L ++ [some e]) j =
      if j = (e.1 : ℕ) then ((e.2 : ℕ) : ℤ) else if j = (e.2 : ℕ) then ((e.1 : ℕ) : ℤ) else fM L j := by
  have hne : e.2 ≠ e.1 := (ne_of_lt hlt).symm
  unfold fM
  by_cases hj : j < N
  · simp only [hj, dite_true, inVB_append, mateL_append]
    by_cases je1 : j = (e.1 : ℕ)
    · have hx : (⟨j, hj⟩ : Fin N) = e.1 := Fin.ext je1
      rw [hx, h1]; simp [inVB_cons, inVB_nil, onO, mateL, je1]
    · by_cases je2 : j = (e.2 : ℕ)
      · have hx : (⟨j, hj⟩ : Fin N) = e.2 := Fin.ext je2
        have hne' : (e.2 : ℕ) ≠ e.1 := fun h => hne (Fin.ext h)
        rw [hx, h2]; simp [inVB_cons, inVB_nil, onO, mateL, je2, hne, hne', Ne.symm hne']
      · have a1 : (⟨j, hj⟩ : Fin N) ≠ e.1 := fun h => je1 (by rw [← h])
        have a2 : (⟨j, hj⟩ : Fin N) ≠ e.2 := fun h => je2 (by rw [← h])
        have h0 : inVB [some e] (⟨j, hj⟩ : Fin N) = false := by
          simp [inVB_cons, inVB_nil, onO, a1, a2]
        by_cases hb : inVB L ⟨j, hj⟩ = true <;> simp [hb, h0, je1, je2]
  · have a1 : j ≠ (e.1 : ℕ) := fun h => hj (h ▸ e.1.isLt)
    have a2 : j ≠ (e.2 : ℕ) := fun h => hj (h ▸ e.2.isLt)
    simp [hj, a1, a2]
theorem eU_some (e : ActualEdge N) : eU N (some e) = (e.1 : ℕ) := rfl
theorem eV_some (e : ActualEdge N) : eV N (some e) = (e.2 : ℕ) := rfl
theorem eU_bnd (o : Option (ActualEdge N)) : 0 ≤ eU N o ∧ eU N o ≤ N := by
  cases o with
  | none => simp [eU]
  | some e => have := e.1.isLt; simp [eU]
theorem eV_bnd (o : Option (ActualEdge N)) : 0 ≤ eV N o ∧ eV N o ≤ N := by
  cases o with
  | none => simp [eV]
  | some e => have := e.2.isLt; simp [eV]
theorem eU_eq_N (o : Option (ActualEdge N)) : eU N o = N ↔ o = none := by
  cases o with
  | none => simp [eU]
  | some e => simp [eU]; exact ne_of_lt e.1.isLt
theorem eUV_inj (o o' : Option (ActualEdge N)) :
    (eU N o = eU N o' ∧ eV N o = eV N o') ↔ o = o' := by
  constructor
  · rintro ⟨h1, h2⟩
    cases o with
    | none =>
      cases o' with
      | none => rfl
      | some e => simp [eU] at h1; exact absurd h1.symm (ne_of_lt e.1.isLt)
    | some e =>
      cases o' with
      | none => simp [eU] at h1; exact absurd h1 (ne_of_lt e.1.isLt)
      | some e' =>
        simp only [eU, eV, Nat.cast_inj] at h1 h2
        rw [Fin.val_eq_val] at h1 h2
        exact congrArg some (Prod.ext h1 h2)
  · rintro rfl; exact ⟨rfl, rfl⟩
theorem onO_iff (x : Fin N) (o : Option (ActualEdge N)) :
    onO x o = true ↔ ((x : ℕ) : ℤ) = eU N o ∨ ((x : ℕ) : ℤ) = eV N o := by
  cases o with
  | none => have := x.isLt; simp [onO, eU, eV]; omega
  | some e => simp [onO, eU, eV, Fin.val_eq_val]
theorem hc1_bnd (h : Finset (Fin N)) : 0 ≤ hc1 N h ∧ hc1 N h ≤ N := by
  unfold hc1; split_ifs <;> simp <;> omega
theorem hc2_bnd (h : Finset (Fin N)) : 0 ≤ hc2 N h ∧ hc2 N h ≤ N := by
  unfold hc2; split_ifs <;> simp <;> omega
theorem mem_hc (h : Finset (Fin N)) (hc : h.card ≤ 2) (x : Fin N) :
    x ∈ h ↔ ((x : ℕ) : ℤ) = hc1 N h ∨ ((x : ℕ) : ℤ) = hc2 N h := by
  constructor
  · intro hx
    have hne : h.Nonempty := ⟨x, hx⟩
    by_cases hmin : x = h.min' hne
    · left; simp [hc1, hne, hmin]
    · right
      have h2 : 2 ≤ h.card := by
        have : ({h.min' hne, x} : Finset (Fin N)) ⊆ h := by
          intro y hy; simp at hy; rcases hy with rfl | rfl
          · exact Finset.min'_mem h hne
          · exact hx
        have := Finset.card_le_card this
        rw [Finset.card_pair (Ne.symm hmin)] at this; exact this
      have hmax : x = h.max' hne := by
        by_contra hmax
        have : ({h.min' hne, x, h.max' hne} : Finset (Fin N)) ⊆ h := by
          intro y hy; simp at hy; rcases hy with rfl | rfl | rfl
          · exact Finset.min'_mem h hne
          · exact hx
          · exact Finset.max'_mem h hne
        have hc3 := Finset.card_le_card this
        have hlt : h.min' hne < h.max' hne := by
          have := Finset.min'_le h x hx; have := Finset.le_max' h x hx
          rcases lt_or_eq_of_le (Finset.min'_le h x hx) with a | a
          · exact lt_of_lt_of_le a (Finset.le_max' h x hx)
          · exact absurd a.symm hmin
        rw [Finset.card_insert_of_notMem, Finset.card_pair hmax] at hc3
        · omega
        · simp; exact ⟨Ne.symm hmin, ne_of_lt hlt⟩
      simp [hc2, hne, h2, hmax]
  · rintro (h1 | h1)
    · unfold hc1 at h1
      split_ifs at h1 with hne
      · have := Fin.ext (by exact_mod_cast h1 : (x : ℕ) = (h.min' hne : ℕ))
        rw [this]; exact Finset.min'_mem h hne
      · exact absurd h1 (by have := x.isLt; omega)
    · unfold hc2 at h1
      split_ifs at h1 with hne
      · have := Fin.ext (by exact_mod_cast h1 : (x : ℕ) = (h.max' hne.1 : ℕ))
        rw [this]; exact Finset.max'_mem h hne.1
      · exact absurd h1 (by have := x.isLt; omega)
theorem le_foldl_max_iff (l : List ℤ) : ∀ (a c : ℤ), c ≤ l.foldl max a ↔ c ≤ a ∨ ∃ y ∈ l, c ≤ y := by
  induction l with
  | nil => intro a c; simp
  | cons y l ih =>
    intro a c
    simp only [List.foldl_cons, List.mem_cons, exists_eq_or_imp]
    rw [ih, le_max_iff]
    tauto
theorem le_maxRank_iff (f : Fin N → ℤ) (c : ℤ) : c ≤ maxRank f ↔ c ≤ -1 ∨ ∃ x, c ≤ f x := by
  classical
  unfold maxRank
  rw [le_foldl_max_iff]
  simp [attained]
end
end WSR.PRE
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace WSR.PRE
open Light TwoMasterRoommates.Capped
section
variable {N : ℕ}
def scLay (G : Instance ℤ N) (L : List (Option (ActualEdge N))) (j : ℕ) : ℤ :=
  if h : j < N then (if G.isA ⟨j, h⟩ then 1 else 0)
  else if h2 : j < 2 * N then G.a ⟨j - N, by omega⟩
  else if h3 : j < 3 * N then G.b ⟨j - 2 * N, by omega⟩
  else if j < 4 * N then fM L (j - 3 * N)
  else 0
def kfun (G : Instance ℤ N) (j : ℕ) : ℤ := if h : j < N then capCode N (G.κ ⟨j, h⟩) else 0
variable (G : Instance ℤ N) (L : List (Option (ActualEdge N)))
theorem scLay_isA (x : Fin N) : scLay G L x = if G.isA x then 1 else 0 := by
  simp [scLay, x.isLt]
theorem scLay_a (x : Fin N) : scLay G L (N + x) = G.a x := by
  have h1 : ¬ (N + (x : ℕ) < N) := by omega
  have h2 : N + (x : ℕ) < 2 * N := by omega
  simp only [scLay, h1, h2, dite_false, dite_true]
  congr 1; ext; simp
theorem scLay_b (x : Fin N) : scLay G L (2 * N + x) = G.b x := by
  have h1 : ¬ (2 * N + (x : ℕ) < N) := by omega
  have h2 : ¬ (2 * N + (x : ℕ) < 2 * N) := by omega
  have h3 : 2 * N + (x : ℕ) < 3 * N := by omega
  simp only [scLay, h1, h2, h3, dite_false, dite_true]
  congr 1; ext; simp
theorem scLay_mt (x : Fin N) : scLay G L (3 * N + x) = fM L x := by
  have h1 : ¬ (3 * N + (x : ℕ) < N) := by omega
  have h2 : ¬ (3 * N + (x : ℕ) < 2 * N) := by omega
  have h3 : ¬ (3 * N + (x : ℕ) < 3 * N) := by omega
  have h4 : 3 * N + (x : ℕ) < 4 * N := by omega
  simp only [scLay, h1, h2, h3, h4, dite_false, if_true]
  congr 1; omega
theorem kfun_fin (x : Fin N) : kfun G x = capCode N (G.κ x) := by simp [kfun, x.isLt]
theorem scLay_bnd (hG : ∀ x, 0 ≤ G.a x ∧ G.a x < N ∧ 0 ≤ G.b x ∧ G.b x < N) : ScB N (scLay G L) := by
  intro j _
  unfold scLay
  split_ifs with h1 h2 h3 h4
  · simp; omega
  · simp
  · have := hG ⟨j - N, by omega⟩; omega
  · have := hG ⟨j - 2 * N, by omega⟩; omega
  · exact fM_bnd L _
  · simp
variable {G L}
variable {ρ : ℕ → ℤ} {kf : ℕ → ℤ}
theorem tv (y : ℕ) {sc : ℕ → ℤ} : (T.v y).sem N ρ sc kf = ρ y := rfl
theorem tc (n : ℕ) {sc : ℕ → ℤ} : (T.c n).sem N ρ sc kf = n := rfl
theorem ev_v {y : ℕ} {x : Fin N} (hx : ρ y = ((x : ℕ) : ℤ)) : (T.v y).sem N ρ (scLay G L) kf = x := hx
theorem ev_isA {y : ℕ} {x : Fin N} (hx : ρ y = ((x : ℕ) : ℤ)) :
    (T.isA y).sem N ρ (scLay G L) kf = if G.isA x then 1 else 0 := by
  simp only [T.sem, hx, Int.toNat_natCast, scLay_isA]
theorem ev_a {y : ℕ} {x : Fin N} (hx : ρ y = ((x : ℕ) : ℤ)) :
    (T.a y).sem N ρ (scLay G L) kf = G.a x := by
  simp only [T.sem, hx, Int.toNat_natCast, scLay_a]
theorem ev_b {y : ℕ} {x : Fin N} (hx : ρ y = ((x : ℕ) : ℤ)) :
    (T.b y).sem N ρ (scLay G L) kf = G.b x := by
  simp only [T.sem, hx, Int.toNat_natCast, scLay_b]
theorem ev_mt {y : ℕ} {x : Fin N} (hx : ρ y = ((x : ℕ) : ℤ)) :
    (T.mt y).sem N ρ (scLay G L) kf = fM L x := by
  simp only [T.sem, hx, Int.toNat_natCast, scLay_mt]
theorem ev_kap {y : ℕ} {x : Fin N} (hx : ρ y = ((x : ℕ) : ℤ)) :
    (T.kap y).sem N ρ (scLay G L) (kfun G) = capCode N (G.κ x) := by
  simp only [T.sem, hx, Int.toNat_natCast, kfun_fin]
theorem ev_r {y z : ℕ} {x x' : Fin N} (hx : ρ y = ((x : ℕ) : ℤ)) (hx' : ρ z = ((x' : ℕ) : ℤ)) :
    (T.r y z).sem N ρ (scLay G L) kf = G.r x x' := by
  simp only [T.sem, hx, hx', Int.toNat_natCast, scLay_isA, scLay_a, scLay_b, Instance.r]
  split_ifs <;> ring
theorem ev_q {y : ℕ} {x : Fin N} (hx : ρ y = ((x : ℕ) : ℤ)) (hin : inVB L x = true) :
    (T.q y).sem N ρ (scLay G L) kf = QL G L x := by
  simp only [T.sem, hx, Int.toNat_natCast, scLay_isA, scLay_mt, fM_fin, hin, if_true,
    scLay_a, scLay_b, QL, Instance.r]
  split_ifs <;> ring
theorem sv_imp (p q : SB) : (F.imp p q).sem N ρ (scLay G L) kf ↔
    (p.sem N ρ (scLay G L) kf → q.sem N ρ (scLay G L) kf) := by
  simp only [F.imp, SB.sem]; tauto
theorem sv_le (a b : T) : (F.le a b).sem N ρ (scLay G L) kf ↔
    a.sem N ρ (scLay G L) kf ≤ b.sem N ρ (scLay G L) kf := by
  simp only [F.le, SB.sem, not_lt]
theorem sv_ne (a b : T) : (F.ne a b).sem N ρ (scLay G L) kf ↔
    a.sem N ρ (scLay G L) kf ≠ b.sem N ρ (scLay G L) kf := by
  simp only [F.ne, SB.sem]
theorem sv_inV {y : ℕ} {x : Fin N} (h0 : ρ 0 = N) (hx : ρ y = ((x : ℕ) : ℤ)) :
    (F.inV y).sem N ρ (scLay G L) kf ↔ inVB L x = true := by
  simp only [F.inV, sv_ne, ev_mt hx, tv, tc, h0, ne_eq, fM_eq_N, Bool.not_eq_false]
theorem sv_isAp {y : ℕ} {x : Fin N} (hx : ρ y = ((x : ℕ) : ℤ)) :
    (F.isAp y).sem N ρ (scLay G L) kf ↔ G.isA x = true := by
  simp only [F.isAp, SB.sem, ev_isA hx, tv, tc]
  split_ifs with h <;> simp [h]
theorem sv_notA {y : ℕ} {x : Fin N} (hx : ρ y = ((x : ℕ) : ℤ)) :
    (F.notA y).sem N ρ (scLay G L) kf ↔ G.isA x = false := by
  simp only [F.notA, SB.sem, ev_isA hx, tv, tc]
  split_ifs with h <;> simp [h]
theorem sv_onS {y u : ℕ} {x : Fin N} {o : Option (ActualEdge N)} (hx : ρ y = ((x : ℕ) : ℤ))
    (hu : ρ u = eU N o) (hw : ρ (u + 1) = eV N o) :
    (F.onS y u).sem N ρ (scLay G L) kf ↔ onO x o = true := by
  simp only [F.onS, SB.sem, tv, tc, hx, hu, hw, onO_iff]
end
structure Env (N : ℕ) (G : Instance ℤ N) (s : BatchState N) (I : ℤ)
    (teb tz hl ht : Option (ActualEdge N)) (q2 : ℕ) (ρ : ℕ → ℤ) : Prop where
  r0 : ρ 0 = N
  r2 : ρ 2 = s.i
  r3 : ρ 3 = s.j
  r5 : ρ 5 = eU N s.ea
  r6 : ρ 6 = eV N s.ea
  r7 : ρ 7 = eU N s.eb
  r8 : ρ 8 = eV N s.eb
  r9 : ρ 9 = eU N s.z
  r10 : ρ 10 = eV N s.z
  r11 : ρ 11 = hc1 N s.h
  r12 : ρ 12 = hc2 N s.h
  r13 : ρ 13 = I
  r14 : ρ 14 = eU N teb
  r15 : ρ 15 = eV N teb
  r16 : ρ 16 = eU N tz
  r17 : ρ 17 = eV N tz
  r18 : ρ 18 = eU N hl
  r19 : ρ 19 = eV N hl
  r20 : ρ 20 = eU N ht
  r21 : ρ 21 = eV N ht
  r22 : ρ 22 = q2
  r27 : ρ 27 = maxRank G.a
  r28 : ρ 28 = maxRank G.b
  hc : s.h.card ≤ 2
section
variable {N : ℕ} {G : Instance ℤ N} {s : BatchState N} {I : ℤ}
  {teb tz hl ht : Option (ActualEdge N)} {q2 : ℕ} {ρ : ℕ → ℤ}
theorem Env.upd (E : Env N G s I teb tz hl ht q2 ρ) (k : ℕ) (hk : k = 24 ∨ k = 25) (v : ℤ) :
    Env N G s I teb tz hl ht q2 (Function.update ρ k v) := by
  have h : ∀ i, i ≠ 24 → i ≠ 25 → Function.update ρ k v i = ρ i :=
    fun i h1 h2 => Function.update_of_ne (by omega) _ _
  exact ⟨(h 0 (by omega) (by omega)).trans E.r0, (h 2 (by omega) (by omega)).trans E.r2,
    (h 3 (by omega) (by omega)).trans E.r3, (h 5 (by omega) (by omega)).trans E.r5,
    (h 6 (by omega) (by omega)).trans E.r6, (h 7 (by omega) (by omega)).trans E.r7,
    (h 8 (by omega) (by omega)).trans E.r8, (h 9 (by omega) (by omega)).trans E.r9,
    (h 10 (by omega) (by omega)).trans E.r10, (h 11 (by omega) (by omega)).trans E.r11,
    (h 12 (by omega) (by omega)).trans E.r12, (h 13 (by omega) (by omega)).trans E.r13,
    (h 14 (by omega) (by omega)).trans E.r14, (h 15 (by omega) (by omega)).trans E.r15,
    (h 16 (by omega) (by omega)).trans E.r16, (h 17 (by omega) (by omega)).trans E.r17,
    (h 18 (by omega) (by omega)).trans E.r18, (h 19 (by omega) (by omega)).trans E.r19,
    (h 20 (by omega) (by omega)).trans E.r20, (h 21 (by omega) (by omega)).trans E.r21,
    (h 22 (by omega) (by omega)).trans E.r22, (h 27 (by omega) (by omega)).trans E.r27,
    (h 28 (by omega) (by omega)).trans E.r28, E.hc⟩
variable {L : List (Option (ActualEdge N))} {kf : ℕ → ℤ}
theorem sv_inH (E : Env N G s I teb tz hl ht q2 ρ) {y : ℕ} {x : Fin N} (hx : ρ y = ((x : ℕ) : ℤ)) :
    (F.inH y).sem N ρ (scLay G L) kf ↔ x ∈ s.h := by
  simp only [F.inH, SB.sem, tv, tc, hx, E.r11, E.r12, mem_hc s.h E.hc x]
theorem sv_inLin (E : Env N G s I teb tz hl ht q2 ρ) {y : ℕ} {x : Fin N} (hx : ρ y = ((x : ℕ) : ℤ)) :
    (F.inLin y).sem N ρ (scLay G L) kf ↔ inVB (inSlots s) x = true := by
  simp only [F.inLin, SB.sem, sv_onS hx E.r5 E.r6, sv_onS hx E.r7 E.r8, sv_onS hx E.r9 E.r10,
    inSlots, inVB, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true]
theorem sv_inOut (E : Env N G s I teb tz hl ht q2 ρ) {y : ℕ} {x : Fin N} (hx : ρ y = ((x : ℕ) : ℤ)) :
    (F.inOut y).sem N ρ (scLay G L) kf ↔ inVB (outSlots s teb tz) x = true := by
  simp only [F.inOut, SB.sem, sv_onS hx E.r14 E.r15, sv_onS hx E.r7 E.r8, sv_onS hx E.r16 E.r17,
    outSlots, inVB, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true]
theorem sv_frB (E : Env N G s I teb tz hl ht q2 ρ) {y : ℕ} {x : Fin N} (hx : ρ y = ((x : ℕ) : ℤ)) :
    (F.frB y).sem N ρ (scLay G L) kf ↔ freeB G s x = true := by
  simp only [F.frB, SB.sem, ev_a hx, ev_b hx, tv, tc, E.r2, E.r3, sv_inH E hx, sv_inLin E hx, freeB,
    Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.not_eq_false]
  constructor
  · rintro ⟨h1, h2, h3⟩; refine ⟨⟨h1, h2⟩, ?_⟩; simpa using h3
  · rintro ⟨⟨h1, h2⟩, h3⟩; refine ⟨h1, h2, ?_⟩; simpa using h3
theorem sv_inLA (E : Env N G s I teb tz hl ht q2 ρ) {y : ℕ} {x : Fin N} (hx : ρ y = ((x : ℕ) : ℤ)) :
    (F.inLA y).sem N ρ (scLay G L) kf ↔ inLA G I s.j x := by
  simp only [F.inLA, SB.sem, sv_isAp hx, ev_a hx, ev_b hx, tv, tc, E.r13, E.r3, inLA]
theorem sv_inJ (E : Env N G s I teb tz hl ht q2 ρ) {y : ℕ} {x : Fin N} (hx : ρ y = ((x : ℕ) : ℤ)) :
    (F.inJ y).sem N ρ (scLay G L) kf ↔ inJ G s L x := by
  simp only [F.inJ, SB.sem, sv_notA hx, ev_a hx, ev_b hx, tv, tc, E.r2, E.r3, sv_inH E hx,
    sv_inV E.r0 hx, inJ, Bool.not_eq_true]
theorem sv_inD (E : Env N G s I teb tz hl ht q2 ρ) {y : ℕ} {x : Fin N} (hx : ρ y = ((x : ℕ) : ℤ)) :
    (F.inD y).sem N ρ (scLay G L) kf ↔ inD G s I L x := by
  simp only [F.inD, SB.sem, sv_notA hx, ev_a hx, ev_b hx, tv, tc, E.r2, E.r3, E.r13,
    sv_inV E.r0 hx, inD, Bool.not_eq_true]
theorem sv_isNone {u : ℕ} {o : Option (ActualEdge N)} (h0 : ρ 0 = N) (hu : ρ u = eU N o) :
    (F.isNone u).sem N ρ (scLay G L) kf ↔ o = none := by
  simp only [F.isNone, SB.sem, tv, tc, hu, h0, eU_eq_N]
theorem sv_sameS {u w : ℕ} {o o' : Option (ActualEdge N)} (hu : ρ u = eU N o) (hu' : ρ (u + 1) = eV N o)
    (hw : ρ w = eU N o') (hw' : ρ (w + 1) = eV N o') :
    (F.sameS u w).sem N ρ (scLay G L) kf ↔ o = o' := by
  simp only [F.sameS, SB.sem, tv, tc, hu, hu', hw, hw', eUV_inj]
theorem sv_inLinS (E : Env N G s I teb tz hl ht q2 ρ) {u : ℕ} {o : Option (ActualEdge N)}
    (hu : ρ u = eU N o) (hu' : ρ (u + 1) = eV N o) :
    (F.inLinS u).sem N ρ (scLay G L) kf ↔ o ∈ inSlots s := by
  simp only [F.inLinS, SB.sem, sv_sameS hu hu' E.r5 E.r6, sv_sameS hu hu' E.r7 E.r8,
    sv_sameS hu hu' E.r9 E.r10, inSlots, List.mem_cons, List.not_mem_nil, or_false]
theorem eU_some' (e : ActualEdge N) : eU N (some e) = (((e.1 : Fin N) : ℕ) : ℤ) := rfl
theorem eV_some' (e : ActualEdge N) : eV N (some e) = (((e.2 : Fin N) : ℕ) : ℤ) := rfl
theorem sv_avail (E : Env N G s I teb tz hl ht q2 ρ) {u : ℕ} {o : Option (ActualEdge N)}
    (hu : ρ u = eU N o) (hu' : ρ (u + 1) = eV N o) :
    (F.avail u).sem N ρ (scLay G L) kf ↔
      ∀ e, o = some e → (some e ∈ inSlots s ∨ (freeB G s e.1 = true ∧ freeB G s e.2 = true)) := by
  simp only [F.avail, SB.sem, sv_isNone E.r0 hu, sv_inLinS E hu hu']
  cases o with
  | none => simp
  | some e =>
    rw [eU_some'] at hu; rw [eV_some'] at hu'
    simp only [sv_frB E hu, sv_frB E hu', reduceCtorEq, false_or, Option.some.injEq, forall_eq']
theorem sv_shp (E : Env N G s I teb tz hl ht q2 ρ) (P : ℕ → ℕ → SB) (Q : Fin N → Fin N → Prop)
    (hP : ∀ y z (x x' : Fin N), ρ y = ((x : ℕ) : ℤ) → ρ z = ((x' : ℕ) : ℤ) →
      ((P y z).sem N ρ (scLay G L) kf ↔ Q x x'))
    {u : ℕ} {o : Option (ActualEdge N)} (hu : ρ u = eU N o) (hu' : ρ (u + 1) = eV N o) :
    (F.shp P u).sem N ρ (scLay G L) kf ↔ shapeO o Q := by
  simp only [F.shp, SB.sem, sv_isNone E.r0 hu, shapeO]
  cases o with
  | none => simp
  | some e =>
    rw [eU_some'] at hu; rw [eV_some'] at hu'
    simp only [reduceCtorEq, false_or, Option.some.injEq, forall_eq', hP u (u + 1) e.1 e.2 hu hu',
      hP (u + 1) u e.2 e.1 hu' hu]
end
end WSR.PRE
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace WSR.PRE
open Light TwoMasterRoommates.Capped
section
variable {N : ℕ} {G : Instance ℤ N} {s : BatchState N} {I : ℤ}
  {teb tz hl ht : Option (ActualEdge N)} {q2 : ℕ} {ρ : ℕ → ℤ}
theorem cap_le (v : ℤ) (k : WithTop ℤ) (hv : v < TOPV N) :
    ((v : WithTop ℤ) ≤ k ↔ v ≤ capCode N k) := by
  cases k with
  | top => simp only [le_top, capCode, WithTop.untopD_top, true_iff]; exact hv.le
  | coe c => simp [capCode]
theorem fin_all (P : ℤ → Prop) : (∀ j < N, P (j : ℤ)) ↔ ∀ x : Fin N, P ((x : ℕ) : ℤ) :=
  ⟨fun h x => h x x.isLt, fun h j hj => h ⟨j, hj⟩⟩
theorem upd24 (x : Fin N) : Function.update ρ 24 ((x : ℕ) : ℤ) 24 = ((x : ℕ) : ℤ) := by simp
theorem upd25 (x y : Fin N) :
    Function.update (Function.update ρ 24 ((x : ℕ) : ℤ)) 25 ((y : ℕ) : ℤ) 25 = ((y : ℕ) : ℤ) := by simp
theorem upd2524 (x y : Fin N) :
    Function.update (Function.update ρ 24 ((x : ℕ) : ℤ)) 25 ((y : ℕ) : ℤ) 24 = ((x : ℕ) : ℤ) := by
  simp
def GRng (G : Instance ℤ N) : Prop := ∀ x, 0 ≤ G.a x ∧ G.a x < N ∧ 0 ≤ G.b x ∧ G.b x < N
theorem QL_rng (hG : GRng G) (L : List (Option (ActualEdge N))) (x : Fin N) :
    0 ≤ QL G L x ∧ QL G L x < N := by
  unfold QL Instance.r
  have := hG (mateL L x)
  split_ifs <;> omega
theorem TOPV_gt (v : ℤ) (h : v ≤ N) : v < TOPV N := by unfold TOPV; omega
variable (E : Env N G s I teb tz hl ht q2 ρ)
include E
theorem kK0 : F.K0.sem N ρ (scLay G (slots s teb tz hl ht)) (kfun G) ↔
    (s.i ≤ maxRank G.a ∧ s.j ≤ maxRank G.b ∧ s.i < I ∧ I ≤ maxRank G.a) := by
  simp only [F.K0, SB.sem, sv_le, tv, E.r2, E.r3, E.r13, E.r27, E.r28]
theorem kK1 : (∀ j < N, F.K1.sem N (Function.update ρ 24 j) (scLay G (slots s teb tz hl ht)) (kfun G)) ↔
    ∀ v ∈ s.h, G.isA v = false ∧ v ∈ boundary G s.i s.j := by
  constructor
  · intro h v hv
    have E' := E.upd 24 (Or.inl rfl) ((v : ℕ) : ℤ)
    have hx := upd24 (ρ := ρ) v
    have := h v v.isLt
    simp only [F.K1, sv_imp, SB.sem, sv_inH E' hx, sv_notA hx, ev_a hx, ev_b hx, tv, E'.r2, E'.r3] at this
    obtain ⟨h1, h2, h3⟩ := this hv
    exact ⟨h1, by simp [boundary, h2, h3]⟩
  · intro h j hj
    let v : Fin N := ⟨j, hj⟩
    have E' := E.upd 24 (Or.inl rfl) ((v : ℕ) : ℤ)
    have hx := upd24 (ρ := ρ) v
    show F.K1.sem N (Function.update ρ 24 ((v : ℕ) : ℤ)) _ _
    simp only [F.K1, sv_imp, SB.sem, sv_inH E' hx, sv_notA hx, ev_a hx, ev_b hx, tv, E'.r2, E'.r3]
    intro hv
    obtain ⟨h1, h2⟩ := h v hv
    simp [boundary] at h2
    exact ⟨h1, h2.1, h2.2⟩
theorem kK2 : F.K2.sem N ρ (scLay G (slots s teb tz hl ht)) (kfun G) ↔
    ∀ e, some e ∈ slots s teb tz hl ht →
      some e ∈ inSlots s ∨ (freeB G s e.1 = true ∧ freeB G s e.2 = true) := by
  simp only [F.K2, SB.sem, sv_avail E E.r14 E.r15, sv_avail E E.r16 E.r17, sv_avail E E.r18 E.r19,
    sv_avail E E.r20 E.r21]
  constructor
  · rintro ⟨h14, h16, h18, h20⟩ e he
    simp only [slots, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with h | h | h | h | h | h | h
    · left; simp [inSlots, h]
    · left; simp [inSlots, h]
    · left; simp [inSlots, h]
    · exact h14 e h.symm
    · exact h16 e h.symm
    · exact h18 e h.symm
    · exact h20 e h.symm
  · intro h
    exact ⟨fun e he => h e (by simp [slots, he]), fun e he => h e (by simp [slots, he]),
      fun e he => h e (by simp [slots, he]), fun e he => h e (by simp [slots, he])⟩
theorem kK3 : F.K3.sem N ρ (scLay G (slots s teb tz hl ht)) (kfun G) ↔
    ((∀ e, hl = some e → some e ∉ inSlots s) ∧ (∀ e, ht = some e → some e ∉ inSlots s)) := by
  simp only [F.K3, SB.sem, sv_isNone E.r0 E.r18, sv_isNone E.r0 E.r20, sv_inLinS E E.r18 E.r19,
    sv_inLinS E E.r20 E.r21]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun e he => ?_, fun e he => ?_⟩
    · rcases h1 with h | h <;> simp_all
    · rcases h2 with h | h <;> simp_all
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · cases hl with
      | none => left; rfl
      | some e => right; exact h1 e rfl
    · cases ht with
      | none => left; rfl
      | some e => right; exact h2 e rfl
theorem kK4 : F.K4.sem N ρ (scLay G (slots s teb tz hl ht)) (kfun G) ↔
    (shapeO teb (fun u v => G.isA u = true ∧ G.a u ≤ I ∧ I < G.a v) ∧
     shapeO tz (fun u v => G.isA u = true ∧ G.isA v = false ∧ G.a u < I ∧ G.a v = I ∧ s.j < G.b v) ∧
     shapeO hl (fun u v => freeB G s u = true ∧ G.isA u = true ∧ G.a u < I ∧ inLA G I s.j v) ∧
     shapeO ht (fun u v => freeB G s u = true ∧ G.isA u = true ∧ G.a u = I ∧ G.b u = s.j ∧
        inLA G I s.j v)) := by
  simp only [F.K4, SB.sem]
  rw [sv_shp E _ _ ?_ E.r14 E.r15, sv_shp E _ _ ?_ E.r16 E.r17, sv_shp E _ _ ?_ E.r18 E.r19,
    sv_shp E _ _ ?_ E.r20 E.r21]
  · intro y z x x' hx hx'
    simp only [F.P4, SB.sem, sv_frB E hx, sv_isAp hx, ev_a hx, ev_b hx, tv, E.r13, E.r3,
      sv_inLA E hx']
  · intro y z x x' hx hx'
    simp only [F.P3, SB.sem, sv_frB E hx, sv_isAp hx, ev_a hx, tv, E.r13, sv_inLA E hx']
  · intro y z x x' hx hx'
    simp only [F.P2, SB.sem, sv_isAp hx, sv_notA hx', ev_a hx, ev_a hx', ev_b hx', tv, E.r13, E.r3]
  · intro y z x x' hx hx'
    simp only [F.P1, SB.sem, sv_isAp hx, sv_le, ev_a hx, ev_a hx', tv, E.r13]
theorem loop1 (K : SB) (C : Fin N → Prop)
    (h : ∀ x : Fin N, Env N G s I teb tz hl ht q2 (Function.update ρ 24 ((x : ℕ) : ℤ)) →
      Function.update ρ 24 ((x : ℕ) : ℤ) 24 = ((x : ℕ) : ℤ) →
      (K.sem N (Function.update ρ 24 ((x : ℕ) : ℤ)) (scLay G (slots s teb tz hl ht)) (kfun G) ↔ C x)) :
    (∀ j < N, K.sem N (Function.update ρ 24 j) (scLay G (slots s teb tz hl ht)) (kfun G)) ↔ ∀ x, C x := by
  constructor
  · intro hh x; exact (h x (E.upd 24 (Or.inl rfl) _) (upd24 x)).1 (hh x x.isLt)
  · intro hh j hj; exact (h ⟨j, hj⟩ (E.upd 24 (Or.inl rfl) _) (upd24 _)).2 (hh _)
theorem loop2 (K : SB) (C : Fin N → Fin N → Prop)
    (h : ∀ x y : Fin N,
      Env N G s I teb tz hl ht q2 (Function.update (Function.update ρ 24 ((x : ℕ) : ℤ)) 25 ((y : ℕ) : ℤ)) →
      Function.update (Function.update ρ 24 ((x : ℕ) : ℤ)) 25 ((y : ℕ) : ℤ) 24 = ((x : ℕ) : ℤ) →
      Function.update (Function.update ρ 24 ((x : ℕ) : ℤ)) 25 ((y : ℕ) : ℤ) 25 = ((y : ℕ) : ℤ) →
      (K.sem N (Function.update (Function.update ρ 24 ((x : ℕ) : ℤ)) 25 ((y : ℕ) : ℤ))
        (scLay G (slots s teb tz hl ht)) (kfun G) ↔ C x y)) :
    (∀ j < N, ∀ j' < N, K.sem N (Function.update (Function.update ρ 24 j) 25 j')
      (scLay G (slots s teb tz hl ht)) (kfun G)) ↔ ∀ x y, C x y := by
  constructor
  · intro hh x y
    exact (h x y ((E.upd 24 (Or.inl rfl) _).upd 25 (Or.inr rfl) _) (upd2524 x y) (upd25 x y)).1
      (hh x x.isLt y y.isLt)
  · intro hh j hj j' hj'
    exact (h ⟨j, hj⟩ ⟨j', hj'⟩ ((E.upd 24 (Or.inl rfl) _).upd 25 (Or.inr rfl) _) (upd2524 _ _)
      (upd25 _ _)).2 (hh _ _)
end
section
variable {N : ℕ} {G : Instance ℤ N} {s : BatchState N} {I : ℤ}
  {teb tz hl ht : Option (ActualEdge N)} {q2 : ℕ} {ρ : ℕ → ℤ}
variable (E : Env N G s I teb tz hl ht q2 ρ)
include E
theorem kK5 (hG : GRng G) :
    (∀ j < N, F.K5.sem N (Function.update ρ 24 j) (scLay G (slots s teb tz hl ht)) (kfun G)) ↔
    ∀ x, inVB (slots s teb tz hl ht) x = true →
      ((QL G (slots s teb tz hl ht) x : ℤ) : WithTop ℤ) ≤ G.κ x := by
  refine loop1 E _ _ fun x E' hx => ?_
  simp only [F.K5, sv_imp, sv_inV E'.r0 hx]
  refine imp_congr_right fun hin => ?_
  rw [sv_le, ev_q hx hin, ev_kap hx, cap_le _ _ (TOPV_gt _ (QL_rng hG _ x).2.le)]
theorem kK6 :
    (∀ j < N, F.K6.sem N (Function.update ρ 24 j) (scLay G (slots s teb tz hl ht)) (kfun G)) ↔
    ∀ x, inVB (slots s teb tz hl ht) x = true → freeB G s x = true → G.isA x = false →
      G.b x = s.j → QL G (slots s teb tz hl ht) x = s.j := by
  refine loop1 E _ _ fun x E' hx => ?_
  simp only [F.K6, sv_imp, sv_inV E'.r0 hx]
  refine imp_congr_right fun hin => ?_
  simp only [sv_imp, SB.sem, sv_frB E' hx, sv_notA hx, ev_b hx, tv, E'.r3, ev_q hx hin]
theorem kK7 :
    (∀ j < N, F.K7.sem N (Function.update ρ 24 j) (scLay G (slots s teb tz hl ht)) (kfun G)) ↔
    ∀ x, inVB (slots s teb tz hl ht) x = true → G.isA x = true → G.a x ≤ I →
      I < QL G (slots s teb tz hl ht) x → onO x teb = true := by
  refine loop1 E _ _ fun x E' hx => ?_
  simp only [F.K7, sv_imp, sv_inV E'.r0 hx]
  refine imp_congr_right fun hin => ?_
  simp only [sv_imp, SB.sem, sv_isAp hx, sv_le, ev_a hx, tv, E'.r13, ev_q hx hin,
    sv_onS hx E'.r14 E'.r15]
theorem kK8 :
    (∀ j < N, F.K8.sem N (Function.update ρ 24 j) (scLay G (slots s teb tz hl ht)) (kfun G)) ↔
    ∀ x, inVB (slots s teb tz hl ht) x = true → G.isA x = false → G.b x ≤ s.j →
      s.j < QL G (slots s teb tz hl ht) x → onO x s.eb = true := by
  refine loop1 E _ _ fun x E' hx => ?_
  simp only [F.K8, sv_imp, sv_inV E'.r0 hx]
  refine imp_congr_right fun hin => ?_
  simp only [sv_imp, SB.sem, sv_notA hx, sv_le, ev_b hx, tv, E'.r3, ev_q hx hin,
    sv_onS hx E'.r7 E'.r8]
theorem kK9 :
    (∀ j < N, F.K9.sem N (Function.update ρ 24 j) (scLay G (slots s teb tz hl ht)) (kfun G)) ↔
    ∀ x, inVB (slots s teb tz hl ht) x = true → G.isA x = true → I < G.a x → G.b x ≤ s.j →
      QL G (slots s teb tz hl ht) x ≤ I := by
  refine loop1 E _ _ fun x E' hx => ?_
  simp only [F.K9, sv_imp, sv_inV E'.r0 hx]
  refine imp_congr_right fun hin => ?_
  simp only [sv_imp, SB.sem, sv_isAp hx, sv_le, ev_a hx, ev_b hx, tv, E'.r3, E'.r13, ev_q hx hin]
theorem kK10 :
    (∀ j < N, F.K10.sem N (Function.update ρ 24 j) (scLay G (slots s teb tz hl ht)) (kfun G)) ↔
    ∀ x, inVB (slots s teb tz hl ht) x = true → G.isA x = false → s.j < G.b x → G.a x ≤ I →
      s.j < QL G (slots s teb tz hl ht) x → G.a x = I ∧ onO x tz = true := by
  refine loop1 E _ _ fun x E' hx => ?_
  simp only [F.K10, sv_imp, sv_inV E'.r0 hx]
  refine imp_congr_right fun hin => ?_
  simp only [sv_imp, SB.sem, sv_notA hx, sv_le, ev_a hx, ev_b hx, tv, E'.r3, E'.r13, ev_q hx hin,
    sv_onS hx E'.r16 E'.r17]
theorem kK11 :
    (∀ j < N, F.K11.sem N (Function.update ρ 24 j) (scLay G (slots s teb tz hl ht)) (kfun G)) ↔
    ∀ x, inVB (slots s teb tz hl ht) x = true → I < G.a x → s.j < G.b x →
      (onO x teb || onO x s.eb) = true := by
  refine loop1 E _ _ fun x E' hx => ?_
  simp only [F.K11, sv_imp, SB.sem, sv_inV E'.r0 hx, ev_a hx, ev_b hx, tv, E'.r3, E'.r13,
    sv_onS hx E'.r14 E'.r15, sv_onS hx E'.r7 E'.r8, Bool.or_eq_true]
theorem kK12 :
    (∀ j < N, F.K12.sem N (Function.update ρ 24 j) (scLay G (slots s teb tz hl ht)) (kfun G)) ↔
    ∀ x, inVB (slots s teb tz hl ht) x = true → G.isA x = false → G.a x = I → s.j < G.b x →
      inVB (outSlots s teb tz) x = true := by
  refine loop1 E _ _ fun x E' hx => ?_
  simp only [F.K12, sv_imp, SB.sem, sv_inV E'.r0 hx, sv_notA hx, ev_a hx, ev_b hx, tv, E'.r3,
    E'.r13, sv_inOut E' hx]
theorem kK13 :
    (∀ j < N, F.K13.sem N (Function.update ρ 24 j) (scLay G (slots s teb tz hl ht)) (kfun G)) ↔
    ∀ x, inVB (slots s teb tz hl ht) x = true → inVB (outSlots s teb tz) x = false →
      QL G (slots s teb tz hl ht) x ≤ (if G.isA x then I else s.j) := by
  refine loop1 E _ _ fun x E' hx => ?_
  simp only [F.K13, sv_imp, sv_inV E'.r0 hx]
  refine imp_congr_right fun hin => ?_
  simp only [SB.sem, sv_imp, sv_inOut E' hx, sv_isAp hx, sv_notA hx, sv_le, ev_q hx hin, tv,
    E'.r3, E'.r13]
  cases h : G.isA x <;> cases inVB (outSlots s teb tz) x <;> simp
theorem kK14 (hjN : s.j ≤ N) :
    (∀ j < N, F.K14.sem N (Function.update ρ 24 j) (scLay G (slots s teb tz hl ht)) (kfun G)) ↔
    ∀ y, (inJ G s (slots s teb tz hl ht) y ∨ inD G s I (slots s teb tz hl ht) y) →
      ((s.j : ℤ) : WithTop ℤ) ≤ G.κ y := by
  refine loop1 E _ _ fun x E' hx => ?_
  simp only [F.K14, sv_imp, SB.sem, sv_inJ E' hx, sv_inD E' hx, sv_le, tv, E'.r3, ev_kap hx,
    cap_le _ _ (TOPV_gt _ hjN)]
theorem kK15 (hIN : I ≤ N) :
    (∀ j < N, F.K15.sem N (Function.update ρ 24 j) (scLay G (slots s teb tz hl ht)) (kfun G)) ↔
    ∀ y, inLA G I s.j y → inVB (slots s teb tz hl ht) y = false → ((I : ℤ) : WithTop ℤ) ≤ G.κ y := by
  refine loop1 E _ _ fun x E' hx => ?_
  simp only [F.K15, sv_imp, SB.sem, sv_inLA E' hx, sv_inV E'.r0 hx, sv_le, tv, E'.r13, ev_kap hx,
    cap_le _ _ (TOPV_gt _ hIN)]
  constructor
  · intro h h1 h2; rcases h h1 with h | h
    · simp_all
    · exact h
  · intro h h1; by_cases h2 : inVB (slots s teb tz hl ht) x = true
    · exact Or.inl h2
    · exact Or.inr (h h1 (by simpa using h2))
theorem fin_cast_ne (x y : Fin N) : ((x : ℕ) : ℤ) ≠ ((y : ℕ) : ℤ) ↔ x ≠ y := by
  simp [Fin.val_inj]
theorem kK16 :
    (∀ j < N, ∀ j' < N, F.K16.sem N (Function.update (Function.update ρ 24 j) 25 j')
      (scLay G (slots s teb tz hl ht)) (kfun G)) ↔
    ∀ x y, inVB (slots s teb tz hl ht) x = true → inVB (slots s teb tz hl ht) y = true → x ≠ y →
      ¬ (G.r x y < QL G (slots s teb tz hl ht) x ∧ G.r y x < QL G (slots s teb tz hl ht) y) := by
  refine loop2 E _ _ fun x y E' hx hy => ?_
  simp only [F.K16, sv_imp, sv_inV E'.r0 hx, sv_inV E'.r0 hy]
  refine imp_congr_right fun hin => imp_congr_right fun hin' => ?_
  simp only [sv_imp, SB.sem, sv_ne, tv, hx, hy, ne_eq, Nat.cast_inj, Fin.val_inj, ev_r hx hy, ev_r hy hx, ev_q hx hin,
    ev_q hy hin']
theorem kK17 :
    (∀ j < N, ∀ j' < N, F.K17.sem N (Function.update (Function.update ρ 24 j) 25 j')
      (scLay G (slots s teb tz hl ht)) (kfun G)) ↔
    ∀ y f, (inJ G s (slots s teb tz hl ht) y ∨ inD G s I (slots s teb tz hl ht) y) →
      inVB (slots s teb tz hl ht) f = true →
      ¬ (G.r y f < s.j ∧ G.r f y < QL G (slots s teb tz hl ht) f) := by
  refine loop2 E _ _ fun x y E' hx hy => ?_
  simp only [F.K17, sv_imp, SB.sem, sv_inJ E' hx, sv_inD E' hx, sv_inV E'.r0 hy]
  refine imp_congr_right fun _ => imp_congr_right fun hin' => ?_
  simp only [SB.sem, tv, E'.r3, ev_r hx hy, ev_r hy hx, ev_q hy hin']
theorem kK18 :
    (∀ j < N, ∀ j' < N, F.K18.sem N (Function.update (Function.update ρ 24 j) 25 j')
      (scLay G (slots s teb tz hl ht)) (kfun G)) ↔
    ∀ y f, inLA G I s.j y → inVB (slots s teb tz hl ht) y = false →
      inVB (slots s teb tz hl ht) f = true →
      ¬ (G.r y f < I ∧ G.r f y < QL G (slots s teb tz hl ht) f) := by
  refine loop2 E _ _ fun x y E' hx hy => ?_
  simp only [F.K18, sv_imp, SB.sem, sv_inLA E' hx, sv_inV E'.r0 hx, sv_inV E'.r0 hy,
    Bool.not_eq_true]
  refine imp_congr_right fun _ => imp_congr_right fun _ => imp_congr_right fun hin' => ?_
  simp only [SB.sem, tv, E'.r13, ev_r hx hy, ev_r hy hx, ev_q hy hin']
theorem kK19 :
    (∀ j < N, F.K19.sem N (Function.update ρ 24 j) (scLay G (slots s teb tz hl ht)) (kfun G)) ↔
    (0 < q2 → ∀ f, inVB (slots s teb tz hl ht) f = true → G.isA f = true →
      ¬ (I < QL G (slots s teb tz hl ht) f ∧ G.b f < s.j)) := by
  have key := loop1 E F.K19 (fun f => 0 < q2 → inVB (slots s teb tz hl ht) f = true →
      G.isA f = true → ¬ (I < QL G (slots s teb tz hl ht) f ∧ G.b f < s.j)) (fun x E' hx => by
    simp only [F.K19, sv_imp, SB.sem, tc, tv, E'.r22, Nat.cast_zero, Nat.cast_pos, sv_inV E'.r0 hx]
    refine imp_congr_right fun _ => imp_congr_right fun hin => ?_
    simp only [sv_imp, SB.sem, sv_isAp hx, tv, E'.r13, E'.r3, ev_q hx hin, ev_b hx])
  rw [key]
  exact ⟨fun h hq f => h f hq, fun h f hq => h hq f⟩
theorem kTh : ∀ x : Fin N, F.pTh.sem N (Function.update ρ 24 ((x : ℕ) : ℤ))
      (scLay G (slots s teb tz hl ht)) (kfun G) ↔
    (inLA G I s.j x ∧ inVB (slots s teb tz hl ht) x = true ∧ inVB (outSlots s teb tz) x = false) := by
  intro x
  have E' := E.upd 24 (Or.inl rfl) ((x : ℕ) : ℤ)
  have hx := upd24 (ρ := ρ) x
  simp only [F.pTh, SB.sem, sv_inLA E' hx, sv_inV E'.r0 hx, sv_inOut E' hx, Bool.not_eq_true]
theorem kNB : ∀ x : Fin N, F.pNB.sem N (Function.update ρ 24 ((x : ℕ) : ℤ))
      (scLay G (slots s teb tz hl ht)) (kfun G) ↔
    (G.isA x = false ∧ G.a x = I ∧ s.j < G.b x ∧ inVB (slots s teb tz hl ht) x = false) := by
  intro x
  have E' := E.upd 24 (Or.inl rfl) ((x : ℕ) : ℤ)
  have hx := upd24 (ρ := ρ) x
  simp only [F.pNB, SB.sem, sv_notA hx, ev_a hx, ev_b hx, tv, E'.r13, E'.r3, sv_inV E'.r0 hx,
    Bool.not_eq_true]
end
end WSR.PRE
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace WSR.PRE
open Light TwoMasterRoommates.Capped
def Item.semφ (N : ℕ) (ρ : ℕ → ℤ) (sc kf : ℕ → ℤ) : Item → Prop
  | .s0 p => p.sem N ρ sc kf
  | .s1 p => ∀ j < N, p.sem N (Function.update ρ 24 j) sc kf
  | .s2 p => ∀ j < N, ∀ j' < N, p.sem N (Function.update (Function.update ρ 24 j) 25 j') sc kf
theorem S0_ne24 : ∀ x ∈ S0, x ≠ 24 := by decide
theorem S0_ne25 : ∀ x ∈ S0, x ≠ 25 := by decide
theorem rng24 {N : ℕ} {σ : State} (hS : ∀ x ∈ S0, 0 ≤ σ.loc x ∧ σ.loc x ≤ N) (j : ℕ) (hj : j < N) :
    ∀ x ∈ (24 :: S0), 0 ≤ (σ.setv 24 j).loc x ∧ (σ.setv 24 j).loc x ≤ N := by
  intro x hx
  simp only [List.mem_cons] at hx
  rcases hx with rfl | hx
  · simp; omega
  · simp [S0_ne24 x hx]; exact hS x hx
theorem Item.φ_iff (it : Item) {N : ℕ} {σ : State} {sc kf : ℕ → ℤ} (hok : it.okv = true)
    (h0 : σ.loc 0 = N) (hm : MemS N σ.mem sc kf) (hb : ScB N sc)
    (hS : ∀ x ∈ S0, 0 ≤ σ.loc x ∧ σ.loc x ≤ N) : it.φ N σ ↔ it.semφ N σ.loc sc kf := by
  cases it with
  | s0 p =>
    exact SB.holds p h0 hm hb (SB.rng_of p S0 [] σ.loc hok hS (by simp))
  | s1 p =>
    refine forall_congr' fun j => imp_congr_right fun hj => ?_
    have := SB.holds (σ := σ.setv 24 j) p (by simp [h0]) hm hb
      (SB.rng_of p (24 :: S0) [24] _ hok (rng24 hS j hj) (by simp; omega))
    simpa using this
  | s2 p =>
    refine forall_congr' fun j => imp_congr_right fun hj => ?_
    refine forall_congr' fun j' => imp_congr_right fun hj' => ?_
    have := SB.holds (σ := (σ.setv 24 j).setv 25 j') p (by simp [h0]) hm hb
      (SB.rng_of p (24 :: 25 :: S0) [24, 25] _ hok ?_ (by simp; omega))
    · simpa using this
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | rfl | hx
      · simp; omega
      · simp; omega
      · simp [S0_ne24 x hx, S0_ne25 x hx]; exact hS x hx
theorem allφ_iff (l : List Item) {N : ℕ} {σ : State} {sc kf : ℕ → ℤ} (hok : l.all Item.okv = true)
    (h0 : σ.loc 0 = N) (hm : MemS N σ.mem sc kf) (hb : ScB N sc)
    (hS : ∀ x ∈ S0, 0 ≤ σ.loc x ∧ σ.loc x ≤ N) :
    allφ N l σ ↔ ∀ it ∈ l, it.semφ N σ.loc sc kf := by
  rw [List.all_eq_true] at hok
  exact forall_congr' fun it => forall_congr' fun hit => it.φ_iff (hok it hit) h0 hm hb hS
section
variable {N : ℕ}
theorem cntP_eq_card (g : Fin N → Prop) {inst : DecidablePred g} (f : ℕ → Prop)
    (h : ∀ x : Fin N, f x ↔ g x) : cntP N f = (@Finset.filter _ g inst Finset.univ).card := by
  classical
  unfold cntP
  symm
  apply Finset.card_bij (fun (x : Fin N) _ => (x : ℕ))
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨x.isLt, (h x).2 hx⟩
  · intro a _ b _ hab; exact Fin.ext hab
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    refine ⟨⟨j, hj.1⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (h ⟨j, hj.1⟩).1 hj.2
theorem minChar_hc1 (S : Finset (Fin N)) (f : ℕ → Prop) (h : ∀ x : Fin N, f x ↔ x ∈ S) (v : ℤ)
    (hv : minChar N f N v) : v = hc1 N S := by
  rcases hv with ⟨hv, hn⟩ | ⟨m, hv, hm, hfm, hmin⟩
  · have : ¬ S.Nonempty := by
      rintro ⟨x, hx⟩; exact hn x x.isLt ((h x).2 hx)
    simp [hc1, this, hv]
  · have hmS : (⟨m, hm⟩ : Fin N) ∈ S := (h ⟨m, hm⟩).1 hfm
    have hne : S.Nonempty := ⟨_, hmS⟩
    have heq : S.min' hne = ⟨m, hm⟩ := by
      apply le_antisymm (Finset.min'_le S _ hmS)
      by_contra hc
      rw [not_le] at hc
      exact hmin _ hc ((h _).2 (Finset.min'_mem S hne))
    simp [hc1, hne, heq, hv]
theorem maxChar_max (S : Finset (Fin N)) (f : ℕ → Prop) (h : ∀ x : Fin N, f x ↔ x ∈ S) (v : ℤ)
    (hv : maxChar N f N v) (hne : S.Nonempty) : v = ((S.max' hne : Fin N) : ℕ) := by
  rcases hv with ⟨_, hn⟩ | ⟨m, hv, hm, hfm, hmax⟩
  · obtain ⟨x, hx⟩ := hne
    exact absurd ((h x).2 hx) (hn x x.isLt)
  · have hmS : (⟨m, hm⟩ : Fin N) ∈ S := (h ⟨m, hm⟩).1 hfm
    have heq : S.max' hne = ⟨m, hm⟩ := by
      apply le_antisymm _ (Finset.le_max' S _ hmS)
      by_contra hc
      rw [not_le] at hc
      exact hmax _ hc (S.max' hne).isLt ((h _).2 (Finset.max'_mem S hne))
    rw [heq, hv]
theorem hc2_of (S : Finset (Fin N)) (f : ℕ → Prop) (h : ∀ x : Fin N, f x ↔ x ∈ S) (v : ℤ)
    (hv : maxChar N f N v) (hc : S.card ≤ 2) :
    (if (S.card : ℤ) = 2 then v else (N : ℤ)) = hc2 N S := by
  by_cases h2 : S.card = 2
  · have hne : S.Nonempty := Finset.card_pos.1 (by omega)
    simp [h2, hc2, hne, maxChar_max S f h v hv hne]
  · have : ¬ (S.Nonempty ∧ 2 ≤ S.card) := fun hh => h2 (by omega)
    have h2' : ¬ ((S.card : ℤ) = 2) := by exact_mod_cast h2
    simp only [h2', if_false, hc2, this, dite_false]
end
section
variable {N : ℕ} {G : Instance ℤ N} {s : BatchState N} {I : ℤ}
  {teb tz hl ht : Option (ActualEdge N)} {q2 : ℕ} {ρ : ℕ → ℤ}
theorem abatch_iff (E : Env N G s I teb tz hl ht q2 ρ) (hG : GRng G) (hi : -1 ≤ s.i) (hj : -1 ≤ s.j)
    (hjN : s.j ≤ N) (hq : s.q ≤ N) (hIN : I ≤ N) (hq2 : q2 ≤ N) :
    (GoodL (slots s teb tz hl ht) ∧
      (∀ it ∈ items, it.semφ N ρ (scLay G (slots s teb tz hl ht)) (kfun G)) ∧
      ((thE G s I teb tz hl ht).card ≤ 2 ∧
        q2 ≤ ((Finset.univ.filter fun y => G.isA y = false ∧ G.a y = I ∧ s.j < G.b y ∧
          inVB (slots s teb tz hl ht) y = false).card))) ↔
    ABatchP G s I teb tz hl ht q2 := by
  simp only [items, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true, Item.semφ]
  rw [kK0 E, kK1 E, kK2 E, kK3 E, kK4 E, kK5 E hG, kK6 E, kK7 E, kK8 E, kK9 E, kK10 E, kK11 E,
    kK12 E, kK13 E, kK14 E hjN, kK15 E hIN, kK16 E, kK17 E, kK18 E, kK19 E]
  simp only [ABatchP, StateBounds, GoodL]
  constructor
  · rintro ⟨⟨g1, g2⟩, ⟨⟨k0a, k0b, k0c, k0d⟩, k1, k2, ⟨k3a, k3b⟩, ⟨k4a, k4b, k4c, k4d⟩, k5, k6, k7,
      k8, k9, k10, k11, k12, k13, k14, k15, k16, k17, k18, k19⟩, c1, c2⟩
    exact ⟨⟨hi, k0a, hj, k0b, hq, E.hc, k1⟩, k0c, k0d, hq2, g1, g2, k2, k3a, k3b, k4a, k4b, k4c,
      k4d, k5, k6, k7, k8, k9, k10, k11, k12, c1, k13, k14, k15, c2, k16, k17, k18, k19⟩
  · rintro ⟨⟨_, k0a, _, k0b, _, _, k1⟩, k0c, k0d, _, g1, g2, k2, k3a, k3b, k4a, k4b, k4c,
      k4d, k5, k6, k7, k8, k9, k10, k11, k12, c1, k13, k14, k15, c2, k16, k17, k18, k19⟩
    exact ⟨⟨g1, g2⟩, ⟨⟨k0a, k0b, k0c, k0d⟩, k1, k2, ⟨k3a, k3b⟩, ⟨k4a, k4b, k4c, k4d⟩, k5, k6, k7,
      k8, k9, k10, k11, k12, k13, k14, k15, k16, k17, k18, k19⟩, c1, c2⟩
end
end WSR.PRE


