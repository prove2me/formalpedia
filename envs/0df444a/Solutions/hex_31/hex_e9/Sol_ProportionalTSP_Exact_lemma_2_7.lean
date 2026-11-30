-- Prove2me | solution 1 for ProportionalTSP.Exact.lemma_2_7
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T08:27:56.802085+00:00
-- url     : https://prove2.me/submissions/702c6d93-5593-4def-bb85-d099b5f358a4

import Definitions.hex_fd.hex_a9.Def_ProportionalTSP_Exact_RAM
import Definitions.hex_50.hex_63.Def_ProportionalTSP_Exact_Symbolic
section
namespace PTSP
open ProportionalTSP.Exact
def arrAddr (A i : ℕ) : ℕ := 1024 + 64 * i + A
structure HState where
  nat : ℕ → ℕ
  reg : ℕ → ℝ
  wt : ℕ → ℕ
  out : List ℕ
  clk : ℕ
structure Ctx where
  I : RAM.Input ℝ
  M : ℕ
  W : ℕ
namespace HState
def setN (σ : HState) (x v : ℕ) : HState := { σ with nat := Function.update σ.nat x v }
def setR (σ : HState) (x : ℕ) (v : ℝ) (w : ℕ) : HState :=
  { σ with reg := Function.update σ.reg x v, wt := Function.update σ.wt x w }
def tick (σ : HState) : HState := { σ with clk := σ.clk + 1 }
def arr (σ : HState) (A i : ℕ) : ℕ := σ.nat (arrAddr A i)
def init : HState := ⟨fun _ => 0, fun _ => 0, fun _ => 0, [], 0⟩
end HState
inductive Cond where
  | nle (a b : ℕ)
  | nlt (a b : ℕ)
  | rle (a b : ℕ)
  | rlt (a b : ℕ)
namespace Cond
def eval : Cond → HState → Prop
  | nle a b, σ => σ.nat a ≤ σ.nat b
  | nlt a b, σ => σ.nat a < σ.nat b
  | rle a b, σ => σ.reg a ≤ σ.reg b
  | rlt a b, σ => σ.reg a < σ.reg b
def wf : Cond → Prop
  | nle a b | nlt a b | rle a b | rlt a b => a < 1000 ∧ b < 1000
noncomputable instance (c : Cond) (σ : HState) : Decidable (c.eval σ) := by
  cases c <;> simp only [eval] <;> infer_instance
end Cond
inductive Stmt where
  | skip
  | nconst (x v : ℕ)
  | nadd (x y z : ℕ)
  | naddi (x y c : ℕ)   
  | nsub (x y z : ℕ)    
  | nsubi (x y c : ℕ)   
  | nhalf (x y : ℕ)
  | ncopy (x y : ℕ)
  | nget (x A i : ℕ)    
  | nset (A i y : ℕ)    
  | nin (x i : ℕ)       
  | rzero (x : ℕ)
  | radd (x y z : ℕ)
  | rcopy (x y : ℕ)
  | rin (x i : ℕ)       
  | emit (x : ℕ)
  | seq (s t : Stmt)
  | ite (c : Cond) (s t : Stmt)
  | loop (c : Cond) (s : Stmt)
open HState
inductive Exec (ctx : Ctx) : Stmt → HState → HState → Prop
  | skip (σ) : Exec ctx .skip σ σ
  | nconst (σ x v) (hx : x < 1000) (hv : v ≤ ctx.M) :
      Exec ctx (.nconst x v) σ (σ.setN x v).tick
  | nadd (σ x y z) (hx : x < 1000) (hy : y < 1000) (hz : z < 1000)
      (hb : σ.nat y + σ.nat z ≤ ctx.M) :
      Exec ctx (.nadd x y z) σ (σ.setN x (σ.nat y + σ.nat z)).tick
  | naddi (σ x y c) (hx : x < 1000) (hy : y < 1000) (hb : σ.nat y + c ≤ ctx.M) :
      Exec ctx (.naddi x y c) σ (σ.setN x (σ.nat y + c)).tick
  | nsub (σ x y z) (hx : x < 1000) (hy : y < 1000) (hz : z < 1000) :
      Exec ctx (.nsub x y z) σ (σ.setN x (σ.nat y - σ.nat z)).tick
  | nsubi (σ x y c) (hx : x < 1000) (hy : y < 1000) (hc : c ≤ ctx.M) :
      Exec ctx (.nsubi x y c) σ (σ.setN x (σ.nat y - c)).tick
  | nhalf (σ x y) (hx : x < 1000) (hy : y < 1000) :
      Exec ctx (.nhalf x y) σ (σ.setN x (σ.nat y / 2)).tick
  | ncopy (σ x y) (hx : x < 1000) (hy : y < 1000) :
      Exec ctx (.ncopy x y) σ (σ.setN x (σ.nat y)).tick
  | nget (σ x A i) (hx : x < 1000) (hA : A < 64) (hi : i < 1000) :
      Exec ctx (.nget x A i) σ (σ.setN x (σ.arr A (σ.nat i))).tick
  | nset (σ A i y) (hA : A < 64) (hi : i < 1000) (hy : y < 1000) :
      Exec ctx (.nset A i y) σ (σ.setN (arrAddr A (σ.nat i)) (σ.nat y)).tick
  | nin (σ x i) (hx : x < 1000) (hi : i < 1000)
      (hb : ctx.I.naturals.getD (σ.nat i) 0 ≤ ctx.M) :
      Exec ctx (.nin x i) σ (σ.setN x (ctx.I.naturals.getD (σ.nat i) 0)).tick
  | rzero (σ x) (hx : x < 1000) : Exec ctx (.rzero x) σ (σ.setR x 0 0).tick
  | radd (σ x y z) (hx : x < 1000) (hy : y < 1000) (hz : z < 1000)
      (hb : σ.wt y + σ.wt z ≤ ctx.W) :
      Exec ctx (.radd x y z) σ (σ.setR x (σ.reg y + σ.reg z) (σ.wt y + σ.wt z)).tick
  | rcopy (σ x y) (hx : x < 1000) (hy : y < 1000) :
      Exec ctx (.rcopy x y) σ (σ.setR x (σ.reg y) (σ.wt y)).tick
  | rin (σ x i) (hx : x < 1000) (hi : i < 1000) (hW : 1 ≤ ctx.W) :
      Exec ctx (.rin x i) σ (σ.setR x (ctx.I.values.getD (σ.nat i) 0) 1).tick
  | emit (σ x) (hx : x < 1000) :
      Exec ctx (.emit x) σ { σ.tick with out := σ.nat x :: σ.out }
  | seq (σ σ₁ σ₂ s t) : Exec ctx s σ σ₁ → Exec ctx t σ₁ σ₂ → Exec ctx (.seq s t) σ σ₂
  | iteT (σ σ' c s t) (hc : c.wf) (h : c.eval σ) :
      Exec ctx s σ.tick σ' → Exec ctx (.ite c s t) σ σ'
  | iteF (σ σ' c s t) (hc : c.wf) (h : ¬ c.eval σ) :
      Exec ctx t σ.tick σ' → Exec ctx (.ite c s t) σ σ'
  | loopT (σ σ₁ σ₂ c s) (hc : c.wf) (h : c.eval σ) :
      Exec ctx s σ.tick σ₁ → Exec ctx (.loop c s) σ₁ σ₂ → Exec ctx (.loop c s) σ σ₂
  | loopF (σ c s) (hc : c.wf) (h : ¬ c.eval σ) : Exec ctx (.loop c s) σ σ.tick
def HT (ctx : Ctx) (P : HState → Prop) (s : Stmt) (Q : HState → Prop) : Prop :=
  ∀ σ, P σ → ∃ σ', Exec ctx s σ σ' ∧ Q σ'
section rules
variable {ctx : Ctx}
theorem Exec.det {s : Stmt} {σ σ₁ σ₂ : HState} (h₁ : Exec ctx s σ σ₁) (h₂ : Exec ctx s σ σ₂) :
    σ₁ = σ₂ := by
  induction h₁ generalizing σ₂ with
  | seq σ σ₁ σ₂' s t _ _ ih₁ ih₂ =>
    cases h₂ with
    | seq _ τ₁ _ _ _ a b => cases ih₁ a; exact ih₂ b
  | iteT σ σ' c s t hc h _ ih =>
    cases h₂ with
    | iteT _ _ _ _ _ _ _ a => exact ih a
    | iteF _ _ _ _ _ _ h' _ => exact absurd h h'
  | iteF σ σ' c s t hc h _ ih =>
    cases h₂ with
    | iteT _ _ _ _ _ _ h' _ => exact absurd h' h
    | iteF _ _ _ _ _ _ _ a => exact ih a
  | loopT σ σ₁ σ₂' c s hc h _ _ ih₁ ih₂ =>
    cases h₂ with
    | loopT _ τ₁ _ _ _ _ _ a b => cases ih₁ a; exact ih₂ b
    | loopF _ _ _ _ h' => exact absurd h h'
  | loopF σ c s hc h =>
    cases h₂ with
    | loopT _ _ _ _ _ _ h' _ _ => exact absurd h' h
    | loopF => rfl
  | _ => cases h₂; rfl
theorem HT.conseq {P P' Q Q' : HState → Prop} {s : Stmt} (h : HT ctx P s Q)
    (hp : ∀ σ, P' σ → P σ) (hq : ∀ σ, Q σ → Q' σ) : HT ctx P' s Q' := by
  intro σ hσ
  obtain ⟨σ', h1, h2⟩ := h σ (hp σ hσ)
  exact ⟨σ', h1, hq σ' h2⟩
theorem HT.pre {P P' Q : HState → Prop} {s : Stmt} (h : HT ctx P s Q)
    (hp : ∀ σ, P' σ → P σ) : HT ctx P' s Q := h.conseq hp (fun _ h => h)
theorem HT.post {P Q Q' : HState → Prop} {s : Stmt} (h : HT ctx P s Q)
    (hq : ∀ σ, Q σ → Q' σ) : HT ctx P s Q' := h.conseq (fun _ h => h) hq
theorem HT.seq {P Q R : HState → Prop} {s t : Stmt} (h₁ : HT ctx P s Q) (h₂ : HT ctx Q t R) :
    HT ctx P (.seq s t) R := by
  intro σ hσ
  obtain ⟨σ₁, e₁, q₁⟩ := h₁ σ hσ
  obtain ⟨σ₂, e₂, q₂⟩ := h₂ σ₁ q₁
  exact ⟨σ₂, .seq _ _ _ _ _ e₁ e₂, q₂⟩
theorem HT.skip {P : HState → Prop} : HT ctx P .skip P := fun σ h => ⟨σ, .skip σ, h⟩
theorem HT.ite {P Q : HState → Prop} {c : Cond} {s t : Stmt} (hc : c.wf)
    (h₁ : HT ctx (fun σ => ∃ τ, P τ ∧ c.eval τ ∧ σ = τ.tick) s Q)
    (h₂ : HT ctx (fun σ => ∃ τ, P τ ∧ ¬ c.eval τ ∧ σ = τ.tick) t Q) :
    HT ctx P (.ite c s t) Q := by
  intro σ hσ
  by_cases hce : c.eval σ
  · obtain ⟨σ', e, q⟩ := h₁ σ.tick ⟨σ, hσ, hce, rfl⟩
    exact ⟨σ', .iteT _ _ _ _ _ hc hce e, q⟩
  · obtain ⟨σ', e, q⟩ := h₂ σ.tick ⟨σ, hσ, hce, rfl⟩
    exact ⟨σ', .iteF _ _ _ _ _ hc hce e, q⟩
theorem HT.loop {Inv : HState → Prop} {c : Cond} {s : Stmt} (V : HState → ℕ) (hc : c.wf)
    (hbody : ∀ τ, Inv τ → c.eval τ →
      HT ctx (fun σ => σ = τ.tick) s (fun σ => Inv σ ∧ V σ < V τ)) :
    HT ctx Inv (.loop c s) (fun σ => ∃ τ, Inv τ ∧ ¬ c.eval τ ∧ σ = τ.tick) := by
  intro σ hσ
  induction hV : V σ using Nat.strong_induction_on generalizing σ with
  | _ v ih =>
    by_cases hce : c.eval σ
    · obtain ⟨σ₁, e₁, i₁, d₁⟩ := hbody σ hσ hce σ.tick rfl
      obtain ⟨σ₂, e₂, q₂⟩ := ih (V σ₁) (hV ▸ d₁) σ₁ i₁ rfl
      exact ⟨σ₂, .loopT _ _ _ _ _ hc hce e₁ e₂, q₂⟩
    · exact ⟨σ.tick, .loopF _ _ _ hc hce, σ, hσ, hce, rfl⟩
theorem HT.nconst {Q : HState → Prop} {x v : ℕ} :
    HT ctx (fun σ => x < 1000 ∧ v ≤ ctx.M ∧ Q (σ.setN x v).tick) (.nconst x v) Q :=
  fun σ ⟨hx, hv, hq⟩ => ⟨_, .nconst σ x v hx hv, hq⟩
theorem HT.nadd {Q : HState → Prop} {x y z : ℕ} :
    HT ctx (fun σ => x < 1000 ∧ y < 1000 ∧ z < 1000 ∧ σ.nat y + σ.nat z ≤ ctx.M ∧
      Q (σ.setN x (σ.nat y + σ.nat z)).tick) (.nadd x y z) Q :=
  fun σ ⟨hx, hy, hz, hb, hq⟩ => ⟨_, .nadd σ x y z hx hy hz hb, hq⟩
theorem HT.naddi {Q : HState → Prop} {x y c : ℕ} :
    HT ctx (fun σ => x < 1000 ∧ y < 1000 ∧ σ.nat y + c ≤ ctx.M ∧
      Q (σ.setN x (σ.nat y + c)).tick) (.naddi x y c) Q :=
  fun σ ⟨hx, hy, hb, hq⟩ => ⟨_, .naddi σ x y c hx hy hb, hq⟩
theorem HT.nsub {Q : HState → Prop} {x y z : ℕ} :
    HT ctx (fun σ => x < 1000 ∧ y < 1000 ∧ z < 1000 ∧
      Q (σ.setN x (σ.nat y - σ.nat z)).tick) (.nsub x y z) Q :=
  fun σ ⟨hx, hy, hz, hq⟩ => ⟨_, .nsub σ x y z hx hy hz, hq⟩
theorem HT.nsubi {Q : HState → Prop} {x y c : ℕ} :
    HT ctx (fun σ => x < 1000 ∧ y < 1000 ∧ c ≤ ctx.M ∧
      Q (σ.setN x (σ.nat y - c)).tick) (.nsubi x y c) Q :=
  fun σ ⟨hx, hy, hc, hq⟩ => ⟨_, .nsubi σ x y c hx hy hc, hq⟩
theorem HT.nhalf {Q : HState → Prop} {x y : ℕ} :
    HT ctx (fun σ => x < 1000 ∧ y < 1000 ∧ Q (σ.setN x (σ.nat y / 2)).tick) (.nhalf x y) Q :=
  fun σ ⟨hx, hy, hq⟩ => ⟨_, .nhalf σ x y hx hy, hq⟩
theorem HT.ncopy {Q : HState → Prop} {x y : ℕ} :
    HT ctx (fun σ => x < 1000 ∧ y < 1000 ∧ Q (σ.setN x (σ.nat y)).tick) (.ncopy x y) Q :=
  fun σ ⟨hx, hy, hq⟩ => ⟨_, .ncopy σ x y hx hy, hq⟩
theorem HT.nget {Q : HState → Prop} {x A i : ℕ} :
    HT ctx (fun σ => x < 1000 ∧ A < 64 ∧ i < 1000 ∧
      Q (σ.setN x (σ.arr A (σ.nat i))).tick) (.nget x A i) Q :=
  fun σ ⟨hx, hA, hi, hq⟩ => ⟨_, .nget σ x A i hx hA hi, hq⟩
theorem HT.nset {Q : HState → Prop} {A i y : ℕ} :
    HT ctx (fun σ => A < 64 ∧ i < 1000 ∧ y < 1000 ∧
      Q (σ.setN (arrAddr A (σ.nat i)) (σ.nat y)).tick) (.nset A i y) Q :=
  fun σ ⟨hA, hi, hy, hq⟩ => ⟨_, .nset σ A i y hA hi hy, hq⟩
theorem HT.nin {Q : HState → Prop} {x i : ℕ} :
    HT ctx (fun σ => x < 1000 ∧ i < 1000 ∧ ctx.I.naturals.getD (σ.nat i) 0 ≤ ctx.M ∧
      Q (σ.setN x (ctx.I.naturals.getD (σ.nat i) 0)).tick) (.nin x i) Q :=
  fun σ ⟨hx, hi, hb, hq⟩ => ⟨_, .nin σ x i hx hi hb, hq⟩
theorem HT.rzero {Q : HState → Prop} {x : ℕ} :
    HT ctx (fun σ => x < 1000 ∧ Q (σ.setR x 0 0).tick) (.rzero x) Q :=
  fun σ ⟨hx, hq⟩ => ⟨_, .rzero σ x hx, hq⟩
theorem HT.radd {Q : HState → Prop} {x y z : ℕ} :
    HT ctx (fun σ => x < 1000 ∧ y < 1000 ∧ z < 1000 ∧ σ.wt y + σ.wt z ≤ ctx.W ∧
      Q (σ.setR x (σ.reg y + σ.reg z) (σ.wt y + σ.wt z)).tick) (.radd x y z) Q :=
  fun σ ⟨hx, hy, hz, hb, hq⟩ => ⟨_, .radd σ x y z hx hy hz hb, hq⟩
theorem HT.rcopy {Q : HState → Prop} {x y : ℕ} :
    HT ctx (fun σ => x < 1000 ∧ y < 1000 ∧ Q (σ.setR x (σ.reg y) (σ.wt y)).tick) (.rcopy x y) Q :=
  fun σ ⟨hx, hy, hq⟩ => ⟨_, .rcopy σ x y hx hy, hq⟩
theorem HT.rin {Q : HState → Prop} {x i : ℕ} :
    HT ctx (fun σ => x < 1000 ∧ i < 1000 ∧ 1 ≤ ctx.W ∧
      Q (σ.setR x (ctx.I.values.getD (σ.nat i) 0) 1).tick) (.rin x i) Q :=
  fun σ ⟨hx, hi, hW, hq⟩ => ⟨_, .rin σ x i hx hi hW, hq⟩
theorem HT.emit {Q : HState → Prop} {x : ℕ} :
    HT ctx (fun σ => x < 1000 ∧ Q { σ.tick with out := σ.nat x :: σ.out }) (.emit x) Q :=
  fun σ ⟨hx, hq⟩ => ⟨_, .emit σ x hx, hq⟩
end rules
section simps
@[simp] theorem setN_nat (σ : HState) (x v a : ℕ) :
    (σ.setN x v).nat a = if a = x then v else σ.nat a := by
  simp [HState.setN, Function.update_apply]
@[simp] theorem setN_reg (σ : HState) (x v : ℕ) : (σ.setN x v).reg = σ.reg := rfl
@[simp] theorem setN_wt (σ : HState) (x v : ℕ) : (σ.setN x v).wt = σ.wt := rfl
@[simp] theorem setN_out (σ : HState) (x v : ℕ) : (σ.setN x v).out = σ.out := rfl
@[simp] theorem setN_clk (σ : HState) (x v : ℕ) : (σ.setN x v).clk = σ.clk := rfl
@[simp] theorem setR_nat (σ : HState) (x : ℕ) (v : ℝ) (w : ℕ) : (σ.setR x v w).nat = σ.nat := rfl
@[simp] theorem setR_reg (σ : HState) (x : ℕ) (v : ℝ) (w a : ℕ) :
    (σ.setR x v w).reg a = if a = x then v else σ.reg a := by
  simp [HState.setR, Function.update_apply]
@[simp] theorem setR_wt (σ : HState) (x : ℕ) (v : ℝ) (w a : ℕ) :
    (σ.setR x v w).wt a = if a = x then w else σ.wt a := by
  simp [HState.setR, Function.update_apply]
@[simp] theorem setR_out (σ : HState) (x : ℕ) (v : ℝ) (w : ℕ) : (σ.setR x v w).out = σ.out := rfl
@[simp] theorem setR_clk (σ : HState) (x : ℕ) (v : ℝ) (w : ℕ) : (σ.setR x v w).clk = σ.clk := rfl
@[simp] theorem tick_nat (σ : HState) : σ.tick.nat = σ.nat := rfl
@[simp] theorem tick_reg (σ : HState) : σ.tick.reg = σ.reg := rfl
@[simp] theorem tick_wt (σ : HState) : σ.tick.wt = σ.wt := rfl
@[simp] theorem tick_out (σ : HState) : σ.tick.out = σ.out := rfl
@[simp] theorem tick_clk (σ : HState) : σ.tick.clk = σ.clk + 1 := rfl
@[simp] theorem arr_def (σ : HState) (A i : ℕ) : σ.arr A i = σ.nat (arrAddr A i) := rfl
theorem arrAddr_ne_var {A i x : ℕ} (hx : x < 1024) : arrAddr A i ≠ x := by
  unfold arrAddr; omega
theorem arrAddr_inj {A i A' i' : ℕ} (hA : A < 64) (hA' : A' < 64) :
    arrAddr A i = arrAddr A' i' ↔ A = A' ∧ i = i' := by
  unfold arrAddr; omega
end simps
end PTSP

end
section
namespace PTSP
open ProportionalTSP.Exact
open scoped Classical
noncomputable section
def Mb (n : ℕ) : ℕ := 2 ^ (8 * (n + 4) ^ 2)
def Wb (n : ℕ) : ℕ := 4 * n + 16
def ctxOf {n : ℕ} (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ) : Ctx :=
  ⟨graphInput G w, Mb n, Wb n⟩
def pf (n : ℕ) : ℕ := 2 ^ 30 * (n + 1) ^ 12
def InArr (A a : ℕ) : Prop := ∃ i, a = arrAddr A i
def Frame (S : ℕ → Prop) (σ σ' : HState) : Prop := ∀ a, ¬ S a → σ'.nat a = σ.nat a
def ZeroArr (σ : HState) (A : ℕ) : Prop := ∀ i, σ.arr A i = 0
def Writes (lo hi : ℕ) (As : List ℕ) (a : ℕ) : Prop :=
  (lo ≤ a ∧ a < hi) ∨ ∃ A ∈ As, InArr A a
def code {n : ℕ} (U : Finset (Fin n)) : ℕ := ∑ v ∈ U, 2 ^ (v : ℕ)
def IsMIS {n : ℕ} (G : SimpleGraph (Fin n)) (R : Finset (Fin n)) : Prop :=
  Independent G R ∧ ∀ S : Finset (Fin n), Independent G S → S.card ≤ R.card
def rSet {n : ℕ} (σ : HState) : Finset (Fin n) := Finset.univ.filter (fun v : Fin n => σ.arr 1 v = 1)
def Post1 {n : ℕ} (G : SimpleGraph (Fin n)) (σ : HState) : Prop :=
  σ.nat 0 = n ∧ σ.out = [] ∧
  (∀ v, σ.arr 1 v ≤ 1) ∧ (∀ v, n ≤ v → σ.arr 1 v = 0) ∧
  IsMIS G (rSet σ) ∧ σ.nat 1 = (rSet (n := n) σ).card ∧
  (∀ A, A < 64 → (A = 2 ∨ A = 3 ∨ A = 4 ∨ 10 ≤ A) → ZeroArr σ A)
def Enc {n m k : ℕ} (σ : HState) (ρ : Vertex m k ≃ Fin n) : Prop :=
  σ.nat 0 = n ∧ σ.nat 1 = k ∧ σ.nat 2 = m ∧
  (∀ l : Fin m, σ.arr 3 l = ρ (.inl l)) ∧ (∀ r : Fin k, σ.arr 2 r = ρ (.inr r)) ∧
  (∀ l : Fin m, σ.arr 4 (ρ (.inl l)) = l) ∧ (∀ r : Fin k, σ.arr 4 (ρ (.inr r)) = r)
def Post2 {n : ℕ} (G : SimpleGraph (Fin n)) (σ : HState) : Prop :=
  ∃ (m k : ℕ) (ρ : Vertex m k ≃ Fin n), Enc σ ρ ∧
    IsMIS G (Finset.univ.image (fun r : Fin k => ρ (.inr r))) ∧
    σ.out.reverse = k :: (List.finRange k).map (fun r => (ρ (.inr r) : ℕ)) ∧
    (∀ A, A < 64 → 10 ≤ A → ZeroArr σ A)
def G' {n m k : ℕ} (G : SimpleGraph (Fin n)) (ρ : Vertex m k ≃ Fin n) : SimpleGraph (Vertex m k) :=
  G.comap ρ
def w' {n m k : ℕ} (w : Sym2 (Fin n) → ℝ) (ρ : Vertex m k ≃ Fin n) : Sym2 (Vertex m k) → ℝ :=
  fun e => w (e.map ρ)
def symCross {n m k : ℕ} (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ) (ρ : Vertex m k ≃ Fin n) :
    Fin m → Fin k → SymbolicCost :=
  cross (symbolicCosts (G' G ρ) (w' w ρ))
def Canon {n m k : ℕ} [NeZero m] (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ)
    (ρ : Vertex m k ≃ Fin n) (d : Load m) : Assignment m k :=
  canonicalBy lexLE (symCross G w ρ) d
def loadCode {m : ℕ} (d : Load m) : ℕ := ∑ l : Fin m, d l * 4 ^ (l : ℕ)
def FeasBal {m : ℕ} (k : ℕ) (d : Load m) : Prop := (∑ l, d l = k) ∧ ∀ l, d l ≤ 2
section family
variable {m k : ℕ} [NeZero m] [NeZero k] (Ad : Load m → Assignment m k)
def inJ (d : Load m) (j : Fin m) : Prop := firstPositive d < j ∧ d j ≤ 1
def rootList (d : Load m) : List (Fin m) := (List.finRange m).filter (fun l => ¬ inJ d l)
def dj (d : Load m) (j : Fin m) : Load m := plusUnit (removeFirst d) j
def rj (d : Load m) (j : Fin m) : Fin k := newVertex (Ad d) (Ad (dj d j)) j
def par (d : Load m) (j : Fin m) : Fin m := Ad d (rj Ad d j)
def climb (d : Load m) : ℕ → Fin m → Fin m × Bool
  | 0, l => (l, false)
  | t + 1, l => let p := climb d t l
      if inJ d p.1 then (par Ad d p.1, !p.2) else p
def color (d : Load m) (mask : ℕ) (l : Fin m) : Bool :=
  let p := climb Ad d m l
  xor (Nat.testBit mask ((rootList d).idxOf p.1)) p.2
def genSet (d : Load m) (mask : ℕ) : Finset (Vertex m k) :=
  Finset.univ.filter (fun v => match v with
    | .inl l => color Ad d mask l = true
    | .inr r => color Ad d mask (Ad d r) = true)
def balLoads (m k : ℕ) : Finset (Fin m → Fin 3) :=
  Finset.univ.filter (fun e => ∑ l, (e l : ℕ) = k)
def toLoad {m : ℕ} (e : Fin m → Fin 3) : Load m := fun l => (e l : ℕ)
def family : Finset (Finset (Vertex m k)) :=
  (balLoads m k).biUnion (fun e =>
    (Finset.range (2 ^ (rootList (toLoad e)).length)).image (genSet Ad (toLoad e)))
def famBound (m k : ℕ) [NeZero m] : ℕ :=
  ∑ e ∈ balLoads m k, 2 ^ (rootList (toLoad e)).length
end family
def TabCell (a : ℕ) : Prop := a < 10 ∨ (300 ≤ a ∧ a < 400) ∨ ∃ A, 10 ≤ A ∧ A < 15 ∧ InArr A a
def btCost (n : ℕ) : ℕ := 2 ^ 20 * (n + 1) ^ 8
def Post3 {n m k : ℕ} [NeZero m] (ctx : Ctx) (bt : Stmt) (G : SimpleGraph (Fin n))
    (w : Sym2 (Fin n) → ℝ) (ρ : Vertex m k ≃ Fin n) (σ : HState) : Prop :=
  ∀ d : Load m, FeasBal k d → ∀ σ₁ : HState, (∀ a, TabCell a → σ₁.nat a = σ.nat a) →
    σ₁.nat 400 = loadCode d →
    ∃ σ₂, Exec ctx bt σ₁ σ₂ ∧ (∀ r : Fin k, σ₂.arr 15 r = Canon G w ρ d r) ∧
      Frame (Writes 400 450 [15]) σ₁ σ₂ ∧ σ₂.out = σ₁.out ∧ σ₂.clk ≤ σ₁.clk + btCost n
def famN {n m k : ℕ} [NeZero m] [NeZero k] (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ)
    (ρ : Vertex m k ≃ Fin n) : Finset (Finset (Fin n)) :=
  (family (Canon G w ρ)).image (fun U => U.map ρ.toEmbedding)
def Post4 {n m k : ℕ} [NeZero m] [NeZero k] (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ)
    (ρ : Vertex m k ≃ Fin n) (σ : HState) : Prop :=
  (∀ c, σ.arr 16 c ≤ 1) ∧
  (∀ U : Finset (Fin n), σ.arr 16 (code U) = 1 ↔ U ∈ famN G w ρ) ∧
  (∀ c, 2 ^ n ≤ c → σ.arr 16 c = 0) ∧
  σ.nat 450 = (famN G w ρ).card ∧
  ((List.range (famN G w ρ).card).map (fun i => σ.arr 17 i)).Nodup ∧
  (∀ i < (famN G w ρ).card, ∃ U ∈ famN G w ρ, σ.arr 17 i = code U)
def IsTourList {n : ℕ} (G : SimpleGraph (Fin n)) (xs : List (Fin n)) : Prop :=
  3 ≤ xs.length ∧ xs.Nodup ∧ xs.toFinset = Finset.univ ∧ ∀ e ∈ cycleEdges xs, e ∈ G.edgeSet
def Admissible {n : ℕ} (G : SimpleGraph (Fin n)) (F : Finset (Finset (Fin n))) (s : Fin n)
    (xs : List (Fin n)) : Prop :=
  IsTourList G xs ∧ xs.head? = some s ∧
  ∃ bl : List ℕ, (∀ b ∈ bl, 1 ≤ b ∧ b ≤ 3) ∧ 1 + bl.sum = xs.length ∧
    ∀ j, 1 ≤ j → j ≤ bl.length → (xs.take (1 + (bl.take j).sum)).toFinset ∈ F
def DPAnswer {n : ℕ} (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ)
    (F : Finset (Finset (Fin n))) (s : Fin n) (ans : List ℕ) : Prop :=
  (ans = [0] ∧ ∀ xs, ¬ Admissible G F s xs) ∨
  ∃ xs : List (Fin n), ans = 1 :: xs.map Fin.val ∧ IsTourList G xs ∧
    ∀ ys, Admissible G F s ys → tourCost w (cycleEdges xs) ≤ tourCost w (cycleEdges ys)
end
end PTSP

end
section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace PTSP.A1
open ProportionalTSP.Exact
section general
variable {V : Type} [DecidableEq V]
theorem len_rot1 (xs : List V) : (xs.drop 1 ++ xs.take 1).length = xs.length := by
  rcases xs with _ | ⟨a, t⟩ <;> simp
theorem getD_rot1 (xs : List V) (d : V) (i : ℕ) (hi : i < xs.length) :
    (xs.drop 1 ++ xs.take 1).getD i d = xs.getD ((i + 1) % xs.length) d := by
  have hL : 1 ≤ xs.length := by omega
  rw [← List.rotate_eq_drop_append_take hL]
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_rotate,
    List.getD_eq_getElem]
theorem mem_cycleEdges (xs : List V) (d : V) (e : Sym2 V) :
    e ∈ cycleEdges xs ↔
      ∃ i < xs.length, e = s(xs.getD i d, xs.getD ((i + 1) % xs.length) d) := by
  unfold cycleEdges
  simp only [Finset.mem_image, List.mem_toFinset]
  constructor
  · rintro ⟨⟨a, b⟩, hab, rfl⟩
    rw [List.mem_iff_getElem] at hab
    obtain ⟨i, hi, hget⟩ := hab
    have hi' : i < xs.length := by simp [len_rot1] at hi; omega
    refine ⟨i, hi', ?_⟩
    rw [List.getElem_zip] at hget
    simp only [Prod.mk.injEq] at hget
    obtain ⟨h1, h2⟩ := hget
    rw [← h1, ← h2, ← getD_rot1 xs d i hi', List.getD_eq_getElem, List.getD_eq_getElem]
  · rintro ⟨i, hi, rfl⟩
    refine ⟨(xs.getD i d, xs.getD ((i + 1) % xs.length) d), ?_, rfl⟩
    rw [List.mem_iff_getElem]
    refine ⟨i, by simp [len_rot1]; omega, ?_⟩
    rw [List.getElem_zip, ← getD_rot1 xs d i hi, List.getD_eq_getElem, List.getD_eq_getElem]
theorem mod_succ_add (i j L : ℕ) : ((i + 1) % L + j) % L = ((i + j) % L + 1) % L := by
  rw [Nat.mod_add_mod, Nat.mod_add_mod]; ring_nf
theorem exists_mod_preimage (i' j L : ℕ) (hi' : i' < L) : ∃ i < L, (i + j) % L = i' := by
  have hL : 0 < L := by omega
  refine ⟨(i' + (L - j % L)) % L, Nat.mod_lt _ hL, ?_⟩
  rw [Nat.mod_add_mod]
  have hr : j % L < L := Nat.mod_lt _ hL
  have : i' + (L - j % L) + j = i' + L * (j / L + 1) := by
    have := Nat.mod_add_div j L
    rw [Nat.mul_add, Nat.mul_one]; omega
  rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi']
theorem cycleEdges_rotate (xs : List V) (j : ℕ) : cycleEdges (xs.rotate j) = cycleEdges xs := by
  rcases xs with _ | ⟨d, t⟩
  · simp
  set xs := d :: t with hxs
  have hL : 0 < xs.length := by simp [xs]
  ext e
  rw [mem_cycleEdges _ d, mem_cycleEdges _ d, List.length_rotate]
  have key : ∀ i < xs.length, (xs.rotate j).getD i d = xs.getD ((i + j) % xs.length) d := by
    intro i hi
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_rotate, List.getD_eq_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    refine ⟨(i + j) % xs.length, Nat.mod_lt _ hL, ?_⟩
    rw [key i hi, key _ (Nat.mod_lt _ hL), mod_succ_add]
  · rintro ⟨i', hi', rfl⟩
    obtain ⟨i, hi, hij⟩ := exists_mod_preimage i' j xs.length hi'
    refine ⟨i, hi, ?_⟩
    rw [key i hi, key _ (Nat.mod_lt _ hL), mod_succ_add, hij]
theorem cycleEdges_reverse (xs : List V) : cycleEdges xs.reverse = cycleEdges xs := by
  rcases xs with _ | ⟨d, t⟩
  · simp
  set xs := d :: t with hxs
  have hL : 0 < xs.length := by simp [xs]
  ext e
  rw [mem_cycleEdges _ d, mem_cycleEdges _ d, List.length_reverse]
  have key : ∀ i < xs.length, xs.reverse.getD i d = xs.getD (xs.length - 1 - i) d := by
    intro i hi
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_reverse, List.getD_eq_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [key i hi, key _ (Nat.mod_lt _ hL)]
    by_cases h : i + 1 < xs.length
    · refine ⟨xs.length - 2 - i, by omega, ?_⟩
      rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (by omega : xs.length - 2 - i + 1 < xs.length),
        Sym2.eq_swap]
      congr 2 <;> omega
    · have : i = xs.length - 1 := by omega
      subst this
      refine ⟨xs.length - 1, by omega, ?_⟩
      rw [Nat.sub_add_cancel hL, Nat.mod_self, Sym2.eq_swap]
      congr 2; omega
  · rintro ⟨i, hi, rfl⟩
    by_cases h : i + 1 < xs.length
    · refine ⟨xs.length - 2 - i, by omega, ?_⟩
      rw [key _ (by omega), key _ (Nat.mod_lt _ hL),
        Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (by omega : xs.length - 2 - i + 1 < xs.length),
        Sym2.eq_swap]
      congr 2 <;> omega
    · have : i = xs.length - 1 := by omega
      subst this
      refine ⟨xs.length - 1, by omega, ?_⟩
      rw [key _ (by omega), key _ (Nat.mod_lt _ hL), Nat.sub_add_cancel hL, Nat.mod_self,
        Sym2.eq_swap]
      congr 2; omega
theorem nbr_of_mem_cycleEdges (xs : List V) (d : V) (hnd : xs.Nodup) (i : ℕ) (hi : i < xs.length)
    (b : V) (hb : s(xs.getD i d, b) ∈ cycleEdges xs) :
    b = xs.getD ((i + 1) % xs.length) d ∨
      b = xs.getD ((i + xs.length - 1) % xs.length) d := by
  have hL : 0 < xs.length := by omega
  have inj : ∀ a < xs.length, ∀ c < xs.length, xs.getD a d = xs.getD c d → a = c := by
    intro a ha c hc h
    rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hc] at h
    exact (List.Nodup.getElem_inj_iff hnd).1 h
  rw [mem_cycleEdges _ d] at hb
  obtain ⟨j, hj, hj'⟩ := hb
  rcases Sym2.eq_iff.1 hj' with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; rw [inj _ hi _ hj h1]; exact h2
  · right
    have := inj _ hi _ (Nat.mod_lt _ hL) h1
    rw [h2]; congr 1
    by_cases hj1 : j + 1 < xs.length
    · rw [Nat.mod_eq_of_lt hj1] at this
      rw [this, show j + 1 + xs.length - 1 = j + xs.length by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hj]
    · have hj2 : j = xs.length - 1 := by omega
      rw [hj2, Nat.sub_add_cancel hL, Nat.mod_self] at this
      rw [this, hj2, show 0 + xs.length - 1 = xs.length - 1 by omega,
        Nat.mod_eq_of_lt (by omega)]
end general
section rotation
variable {V : Type}
def rot (p : List V) (i : ℕ) : List V := p.take (i + 1) ++ (p.drop (i + 1)).reverse
theorem rot_length (p : List V) (i : ℕ) (hi : i < p.length) : (rot p i).length = p.length := by
  simp [rot]; omega
theorem rot_perm (p : List V) (i : ℕ) : (rot p i).Perm p := by
  unfold rot
  calc (p.take (i + 1) ++ (p.drop (i + 1)).reverse).Perm (p.take (i + 1) ++ p.drop (i + 1)) :=
        (List.perm_append_left_iff _).2 (List.reverse_perm _)
    _ = p := List.take_append_drop _ _
theorem getD_rot (p : List V) (d : V) (i j : ℕ) (hi : i < p.length) (hj : j < p.length) :
    (rot p i).getD j d = p.getD (if j ≤ i then j else p.length + i - j) d := by
  have hl := rot_length p i hi
  rw [List.getD_eq_getElem _ _ (by omega)]
  unfold rot
  split_ifs with h
  · rw [List.getElem_append_left (by simp; omega), List.getElem_take, List.getD_eq_getElem]
  · rw [List.getElem_append_right (by simp; omega), List.getElem_reverse, List.getElem_drop,
      List.getD_eq_getElem _ _ (by omega)]
    congr 1
    simp only [List.length_drop, List.length_take]
    omega
theorem rot_rot (p : List V) (i : ℕ) (hi : i < p.length) : rot (rot p i) i = p := by
  have hl := rot_length p i hi
  have hl2 : (rot (rot p i) i).length = p.length := by
    rw [rot_length _ i (by omega), hl]
  rcases p with _ | ⟨d, t⟩
  · simp at hi
  apply List.ext_getElem hl2
  intro j h1 h2
  rw [← List.getD_eq_getElem _ d h1, ← List.getD_eq_getElem _ d h2,
    getD_rot _ d i j (by omega) (by omega)]
  split_ifs with hj
  · rw [getD_rot _ d i j hi h2, if_pos hj]
  · rw [hl, getD_rot _ d i _ hi (by omega), if_neg (by omega)]
    congr 1; omega
end rotation
section main
open scoped Classical
variable {h : ℕ} (K : SimpleGraph (Vertex h h))
def IsHP (y0 x0 : Vertex h h) (p : List (Vertex h h)) : Prop :=
  p.Nodup ∧ p.length = 2 * h ∧
    (∀ i, i + 1 < p.length → K.Adj (p.getD i y0) (p.getD (i + 1) y0)) ∧
    p.getD 0 y0 = y0 ∧ p.getD 1 y0 = x0
def lastV (y0 : Vertex h h) (p : List (Vertex h h)) : Vertex h h := p.getD (p.length - 1) y0
def Valid (y0 : Vertex h h) (p : List (Vertex h h)) (i : ℕ) : Prop :=
  1 ≤ i ∧ i + 3 ≤ p.length ∧ K.Adj (lastV y0 p) (p.getD i y0)
variable {K}
theorem getD_inj {p : List (Vertex h h)} (d : Vertex h h) (hnd : p.Nodup) {a c : ℕ}
    (ha : a < p.length) (hc : c < p.length) (h : p.getD a d = p.getD c d) : a = c := by
  rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hc] at h
  exact (List.Nodup.getElem_inj_iff hnd).1 h
theorem isHP_rot {y0 x0 : Vertex h h} {p : List (Vertex h h)} (hp : IsHP K y0 x0 p) {i : ℕ}
    (hv : Valid K y0 p i) : IsHP K y0 x0 (rot p i) := by
  obtain ⟨hnd, hlen, hadj, h0, h1⟩ := hp
  obtain ⟨hi1, hi3, hiv⟩ := hv
  have hiL : i < p.length := by omega
  have hl := rot_length p i hiL
  refine ⟨(rot_perm p i).nodup_iff.2 hnd, by omega, ?_, ?_, ?_⟩
  · intro j hj
    rw [getD_rot p y0 i j hiL (by omega), getD_rot p y0 i (j + 1) hiL (by omega)]
    by_cases hji : j + 1 ≤ i
    · rw [if_pos (by omega), if_pos hji]; exact hadj j (by omega)
    · by_cases hji' : j = i
      · subst hji'
        rw [if_pos le_rfl, if_neg (by omega)]
        unfold lastV at hiv
        rw [show p.length + j - (j + 1) = p.length - 1 by omega]
        exact hiv.symm
      · rw [if_neg (by omega), if_neg (by omega)]
        have := hadj (p.length + i - (j + 1)) (by omega)
        rw [show p.length + i - (j + 1) + 1 = p.length + i - j by omega] at this
        exact this.symm
  · rw [getD_rot p y0 i 0 hiL (by omega), if_pos (by omega)]; exact h0
  · rw [getD_rot p y0 i 1 hiL (by omega), if_pos (by omega)]; exact h1
theorem lastV_rot {y0 : Vertex h h} {p : List (Vertex h h)} {i : ℕ} (hi : i + 3 ≤ p.length) :
    lastV y0 (rot p i) = p.getD (i + 1) y0 := by
  unfold lastV
  rw [rot_length p i (by omega), getD_rot p y0 i _ (by omega) (by omega), if_neg (by omega)]
  congr 1; omega
theorem valid_rot {y0 x0 : Vertex h h} {p : List (Vertex h h)} (hp : IsHP K y0 x0 p) {i : ℕ}
    (hv : Valid K y0 p i) : Valid K y0 (rot p i) i := by
  obtain ⟨hi1, hi3, hiv⟩ := hv
  have hiL : i < p.length := by omega
  refine ⟨hi1, by rw [rot_length p i hiL]; exact hi3, ?_⟩
  rw [lastV_rot hi3, getD_rot p y0 i i hiL hiL, if_pos le_rfl]
  exact (hp.2.2.1 i (by omega)).symm
variable (K)
abbrev PT (y0 x0 : Vertex h h) := {p : List (Vertex h h) // IsHP K y0 x0 p}
instance PT_finite (y0 x0 : Vertex h h) : Finite (PT K y0 x0) := by
  apply Finite.of_injective (fun p : PT K y0 x0 => (fun i : Fin (2 * h) => p.1.getD i y0))
  intro p q hpq
  apply Subtype.ext
  apply List.ext_getElem (by rw [p.2.2.1, q.2.2.1])
  intro j h1 h2
  have := congrFun hpq ⟨j, by rw [← p.2.2.1]; exact h1⟩
  simp only at this
  rwa [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at this
noncomputable instance PT_fintype (y0 x0 : Vertex h h) : Fintype (PT K y0 x0) := Fintype.ofFinite _
def RG (y0 x0 : Vertex h h) : SimpleGraph (PT K y0 x0) where
  Adj p q := p ≠ q ∧ ∃ i, Valid K y0 p.1 i ∧ rot p.1 i = q.1
  symm := ⟨by
    rintro p q ⟨hne, i, hv, hr⟩
    refine ⟨hne.symm, i, ?_, ?_⟩
    · rw [← hr]; exact valid_rot p.2 hv
    · rw [← hr]; exact rot_rot _ _ (by have := hv.2.1; omega)⟩
  loopless := ⟨fun p h => h.1 rfl⟩
noncomputable def validSet (y0 : Vertex h h) (p : List (Vertex h h)) : Finset ℕ :=
  (Finset.range p.length).filter (Valid K y0 p)
variable {K}
theorem degree_RG {y0 x0 : Vertex h h} (p : PT K y0 x0) :
    (RG K y0 x0).degree p = (validSet K y0 p.1).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  symm
  have hnd := p.2.1
  apply Finset.card_bij
    (fun i hi => (⟨rot p.1 i, isHP_rot p.2 (Finset.mem_filter.1 hi).2⟩ : PT K y0 x0))
  · intro i hi
    have hv := (Finset.mem_filter.1 hi).2
    rw [SimpleGraph.mem_neighborFinset]
    refine ⟨?_, i, hv, rfl⟩
    intro heq
    have := congrArg (fun q : PT K y0 x0 => lastV y0 q.1) heq
    simp only at this
    rw [lastV_rot hv.2.1] at this
    unfold lastV at this
    have := getD_inj y0 hnd (by have := hv.2.1; omega) (by have := hv.2.1; omega) this
    have := hv.2.1; omega
  · intro i hi j hj heq
    have hvi := (Finset.mem_filter.1 hi).2
    have hvj := (Finset.mem_filter.1 hj).2
    have := congrArg (fun q : PT K y0 x0 => lastV y0 q.1) heq
    simp only at this
    rw [lastV_rot hvi.2.1, lastV_rot hvj.2.1] at this
    have := getD_inj y0 hnd (by have := hvi.2.1; omega) (by have := hvj.2.1; omega) this
    omega
  · intro q hq
    rw [SimpleGraph.mem_neighborFinset] at hq
    obtain ⟨_, i, hv, hr⟩ := hq
    exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by have := hv.2.1; omega), hv⟩,
      Subtype.ext hr⟩
section counting
variable (hbip : ∀ x y, K.Adj x y →
      (∃ l r, x = Sum.inl l ∧ y = Sum.inr r) ∨ (∃ l r, y = Sum.inl l ∧ x = Sum.inr r))
include hbip
theorem adj_side {a b : Vertex h h} (hab : K.Adj a b) : a.isLeft = !b.isLeft := by
  rcases hbip a b hab with ⟨l, r, rfl, rfl⟩ | ⟨l, r, rfl, rfl⟩ <;> rfl
theorem side_HP {y0 x0 : Vertex h h} (hy0 : y0.isLeft = false) {p : List (Vertex h h)}
    (hp : IsHP K y0 x0 p) : ∀ i < p.length, (p.getD i y0).isLeft = decide (i % 2 = 1) := by
  intro i
  induction i with
  | zero => intro _; rw [hp.2.2.2.1, hy0]; rfl
  | succ i ih =>
    intro hi
    have := adj_side hbip (hp.2.2.1 i hi)
    rw [ih (by omega)] at this
    rcases Nat.mod_two_eq_zero_or_one i with h0 | h1
    · have : (i + 1) % 2 = 1 := by omega
      simp_all
    · have : (i + 1) % 2 = 0 := by omega
      simp_all
theorem validSet_card (hdeg : ∀ x : Fin h, K.degree (.inl x) = 3) (hh : 3 ≤ h)
    {y0 x0 : Vertex h h} (hy0 : y0.isLeft = false) {p : List (Vertex h h)}
    (hp : IsHP K y0 x0 p) :
    (validSet K y0 p).card = if K.Adj (lastV y0 p) y0 then 1 else 2 := by
  obtain ⟨hnd, hlen, hadj, h0, h1⟩ := hp
  set L := p.length with hL
  set v := lastV y0 p with hv
  have hvl : v.isLeft = true := by
    have := side_HP hbip hy0 ⟨hnd, hlen, hadj, h0, h1⟩ (L - 1) (by omega)
    show (p.getD (L - 1) y0).isLeft = true
    rw [this]; simp; omega
  obtain ⟨x, hx⟩ : ∃ x, v = Sum.inl x := by
    rcases hvv : v with x | y
    · exact ⟨x, rfl⟩
    · rw [hvv] at hvl; simp at hvl
  set J := (Finset.range L).filter (fun j => K.Adj v (p.getD j y0)) with hJ
  have hJcard : J.card = 3 := by
    rw [← hdeg x, ← hx, ← SimpleGraph.card_neighborFinset_eq_degree]
    apply Finset.card_bij (fun j _ => p.getD j y0)
    · intro j hj
      rw [SimpleGraph.mem_neighborFinset]; exact (Finset.mem_filter.1 hj).2
    · intro a ha c hc heq
      exact getD_inj y0 hnd (Finset.mem_range.1 (Finset.mem_filter.1 ha).1)
        (Finset.mem_range.1 (Finset.mem_filter.1 hc).1) heq
    · intro u hu
      rw [SimpleGraph.mem_neighborFinset] at hu
      have hcard : p.toFinset.card = Fintype.card (Vertex h h) := by
        rw [List.toFinset_card_of_nodup hnd]; simp; omega
      have hmem : u ∈ p := by
        rw [← List.mem_toFinset, Finset.eq_univ_of_card _ hcard]; exact Finset.mem_univ _
      obtain ⟨j, hj, hju⟩ := List.mem_iff_getElem.1 hmem
      refine ⟨j, Finset.mem_filter.2 ⟨Finset.mem_range.2 hj, ?_⟩, ?_⟩
      · rw [List.getD_eq_getElem _ _ hj, hju]; exact hu
      · rw [List.getD_eq_getElem _ _ hj, hju]
  have hpred : L - 2 ∈ J := by
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), ?_⟩
    have := hadj (L - 2) (by omega)
    rw [show L - 2 + 1 = L - 1 by omega] at this
    exact this.symm
  have hset : validSet K y0 p = (J.erase (L - 2)).erase 0 := by
    ext j
    simp only [validSet, Valid, Finset.mem_filter, Finset.mem_range, Finset.mem_erase, hJ]
    constructor
    · rintro ⟨hj, hj1, hj3, ha⟩
      exact ⟨by omega, by omega, hj, ha⟩
    · rintro ⟨hj0, hj2, hj, ha⟩
      refine ⟨hj, by omega, ?_, ha⟩
      by_contra hc
      have : j = L - 1 := by omega
      rw [this] at ha
      exact K.irrefl ha
  rw [hset, Finset.card_erase_eq_ite, Finset.card_erase_of_mem hpred, hJcard]
  have h0J : (0 ∈ J.erase (L - 2)) ↔ K.Adj v y0 := by
    simp only [Finset.mem_erase, hJ, Finset.mem_filter, Finset.mem_range, h0]
    constructor
    · rintro ⟨_, _, h⟩; exact h
    · intro h; exact ⟨by omega, by omega, h⟩
  by_cases hA : K.Adj v y0
  · rw [if_pos (h0J.2 hA), if_pos hA]
  · rw [if_neg (fun h => hA (h0J.1 h)), if_neg hA]
end counting
section tours
theorem toFinset_univ_of_nodup {p : List (Vertex h h)} (hnd : p.Nodup) (hlen : p.length = 2 * h) :
    p.toFinset = Finset.univ := by
  apply Finset.eq_univ_of_card
  rw [List.toFinset_card_of_nodup hnd]; simp; omega
theorem length_of_univ {p : List (Vertex h h)} (hnd : p.Nodup) (hu : p.toFinset = Finset.univ) :
    p.length = 2 * h := by
  rw [← List.toFinset_card_of_nodup hnd, hu, Finset.card_univ]; simp; omega
theorem tour_of_HP (hh : 3 ≤ h) {y0 x0 : Vertex h h} {p : List (Vertex h h)}
    (hp : IsHP K y0 x0 p) (hl : K.Adj (lastV y0 p) y0) :
    IsTour K (cycleEdges p) ∧ s(y0, x0) ∈ cycleEdges p := by
  obtain ⟨hnd, hlen, hadj, h0, h1⟩ := hp
  refine ⟨⟨p, by omega, hnd, toFinset_univ_of_nodup hnd hlen, rfl, ?_⟩, ?_⟩
  · intro e he
    rw [mem_cycleEdges p y0] at he
    obtain ⟨i, hi, rfl⟩ := he
    rw [SimpleGraph.mem_edgeSet]
    by_cases hi1 : i + 1 < p.length
    · rw [Nat.mod_eq_of_lt hi1]; exact hadj i hi1
    · have : i = p.length - 1 := by omega
      subst this
      rw [Nat.sub_add_cancel (by omega), Nat.mod_self, h0]; exact hl
  · rw [mem_cycleEdges p y0]
    refine ⟨0, by omega, ?_⟩
    rw [Nat.mod_eq_of_lt (by omega), h0, zero_add, h1]
theorem HP_eq_of_cycleEdges {y0 x0 : Vertex h h} {p q : List (Vertex h h)}
    (hp : IsHP K y0 x0 p) (hq : IsHP K y0 x0 q) (he : cycleEdges p = cycleEdges q) : p = q := by
  have hlen : q.length = p.length := by rw [hp.2.1, hq.2.1]
  have key : ∀ i, i < p.length → q.getD i y0 = p.getD i y0 := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi
      match i, ih, hi with
      | 0, _, _ => rw [hp.2.2.2.1, hq.2.2.2.1]
      | 1, _, _ => rw [hp.2.2.2.2, hq.2.2.2.2]
      | j + 2, ih, hi =>
        have hm : s(q.getD (j + 1) y0, q.getD (j + 2) y0) ∈ cycleEdges p := by
          rw [he, mem_cycleEdges q y0]
          exact ⟨j + 1, by omega, by rw [Nat.mod_eq_of_lt (by omega)]⟩
        rw [ih (j + 1) (by omega) (by omega)] at hm
        rcases nbr_of_mem_cycleEdges p y0 hp.1 (j + 1) (by omega) _ hm with h1 | h1
        · rw [h1, Nat.mod_eq_of_lt (by omega)]
        · rw [show (j + 1 + p.length - 1) % p.length = j by
            rw [show j + 1 + p.length - 1 = j + p.length by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]] at h1
          rw [← ih j (by omega) (by omega)] at h1
          have := getD_inj y0 hq.1 (by omega) (by omega) h1
          omega
  apply List.ext_getElem hlen.symm
  intro i h1 h2
  rw [← List.getD_eq_getElem _ y0 h1, ← List.getD_eq_getElem _ y0 h2, key i h1]
theorem HP_of_list (hh : 3 ≤ h) {y0 x0 : Vertex h h} {ys : List (Vertex h h)} (hnd : ys.Nodup)
    (hlen : ys.length = 2 * h) (hH : ∀ e ∈ cycleEdges ys, e ∈ K.edgeSet) {j : ℕ} (hj : j < 2 * h)
    (hy : ys.getD j y0 = y0) (hx : ys.getD ((j + 1) % (2 * h)) y0 = x0) :
    IsHP K y0 x0 (ys.rotate j) ∧ K.Adj (lastV y0 (ys.rotate j)) y0 := by
  have hql : (ys.rotate j).length = 2 * h := by rw [List.length_rotate, hlen]
  have key : ∀ i < 2 * h, (ys.rotate j).getD i y0 = ys.getD ((i + j) % (2 * h)) y0 := by
    intro i hi
    rw [List.getD_eq_getElem _ _ (by omega), List.getElem_rotate, List.getD_eq_getElem _ _ (by
      rw [hlen]; exact Nat.mod_lt _ (by omega))]
    simp [hlen]
  have hE : ∀ e ∈ cycleEdges (ys.rotate j), e ∈ K.edgeSet := by
    rw [cycleEdges_rotate]; exact hH
  have h0 : (ys.rotate j).getD 0 y0 = y0 := by
    rw [key 0 (by omega), zero_add, Nat.mod_eq_of_lt hj, hy]
  refine ⟨⟨(List.nodup_rotate).2 hnd, hql, ?_, h0, ?_⟩, ?_⟩
  · intro i hi
    have := hE s((ys.rotate j).getD i y0, (ys.rotate j).getD (i + 1) y0) (by
      rw [mem_cycleEdges _ y0]; exact ⟨i, by omega, by rw [Nat.mod_eq_of_lt hi]⟩)
    exact this
  · rw [key 1 (by omega), add_comm, hx]
  · have := hE s(lastV y0 (ys.rotate j), (ys.rotate j).getD 0 y0) (by
      rw [mem_cycleEdges _ y0]
      refine ⟨(ys.rotate j).length - 1, by omega, ?_⟩
      rw [Nat.sub_add_cancel (by omega), Nat.mod_self]; rfl)
    rw [h0] at this; exact this
end tours
end main
end PTSP.A1
namespace PTSP
open ProportionalTSP.Exact
open scoped Classical
noncomputable section
open A1 in
theorem lemma_2_7_i_pf (h : ℕ) (K : SimpleGraph (Vertex h h))
    (hbip : ∀ x y, K.Adj x y →
      (∃ l r, x = Sum.inl l ∧ y = Sum.inr r) ∨ (∃ l r, y = Sum.inl l ∧ x = Sum.inr r))
    (hdeg : ∀ x : Fin h, K.degree (.inl x) = 3) :
    (∀ e ∈ K.edgeSet, Even ((Finset.univ.filter (fun H : Finset (Sym2 (Vertex h h)) =>
      IsTour K H ∧ e ∈ H)).card)) ∧
    (∀ H, IsTour K H → ∃ H', IsTour K H' ∧ H' ≠ H) := by
  have parity : ∀ e ∈ K.edgeSet, Even ((Finset.univ.filter (fun H : Finset (Sym2 (Vertex h h)) =>
      IsTour K H ∧ e ∈ H)).card) := by
    intro e he
    induction e using Sym2.ind with
    | h a b =>
    rw [SimpleGraph.mem_edgeSet] at he
    obtain ⟨l, r, hlr, hadj⟩ : ∃ l r, s(a, b) = s(Sum.inr r, Sum.inl l) ∧
        K.Adj (Sum.inr r) (Sum.inl l) := by
      rcases hbip a b he with ⟨l, r, rfl, rfl⟩ | ⟨l, r, rfl, rfl⟩
      · exact ⟨l, r, Sym2.eq_swap, he.symm⟩
      · exact ⟨l, r, rfl, he⟩
    rw [hlr]
    set y0 : Vertex h h := Sum.inr r
    set x0 : Vertex h h := Sum.inl l
    have hy0 : y0.isLeft = false := rfl
    have hh : 3 ≤ h := by
      rw [← hdeg l, ← SimpleGraph.card_neighborFinset_eq_degree]
      calc (K.neighborFinset (Sum.inl l)).card ≤ (Finset.univ.image (Sum.inr : Fin h → Vertex h h)).card := by
            apply Finset.card_le_card
            intro u hu
            rw [SimpleGraph.mem_neighborFinset] at hu
            rcases hbip _ _ hu with ⟨l', r', h1, rfl⟩ | ⟨l', r', rfl, h2⟩
            · exact Finset.mem_image.2 ⟨r', Finset.mem_univ _, rfl⟩
            · cases h2
        _ ≤ h := by
            refine (Finset.card_image_le).trans ?_; simp
    have hcard : (Finset.univ.filter (fun H : Finset (Sym2 (Vertex h h)) =>
        IsTour K H ∧ s(y0, x0) ∈ H)).card =
        (Finset.univ.filter (fun p : PT K y0 x0 => K.Adj (lastV y0 p.1) y0)).card := by
      symm
      apply Finset.card_bij (fun p _ => cycleEdges p.1)
      · intro p hp
        have hp' := (Finset.mem_filter.1 hp).2
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, tour_of_HP hh p.2 hp'⟩
      · intro p _ q _ he
        exact Subtype.ext (HP_eq_of_cycleEdges p.2 q.2 he)
      · intro H hH
        obtain ⟨⟨xs, h3, hnd, hu, rfl, hedges⟩, hmem⟩ := (Finset.mem_filter.1 hH).2
        have hlen := length_of_univ hnd hu
        rw [mem_cycleEdges xs y0] at hmem
        obtain ⟨j, hj, hjeq⟩ := hmem
        rcases Sym2.eq_iff.1 hjeq with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · rw [hlen] at hj e2
          obtain ⟨hHP, hlast⟩ := HP_of_list hh hnd hlen hedges hj e1.symm e2.symm
          refine ⟨⟨xs.rotate j, hHP⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hlast⟩, ?_⟩
          exact cycleEdges_rotate xs j
        · 
          set L := xs.length
          have hrev : ∀ i < L, xs.reverse.getD i y0 = xs.getD (L - 1 - i) y0 := by
            intro i hi
            rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_reverse,
              List.getD_eq_getElem]
          have hE' : ∀ e ∈ cycleEdges xs.reverse, e ∈ K.edgeSet := by
            rw [cycleEdges_reverse]; exact hedges
          have hlen' : xs.reverse.length = 2 * h := by rw [List.length_reverse]; exact hlen
          set j' := L - 1 - (j + 1) % L with hj'
          have hjL : j' < 2 * h := by omega
          have hm : (j + 1) % L < L := Nat.mod_lt _ (by omega)
          have hy : xs.reverse.getD j' y0 = y0 := by
            rw [hrev j' (by omega), show L - 1 - j' = (j + 1) % L by omega]; exact e1.symm
          have hidx : (j' + 1) % (2 * h) < L ∧ L - 1 - (j' + 1) % (2 * h) = j := by
            rw [← hlen]
            by_cases hj1 : j + 1 < L
            · rw [Nat.mod_eq_of_lt hj1] at hj'
              rw [hj', Nat.mod_eq_of_lt (by omega)]; omega
            · have hjj : j = L - 1 := by omega
              rw [hjj, Nat.sub_add_cancel (by omega), Nat.mod_self] at hj'
              rw [hj', Nat.sub_zero, Nat.sub_add_cancel (by omega), Nat.mod_self]; omega
          have hx : xs.reverse.getD ((j' + 1) % (2 * h)) y0 = x0 := by
            rw [hrev _ hidx.1, hidx.2]; exact e2.symm
          obtain ⟨hHP, hlast⟩ := HP_of_list hh (List.nodup_reverse.2 hnd) hlen' hE' hjL hy hx
          refine ⟨⟨xs.reverse.rotate j', hHP⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hlast⟩, ?_⟩
          show cycleEdges (xs.reverse.rotate j') = cycleEdges xs
          rw [cycleEdges_rotate, cycleEdges_reverse]
    rw [hcard]
    have hev := (RG K y0 x0).even_card_odd_degree_vertices
    convert hev using 3 with p
    rw [degree_RG, validSet_card hbip hdeg hh hy0 p.2]
    split_ifs with hA
    · simp [hA]
    · simp [hA]
  refine ⟨parity, ?_⟩
  intro H hH
  obtain ⟨xs, h3, hnd, hu, rfl, hedges⟩ := hH
  set d := xs[0]'(by omega)
  have hmem : s(xs.getD 0 d, xs.getD 1 d) ∈ cycleEdges xs := by
    rw [mem_cycleEdges xs d]; exact ⟨0, by omega, by rw [Nat.mod_eq_of_lt (by omega)]⟩
  have hev := parity _ (hedges _ hmem)
  set S := Finset.univ.filter (fun H : Finset (Sym2 (Vertex h h)) =>
      IsTour K H ∧ s(xs.getD 0 d, xs.getD 1 d) ∈ H)
  have hin : cycleEdges xs ∈ S :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨xs, h3, hnd, hu, rfl, hedges⟩, hmem⟩
  have h2 : 1 < S.card := by
    have h1 : 0 < S.card := Finset.card_pos.2 ⟨_, hin⟩
    rcases hev with ⟨t, ht⟩; omega
  obtain ⟨H', hH', hne⟩ := Finset.exists_mem_ne h2 (cycleEdges xs)
  exact ⟨H', (Finset.mem_filter.1 hH').2.1, hne⟩
end
end PTSP

end
open ProportionalTSP.Exact
open scoped Classical
theorem solution (h : ℕ) (K : SimpleGraph (Vertex h h))
    (hbip : ∀ x y, K.Adj x y →
      (∃ l r, x = Sum.inl l ∧ y = Sum.inr r) ∨ (∃ l r, y = Sum.inl l ∧ x = Sum.inr r))
    (hdeg : ∀ x : Fin h, K.degree (.inl x) = 3) :
    (∀ e ∈ K.edgeSet, Even ((Finset.univ.filter (fun H : Finset (Sym2 (Vertex h h)) =>
      IsTour K H ∧ e ∈ H)).card)) ∧
    (∀ H, IsTour K H → ∃ H', IsTour K H' ∧ H' ≠ H) := PTSP.lemma_2_7_i_pf h K hbip hdeg

