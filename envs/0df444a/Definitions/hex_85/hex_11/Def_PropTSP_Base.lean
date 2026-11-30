-- Prove2me | Definitions.hex_85.hex_11.Def_PropTSP_Base
-- name    : PropTSP_Base
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T09:01:33.897056+00:00
-- url     : https://prove2.me/theorems/85112e0b-e85c-4fd5-a6dd-ad1ecaa81ade
-- title:
--   Proportional TSP formalization: HL language, specifications, interfaces
-- statement:
--   Infrastructure for the formalization of Theorem 1.1 of Fang–Guo–Lu–Yao. It contains three parts.
--
--   1. A small structured imperative language (HL) with natural-number scalars and arrays, real registers that support only zero, copy, addition and comparison, and output. It has a big-step semantics carrying a clock and total-correctness Hoare triples with their proof rules.
--   2. The mathematical objects used by the algorithm: maximum independent sets, the relabelling into $L\sqcup R$, symbolic costs, canonical assignments by lexicographic comparison, the root/colour/climb description of the generated family, and admissible tours for the restricted Held–Karp recursion.
--   3. The specifications of the five program phases (independent set, relabelling, assignment dynamic program, enumeration, restricted Held–Karp) and of the compiler from HL to the platform RAM model.
-- source:
--   Fang, Guo, Lu, Yao, Traveling Salesman Problem on Graphs with Proportional Independent Set (STOC'27 #481); formalization library for Theorem 1.1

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
namespace PTSP
open ProportionalTSP.Exact
open scoped Classical
noncomputable section
def Phase1Spec (p : Stmt) : Prop :=
  ∀ {n : ℕ} (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ),
    HT (ctxOf G w) (fun σ => σ = HState.init) p
      (fun σ => Post1 G σ ∧ σ.clk ≤ pf n * 2 ^ ((n + 1) / 2))
def Phase2Spec (p : Stmt) : Prop :=
  ∀ {n : ℕ} (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ) (σ₀ : HState), Post1 G σ₀ →
    HT (ctxOf G w) (fun σ => σ = σ₀) p
      (fun σ => Post2 G σ ∧ σ.clk ≤ σ₀.clk + pf n)
def Phase3Spec (p bt : Stmt) : Prop :=
  ∀ {n m k : ℕ} [NeZero m] (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ)
    (ρ : Vertex m k ≃ Fin n), 1 ≤ k → k ≤ m →
    ∀ σ₀ : HState, Enc σ₀ ρ → (∀ A, A < 64 → 10 ≤ A → ZeroArr σ₀ A) →
    HT (ctxOf G w) (fun σ => σ = σ₀) p
      (fun σ => Post3 (ctxOf G w) bt G w ρ σ ∧ Frame (Writes 300 400 [10, 11, 12, 13, 14]) σ₀ σ ∧
        σ.out = σ₀.out ∧ σ.clk ≤ σ₀.clk + pf n * 3 ^ m)
def Phase4Spec (p : Stmt → Stmt) : Prop :=
  ∀ (bt : Stmt) {n m k : ℕ} [NeZero m] [NeZero k] (G : SimpleGraph (Fin n))
    (w : Sym2 (Fin n) → ℝ) (ρ : Vertex m k ≃ Fin n), k ≤ m →
    ∀ σ₀ : HState, Enc σ₀ ρ → Post3 (ctxOf G w) bt G w ρ σ₀ →
    (∀ A, A < 64 → 15 ≤ A → ZeroArr σ₀ A) →
    HT (ctxOf G w) (fun σ => σ = σ₀) (p bt)
      (fun σ => Post4 G w ρ σ ∧ Frame (Writes 400 600 (List.range' 15 15)) σ₀ σ ∧
        σ.out = σ₀.out ∧ σ.clk ≤ σ₀.clk + pf n * (3 ^ m + famBound m k))
def Phase5Spec (p : Stmt) : Prop :=
  ∀ {n m k : ℕ} [NeZero m] [NeZero k] (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ)
    (ρ : Vertex m k ≃ Fin n), k ≤ m → 3 ≤ n →
    ∀ σ₀ : HState, Enc σ₀ ρ → Post4 G w ρ σ₀ → (∀ A, A < 64 → 30 ≤ A → ZeroArr σ₀ A) →
    HT (ctxOf G w) (fun σ => σ = σ₀) p
      (fun σ => ∃ ans : List ℕ, σ.out = ans.reverse ++ σ₀.out ∧
        DPAnswer G w (famN G w ρ) (ρ (.inr 0)) ans ∧
        σ.clk ≤ σ₀.clk + pf n * ((famN G w ρ).card + 1))
def stepCostBound (Plen B M W : ℕ) : ℕ :=
  (4 + 4 * Plen + 16 * (64 * M + 4096).size + 16 * (W + 1) * (B + 1)) ^ 3
def CompileReal (mkP : Stmt → RAM.Program) : Prop :=
  ∀ (s : Stmt) (I : RAM.Input ℝ) (M W : ℕ) (σ' : HState), Exec ⟨I, M, W⟩ s HState.init σ' →
    ∃ t ≤ 16 * σ'.clk + 16, RAM.Halts (mkP s) I t ∧ (RAM.run (mkP s) I t).out = σ'.out
def CompileRat (mkP : Stmt → RAM.Program) : Prop :=
  ∀ (s : Stmt) (I : RAM.Input ℚ) (M W : ℕ) (σ' : HState),
    Exec ⟨⟨I.naturals, I.values.map (fun q : ℚ => (q : ℝ))⟩, M, W⟩ s HState.init σ' →
    ∃ t ≤ 16 * σ'.clk + 16, RAM.Halts (mkP s) I t ∧ (RAM.run (mkP s) I t).out = σ'.out ∧
      RAM.bitTime (mkP s) I t ≤ t * stepCostBound (mkP s).length (RAM.inputBits I) M W
end
end PTSP

end


