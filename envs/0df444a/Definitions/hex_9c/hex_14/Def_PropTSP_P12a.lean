-- Prove2me | Definitions.hex_9c.hex_14.Def_PropTSP_P12a
-- name    : PropTSP_P12a
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T10:24:24.070933+00:00
-- url     : https://prove2.me/theorems/9c1419cb-5c71-5b07-b90e-8f20d0fc2f0d
-- title:
--   Proportional TSP: maximum independent set phase, part 1
-- statement:
--   First part of the verified HL implementation of phase 1 of the algorithm for Theorem 1.1 of Fang–Guo–Lu–Yao: computing a maximum independent set by meet-in-the-middle over the two halves of the vertex set. It contains the basic HL macros (adjacency lookup, independence tests, counting) with their specifications and supporting arithmetic.
-- source:
--   Fang, Guo, Lu, Yao, Traveling Salesman Problem on Graphs with Proportional Independent Set (STOC'27 #481); formalization library for Theorem 1.1

import Definitions.hex_85.hex_11.Def_PropTSP_Base
section
namespace PTSP.P1
open ProportionalTSP.Exact PTSP
def wrN : Stmt → List ℕ
  | .skip => []
  | .nconst x _ | .nadd x _ _ | .naddi x _ _ | .nsub x _ _ | .nsubi x _ _ | .nhalf x _
  | .ncopy x _ | .nget x _ _ | .nin x _ => [x]
  | .nset _ _ _ => []
  | .rzero _ | .radd _ _ _ | .rcopy _ _ | .rin _ _ | .emit _ => []
  | .seq s t => wrN s ++ wrN t
  | .ite _ s t => wrN s ++ wrN t
  | .loop _ s => wrN s
def wrA : Stmt → List ℕ
  | .nset A _ _ => [A]
  | .seq s t => wrA s ++ wrA t
  | .ite _ s t => wrA s ++ wrA t
  | .loop _ s => wrA s
  | _ => []
def hasEmit : Stmt → Bool
  | .emit _ => true
  | .seq s t => hasEmit s || hasEmit t
  | .ite _ s t => hasEmit s || hasEmit t
  | .loop _ s => hasEmit s
  | _ => false
def NW (s : Stmt) (a : ℕ) : Prop := a ∉ wrN s ∧ ∀ A ∈ wrA s, ∀ i, a ≠ arrAddr A i
variable {ctx : Ctx}
theorem exec_frame {s : Stmt} {σ σ' : HState} (h : Exec ctx s σ σ') :
    ∀ a, NW s a → σ'.nat a = σ.nat a := by
  induction h with
  | seq σ σ₁ σ₂ s t _ _ ih₁ ih₂ =>
    intro a ⟨h1, h2⟩
    simp only [wrN, List.mem_append, not_or] at h1
    simp only [wrA, List.mem_append] at h2
    rw [ih₂ a ⟨h1.2, fun A hA => h2 A (Or.inr hA)⟩, ih₁ a ⟨h1.1, fun A hA => h2 A (Or.inl hA)⟩]
  | iteT σ σ' c s t _ _ _ ih =>
    intro a ⟨h1, h2⟩
    simp only [wrN, List.mem_append, not_or] at h1
    simp only [wrA, List.mem_append] at h2
    exact ih a ⟨h1.1, fun A hA => h2 A (Or.inl hA)⟩
  | iteF σ σ' c s t _ _ _ ih =>
    intro a ⟨h1, h2⟩
    simp only [wrN, List.mem_append, not_or] at h1
    simp only [wrA, List.mem_append] at h2
    exact ih a ⟨h1.2, fun A hA => h2 A (Or.inr hA)⟩
  | loopT σ σ₁ σ₂ c s _ _ _ _ ih₁ ih₂ =>
    intro a ha
    rw [ih₂ a ha, ih₁ a ha]; rfl
  | loopF => intro a _; rfl
  | skip => intro a _; rfl
  | nset σ A i y hA _ _ =>
    intro a ⟨_, h2⟩
    have := h2 A (by simp [wrA]) (σ.nat i)
    simp [this]
  | emit => intro a _; rfl
  | rzero | radd | rcopy | rin => intro a _; rfl
  | _ =>
    intro a ⟨h1, _⟩
    simp only [wrN, List.mem_singleton] at h1
    simp [h1]
theorem exec_out {s : Stmt} {σ σ' : HState} (h : Exec ctx s σ σ') (he : hasEmit s = false) :
    σ'.out = σ.out := by
  induction h with
  | seq σ σ₁ σ₂ s t _ _ ih₁ ih₂ =>
    simp only [hasEmit, Bool.or_eq_false_iff] at he; rw [ih₂ he.2, ih₁ he.1]
  | iteT σ σ' c s t _ _ _ ih =>
    simp only [hasEmit, Bool.or_eq_false_iff] at he; rw [ih he.1]; rfl
  | iteF σ σ' c s t _ _ _ ih =>
    simp only [hasEmit, Bool.or_eq_false_iff] at he; rw [ih he.2]; rfl
  | loopT σ σ₁ σ₂ c s _ _ _ _ ih₁ ih₂ => rw [ih₂ he, ih₁ he]; rfl
  | emit => simp [hasEmit] at he
  | _ => rfl
theorem exec_clk {s : Stmt} {σ σ' : HState} (h : Exec ctx s σ σ') : σ.clk ≤ σ'.clk := by
  induction h with
  | seq _ _ _ _ _ _ _ ih₁ ih₂ => omega
  | iteT _ _ _ _ _ _ _ _ ih => simp at ih; omega
  | iteF _ _ _ _ _ _ _ _ ih => simp at ih; omega
  | loopT _ _ _ _ _ _ _ _ _ ih₁ ih₂ => simp at ih₁; omega
  | loopF => simp
  | skip => simp
  | emit => simp
  | _ => simp
theorem HT.frame {σ₀ : HState} {s : Stmt} {Q : HState → Prop}
    (h : HT ctx (fun σ => σ = σ₀) s Q) :
    HT ctx (fun σ => σ = σ₀) s (fun σ => Q σ ∧ (∀ a, NW s a → σ.nat a = σ₀.nat a) ∧
      (hasEmit s = false → σ.out = σ₀.out) ∧ σ₀.clk ≤ σ.clk) := by
  intro σ hσ; subst hσ
  obtain ⟨σ', e, q⟩ := h σ rfl
  exact ⟨σ', e, q, exec_frame e, exec_out e, exec_clk e⟩
theorem HT.bind {σ₀ : HState} {s t : Stmt} {Q R : HState → Prop}
    (h₁ : HT ctx (fun σ => σ = σ₀) s Q) (h₂ : ∀ σ₁, Q σ₁ → HT ctx (fun σ => σ = σ₁) t R) :
    HT ctx (fun σ => σ = σ₀) (.seq s t) R := by
  intro σ hσ
  obtain ⟨σ₁, e₁, q₁⟩ := h₁ σ hσ
  obtain ⟨σ₂, e₂, q₂⟩ := h₂ σ₁ q₁ σ₁ rfl
  exact ⟨σ₂, .seq _ _ _ _ _ e₁ e₂, q₂⟩
theorem HT.of_forall {P Q : HState → Prop} {s : Stmt}
    (h : ∀ σ₀, P σ₀ → HT ctx (fun σ => σ = σ₀) s Q) : HT ctx P s Q :=
  fun σ hσ => h σ hσ σ rfl
theorem HT.post' {σ₀ : HState} {s : Stmt} {Q Q' : HState → Prop}
    (h : HT ctx (fun σ => σ = σ₀) s Q) (hq : ∀ σ, Q σ → Q' σ) :
    HT ctx (fun σ => σ = σ₀) s Q' := h.post hq
noncomputable def wp (ctx : Ctx) : Stmt → (HState → Prop) → HState → Prop
  | .skip, Q => Q
  | .nconst x v, Q => fun σ => x < 1000 ∧ v ≤ ctx.M ∧ Q (σ.setN x v).tick
  | .nadd x y z, Q => fun σ => x < 1000 ∧ y < 1000 ∧ z < 1000 ∧ σ.nat y + σ.nat z ≤ ctx.M ∧
      Q (σ.setN x (σ.nat y + σ.nat z)).tick
  | .naddi x y c, Q => fun σ => x < 1000 ∧ y < 1000 ∧ σ.nat y + c ≤ ctx.M ∧
      Q (σ.setN x (σ.nat y + c)).tick
  | .nsub x y z, Q => fun σ => x < 1000 ∧ y < 1000 ∧ z < 1000 ∧
      Q (σ.setN x (σ.nat y - σ.nat z)).tick
  | .nsubi x y c, Q => fun σ => x < 1000 ∧ y < 1000 ∧ c ≤ ctx.M ∧ Q (σ.setN x (σ.nat y - c)).tick
  | .nhalf x y, Q => fun σ => x < 1000 ∧ y < 1000 ∧ Q (σ.setN x (σ.nat y / 2)).tick
  | .ncopy x y, Q => fun σ => x < 1000 ∧ y < 1000 ∧ Q (σ.setN x (σ.nat y)).tick
  | .nget x A i, Q => fun σ => x < 1000 ∧ A < 64 ∧ i < 1000 ∧
      Q (σ.setN x (σ.arr A (σ.nat i))).tick
  | .nset A i y, Q => fun σ => A < 64 ∧ i < 1000 ∧ y < 1000 ∧
      Q (σ.setN (arrAddr A (σ.nat i)) (σ.nat y)).tick
  | .nin x i, Q => fun σ => x < 1000 ∧ i < 1000 ∧ ctx.I.naturals.getD (σ.nat i) 0 ≤ ctx.M ∧
      Q (σ.setN x (ctx.I.naturals.getD (σ.nat i) 0)).tick
  | .rzero x, Q => fun σ => x < 1000 ∧ Q (σ.setR x 0 0).tick
  | .radd x y z, Q => fun σ => x < 1000 ∧ y < 1000 ∧ z < 1000 ∧ σ.wt y + σ.wt z ≤ ctx.W ∧
      Q (σ.setR x (σ.reg y + σ.reg z) (σ.wt y + σ.wt z)).tick
  | .rcopy x y, Q => fun σ => x < 1000 ∧ y < 1000 ∧ Q (σ.setR x (σ.reg y) (σ.wt y)).tick
  | .rin x i, Q => fun σ => x < 1000 ∧ i < 1000 ∧ 1 ≤ ctx.W ∧
      Q (σ.setR x (ctx.I.values.getD (σ.nat i) 0) 1).tick
  | .emit x, Q => fun σ => x < 1000 ∧ Q { σ.tick with out := σ.nat x :: σ.out }
  | .seq s t, Q => wp ctx s (wp ctx t Q)
  | .ite c s t, Q => fun σ => c.wf ∧ (c.eval σ → wp ctx s Q σ.tick) ∧ (¬ c.eval σ → wp ctx t Q σ.tick)
  | .loop _ _, _ => fun _ => False
theorem wp_sound (s : Stmt) (Q : HState → Prop) : HT ctx (wp ctx s Q) s Q := by
  induction s generalizing Q with
  | skip => exact HT.skip
  | nconst => exact HT.nconst
  | nadd => exact HT.nadd
  | naddi => exact HT.naddi
  | nsub => exact HT.nsub
  | nsubi => exact HT.nsubi
  | nhalf => exact HT.nhalf
  | ncopy => exact HT.ncopy
  | nget => exact HT.nget
  | nset => exact HT.nset
  | nin => exact HT.nin
  | rzero => exact HT.rzero
  | radd => exact HT.radd
  | rcopy => exact HT.rcopy
  | rin => exact HT.rin
  | emit => exact HT.emit
  | seq s t ihs iht => exact HT.seq (ihs _) (iht _)
  | ite c s t ihs iht =>
    intro σ ⟨hc, h1, h2⟩
    by_cases hce : c.eval σ
    · obtain ⟨σ', e, q⟩ := ihs Q σ.tick (h1 hce)
      exact ⟨σ', .iteT _ _ _ _ _ hc hce e, q⟩
    · obtain ⟨σ', e, q⟩ := iht Q σ.tick (h2 hce)
      exact ⟨σ', .iteF _ _ _ _ _ hc hce e, q⟩
  | loop => intro σ h; exact h.elim
theorem HT.of_wp {σ₀ : HState} {s : Stmt} {Q : HState → Prop} (h : wp ctx s Q σ₀) :
    HT ctx (fun σ => σ = σ₀) s Q := (wp_sound s Q).pre (fun σ hσ => hσ ▸ h)
theorem HT.ite' {σ₀ : HState} {c : Cond} {s t : Stmt} {Q : HState → Prop} (hc : c.wf)
    (h₁ : c.eval σ₀ → HT ctx (fun σ => σ = σ₀.tick) s Q)
    (h₂ : ¬ c.eval σ₀ → HT ctx (fun σ => σ = σ₀.tick) t Q) :
    HT ctx (fun σ => σ = σ₀) (.ite c s t) Q := by
  intro σ hσ; subst hσ
  by_cases hce : c.eval σ
  · obtain ⟨σ', e, q⟩ := h₁ hce _ rfl
    exact ⟨σ', .iteT _ _ _ _ _ hc hce e, q⟩
  · obtain ⟨σ', e, q⟩ := h₂ hce _ rfl
    exact ⟨σ', .iteF _ _ _ _ _ hc hce e, q⟩
theorem HT.while' {c : Cond} {s : Stmt} (Inv : HState → Prop) (V : HState → ℕ) (hc : c.wf)
    (hbody : ∀ τ, Inv τ → c.eval τ →
      HT ctx (fun σ => σ = τ.tick) s (fun σ => Inv σ ∧ V σ < V τ))
    {σ₀ : HState} (h0 : Inv σ₀) :
    HT ctx (fun σ => σ = σ₀) (.loop c s) (fun σ => ∃ τ, Inv τ ∧ ¬ c.eval τ ∧ σ = τ.tick) :=
  (HT.loop V hc hbody).pre (fun σ hσ => hσ ▸ h0)
def forUp (i N : ℕ) (body : Stmt) : Stmt :=
  .seq (.nconst i 0) (.loop (.nlt i N) (.seq body (.naddi i i 1)))
theorem wrN_forUp (i N : ℕ) (b : Stmt) : wrN (forUp i N b) = i :: (wrN b ++ [i]) := rfl
theorem wrA_forUp (i N : ℕ) (b : Stmt) : wrA (forUp i N b) = wrA b ++ [] := by
  simp [forUp, wrA]
theorem hasEmit_forUp (i N : ℕ) (b : Stmt) : hasEmit (forUp i N b) = hasEmit b := by
  simp [forUp, hasEmit]
theorem HT.forUp {i N : ℕ} {body : Stmt} (hi : i < 1000) (hN : N < 1000) (bnd : ℕ)
    (J : ℕ → HState → Prop)
    (hJ : ∀ j σ, J j σ → σ.nat i = j ∧ σ.nat N = bnd)
    (hbody : ∀ j < bnd, ∀ σ, J j σ →
      HT ctx (fun τ => τ = σ.tick) body
        (fun τ => τ.nat i = j ∧ j + 1 ≤ ctx.M ∧ J (j + 1) (τ.setN i (j + 1)).tick))
    {σ₀ : HState} (h0 : J 0 (σ₀.setN i 0).tick) (hM : 0 ≤ ctx.M) :
    HT ctx (fun σ => σ = σ₀) (forUp i N body) (fun σ => ∃ τ, J bnd τ ∧ σ = τ.tick) := by
  unfold PTSP.P1.forUp
  refine HT.bind (Q := fun σ => σ = (σ₀.setN i 0).tick) (HT.of_wp ⟨hi, hM, rfl⟩) ?_
  intro σ₁ hσ₁; subst hσ₁
  have key := HT.while' (ctx := ctx) (c := .nlt i N) (s := .seq body (.naddi i i 1))
    (fun σ => ∃ j ≤ bnd, J j σ) (fun σ => bnd - σ.nat i) ⟨hi, hN⟩ ?_ ⟨0, Nat.zero_le _, h0⟩
  · refine key.post ?_
    rintro σ ⟨τ, ⟨j, hj, hJj⟩, hne, rfl⟩
    obtain ⟨h1, h2⟩ := hJ j τ hJj
    simp only [Cond.eval, h1, h2, not_lt] at hne
    obtain rfl : j = bnd := le_antisymm hj hne
    exact ⟨τ, hJj, rfl⟩
  · rintro τ ⟨j, hj, hJj⟩ hlt
    obtain ⟨h1, h2⟩ := hJ j τ hJj
    simp only [Cond.eval, h1, h2] at hlt
    refine HT.seq (Q := fun τ' => τ'.nat i = j ∧ j + 1 ≤ ctx.M ∧ J (j + 1) (τ'.setN i (j + 1)).tick)
      (hbody j hlt τ hJj) ?_
    refine (HT.naddi).pre ?_
    rintro σ ⟨hσi, hM', hJ'⟩
    refine ⟨hi, hi, by rw [hσi]; exact hM', ?_⟩
    rw [hσi]
    refine ⟨⟨j + 1, hlt, hJ'⟩, ?_⟩
    have := (hJ (j+1) _ hJ').1
    simp only [tick_nat] at this ⊢
    rw [this, h1]; omega
theorem NW_of {s : Stmt} {a : ℕ} (h1 : a ∉ wrN s) (h2 : ∀ A ∈ wrA s, ∀ i, a ≠ arrAddr A i) :
    NW s a := ⟨h1, h2⟩
theorem NW_scalar {s : Stmt} {a : ℕ} (ha : a < 1024) (h1 : a ∉ wrN s) : NW s a :=
  ⟨h1, fun _ _ _ h => arrAddr_ne_var ha h.symm⟩
theorem NW_arr {s : Stmt} {A i : ℕ} (hA : A < 64) (h1 : ∀ x ∈ wrN s, x < 1000)
    (h2 : A ∉ wrA s) (h3 : ∀ B ∈ wrA s, B < 64) : NW s (arrAddr A i) := by
  refine ⟨fun h => ?_, fun B hB j hj => ?_⟩
  · have := h1 _ h; unfold arrAddr at this; omega
  · have := (arrAddr_inj hA (h3 B hB)).1 hj
    exact h2 (this.1 ▸ hB)
theorem getElem?_flatten_uniform {α : Type} (L : List (List α)) (n : ℕ)
    (h : ∀ l ∈ L, l.length = n) (i j : ℕ) (hj : j < n) :
    L.flatten[i * n + j]? = (L[i]?).bind (fun l => l[j]?) := by
  induction L generalizing i with
  | nil => simp
  | cons l L ih =>
    have hl : l.length = n := h l (by simp)
    rcases i with _ | i
    · simp only [Nat.zero_mul, Nat.zero_add, List.flatten_cons, List.getElem?_cons_zero,
        Option.bind_some]
      rw [List.getElem?_append_left (by omega)]
    · simp only [List.flatten_cons, List.getElem?_cons_succ]
      rw [List.getElem?_append_right (by rw [hl]; nlinarith)]
      have : (i + 1) * n + j - l.length = i * n + j := by rw [hl]; ring_nf; omega
      rw [this]
      exact ih (fun l' hl' => h l' (by simp [hl'])) i
theorem matrix_getD {α : Type} (n : ℕ) (f : Fin n → Fin n → α) (d : α) (i j : Fin n) :
    ((List.finRange n).flatMap (fun a => (List.finRange n).map (f a))).getD (i * n + j) d
      = f i j := by
  rw [List.getD_eq_getElem?_getD, List.flatMap_def,
    getElem?_flatten_uniform _ n (by simp) i j j.isLt]
  simp
end PTSP.P1
namespace PTSP.P1
open ProportionalTSP.Exact PTSP
variable {ctx : Ctx}
theorem HT.wp_seq {σ₀ : HState} {s t : Stmt} {R : HState → Prop}
    (h : wp ctx s (fun τ => HT ctx (fun σ => σ = τ) t R) σ₀) :
    HT ctx (fun σ => σ = σ₀) (.seq s t) R :=
  HT.bind (HT.of_wp h) (fun _ h1 => h1)
theorem HT.rfl_of {σ₀ : HState} {Q : HState → Prop} (h : Q σ₀) :
    HT ctx (fun σ => σ = σ₀) .skip Q := HT.of_wp h
end PTSP.P1

end
section
namespace PTSP.P1
open ProportionalTSP.Exact PTSP
open scoped Classical
variable {ctx : Ctx}
def TB (lo c v : ℕ) : Stmt :=
  .seq (.ncopy (lo+1) c) (.seq (forUp (lo+2) v (.nhalf (lo+1) (lo+1)))
    (.seq (.nhalf (lo+3) (lo+1)) (.seq (.nadd (lo+3) (lo+3) (lo+3)) (.nsub lo (lo+1) (lo+3)))))
theorem TB_spec (lo c v : ℕ) (hlo : lo + 4 ≤ 1000) (hc : c < 1000) (hv : v < 1000)
    (hcl : c < lo ∨ lo + 4 ≤ c) (hvl : v < lo ∨ lo + 4 ≤ v) (σ : HState)
    (hcM : σ.nat c ≤ ctx.M) (hvM : σ.nat v ≤ ctx.M) :
    HT ctx (fun τ => τ = σ) (TB lo c v) (fun τ =>
      τ.nat lo = (if (σ.nat c).testBit (σ.nat v) then 1 else 0) ∧
      τ.clk = σ.clk + 3 * σ.nat v + 6) := by
  unfold TB
  apply HT.wp_seq
  refine ⟨by omega, hc, ?_⟩
  have hv1 : v ≠ lo + 1 := by omega
  have hv2 : v ≠ lo + 2 := by omega
  refine HT.bind (HT.forUp (by omega) hv (σ.nat v)
    (fun j τ => τ.nat (lo+2) = j ∧ τ.nat v = σ.nat v ∧ τ.nat (lo+1) = σ.nat c / 2 ^ j ∧
      τ.clk = σ.clk + 2 + 3 * j) ?_ ?_ ?_ (Nat.zero_le _)) ?_
  · intro j τ h; exact ⟨h.1, h.2.1⟩
  · intro j hj τ ⟨h1, h2, h3, h4⟩
    apply HT.of_wp
    simp only [wp]
    refine ⟨by omega, by omega, ?_⟩
    have e1 : lo + 2 ≠ lo + 1 := by omega
    simp [e1, h1, h2, h3, hv1, hv2, Nat.div_div_eq_div_mul, pow_succ]
    omega
  · have e1 : lo + 2 ≠ lo + 1 := by omega
    simp [hv1, hv2]
  · rintro σ₂ ⟨τ, ⟨h1, h2, h3, h4⟩, rfl⟩
    apply HT.of_wp
    have hdiv : σ.nat c / 2 ^ σ.nat v / 2 + σ.nat c / 2 ^ σ.nat v / 2 ≤ ctx.M := by
      have := Nat.div_le_self (σ.nat c) (2 ^ σ.nat v)
      omega
    simp only [wp]
    have e1 : lo + 1 ≠ lo + 3 := by omega
    have e2 : lo ≠ lo + 3 := by omega
    have e3 : lo ≠ lo + 1 := by omega
    simp [e1, e2, e3, h3]
    refine ⟨by omega, by omega, by omega, hdiv, by omega, by omega, by omega, ?_, by omega⟩
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have := Nat.mod_two_eq_zero_or_one (σ.nat c / 2 ^ σ.nat v)
    rcases this with h | h <;> simp [h] <;> omega
theorem testBit_sum (s : Finset ℕ) (j : ℕ) : (∑ i ∈ s, 2 ^ i).testBit j ↔ j ∈ s := by
  rw [← Nat.mem_bitIndices, ← List.mem_toFinset, Finset.toFinset_bitIndices_sum_two_pow]
theorem eq_sum_bits (t : ℕ) : t = ∑ i ∈ t.bitIndices.toFinset, 2 ^ i :=
  (Finset.sum_toFinset_bitIndices_two_pow t).symm
theorem testBit_sub_two_pow {t i : ℕ} (h : t.testBit i = true) (j : ℕ) :
    (t - 2 ^ i).testBit j = (t.testBit j && decide (j ≠ i)) := by
  set B := t.bitIndices.toFinset
  have hiB : i ∈ B := by simp [B, h]
  have ht : t = 2 ^ i + ∑ x ∈ B.erase i, 2 ^ x := by
    conv_lhs => rw [eq_sum_bits t]
    rw [← Finset.add_sum_erase _ _ hiB]
  have : t - 2 ^ i = ∑ x ∈ B.erase i, 2 ^ x := by omega
  rw [this]
  have h1 := testBit_sum (B.erase i) j
  have h2 : t.testBit j ↔ j ∈ B := by simp [B]
  by_cases hj : j = i
  · subst hj; simp at h1; simp [h1]
  · rw [Finset.mem_erase] at h1
    cases hb : (∑ x ∈ B.erase i, 2 ^ x).testBit j <;> cases ht2 : t.testBit j <;> simp_all
theorem sub_two_pow_le {t i : ℕ} : t - 2 ^ i ≤ t := Nat.sub_le _ _
def PW (lo e : ℕ) : Stmt := .seq (.nconst lo 1) (forUp (lo+1) e (.nadd lo lo lo))
theorem PW_spec (lo e : ℕ) (hlo : lo + 2 ≤ 1000) (he : e < 1000) (hel : e < lo ∨ lo + 2 ≤ e)
    (σ : HState) (hM : 2 ^ σ.nat e ≤ ctx.M) :
    HT ctx (fun τ => τ = σ) (PW lo e) (fun τ =>
      τ.nat lo = 2 ^ σ.nat e ∧ τ.clk = σ.clk + 3 * σ.nat e + 3) := by
  unfold PW
  apply HT.wp_seq
  simp only [wp]
  have h1 : 1 ≤ ctx.M := le_trans Nat.one_le_two_pow hM
  refine ⟨by omega, h1, ?_⟩
  have he1 : e ≠ lo := by omega
  have he2 : e ≠ lo + 1 := by omega
  refine (HT.forUp (by omega) he (σ.nat e)
    (fun j τ => τ.nat (lo+1) = j ∧ τ.nat e = σ.nat e ∧ τ.nat lo = 2 ^ j ∧
      τ.clk = σ.clk + 2 + 3 * j) ?_ ?_ ?_ (Nat.zero_le _)).post ?_
  · intro j τ h; exact ⟨h.1, h.2.1⟩
  · intro j hj τ ⟨h1, h2, h3, h4⟩
    apply HT.of_wp
    simp only [wp]
    have hp : 2 ^ j + 2 ^ j ≤ ctx.M := by
      have : 2 ^ (j+1) ≤ 2 ^ σ.nat e := Nat.pow_le_pow_right (by norm_num) hj
      rw [pow_succ] at this; omega
    have hjM : j + 1 ≤ ctx.M := le_trans (Nat.lt_two_pow_self (n := j+1)).le
      (le_trans (Nat.pow_le_pow_right (by norm_num) hj) hM)
    refine ⟨by omega, by omega, by omega, by simpa [h3] using hp, ?_⟩
    simp [h1, h2, h3, he1, he2, pow_succ]
    refine ⟨hjM, by ring, by omega⟩
  · simp [he1, he2]
  · rintro τ ⟨τ', ⟨h1, h2, h3, h4⟩, rfl⟩
    simp [h3, h4]; omega
noncomputable def adjN {n : ℕ} (G : SimpleGraph (Fin n)) (a b : ℕ) : Bool :=
  if h : a < n ∧ b < n then decide (G.Adj ⟨a, h.1⟩ ⟨b, h.2⟩) else false
theorem graphInput_nat {n : ℕ} (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ) (a b : ℕ)
    (ha : a < n) (hb : b < n) :
    (graphInput G w).naturals.getD (1 + a * n + b) 0 = if adjN G a b then 1 else 0 := by
  simp only [graphInput]
  rw [show 1 + a * n + b = (a * n + b) + 1 by ring, List.getD_cons_succ]
  have := matrix_getD n (fun i j => if G.Adj i j then 1 else 0) 0 ⟨a, ha⟩ ⟨b, hb⟩
  simp only at this
  rw [this]
  simp [adjN, ha, hb]
theorem Mb_ge {n : ℕ} : (n + 1) ^ 2 ≤ Mb n := by
  unfold Mb
  calc (n+1)^2 ≤ 2 ^ (n+1) * 2 ^ (n+1) := by
        rw [sq]; exact Nat.mul_le_mul (Nat.lt_two_pow_self).le (Nat.lt_two_pow_self).le
    _ = 2 ^ (2 * n + 2) := by rw [← pow_add]; ring_nf
    _ ≤ 2 ^ (8 * (n + 4) ^ 2) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
def AD (lo i j : ℕ) : Stmt :=
  .seq (.nconst (lo+1) 1) (.seq (forUp (lo+2) i (.nadd (lo+1) (lo+1) 0))
    (.seq (.nadd (lo+1) (lo+1) j) (.nin lo (lo+1))))
theorem AD_spec {n : ℕ} (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ)
    (lo i j : ℕ) (hlo : lo + 3 ≤ 1000) (h0 : 0 < lo) (hi : i < 1000) (hj : j < 1000)
    (hil : i < lo ∨ lo + 3 ≤ i) (hjl : j < lo ∨ lo + 3 ≤ j)
    (σ : HState) (hn : σ.nat 0 = n) (hin : σ.nat i < n) (hjn : σ.nat j < n) :
    HT (ctxOf G w) (fun τ => τ = σ) (AD lo i j) (fun τ =>
      τ.nat lo = (if adjN G (σ.nat i) (σ.nat j) then 1 else 0) ∧
      τ.clk = σ.clk + 3 * σ.nat i + 5) := by
  have hMb := (Mb_ge (n := n))
  have hM : (ctxOf G w).M = Mb n := rfl
  unfold AD
  apply HT.wp_seq
  simp only [wp]
  refine ⟨by omega, by rw [hM]; nlinarith, ?_⟩
  have hi1 : i ≠ lo + 1 := by omega
  have hi2 : i ≠ lo + 2 := by omega
  have hj1 : j ≠ lo + 1 := by omega
  have hj2 : j ≠ lo + 2 := by omega
  have h01 : (0:ℕ) ≠ lo + 1 := by omega
  have h02 : (0:ℕ) ≠ lo + 2 := by omega
  refine HT.bind (HT.forUp (by omega) hi (σ.nat i)
    (fun c τ => τ.nat (lo+2) = c ∧ τ.nat i = σ.nat i ∧ τ.nat j = σ.nat j ∧ τ.nat 0 = n ∧
      τ.nat (lo+1) = 1 + c * n ∧ τ.clk = σ.clk + 2 + 3 * c) ?_ ?_ ?_ (Nat.zero_le _)) ?_
  · intro c τ h; exact ⟨h.1, h.2.1⟩
  · intro c hc τ ⟨h1, h2, h3, h4, h5, h6⟩
    apply HT.of_wp
    simp only [wp]
    have hb : 1 + c * n + n ≤ Mb n := by
      have : (c + 1) * n ≤ n * n := Nat.mul_le_mul_right _ (by omega)
      nlinarith
    refine ⟨by omega, by omega, by omega, by simp [h5, h4]; rw [hM]; exact hb, ?_⟩
    simp [h1, h2, h3, h4, h5, hi1, hi2, hj1, hj2, h01, h02]
    refine ⟨by rw [hM]; nlinarith, by ring, by omega⟩
  · simp [hi1, hi2, hj1, hj2, h01, h02, hn]
  · rintro σ₂ ⟨τ, ⟨h1, h2, h3, h4, h5, h6⟩, rfl⟩
    apply HT.of_wp
    simp only [wp]
    have hb : 1 + σ.nat i * n + σ.nat j ≤ Mb n := by
      have : σ.nat i * n ≤ n * n := Nat.mul_le_mul_right _ hin.le
      nlinarith
    have hv := graphInput_nat G w (σ.nat i) (σ.nat j) hin hjn
    refine ⟨by omega, by omega, by omega, by simp [h5, h3]; rw [hM]; exact hb, by omega, by omega, ?_⟩
    have e : lo ≠ lo + 1 := by omega
    simp only [setN_nat, tick_nat, if_true, h5, h3, ctxOf]
    rw [hv]
    refine ⟨?_, ?_⟩
    · split <;> omega
    · simp [e, h6]; omega
end PTSP.P1
namespace PTSP.P1
open ProportionalTSP.Exact PTSP
variable {ctx : Ctx}
def InR (s : Stmt) (lo hi : ℕ) : Prop :=
  (∀ x ∈ wrN s, lo ≤ x ∧ x < hi) ∧ wrA s = [] ∧ hasEmit s = false
theorem HT.frameR {σ₀ : HState} {s : Stmt} {Q : HState → Prop} {lo hi : ℕ} (hs : InR s lo hi)
    (h : HT ctx (fun σ => σ = σ₀) s Q) :
    HT ctx (fun σ => σ = σ₀) s (fun σ => Q σ ∧ (∀ a, a < lo ∨ hi ≤ a → σ.nat a = σ₀.nat a) ∧
      σ.out = σ₀.out) := by
  refine (HT.frame h).post ?_
  rintro σ ⟨hq, hf, ho, -⟩
  refine ⟨hq, fun a ha => hf a ⟨fun hm => ?_, by simp [hs.2.1]⟩, ho hs.2.2⟩
  have := hs.1 a hm; omega
theorem InR_TB (lo c v : ℕ) : InR (TB lo c v) lo (lo + 4) := by
  refine ⟨?_, rfl, rfl⟩; simp [TB, forUp, wrN]
theorem InR_PW (lo e : ℕ) : InR (PW lo e) lo (lo + 2) := by
  refine ⟨?_, rfl, rfl⟩; simp [PW, forUp, wrN]
theorem InR_AD (lo i j : ℕ) : InR (AD lo i j) lo (lo + 3) := by
  refine ⟨?_, rfl, rfl⟩; simp [AD, forUp, wrN]
end PTSP.P1

end
section
namespace PTSP.P1
open ProportionalTSP.Exact PTSP
open scoped Classical
noncomputable section
variable {n : ℕ} (G : SimpleGraph (Fin n))
def mis (T : Finset (Fin n)) : ℕ := (T.powerset.filter (fun S => Independent G S)).sup Finset.card
theorem indep_empty : Independent G (∅ : Finset (Fin n)) := by simp [Independent]
theorem indep_mono {S T : Finset (Fin n)} (h : S ⊆ T) (hT : Independent G T) : Independent G S :=
  fun x hx y hy => hT x (h hx) y (h hy)
theorem mis_le {S T : Finset (Fin n)} (h : S ⊆ T) (hS : Independent G S) : S.card ≤ mis G T :=
  Finset.le_sup (f := Finset.card) (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 h, hS⟩)
theorem mis_attained (T : Finset (Fin n)) : ∃ S ⊆ T, Independent G S ∧ S.card = mis G T := by
  obtain ⟨S, hS, h⟩ := Finset.exists_mem_eq_sup (T.powerset.filter (fun S => Independent G S))
    ⟨∅, Finset.mem_filter.2 ⟨Finset.empty_mem_powerset _, indep_empty G⟩⟩ Finset.card
  rw [Finset.mem_filter, Finset.mem_powerset] at hS
  exact ⟨S, hS.1, hS.2, h.symm⟩
theorem mis_empty : mis G ∅ = 0 := by
  obtain ⟨S, hS, -, h⟩ := mis_attained G ∅
  rw [Finset.subset_empty] at hS; subst hS; simpa using h.symm
theorem mis_mono {T T' : Finset (Fin n)} (h : T ⊆ T') : mis G T ≤ mis G T' := by
  obtain ⟨S, hS, hi, hc⟩ := mis_attained G T
  rw [← hc]; exact mis_le G (hS.trans h) hi
theorem mis_le_card (T : Finset (Fin n)) : mis G T ≤ T.card := by
  obtain ⟨S, hS, -, hc⟩ := mis_attained G T
  rw [← hc]; exact Finset.card_le_card hS
def nbrDel (T : Finset (Fin n)) (v : Fin n) : Finset (Fin n) :=
  T.filter (fun u => u ≠ v ∧ ¬ G.Adj v u)
theorem mis_rec (T : Finset (Fin n)) (v : Fin n) (hv : v ∈ T) :
    mis G T = max (mis G (T.erase v)) (1 + mis G (nbrDel G T v)) := by
  apply le_antisymm
  · obtain ⟨S, hS, hi, hc⟩ := mis_attained G T
    rw [← hc]
    by_cases hvS : v ∈ S
    · apply le_max_of_le_right
      have hsub : S.erase v ⊆ nbrDel G T v := by
        intro u hu
        rw [Finset.mem_erase] at hu
        simp only [nbrDel, Finset.mem_filter]
        exact ⟨hS hu.2, hu.1, hi v hvS u hu.2⟩
      have := mis_le G hsub (indep_mono G (Finset.erase_subset _ _) hi)
      rw [Finset.card_erase_of_mem hvS] at this
      have : 0 < S.card := Finset.card_pos.2 ⟨v, hvS⟩
      omega
    · apply le_max_of_le_left
      exact mis_le G (fun u hu => Finset.mem_erase.2 ⟨fun h => hvS (h ▸ hu), hS hu⟩) hi
  · apply max_le
    · exact mis_mono G (Finset.erase_subset _ _)
    · obtain ⟨S, hS, hi, hc⟩ := mis_attained G (nbrDel G T v)
      have hvS : v ∉ S := fun h => by
        have := hS h; simp [nbrDel] at this
      have hsub : insert v S ⊆ T := by
        intro u hu
        rcases Finset.mem_insert.1 hu with rfl | hu
        · exact hv
        · exact (Finset.mem_filter.1 (hS hu)).1
      have hind : Independent G (insert v S) := by
        intro x hx y hy
        rw [Finset.mem_insert] at hx hy
        rcases hx with rfl | hx <;> rcases hy with rfl | hy
        · exact G.irrefl
        · exact (Finset.mem_filter.1 (hS hy)).2.2
        · intro h; exact (Finset.mem_filter.1 (hS hx)).2.2 h.symm
        · exact hi x hx y hy
      have := mis_le G hsub hind
      rw [Finset.card_insert_of_notMem hvS, hc] at this
      omega
def S1 (s : ℕ) : Finset (Fin n) := Finset.univ.filter (fun v => v.val < n / 2 ∧ s.testBit v.val)
def S2 (t : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun v => n / 2 ≤ v.val ∧ t.testBit (v.val - n / 2))
theorem mem_S1 {s : ℕ} {v : Fin n} : v ∈ S1 (n := n) s ↔ v.val < n / 2 ∧ s.testBit v.val := by
  simp [S1]
theorem mem_S2 {t : ℕ} {v : Fin n} : v ∈ S2 (n := n) t ↔ n / 2 ≤ v.val ∧ t.testBit (v.val - n / 2) := by
  simp [S2]
theorem S2_zero : S2 (n := n) 0 = ∅ := by
  ext v; simp [mem_S2]
theorem S2_sub {t i : ℕ} (hb : t.testBit i = true) (hi : n / 2 + i < n) :
    S2 (n := n) (t - 2 ^ i) = (S2 t).erase ⟨n / 2 + i, hi⟩ := by
  ext v
  simp only [mem_S2, Finset.mem_erase, testBit_sub_two_pow hb, Bool.and_eq_true,
    decide_eq_true_eq, ne_eq, Fin.ext_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, h1, h2⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h3, by omega⟩
theorem testBit_hi {t j : ℕ} (ht : t < 2 ^ (n - n / 2)) (hb : t.testBit j = true) :
    n / 2 + j < n := by
  by_contra h
  have : t.testBit j = false := Nat.testBit_lt_two_pow
    (lt_of_lt_of_le ht (Nat.pow_le_pow_right (by norm_num) (by omega)))
  simp_all
theorem S2_card_lt {t i : ℕ} (hb : t.testBit i = true) (hi : n / 2 + i < n) :
    (S2 (n := n) (t - 2 ^ i)).card < (S2 (n := n) t).card := by
  rw [S2_sub hb hi]
  apply Finset.card_erase_lt_of_mem
  simp [mem_S2, hb]
def lowCode (A : Finset (Fin n)) : ℕ := ∑ v ∈ A.image Fin.val, 2 ^ v
theorem testBit_lowCode (A : Finset (Fin n)) (j : ℕ) :
    (lowCode A).testBit j ↔ ∃ v ∈ A, v.val = j := by
  rw [lowCode, testBit_sum]; simp
theorem lowCode_lt (A : Finset (Fin n)) (hA : ∀ v ∈ A, v.val < n / 2) :
    lowCode A < 2 ^ (n / 2) := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  by_contra h
  have : (lowCode A).testBit i = true := by simpa using h
  rw [testBit_lowCode] at this
  obtain ⟨v, hv, rfl⟩ := this
  have := hA v hv; omega
theorem S1_lowCode (A : Finset (Fin n)) (hA : ∀ v ∈ A, v.val < n / 2) : S1 (lowCode A) = A := by
  ext v
  rw [mem_S1]
  constructor
  · rintro ⟨-, h⟩
    rw [testBit_lowCode] at h
    obtain ⟨u, hu, e⟩ := h
    rwa [← Fin.ext e]
  · intro hv
    exact ⟨hA v hv, (testBit_lowCode A v).2 ⟨v, hv, rfl⟩⟩
end
end PTSP.P1

end
section
namespace PTSP.P1
open ProportionalTSP.Exact PTSP
open scoped Classical
variable {ctx : Ctx}
def LB : Stmt :=
  .seq (.nconst 110 0) (.seq (.nconst 111 0) (.seq (TB 112 129 110)
    (.loop (.nle 112 111) (.seq (.naddi 110 110 1) (TB 112 129 110)))))
theorem InR_LB : InR LB 110 116 := by
  refine ⟨?_, rfl, rfl⟩; simp [LB, TB, forUp, wrN]
theorem LB_spec (σ : HState) (hT0 : σ.nat 129 ≠ 0) (hTM : σ.nat 129 ≤ ctx.M) :
    HT ctx (fun τ => τ = σ) LB (fun τ =>
      ((σ.nat 129).testBit (τ.nat 110) = true ∧ (∀ j < τ.nat 110, (σ.nat 129).testBit j = false) ∧
      τ.clk ≤ σ.clk + 9 + τ.nat 110 * (3 * τ.nat 110 + 11)) ∧
      (∀ a, a < 110 ∨ 116 ≤ a → τ.nat a = σ.nat a) ∧ τ.out = σ.out) := by
  apply HT.frameR InR_LB
  have hex := Nat.exists_testBit_of_ne_zero hT0
  have hibb : (σ.nat 129).testBit (Nat.find hex) = true := Nat.find_spec hex
  have hibM : Nat.find hex + 1 ≤ ctx.M := by
    have h1 := Nat.ge_two_pow_of_testBit hibb
    have h2 : Nat.find hex < 2 ^ Nat.find hex := Nat.lt_two_pow_self
    omega
  unfold LB
  apply HT.wp_seq
  simp only [wp]
  refine ⟨by omega, by omega, ?_⟩
  apply HT.wp_seq
  simp only [wp]
  refine ⟨by omega, by omega, ?_⟩
  refine HT.bind (HT.frameR (InR_TB _ _ _) (TB_spec 112 129 110 (by omega) (by omega) (by omega)
    (by omega) (by omega) _ (by simpa using hTM) (by simp))) ?_
  rintro σc ⟨⟨hv, hclk⟩, hfr, -⟩
  simp only [setN_nat, tick_nat, tick_clk, setN_clk] at hv hclk
  norm_num at hv hclk
  have hc0 : σc.nat 110 = 0 := by rw [hfr 110 (by omega)]; simp
  have hc1 : σc.nat 111 = 0 := by rw [hfr 111 (by omega)]; simp
  have hct : σc.nat 129 = σ.nat 129 := by rw [hfr 129 (by omega)]; simp
  let Inv : HState → Prop := fun τ => τ.nat 110 ≤ Nat.find hex ∧
    (∀ j' < τ.nat 110, (σ.nat 129).testBit j' = false) ∧
    τ.nat 112 = (if (σ.nat 129).testBit (τ.nat 110) then 1 else 0) ∧ τ.nat 111 = 0 ∧
    τ.nat 129 = σ.nat 129 ∧ τ.clk ≤ σ.clk + 8 + τ.nat 110 * (3 * τ.nat 110 + 11)
  refine (HT.while' Inv (fun τ => Nat.find hex - τ.nat 110) (by simp only [Cond.wf]; omega)
    ?_ ?_).post ?_
  · rintro τ ⟨i1, i2, i3, i4, i5, i6⟩ hc
    simp only [Cond.eval, i3, i4] at hc
    have hb0 : (σ.nat 129).testBit (τ.nat 110) = false := by
      by_contra h; simp [h] at hc
    have hlt : τ.nat 110 < Nat.find hex := by
      rcases Nat.lt_or_ge (τ.nat 110) (Nat.find hex) with h | h
      · exact h
      · exfalso; have : τ.nat 110 = Nat.find hex := le_antisymm i1 h
        rw [this] at hb0; simp [hibb] at hb0
    apply HT.wp_seq
    simp only [wp]
    refine ⟨by omega, by omega, by simp; omega, ?_⟩
    refine (HT.frameR (InR_TB _ _ _) (TB_spec 112 129 110 (by omega) (by omega) (by omega)
      (by omega) (by omega) _ (by simpa [i5] using hTM) (by simp; omega))).post ?_
    rintro τ' ⟨⟨hv', hclk'⟩, hfr', -⟩
    have e0 : τ'.nat 110 = τ.nat 110 + 1 := by rw [hfr' 110 (by omega)]; simp
    have e1 : τ'.nat 111 = 0 := by rw [hfr' 111 (by omega)]; simp [i4]
    have e5 : τ'.nat 129 = σ.nat 129 := by rw [hfr' 129 (by omega)]; simp [i5]
    simp only [setN_nat, tick_nat, tick_clk, setN_clk] at hv' hclk'
    norm_num [i5] at hv' hclk'
    refine ⟨⟨by omega, ?_, by rw [hv', e0], e1, e5, ?_⟩, by omega⟩
    · intro j' hj'
      rw [e0] at hj'
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with h | h
      · exact i2 j' h
      · rw [h]; exact hb0
    · rw [e0, hclk']; nlinarith
  · refine ⟨by omega, by simp [hc0], by rw [hv, hc0]; simp [Nat.testBit_zero], hc1, hct, by rw [hc0, hclk]⟩
  · rintro σ' ⟨τ, ⟨i1, i2, i3, i4, i5, i6⟩, hc, rfl⟩
    simp only [Cond.eval, i3, i4, not_le] at hc
    refine ⟨?_, i2, ?_⟩
    · by_contra h; simp only [tick_nat, Bool.not_eq_true] at h; simp [h] at hc
    · simp only [tick_clk, tick_nat]; omega
def Agr (lo hi : ℕ) (σ τ : HState) : Prop := ∀ a, a < lo ∨ hi ≤ a → τ.nat a = σ.nat a
theorem Agr.refl (lo hi : ℕ) (σ : HState) : Agr lo hi σ σ := fun _ _ => rfl
theorem Agr.trans {lo hi : ℕ} {σ τ υ : HState} (h1 : Agr lo hi σ τ) (h2 : Agr lo hi τ υ) :
    Agr lo hi σ υ := fun a ha => (h2 a ha).trans (h1 a ha)
theorem Agr.mono {lo hi lo' hi' : ℕ} {σ τ : HState} (h : Agr lo hi σ τ) (h1 : lo' ≤ lo)
    (h2 : hi ≤ hi') : Agr lo' hi' σ τ := fun a ha => h a (by omega)
theorem Agr.setN {lo hi x v : ℕ} (σ : HState) (hx : lo ≤ x ∧ x < hi) :
    Agr lo hi σ (σ.setN x v) := fun a ha => by simp; omega
theorem Agr.tick {lo hi : ℕ} (σ : HState) : Agr lo hi σ σ.tick := fun _ _ => rfl
theorem Agr.setNt {lo hi x v : ℕ} (σ : HState) (hx : lo ≤ x ∧ x < hi) :
    Agr lo hi σ (σ.setN x v).tick := Agr.setN σ hx
theorem Agr.tick' {lo hi : ℕ} {σ τ : HState} (h : Agr lo hi σ τ) : Agr lo hi σ τ.tick := h
theorem Agr.tick_l {lo hi : ℕ} {σ τ : HState} (h : Agr lo hi σ τ) : Agr lo hi σ.tick τ := h
theorem Mb_pow {n e : ℕ} (he : e ≤ n) : 2 ^ e ≤ Mb n := by
  unfold Mb; exact Nat.pow_le_pow_right (by norm_num) (by nlinarith)
theorem Mb_lin {n : ℕ} : n + 1 ≤ Mb n := by
  have := Mb_ge (n := n); nlinarith
def RN : Stmt :=
  .seq (.ncopy 130 120) (.seq (.nconst 133 0) (forUp 131 102
    (.seq (.nadd 132 101 131) (.seq (TB 134 130 131) (.seq (AD 138 122 132)
      (.ite (.nlt 133 134) (.ite (.nlt 133 138)
        (.seq (PW 141 131) (.nsub 130 130 141)) .skip) .skip))))))
theorem InR_RN : InR RN 130 143 := by
  refine ⟨?_, rfl, rfl⟩; simp [RN, TB, AD, PW, forUp, wrN]
set_option maxHeartbeats 1000000 in
theorem RN_spec {n : ℕ} (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ)
    (σ : HState) (hn : σ.nat 0 = n) (hh : σ.nat 101 = n / 2) (hnb : σ.nat 102 = n - n / 2)
    (hvn : σ.nat 122 < n) (htb : σ.nat 120 < 2 ^ (n - n / 2)) :
    HT (ctxOf G w) (fun τ => τ = σ) RN (fun τ =>
      ((∀ j, (τ.nat 130).testBit j =
        ((σ.nat 120).testBit j && !(decide (j < n - n / 2) && adjN G (σ.nat 122) (n / 2 + j)))) ∧
      τ.nat 130 ≤ σ.nat 120 ∧ τ.clk ≤ σ.clk + 4 + (n - n / 2) * (9 * n + 20)) ∧
      Agr 130 143 σ τ ∧ τ.out = σ.out) := by
  have hM : (ctxOf G w).M = Mb n := rfl
  have hTM : σ.nat 120 ≤ Mb n := le_trans htb.le (Mb_pow (by omega))
  have hMl := Mb_lin (n := n)
  refine HT.post' (HT.frameR InR_RN ?_) (fun τ h => ⟨h.1, h.2.1, h.2.2⟩)
  unfold RN
  apply HT.wp_seq
  simp only [wp]
  refine ⟨by omega, by omega, ?_⟩
  apply HT.wp_seq
  simp only [wp]
  refine ⟨by omega, by omega, ?_⟩
  refine (HT.forUp (by omega) (by omega) (n - n / 2)
    (fun j τ => τ.nat 131 = j ∧ τ.nat 133 = 0 ∧ Agr 130 143 σ τ ∧ τ.nat 130 ≤ σ.nat 120 ∧
      (∀ j', (τ.nat 130).testBit j' =
        ((σ.nat 120).testBit j' && !(decide (j' < j) && adjN G (σ.nat 122) (n / 2 + j')))) ∧
      τ.clk ≤ σ.clk + 3 + j * (9 * n + 20)) ?_ ?_ ?_ (Nat.zero_le _)).post ?_
  · intro j τ h; exact ⟨h.1, by rw [h.2.2.1 102 (by omega), hnb]⟩
  · intro j hj τ ⟨i1, i2, iag, i3, i4, i5⟩
    have e0 : τ.nat 0 = n := by rw [iag 0 (by omega), hn]
    have e101 : τ.nat 101 = n / 2 := by rw [iag 101 (by omega), hh]
    have e122 : τ.nat 122 = σ.nat 122 := iag 122 (by omega)
    apply HT.wp_seq
    simp only [wp]
    refine ⟨by omega, by omega, by omega, by simp only [tick_nat, e101, i1, hM]; omega, ?_⟩
    set τ1 := ((τ.tick).setN 132 (τ.nat 101 + τ.nat 131)).tick with hτ1
    have a1 : Agr 130 143 τ τ1 := Agr.setNt _ (by omega)
    refine HT.bind (HT.frameR (InR_TB _ _ _) (TB_spec 134 130 131 (by omega) (by omega)
      (by omega) (by omega) (by omega) τ1 (by simp [hτ1]; rw [hM]; omega) (by simp [hτ1, i1, hM]; omega))) ?_
    rintro τ2 ⟨⟨b2, c2⟩, f2, -⟩
    have t130 : τ1.nat 130 = τ.nat 130 := by simp [hτ1]
    have t131 : τ1.nat 131 = j := by simp [hτ1, i1]
    have t132 : τ1.nat 132 = n / 2 + j := by simp [hτ1, i1, e101]
    have t1c : τ1.clk = τ.clk + 2 := by simp [hτ1]
    rw [t130, t131] at b2
    rw [t131, t1c] at c2
    have a2 : Agr 130 143 τ τ2 := a1.trans (fun a ha => f2 a (by omega))
    have u132 : τ2.nat 132 = n / 2 + j := by rw [f2 132 (by omega)]; exact t132
    have u0 : τ2.nat 0 = n := by rw [a2 0 (by omega), e0]
    have u122 : τ2.nat 122 = σ.nat 122 := by rw [a2 122 (by omega), e122]
    refine HT.bind (HT.frameR (InR_AD _ _ _) (AD_spec G w 138 122 132 (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) τ2 u0 (by rw [u122]; exact hvn)
      (by rw [u132]; omega))) ?_
    rintro τ3 ⟨⟨b3, c3⟩, f3, -⟩
    rw [u122, u132] at b3
    rw [u122] at c3
    have a3 : Agr 130 143 τ τ3 := a2.trans (fun a ha => f3 a (by omega))
    have v133 : τ3.nat 133 = 0 := by rw [f3 133 (by omega), f2 133 (by omega)]; simp [hτ1, i2]
    have v134 : τ3.nat 134 = if (τ.nat 130).testBit j then 1 else 0 := by
      rw [f3 134 (by omega), b2]
    have v130 : τ3.nat 130 = τ.nat 130 := by rw [f3 130 (by omega), f2 130 (by omega)]; exact t130
    have v131 : τ3.nat 131 = j := by rw [f3 131 (by omega), f2 131 (by omega)]; exact t131
    have v3c : τ3.clk ≤ τ.clk + 3 * j + 3 * n + 15 := by rw [c3, c2]; omega
    have hjn : j + 1 ≤ n := by omega
    have fin : ∀ τ' : HState, τ'.nat 131 = j → τ'.nat 133 = 0 → Agr 130 143 τ τ' →
        τ'.nat 130 ≤ σ.nat 120 →
        (∀ j', (τ'.nat 130).testBit j' =
          ((σ.nat 120).testBit j' && !(decide (j' < j + 1) && adjN G (σ.nat 122) (n / 2 + j')))) →
        τ'.clk ≤ τ.clk + 6 * j + 3 * n + 21 →
        (τ'.nat 131 = j ∧ j + 1 ≤ (ctxOf G w).M ∧
          ((τ'.setN 131 (j + 1)).tick.nat 131 = j + 1 ∧ (τ'.setN 131 (j + 1)).tick.nat 133 = 0 ∧
          Agr 130 143 σ (τ'.setN 131 (j + 1)).tick ∧
          (τ'.setN 131 (j + 1)).tick.nat 130 ≤ σ.nat 120 ∧
          (∀ j', ((τ'.setN 131 (j + 1)).tick.nat 130).testBit j' =
            ((σ.nat 120).testBit j' && !(decide (j' < j + 1) && adjN G (σ.nat 122) (n / 2 + j')))) ∧
          (τ'.setN 131 (j + 1)).tick.clk ≤ σ.clk + 3 + (j + 1) * (9 * n + 20))) := by
      intro τ' h1 h2 h3 h4 h5 h6
      refine ⟨h1, by rw [hM]; omega, by simp, by simp [h2], ?_, by simp [h4], by simpa using h5, ?_⟩
      · exact (iag.trans h3).trans (Agr.setNt _ (by omega))
      · simp only [tick_clk, setN_clk]
        rw [Nat.succ_mul]
        generalize j * (9 * n + 20) = P at *
        omega
    apply HT.ite' (by simp only [Cond.wf]; omega)
    · intro hb
      simp only [Cond.eval, v133, v134] at hb
      have hbit : (τ.nat 130).testBit j = true := by by_contra h; simp [h] at hb
      apply HT.ite' (by simp only [Cond.wf]; omega)
      · intro ha
        simp only [Cond.eval, tick_nat, v133, b3] at ha
        have hadjt : adjN G (σ.nat 122) (n / 2 + j) = true := by by_contra h; simp [h] at ha
        refine HT.bind (HT.frameR (InR_PW _ _) (PW_spec 141 131 (by omega) (by omega)
          (by omega) _ (by simp only [tick_nat, v131, hM]; exact Mb_pow (by omega)))) ?_
        rintro τ4 ⟨⟨b4, c4⟩, f4, -⟩
        simp only [tick_nat, tick_clk, v131] at b4 c4
        apply HT.of_wp
        simp only [wp]
        refine ⟨by omega, by omega, by omega, ?_⟩
        have g130 : τ4.nat 130 = τ.nat 130 := by rw [f4 130 (by omega)]; simp [v130]
        apply fin
        · simp; rw [f4 131 (by omega)]; simp [v131]
        · simp; rw [f4 133 (by omega)]; simp [v133]
        · exact (a3.trans (fun a ha => f4 a (by omega))).trans (Agr.setNt _ (by omega))
        · simp [g130]; omega
        · intro j'
          simp only [setN_nat, tick_nat, if_pos rfl, ite_true, g130, b4]
          rw [testBit_sub_two_pow hbit, i4 j']
          by_cases hjj : j' = j
          · subst hjj; simp [hadjt]
          · have : (j' < j + 1) ↔ (j' < j) := by omega
            have h2 : (j' ≤ j) ↔ (j' < j) := by omega
            simp [hjj, this, h2]
        · simp only [tick_clk, setN_clk]; omega
      · intro ha
        simp only [Cond.eval, tick_nat, v133, b3] at ha
        have hadjf : adjN G (σ.nat 122) (n / 2 + j) = false := by
          by_contra h; simp at h; simp [h] at ha
        apply HT.rfl_of
        apply fin
        · simp [v131]
        · simp [v133]
        · exact a3
        · simp [v130]; omega
        · intro j'
          simp only [tick_nat, v130, i4 j']
          by_cases hjj : j' = j
          · subst hjj; simp [hadjf]
          · have : (j' < j + 1) ↔ (j' < j) := by omega
            have h2 : (j' ≤ j) ↔ (j' < j) := by omega
            simp [this, h2]
        · simp only [tick_clk]; omega
    · intro hb
      simp only [Cond.eval, v133, v134] at hb
      have hbit : (τ.nat 130).testBit j = false := by by_contra h; simp at h; simp [h] at hb
      apply HT.rfl_of
      apply fin
      · simp [v131]
      · simp [v133]
      · exact a3
      · simp [v130]; omega
      · intro j'
        simp only [tick_nat, v130, i4 j']
        by_cases hjj : j' = j
        · subst hjj; rw [i4 j'] at hbit; simp at hbit ⊢; simp [hbit]
        · have : (j' < j + 1) ↔ (j' < j) := by omega
          have h2 : (j' ≤ j) ↔ (j' < j) := by omega
          simp [this, h2]
      · simp only [tick_clk]; omega
  · refine ⟨by simp, by simp, ?_, by simp, by simp, by simp⟩
    exact ((((Agr.setNt _ (by omega)).trans (Agr.setNt _ (by omega))).trans (Agr.setNt _ (by omega))))
  · rintro σ' ⟨τ, ⟨i1, i2, iag, i3, i4, i5⟩, rfl⟩
    refine ⟨fun j' => by simpa using i4 j', by simpa using i3, ?_⟩
    simp only [tick_clk]; omega
def PC : Stmt :=
  .seq (.nconst 182 0) (forUp 183 101 (.seq (TB 184 199 183) (.nadd 182 182 184)))
theorem InR_PC : InR PC 182 188 := by
  refine ⟨?_, rfl, rfl⟩; simp [PC, TB, forUp, wrN]
theorem PC_spec {n : ℕ} (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ)
    (σ : HState) (hh : σ.nat 101 = n / 2) (hs : σ.nat 199 ≤ Mb n) :
    HT (ctxOf G w) (fun τ => τ = σ) PC (fun τ =>
      (τ.nat 182 = ((Finset.range (n / 2)).filter (fun x => (σ.nat 199).testBit x)).card ∧
      τ.clk ≤ σ.clk + 3 + n * (3 * n + 9)) ∧ Agr 182 188 σ τ ∧ τ.out = σ.out) := by
  have hM : (ctxOf G w).M = Mb n := rfl
  have hMl := Mb_lin (n := n)
  refine HT.post' (HT.frameR InR_PC ?_) (fun τ h => ⟨h.1, h.2.1, h.2.2⟩)
  unfold PC
  apply HT.wp_seq
  simp only [wp]
  refine ⟨by omega, by omega, ?_⟩
  refine (HT.forUp (by omega) (by omega) (n / 2)
    (fun j τ => τ.nat 183 = j ∧ Agr 182 188 σ τ ∧
      τ.nat 182 = ((Finset.range j).filter (fun x => (σ.nat 199).testBit x)).card ∧
      τ.clk ≤ σ.clk + 2 + j * (3 * n + 9)) ?_ ?_ ?_ (Nat.zero_le _)).post ?_
  · intro j τ h; exact ⟨h.1, by rw [h.2.1 101 (by omega), hh]⟩
  · intro j hj τ ⟨i1, iag, i2, i3⟩
    have hcard : ((Finset.range j).filter (fun x => (σ.nat 199).testBit x)).card ≤ j := by
      calc _ ≤ (Finset.range j).card := Finset.card_filter_le _ _
        _ = j := Finset.card_range j
    refine HT.bind (HT.frameR (InR_TB _ _ _) (TB_spec 184 199 183 (by omega) (by omega)
      (by omega) (by omega) (by omega) τ.tick (by simp [iag 199 (by omega), hM, hs])
      (by simp [i1, hM]; omega))) ?_
    rintro τ2 ⟨⟨b2, c2⟩, f2, -⟩
    simp only [tick_nat, tick_clk, i1, iag 199 (by omega)] at b2 c2
    have g182 : τ2.nat 182 = τ.nat 182 := f2 182 (by omega)
    have g183 : τ2.nat 183 = j := by rw [f2 183 (by omega)]; exact i1
    apply HT.of_wp
    simp only [wp]
    refine ⟨by omega, by omega, by omega, ?_, ?_⟩
    · rw [g182, b2, hM, i2]; split <;> omega
    refine ⟨by simp [g183], by rw [hM]; omega, by simp, ?_, ?_, ?_⟩
    · exact ((iag.trans (fun a ha => f2 a (by omega))).trans (Agr.setNt _ (by omega))).trans
        (Agr.setNt _ (by omega))
    · simp only [setN_nat, tick_nat]
      norm_num
      rw [g182, b2, i2, Finset.range_add_one, Finset.filter_insert]
      by_cases hb : (σ.nat 199).testBit j = true
      · simp only [hb, if_true]
        rw [Finset.card_insert_of_notMem (by simp)]
      · simp [hb]
    · simp only [setN_clk, tick_clk]
      rw [c2, add_mul, one_mul]
      generalize j * (3 * n + 9) = P at *
      omega
  · refine ⟨by simp, ?_, by simp, by simp⟩
    exact (Agr.setNt _ (by omega)).trans (Agr.setNt _ (by omega))
  · rintro σ' ⟨τ, ⟨i1, iag, i2, i3⟩, rfl⟩
    refine ⟨by simpa using i2, ?_⟩
    simp only [tick_clk]
    have : n / 2 * (3 * n + 9) ≤ n * (3 * n + 9) := Nat.mul_le_mul_right _ (Nat.div_le_self _ _)
    omega
def BadP {n : ℕ} (G : SimpleGraph (Fin n)) (s x y : ℕ) : Prop :=
  s.testBit x = true ∧ s.testBit y = true ∧ adjN G x y = true
theorem exists_lt_succ_iff (A : Prop) (P : ℕ → Prop) (y : ℕ) :
    (A ∨ ∃ y' < y + 1, P y') ↔ ((A ∨ ∃ y' < y, P y') ∨ P y) := by
  constructor
  · rintro (h | ⟨y', hy', h⟩)
    · exact Or.inl (Or.inl h)
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hy' with h' | rfl
      · exact Or.inl (Or.inr ⟨y', h', h⟩)
      · exact Or.inr h
  · rintro ((h | ⟨y', hy', h⟩) | h)
    · exact Or.inl h
    · exact Or.inr ⟨y', by omega, h⟩
    · exact Or.inr ⟨y, by omega, h⟩
def IND : Stmt :=
  .seq (.nconst 145 1) (.seq (.nconst 146 0) (forUp 147 101 (forUp 148 101
    (.seq (TB 149 199 147) (.seq (TB 153 199 148) (.seq (AD 157 147 148)
      (.ite (.nlt 146 149) (.ite (.nlt 146 153) (.ite (.nlt 146 157) (.nconst 145 0) .skip)
        .skip) .skip)))))))
theorem InR_IND : InR IND 145 160 := by
  refine ⟨?_, rfl, rfl⟩; simp [IND, TB, AD, forUp, wrN]
set_option maxHeartbeats 1000000 in
theorem IND_spec {n : ℕ} (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ)
    (σ : HState) (hn : σ.nat 0 = n) (hh : σ.nat 101 = n / 2) (hs : σ.nat 199 ≤ Mb n) :
    HT (ctxOf G w) (fun τ => τ = σ) IND (fun τ =>
      (τ.nat 145 = (if ∃ x < n / 2, ∃ y < n / 2, BadP G (σ.nat 199) x y then 0 else 1) ∧
      τ.clk ≤ σ.clk + 4 + n * (n * (9 * n + 23) + 4)) ∧ Agr 145 160 σ τ ∧ τ.out = σ.out) := by
  have hM : (ctxOf G w).M = Mb n := rfl
  have hMl := Mb_lin (n := n)
  refine HT.post' (HT.frameR InR_IND ?_) (fun τ h => ⟨h.1, h.2.1, h.2.2⟩)
  unfold IND
  apply HT.wp_seq
  simp only [wp]
  refine ⟨by omega, by omega, ?_⟩
  apply HT.wp_seq
  simp only [wp]
  refine ⟨by omega, by omega, ?_⟩
  refine (HT.forUp (by omega) (by omega) (n / 2)
    (fun x τ => τ.nat 147 = x ∧ τ.nat 146 = 0 ∧ Agr 145 160 σ τ ∧
      τ.nat 145 = (if ∃ x' < x, ∃ y < n / 2, BadP G (σ.nat 199) x' y then 0 else 1) ∧
      τ.clk ≤ σ.clk + 3 + x * (n * (9 * n + 23) + 4)) ?_ ?_ ?_ (Nat.zero_le _)).post ?_
  · intro j τ h; exact ⟨h.1, by rw [h.2.2.1 101 (by omega), hh]⟩
  · intro x hx τ ⟨i1, i2, iag, i3, i4⟩
    refine (HT.forUp (by omega) (by omega) (n / 2)
      (fun y υ => υ.nat 148 = y ∧ υ.nat 147 = x ∧ υ.nat 146 = 0 ∧ Agr 145 160 σ υ ∧
        υ.nat 145 = (if (∃ x' < x, ∃ y' < n / 2, BadP G (σ.nat 199) x' y') ∨
          (∃ y' < y, BadP G (σ.nat 199) x y') then 0 else 1) ∧
        υ.clk ≤ τ.clk + 2 + y * (9 * n + 23)) ?_ ?_ ?_ (Nat.zero_le _)).post ?_
    · intro j υ h; exact ⟨h.1, by rw [h.2.2.2.1 101 (by omega), hh]⟩
    · intro y hy υ ⟨j1, j2, j3, jag, j4, j5⟩
      have e199 : υ.nat 199 = σ.nat 199 := jag 199 (by omega)
      have e0 : υ.nat 0 = n := by rw [jag 0 (by omega), hn]
      have fin : ∀ υ' : HState, υ'.nat 148 = y → υ'.nat 147 = x → υ'.nat 146 = 0 →
          Agr 145 160 σ υ' →
          υ'.nat 145 = (if ((∃ x' < x, ∃ y' < n / 2, BadP G (σ.nat 199) x' y') ∨
            (∃ y' < y, BadP G (σ.nat 199) x y')) ∨ BadP G (σ.nat 199) x y then 0 else 1) →
          υ'.clk ≤ υ.clk + 6 * x + 3 * y + 22 →
          (υ'.nat 148 = y ∧ y + 1 ≤ (ctxOf G w).M ∧
            ((υ'.setN 148 (y + 1)).tick.nat 148 = y + 1 ∧ (υ'.setN 148 (y + 1)).tick.nat 147 = x ∧
            (υ'.setN 148 (y + 1)).tick.nat 146 = 0 ∧ Agr 145 160 σ (υ'.setN 148 (y + 1)).tick ∧
            (υ'.setN 148 (y + 1)).tick.nat 145 = (if (∃ x' < x, ∃ y' < n / 2,
              BadP G (σ.nat 199) x' y') ∨ (∃ y' < y + 1, BadP G (σ.nat 199) x y') then 0 else 1) ∧
            (υ'.setN 148 (y + 1)).tick.clk ≤ τ.clk + 2 + (y + 1) * (9 * n + 23))) := by
        intro υ' h1 h2 h3 h4 h5 h6
        refine ⟨h1, by rw [hM]; omega, by simp, by simp [h2], by simp [h3],
          h4.trans (Agr.setNt _ (by omega)), ?_, ?_⟩
        · rw [show (υ'.setN 148 (y + 1)).tick.nat 145 = υ'.nat 145 by simp, h5]
          exact if_congr (exists_lt_succ_iff _ _ _).symm rfl rfl
        · simp only [setN_clk, tick_clk]
          rw [add_mul, one_mul]
          generalize y * (9 * n + 23) = P at *
          omega
      refine HT.bind (HT.frameR (InR_TB _ _ _) (TB_spec 149 199 147 (by omega) (by omega)
        (by omega) (by omega) (by omega) υ.tick (by simp [e199, hM, hs])
        (by simp [j2, hM]; omega))) ?_
      rintro υ2 ⟨⟨b2, c2⟩, f2, -⟩
      simp only [tick_nat, tick_clk, j2, e199] at b2 c2
      refine HT.bind (HT.frameR (InR_TB _ _ _) (TB_spec 153 199 148 (by omega) (by omega)
        (by omega) (by omega) (by omega) υ2 (by rw [f2 199 (by omega)]; simp [e199, hM, hs])
        (by rw [f2 148 (by omega)]; simp [j1, hM]; omega))) ?_
      rintro υ3 ⟨⟨b3, c3⟩, f3, -⟩
      have g199 : υ2.nat 199 = σ.nat 199 := by rw [f2 199 (by omega)]; exact e199
      have g148 : υ2.nat 148 = y := by rw [f2 148 (by omega)]; exact j1
      rw [g199, g148] at b3
      rw [g148] at c3
      have h147 : υ3.nat 147 = x := by rw [f3 147 (by omega), f2 147 (by omega)]; exact j2
      have h148 : υ3.nat 148 = y := by rw [f3 148 (by omega)]; exact g148
      have h0 : υ3.nat 0 = n := by rw [f3 0 (by omega), f2 0 (by omega)]; exact e0
      refine HT.bind (HT.frameR (InR_AD _ _ _) (AD_spec G w 157 147 148 (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) υ3 h0 (by rw [h147]; omega)
        (by rw [h148]; omega))) ?_
      rintro υ4 ⟨⟨b4, c4⟩, f4, -⟩
      rw [h147, h148] at b4
      rw [h147] at c4
      have ag4 : Agr 145 160 σ υ4 := ((jag.trans (fun a ha => f2 a (by omega))).trans
        (fun a ha => f3 a (by omega))).trans (fun a ha => f4 a (by omega))
      have k146 : υ4.nat 146 = 0 := by
        rw [f4 146 (by omega), f3 146 (by omega), f2 146 (by omega)]; exact j3
      have k145 : υ4.nat 145 = υ.nat 145 := by
        rw [f4 145 (by omega), f3 145 (by omega), f2 145 (by omega)]; rfl
      have k147 : υ4.nat 147 = x := by rw [f4 147 (by omega)]; exact h147
      have k148 : υ4.nat 148 = y := by rw [f4 148 (by omega)]; exact h148
      have k149 : υ4.nat 149 = if (σ.nat 199).testBit x then 1 else 0 := by
        rw [f4 149 (by omega), f3 149 (by omega), b2]
      have k153 : υ4.nat 153 = if (σ.nat 199).testBit y then 1 else 0 := by
        rw [f4 153 (by omega), b3]
      have kc : υ4.clk ≤ υ.clk + 6 * x + 3 * y + 18 := by rw [c4, c3, c2]; omega
      apply HT.ite' (by simp only [Cond.wf]; omega)
      · intro hbx
        simp only [Cond.eval, k146, k149] at hbx
        have bx : (σ.nat 199).testBit x = true := by by_contra h; simp [h] at hbx
        apply HT.ite' (by simp only [Cond.wf]; omega)
        · intro hby
          simp only [Cond.eval, tick_nat, k146, k153] at hby
          have bxy : (σ.nat 199).testBit y = true := by by_contra h; simp [h] at hby
          apply HT.ite' (by simp only [Cond.wf]; omega)
          · intro hadj
            simp only [Cond.eval, tick_nat, k146, b4] at hadj
            have ba : adjN G x y = true := by by_contra h; simp [h] at hadj
            apply HT.of_wp
            simp only [wp]
            refine ⟨by omega, by omega, ?_⟩
            apply fin
            · simp [k148]
            · simp [k147]
            · simp [k146]
            · exact ag4.trans (Agr.setNt _ (by omega))
            · rw [if_pos (Or.inr ⟨bx, bxy, ba⟩)]; simp
            · simp only [tick_clk, setN_clk]; omega
          · intro hadj
            simp only [Cond.eval, tick_nat, k146, b4] at hadj
            have ba : adjN G x y = false := by by_contra h; simp at h; simp [h] at hadj
            apply HT.rfl_of
            apply fin
            · simp [k148]
            · simp [k147]
            · simp [k146]
            · exact ag4
            · simp only [tick_nat, k145, j4]
              have : ¬ BadP G (σ.nat 199) x y := fun h => by simp [h.2.2] at ba
              simp [this]
            · simp only [tick_clk]; omega
        · intro hby
          simp only [Cond.eval, tick_nat, k146, k153] at hby
          have bxy : (σ.nat 199).testBit y = false := by by_contra h; simp at h; simp [h] at hby
          apply HT.rfl_of
          apply fin
          · simp [k148]
          · simp [k147]
          · simp [k146]
          · exact ag4
          · simp only [tick_nat, k145, j4]
            have : ¬ BadP G (σ.nat 199) x y := fun h => by simp [h.2.1] at bxy
            simp [this]
          · simp only [tick_clk]; omega
      · intro hbx
        simp only [Cond.eval, k146, k149] at hbx
        have bx : (σ.nat 199).testBit x = false := by by_contra h; simp at h; simp [h] at hbx
        apply HT.rfl_of
        apply fin
        · simp [k148]
        · simp [k147]
        · simp [k146]
        · exact ag4
        · simp only [tick_nat, k145, j4]
          have : ¬ BadP G (σ.nat 199) x y := fun h => by simp [h.1] at bx
          simp [this]
        · simp only [tick_clk]; omega
    · refine ⟨by simp, by simp [i1], by simp [i2], iag.trans (Agr.setNt _ (by omega)), ?_, by simp⟩
      rw [show ((τ.tick.setN 148 0).tick.nat 145) = τ.nat 145 by simp, i3]
      simp
    · rintro σ' ⟨υ, ⟨j1, j2, j3, jag, j4, j5⟩, rfl⟩
      refine ⟨by simp [j2], by rw [hM]; omega, by simp, by simp [j3],
        jag.trans (Agr.setNt _ (by omega)), ?_, ?_⟩
      · rw [show ((υ.tick.setN 147 (x + 1)).tick.nat 145) = υ.nat 145 by simp, j4]
        have : ((∃ x' < x, ∃ y' < n / 2, BadP G (σ.nat 199) x' y') ∨
            (∃ y' < n / 2, BadP G (σ.nat 199) x y')) ↔
            ∃ x' < x + 1, ∃ y' < n / 2, BadP G (σ.nat 199) x' y' := by
          constructor
          · rintro (⟨x', hx', h⟩ | h)
            · exact ⟨x', by omega, h⟩
            · exact ⟨x, by omega, h⟩
          · rintro ⟨x', hx', h⟩
            rcases Nat.lt_succ_iff_lt_or_eq.1 hx' with h' | rfl
            · exact Or.inl ⟨x', h', h⟩
            · exact Or.inr h
        rw [if_congr this rfl rfl]
      · simp only [setN_clk, tick_clk]
        have : n / 2 * (9 * n + 23) ≤ n * (9 * n + 23) := Nat.mul_le_mul_right _ (Nat.div_le_self _ _)
        rw [add_mul, one_mul]
        generalize x * (n * (9 * n + 23) + 4) = P at *
        generalize n / 2 * (9 * n + 23) = Q at *
        generalize n * (9 * n + 23) = R at *
        omega
  · refine ⟨by simp, by simp, ?_, by simp, by simp⟩
    exact (Agr.setNt _ (by omega)).trans (Agr.setNt _ (by omega)) |>.trans (Agr.setNt _ (by omega))
  · rintro σ' ⟨τ, ⟨i1, i2, iag, i3, i4⟩, rfl⟩
    refine ⟨by simpa using i3, ?_⟩
    simp only [tick_clk]
    have : n / 2 * (n * (9 * n + 23) + 4) ≤ n * (n * (9 * n + 23) + 4) :=
      Nat.mul_le_mul_right _ (Nat.div_le_self _ _)
    omega
def CT : Stmt :=
  .seq (PW 161 102) (.seq (.nsubi 160 161 1) (.seq (.nconst 167 0) (forUp 168 101
    (.seq (TB 163 199 168) (.ite (.nlt 167 163)
      (.seq (.ncopy 120 160) (.seq (.ncopy 122 168) (.seq RN (.ncopy 160 130)))) .skip)))))
theorem InR_CT : InR CT 120 169 := by
  refine ⟨?_, rfl, rfl⟩; simp [CT, RN, TB, AD, PW, forUp, wrN]
set_option maxHeartbeats 1000000 in
theorem CT_spec {n : ℕ} (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ)
    (σ : HState) (hn : σ.nat 0 = n) (hh : σ.nat 101 = n / 2) (hnb : σ.nat 102 = n - n / 2)
    (hs : σ.nat 199 ≤ Mb n) :
    HT (ctxOf G w) (fun τ => τ = σ) CT (fun τ =>
      ((∀ j, (τ.nat 160).testBit j = true ↔ (j < n - n / 2 ∧
        ∀ x < n / 2, (σ.nat 199).testBit x = true → adjN G x (n / 2 + j) = false)) ∧
      τ.nat 160 < 2 ^ (n - n / 2) ∧
      τ.clk ≤ σ.clk + 7 + 3 * n + n * (3 * n + 16 + n * (9 * n + 20))) ∧
      Agr 120 169 σ τ ∧ τ.out = σ.out) := by
  have hM : (ctxOf G w).M = Mb n := rfl
  have hMl := Mb_lin (n := n)
  have hP : 2 ^ (n - n / 2) ≤ Mb n := Mb_pow (by omega)
  have hP1 : 1 ≤ 2 ^ (n - n / 2) := Nat.one_le_two_pow
  refine HT.post' (HT.frameR InR_CT ?_) (fun τ h => ⟨h.1, h.2.1, h.2.2⟩)
  unfold CT
  refine HT.bind (HT.frameR (InR_PW _ _) (PW_spec 161 102 (by omega) (by omega) (by omega) σ
    (by rw [hnb, hM]; exact hP))) ?_
  rintro τ0 ⟨⟨b0, c0⟩, f0, -⟩
  rw [hnb] at b0 c0
  apply HT.wp_seq
  simp only [wp]
  refine ⟨by omega, by omega, by rw [hM]; omega, ?_⟩
  apply HT.wp_seq
  simp only [wp]
  refine ⟨by omega, by omega, ?_⟩
  refine (HT.forUp (by omega) (by omega) (n / 2)
    (fun x τ => τ.nat 168 = x ∧ τ.nat 167 = 0 ∧ Agr 120 169 σ τ ∧ τ.nat 160 < 2 ^ (n - n / 2) ∧
      (∀ j, (τ.nat 160).testBit j = true ↔ (j < n - n / 2 ∧
        ∀ x' < x, (σ.nat 199).testBit x' = true → adjN G x' (n / 2 + j) = false)) ∧
      τ.clk ≤ σ.clk + 6 + 3 * n + x * (3 * n + 16 + n * (9 * n + 20))) ?_ ?_ ?_ (Nat.zero_le _)).post ?_
  · intro j τ h; exact ⟨h.1, by rw [h.2.2.1 101 (by omega), hh]⟩
  · intro x hx τ ⟨i1, i2, iag, i3, i4, i5⟩
    have e199 : τ.nat 199 = σ.nat 199 := iag 199 (by omega)
    have fin : ∀ τ' : HState, τ'.nat 168 = x → τ'.nat 167 = 0 → Agr 120 169 σ τ' →
        τ'.nat 160 < 2 ^ (n - n / 2) →
        (∀ j, (τ'.nat 160).testBit j = true ↔ (j < n - n / 2 ∧
          ∀ x' < x + 1, (σ.nat 199).testBit x' = true → adjN G x' (n / 2 + j) = false)) →
        τ'.clk ≤ τ.clk + 3 * x + 15 + (n - n / 2) * (9 * n + 20) →
        (τ'.nat 168 = x ∧ x + 1 ≤ (ctxOf G w).M ∧
          ((τ'.setN 168 (x + 1)).tick.nat 168 = x + 1 ∧ (τ'.setN 168 (x + 1)).tick.nat 167 = 0 ∧
          Agr 120 169 σ (τ'.setN 168 (x + 1)).tick ∧
          (τ'.setN 168 (x + 1)).tick.nat 160 < 2 ^ (n - n / 2) ∧
          (∀ j, ((τ'.setN 168 (x + 1)).tick.nat 160).testBit j = true ↔ (j < n - n / 2 ∧
            ∀ x' < x + 1, (σ.nat 199).testBit x' = true → adjN G x' (n / 2 + j) = false)) ∧
          (τ'.setN 168 (x + 1)).tick.clk ≤
            σ.clk + 6 + 3 * n + (x + 1) * (3 * n + 16 + n * (9 * n + 20)))) := by
      intro τ' h1 h2 h3 h4 h5 h6
      refine ⟨h1, by rw [hM]; omega, by simp, by simp [h2], h3.trans (Agr.setNt _ (by omega)),
        by simpa using h4, fun j => by simpa using h5 j, ?_⟩
      simp only [setN_clk, tick_clk]
      have : (n - n / 2) * (9 * n + 20) ≤ n * (9 * n + 20) :=
        Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      rw [add_mul, one_mul]
      generalize x * (3 * n + 16 + n * (9 * n + 20)) = P at *
      generalize (n - n / 2) * (9 * n + 20) = Q at *
      generalize n * (9 * n + 20) = R at *
      omega
    refine HT.bind (HT.frameR (InR_TB _ _ _) (TB_spec 163 199 168 (by omega) (by omega)
      (by omega) (by omega) (by omega) τ.tick (by simp [e199, hM, hs])
      (by simp [i1, hM]; omega))) ?_
    rintro τ2 ⟨⟨b2, c2⟩, f2, -⟩
    simp only [tick_nat, tick_clk, i1, e199] at b2 c2
    have g167 : τ2.nat 167 = 0 := by rw [f2 167 (by omega)]; exact i2
    have g168 : τ2.nat 168 = x := by rw [f2 168 (by omega)]; exact i1
    have g160 : τ2.nat 160 = τ.nat 160 := f2 160 (by omega)
    have ag2 : Agr 120 169 σ τ2 := iag.trans (fun a ha => f2 a (by omega))
    apply HT.ite' (by simp only [Cond.wf]; omega)
    · intro hb
      simp only [Cond.eval, g167, b2] at hb
      have bx : (σ.nat 199).testBit x = true := by by_contra h; simp [h] at hb
      apply HT.wp_seq
      simp only [wp]
      refine ⟨by omega, by omega, ?_⟩
      apply HT.wp_seq
      simp only [wp]
      refine ⟨by omega, by omega, ?_⟩
      refine HT.bind (RN_spec G w _ (by simp; rw [ag2 0 (by omega), hn])
        (by simp; rw [ag2 101 (by omega), hh]) (by simp; rw [ag2 102 (by omega), hnb])
        (by simp [g168]; omega) (by simp [g160]; exact i3)) ?_
      rintro τ5 ⟨⟨r1, r2, r3⟩, ag5, -⟩
      apply HT.of_wp
      simp only [wp]
      refine ⟨by omega, by omega, ?_⟩
      have q160 : τ5.nat 160 = τ.nat 160 := by rw [ag5 160 (by omega)]; simp [g160]
      have q168 : τ5.nat 168 = x := by rw [ag5 168 (by omega)]; simp [g168]
      have q167 : τ5.nat 167 = 0 := by rw [ag5 167 (by omega)]; simp [g167]
      simp only [setN_nat, tick_nat, tick_clk, setN_clk] at r1 r2 r3
      norm_num [g160, g168] at r1 r2 r3
      apply fin
      · simp [q168]
      · simp [q167]
      · exact (ag2.trans (((Agr.setNt (lo := 120) (hi := 169) _ (by omega)).trans
          (Agr.setNt (lo := 120) (hi := 169) _ (by omega))).trans
          (ag5.mono (by omega) (by omega)))).trans (Agr.setNt _ (by omega))
      · simp; omega
      · intro j
        simp only [setN_nat, tick_nat, ite_true]
        rw [r1 j, Bool.and_eq_true, i4 j]
        cases hadj : adjN G x (n / 2 + j)
        · simp only [Bool.not_false, Bool.or_true, and_true]
          constructor
          · rintro ⟨hj, hall⟩
            refine ⟨hj, fun x' hx' hb' => ?_⟩
            rcases Nat.lt_succ_iff_lt_or_eq.1 hx' with h' | rfl
            · exact hall x' h' hb'
            · exact hadj
          · rintro ⟨hj, hall⟩; exact ⟨hj, fun x' hx' => hall x' (by omega)⟩
        · simp only [Bool.not_true, Bool.or_false, Bool.not_eq_true', decide_eq_false_iff_not]
          constructor
          · rintro ⟨⟨hj, -⟩, hn⟩; exact absurd hj hn
          · rintro ⟨hj, hall⟩; exact absurd (hall x (by omega) bx) (by simp [hadj])
      · simp only [setN_clk, tick_clk]; omega
    · intro hb
      simp only [Cond.eval, g167, b2] at hb
      have bx : (σ.nat 199).testBit x = false := by by_contra h; simp at h; simp [h] at hb
      apply HT.rfl_of
      apply fin
      · simp [g168]
      · simp [g167]
      · exact ag2
      · simp [g160]; exact i3
      · intro j
        simp only [tick_nat, g160]
        rw [i4 j]
        constructor
        · rintro ⟨hj, hall⟩
          refine ⟨hj, fun x' hx' hb' => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hx' with h' | rfl
          · exact hall x' h' hb'
          · simp [bx] at hb'
        · rintro ⟨hj, hall⟩
          exact ⟨hj, fun x' hx' => hall x' (by omega)⟩
      · simp only [tick_clk]; omega
  · refine ⟨by simp, by simp, ?_, ?_, ?_, ?_⟩
    · have a0 : Agr 120 169 σ τ0 := fun a ha => f0 a (by omega)
      exact (a0.trans (Agr.setNt _ (by omega))).trans
        ((Agr.setNt _ (by omega)).trans (Agr.setNt _ (by omega)))
    · simp [b0]
    · intro j
      simp only [setN_nat, tick_nat]
      norm_num [b0, Nat.testBit_two_pow_sub_one]
    · simp; omega
  · rintro σ' ⟨τ, ⟨i1, i2, iag, i3, i4, i5⟩, rfl⟩
    refine ⟨fun j => by simpa using i4 j, by simpa using i3, ?_⟩
    simp only [tick_clk]
    have : n / 2 * (3 * n + 16 + n * (9 * n + 20)) ≤ n * (3 * n + 16 + n * (9 * n + 20)) :=
      Nat.mul_le_mul_right _ (Nat.div_le_self _ _)
    omega
end PTSP.P1

end


