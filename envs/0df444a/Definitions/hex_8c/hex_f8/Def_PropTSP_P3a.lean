-- Prove2me | Definitions.hex_8c.hex_f8.Def_PropTSP_P3a
-- name    : PropTSP_P3a
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T10:09:55.110154+00:00
-- url     : https://prove2.me/theorems/8cf834c6-3d3e-402f-8112-e7db2ab19b0a
-- title:
--   Proportional TSP: assignment dynamic program, part 1
-- statement:
--   First part of the verified HL implementation of the assignment dynamic program (phase 3) in the algorithm for Theorem 1.1 of Fang–Guo–Lu–Yao. It contains three groups of results.
--
--   1. Table setup.
--   2. Symbolic cross costs, encoded as a missing-edge flag, the real cost and a power-of-two tie-breaker.
--   3. Invariants of the layer-by-layer computation over base-4 load codes, together with the mathematical fact that lexicographic minimizers are canonical.
-- source:
--   Fang, Guo, Lu, Yao, Traveling Salesman Problem on Graphs with Proportional Independent Set (STOC'27 #481); formalization library for Theorem 1.1

import Definitions.hex_85.hex_11.Def_PropTSP_Base
import Definitions.hex_d3.hex_40.Def_PropTSP_Math1
section
namespace PTSP.P3
open ProportionalTSP.Exact PTSP HState
def Sp (ctx : Ctx) (s : Stmt) (σ : HState) (Q : HState → Prop) : Prop :=
  ∃ σ', Exec ctx s σ σ' ∧ Q σ'
section sp
variable {ctx : Ctx} {σ : HState} {Q : HState → Prop}
theorem Sp.mono {s : Stmt} {Q' : HState → Prop} (h : Sp ctx s σ Q) (hq : ∀ x, Q x → Q' x) :
    Sp ctx s σ Q' := let ⟨σ', e, q⟩ := h; ⟨σ', e, hq _ q⟩
theorem sp_seq {s t : Stmt} (h : Sp ctx s σ (fun σ₁ => Sp ctx t σ₁ Q)) : Sp ctx (.seq s t) σ Q := by
  obtain ⟨σ₁, e₁, σ₂, e₂, q⟩ := h
  exact ⟨σ₂, .seq _ _ _ _ _ e₁ e₂, q⟩
theorem sp_skip (h : Q σ) : Sp ctx .skip σ Q := ⟨σ, .skip σ, h⟩
theorem sp_nconst {x v : ℕ} (hx : x < 1000) (hv : v ≤ ctx.M) (h : Q (σ.setN x v).tick) :
    Sp ctx (.nconst x v) σ Q := ⟨_, .nconst σ x v hx hv, h⟩
theorem sp_nadd {x y z : ℕ} (hx : x < 1000) (hy : y < 1000) (hz : z < 1000)
    (hb : σ.nat y + σ.nat z ≤ ctx.M) (h : Q (σ.setN x (σ.nat y + σ.nat z)).tick) :
    Sp ctx (.nadd x y z) σ Q := ⟨_, .nadd σ x y z hx hy hz hb, h⟩
theorem sp_naddi {x y c : ℕ} (hx : x < 1000) (hy : y < 1000) (hb : σ.nat y + c ≤ ctx.M)
    (h : Q (σ.setN x (σ.nat y + c)).tick) : Sp ctx (.naddi x y c) σ Q :=
  ⟨_, .naddi σ x y c hx hy hb, h⟩
theorem sp_nsub {x y z : ℕ} (hx : x < 1000) (hy : y < 1000) (hz : z < 1000)
    (h : Q (σ.setN x (σ.nat y - σ.nat z)).tick) : Sp ctx (.nsub x y z) σ Q :=
  ⟨_, .nsub σ x y z hx hy hz, h⟩
theorem sp_nsubi {x y c : ℕ} (hx : x < 1000) (hy : y < 1000) (hc : c ≤ ctx.M)
    (h : Q (σ.setN x (σ.nat y - c)).tick) : Sp ctx (.nsubi x y c) σ Q :=
  ⟨_, .nsubi σ x y c hx hy hc, h⟩
theorem sp_ncopy {x y : ℕ} (hx : x < 1000) (hy : y < 1000) (h : Q (σ.setN x (σ.nat y)).tick) :
    Sp ctx (.ncopy x y) σ Q := ⟨_, .ncopy σ x y hx hy, h⟩
theorem sp_nget {x A i : ℕ} (hx : x < 1000) (hA : A < 64) (hi : i < 1000)
    (h : Q (σ.setN x (σ.arr A (σ.nat i))).tick) : Sp ctx (.nget x A i) σ Q :=
  ⟨_, .nget σ x A i hx hA hi, h⟩
theorem sp_nset {A i y : ℕ} (hA : A < 64) (hi : i < 1000) (hy : y < 1000)
    (h : Q (σ.setN (arrAddr A (σ.nat i)) (σ.nat y)).tick) : Sp ctx (.nset A i y) σ Q :=
  ⟨_, .nset σ A i y hA hi hy, h⟩
theorem sp_nin {x i : ℕ} (hx : x < 1000) (hi : i < 1000)
    (hb : ctx.I.naturals.getD (σ.nat i) 0 ≤ ctx.M)
    (h : Q (σ.setN x (ctx.I.naturals.getD (σ.nat i) 0)).tick) : Sp ctx (.nin x i) σ Q :=
  ⟨_, .nin σ x i hx hi hb, h⟩
theorem sp_rzero {x : ℕ} (hx : x < 1000) (h : Q (σ.setR x 0 0).tick) : Sp ctx (.rzero x) σ Q :=
  ⟨_, .rzero σ x hx, h⟩
theorem sp_radd {x y z : ℕ} (hx : x < 1000) (hy : y < 1000) (hz : z < 1000)
    (hb : σ.wt y + σ.wt z ≤ ctx.W)
    (h : Q (σ.setR x (σ.reg y + σ.reg z) (σ.wt y + σ.wt z)).tick) : Sp ctx (.radd x y z) σ Q :=
  ⟨_, .radd σ x y z hx hy hz hb, h⟩
theorem sp_rcopy {x y : ℕ} (hx : x < 1000) (hy : y < 1000)
    (h : Q (σ.setR x (σ.reg y) (σ.wt y)).tick) : Sp ctx (.rcopy x y) σ Q :=
  ⟨_, .rcopy σ x y hx hy, h⟩
theorem sp_rin {x i : ℕ} (hx : x < 1000) (hi : i < 1000) (hW : 1 ≤ ctx.W)
    (h : Q (σ.setR x (ctx.I.values.getD (σ.nat i) 0) 1).tick) : Sp ctx (.rin x i) σ Q :=
  ⟨_, .rin σ x i hx hi hW, h⟩
theorem sp_ite {c : Cond} {s t : Stmt} (hc : c.wf) (h1 : c.eval σ → Sp ctx s σ.tick Q)
    (h2 : ¬ c.eval σ → Sp ctx t σ.tick Q) : Sp ctx (.ite c s t) σ Q := by
  by_cases h : c.eval σ
  · obtain ⟨σ', e, q⟩ := h1 h; exact ⟨σ', .iteT _ _ _ _ _ hc h e, q⟩
  · obtain ⟨σ', e, q⟩ := h2 h; exact ⟨σ', .iteF _ _ _ _ _ hc h e, q⟩
theorem sp_loop {c : Cond} {s : Stmt} (Inv : HState → Prop) (V : HState → ℕ) (hc : c.wf)
    (h0 : Inv σ)
    (hb : ∀ τ, Inv τ → c.eval τ → Sp ctx s τ.tick (fun τ' => Inv τ' ∧ V τ' < V τ))
    (hq : ∀ τ, Inv τ → ¬ c.eval τ → Q τ.tick) : Sp ctx (.loop c s) σ Q := by
  induction hV : V σ using Nat.strong_induction_on generalizing σ with
  | _ v ih =>
    by_cases hce : c.eval σ
    · obtain ⟨σ₁, e₁, i₁, d₁⟩ := hb σ h0 hce
      obtain ⟨σ₂, e₂, q₂⟩ := ih (V σ₁) (hV ▸ d₁) i₁ rfl
      exact ⟨σ₂, .loopT _ _ _ _ _ hc hce e₁ e₂, q₂⟩
    · exact ⟨σ.tick, .loopF _ _ _ hc hce, hq σ h0 hce⟩
end sp
def wrN : Stmt → List ℕ
  | .nconst x _ | .nadd x _ _ | .naddi x _ _ | .nsub x _ _ | .nsubi x _ _ | .nhalf x _
  | .ncopy x _ | .nget x _ _ | .nin x _ => [x]
  | .seq s t => wrN s ++ wrN t
  | .ite _ s t => wrN s ++ wrN t
  | .loop _ s => wrN s
  | _ => []
def wrA : Stmt → List ℕ
  | .nset A _ _ => [A]
  | .seq s t => wrA s ++ wrA t
  | .ite _ s t => wrA s ++ wrA t
  | .loop _ s => wrA s
  | _ => []
def wrR : Stmt → List ℕ
  | .rzero x | .radd x _ _ | .rcopy x _ | .rin x _ => [x]
  | .seq s t => wrR s ++ wrR t
  | .ite _ s t => wrR s ++ wrR t
  | .loop _ s => wrR s
  | _ => []
def noEmit : Stmt → Prop
  | .emit _ => False
  | .seq s t => noEmit s ∧ noEmit t
  | .ite _ s t => noEmit s ∧ noEmit t
  | .loop _ s => noEmit s
  | _ => True
def NW (s : Stmt) (a : ℕ) : Prop := a ∉ wrN s ∧ ∀ A ∈ wrA s, ∀ i, a ≠ arrAddr A i
theorem exec_frame {ctx : Ctx} {s : Stmt} {σ σ' : HState} (h : Exec ctx s σ σ') :
    (∀ a, NW s a → σ'.nat a = σ.nat a) ∧ (∀ a, a ∉ wrR s → σ'.reg a = σ.reg a ∧ σ'.wt a = σ.wt a) ∧
      (noEmit s → σ'.out = σ.out) := by
  induction h with
  | seq σ σ₁ σ₂ s t _ _ ih₁ ih₂ =>
    refine ⟨fun a ha => ?_, fun a ha => ?_, fun he => ?_⟩
    · simp only [NW, wrN, wrA, List.mem_append, not_or] at ha
      rw [ih₂.1 a ⟨ha.1.2, fun A hA => ha.2 A (Or.inr hA)⟩,
        ih₁.1 a ⟨ha.1.1, fun A hA => ha.2 A (Or.inl hA)⟩]
    · simp only [wrR, List.mem_append, not_or] at ha
      obtain ⟨a1, a2⟩ := ih₂.2.1 a ha.2; obtain ⟨b1, b2⟩ := ih₁.2.1 a ha.1
      exact ⟨a1.trans b1, a2.trans b2⟩
    · exact (ih₂.2.2 he.2).trans (ih₁.2.2 he.1)
  | iteT σ σ' c s t _ _ _ ih =>
    refine ⟨fun a ha => ?_, fun a ha => ?_, fun he => ?_⟩
    · simp only [NW, wrN, wrA, List.mem_append, not_or] at ha
      exact ih.1 a ⟨ha.1.1, fun A hA => ha.2 A (Or.inl hA)⟩
    · simp only [wrR, List.mem_append, not_or] at ha; exact ih.2.1 a ha.1
    · exact ih.2.2 he.1
  | iteF σ σ' c s t _ _ _ ih =>
    refine ⟨fun a ha => ?_, fun a ha => ?_, fun he => ?_⟩
    · simp only [NW, wrN, wrA, List.mem_append, not_or] at ha
      exact ih.1 a ⟨ha.1.2, fun A hA => ha.2 A (Or.inr hA)⟩
    · simp only [wrR, List.mem_append, not_or] at ha; exact ih.2.1 a ha.2
    · exact ih.2.2 he.2
  | loopT σ σ₁ σ₂ c s _ _ _ _ ih₁ ih₂ =>
    refine ⟨fun a ha => ?_, fun a ha => ?_, fun he => ?_⟩
    · rw [ih₂.1 a ha]; exact ih₁.1 a (by simpa [NW, wrN, wrA] using ha)
    · obtain ⟨a1, a2⟩ := ih₂.2.1 a ha; obtain ⟨b1, b2⟩ := ih₁.2.1 a (by simpa [wrR] using ha)
      exact ⟨a1.trans b1, a2.trans b2⟩
    · exact (ih₂.2.2 he).trans (ih₁.2.2 he)
  | loopF => exact ⟨fun _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
  | skip => exact ⟨fun _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
  | nset σ A i y =>
    refine ⟨fun a ha => ?_, fun _ _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
    simp only [NW, wrA, List.mem_singleton, forall_eq] at ha
    simp [ha.2 (σ.nat i)]
  | emit σ x =>
    exact ⟨fun _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩, fun he => he.elim⟩
  | rzero σ x | radd σ x | rcopy σ x | rin σ x =>
    refine ⟨fun _ _ => rfl, fun a ha => ?_, fun _ => rfl⟩
    simp only [wrR, List.mem_singleton] at ha
    simp [ha]
  | _ =>
    refine ⟨fun a ha => ?_, fun _ _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
    simp only [NW, wrN, List.mem_singleton] at ha
    simp [ha.1]
theorem arrAddr_ne_small' {A i a : ℕ} (h : a < 1024) : (arrAddr A i = a) = False := by
  simp only [eq_iff_iff, iff_false]; unfold arrAddr; omega
theorem small_ne_arrAddr {A i a : ℕ} (h : a < 1024) : (a = arrAddr A i) = False := by
  simp only [eq_iff_iff, iff_false]; unfold arrAddr; omega
theorem arrAddr_eq_arrAddr {A i A' i' : ℕ} (hA : A < 64) (hA' : A' < 64) :
    (arrAddr A i = arrAddr A' i') = (A = A' ∧ i = i') := by
  rw [arrAddr_inj hA hA']
theorem arr_setN (σ : HState) (a v A i : ℕ) :
    (σ.setN a v).arr A i = if arrAddr A i = a then v else σ.arr A i := by
  simp [HState.arr]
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
open scoped Classical in
theorem gi_nat {n : ℕ} (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ) (i j : Fin n) :
    (graphInput G w).naturals.getD (1 + (i * n + j)) 0 = if G.Adj i j then 1 else 0 := by
  simp only [graphInput]
  rw [add_comm, List.getD_cons_succ, matrix_getD]
open scoped Classical in
theorem gi_val {n : ℕ} (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ) (i j : Fin n) :
    (graphInput G w).values.getD (i * n + j) 0 = if G.Adj i j then w s(i, j) else 0 := by
  simp only [graphInput]
  rw [matrix_getD]
end PTSP.P3

end
section
namespace PTSP.P3
open ProportionalTSP.Exact
open scoped Classical
noncomputable section
theorem lexLE_refl (x : SymbolicCost) : lexLE x x := by
  unfold lexLE; right; refine ⟨rfl, ?_⟩; right; exact ⟨rfl, le_rfl⟩
theorem lexLE_total (x y : SymbolicCost) : lexLE x y ∨ lexLE y x := by
  obtain ⟨a, b, c⟩ := x; obtain ⟨a', b', c'⟩ := y
  unfold lexLE; simp only
  rcases lt_trichotomy a a' with h | h | h
  · left; left; exact h
  · subst h
    rcases lt_trichotomy b b' with h2 | h2 | h2
    · left; right; exact ⟨rfl, Or.inl h2⟩
    · subst h2
      rcases le_total c c' with h3 | h3
      · left; right; exact ⟨rfl, Or.inr ⟨rfl, h3⟩⟩
      · right; right; exact ⟨rfl, Or.inr ⟨rfl, h3⟩⟩
    · right; right; exact ⟨rfl, Or.inl h2⟩
  · right; left; exact h
theorem lexLE_trans {x y z : SymbolicCost} (h1 : lexLE x y) (h2 : lexLE y z) : lexLE x z := by
  obtain ⟨a, b, c⟩ := x; obtain ⟨a', b', c'⟩ := y; obtain ⟨a'', b'', c''⟩ := z
  unfold lexLE at *; simp only at *
  rcases h1 with h1 | ⟨rfl, h1 | ⟨rfl, h1⟩⟩ <;>
  rcases h2 with h2 | ⟨rfl, h2 | ⟨rfl, h2⟩⟩
  all_goals first
    | (left; omega)
    | (right; refine ⟨rfl, Or.inl (by linarith)⟩)
    | (right; exact ⟨rfl, Or.inr ⟨rfl, le_trans h1 h2⟩⟩)
    | (left; assumption)
    | (right; refine ⟨rfl, Or.inl ?_⟩; assumption)
theorem lexLE_add_right {x y : SymbolicCost} (z : SymbolicCost) (h : lexLE x y) :
    lexLE (x + z) (y + z) := by
  obtain ⟨a, b, c⟩ := x; obtain ⟨a', b', c'⟩ := y; obtain ⟨a'', b'', c''⟩ := z
  unfold lexLE at *
  simp only [Prod.fst_add, Prod.snd_add] at *
  rcases h with h | ⟨rfl, h | ⟨rfl, h⟩⟩
  · left; omega
  · right; exact ⟨rfl, Or.inl (by linarith)⟩
  · right; exact ⟨rfl, Or.inr ⟨rfl, by omega⟩⟩
theorem lexLE_of_not {x y : SymbolicCost} (h : ¬ lexLE x y) : lexLE y x :=
  (lexLE_total x y).resolve_left h
def bcode (b m : ℕ) (V : ℕ → ℕ) : ℕ := ∑ l ∈ Finset.range m, V l * b ^ l
def vsum (m : ℕ) (V : ℕ → ℕ) : ℕ := ∑ l ∈ Finset.range m, V l
def Valid (m : ℕ) (V : ℕ → ℕ) : Prop := ∀ l, (l < m → V l ≤ 2) ∧ (m ≤ l → V l = 0)
def dec (V : ℕ → ℕ) (l : ℕ) : ℕ → ℕ := Function.update V l (V l - 1)
def incr (V : ℕ → ℕ) (l : ℕ) : ℕ → ℕ := Function.update V l (V l + 1)
theorem bcode_lt (b m : ℕ) (hb : 1 ≤ b) (V : ℕ → ℕ) (hV : ∀ l < m, V l < b) :
    bcode b m V < b ^ m := by
  induction m with
  | zero => simp [bcode]
  | succ m ih =>
    unfold bcode at *
    rw [Finset.sum_range_succ, pow_succ]
    have h1 := ih (fun l hl => hV l (by omega))
    have h2 : V m ≤ b - 1 := by have := hV m (by omega); omega
    have h3 : V m * b ^ m ≤ (b - 1) * b ^ m := Nat.mul_le_mul_right _ h2
    have h4 : (b - 1) * b ^ m + b ^ m = b ^ m * b := by
      cases b with
      | zero => omega
      | succ b => simp [Nat.succ_sub_one]; ring
    omega
theorem bcode_inj (b m : ℕ) (hb : 1 ≤ b) (V V' : ℕ → ℕ) (hV : ∀ l < m, V l < b)
    (hV' : ∀ l < m, V' l < b) (h : bcode b m V = bcode b m V') : ∀ l < m, V l = V' l := by
  induction m with
  | zero => intro l hl; omega
  | succ m ih =>
    unfold bcode at h
    rw [Finset.sum_range_succ, Finset.sum_range_succ] at h
    have a1 := bcode_lt b m hb V (fun l hl => hV l (by omega))
    have a2 := bcode_lt b m hb V' (fun l hl => hV' l (by omega))
    unfold bcode at a1 a2
    have hpos : 0 < b ^ m := Nat.pos_of_ne_zero (by positivity)
    have htop : V m = V' m := by
      have e1 : (∑ x ∈ Finset.range m, V x * b ^ x + V m * b ^ m) / b ^ m = V m := by
        rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt a1, zero_add]
      have e2 : (∑ x ∈ Finset.range m, V' x * b ^ x + V' m * b ^ m) / b ^ m = V' m := by
        rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt a2, zero_add]
      rw [← e1, ← e2, h]
    have hrest : bcode b m V = bcode b m V' := by
      unfold bcode; rw [htop] at h; omega
    intro l hl
    rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hl | hl
    · exact ih (fun l hl => hV l (by omega)) (fun l hl => hV' l (by omega)) hrest l hl
    · subst hl; exact htop
theorem bcode_dec (b m : ℕ) (V : ℕ → ℕ) (l : ℕ) (hl : l < m) (h : 1 ≤ V l) :
    bcode b m (dec V l) + b ^ l = bcode b m V := by
  unfold bcode dec
  rw [← Finset.add_sum_erase _ _ (Finset.mem_range.2 hl),
      ← Finset.add_sum_erase _ _ (Finset.mem_range.2 hl)]
  have : ∑ x ∈ (Finset.range m).erase l, Function.update V l (V l - 1) x * b ^ x =
      ∑ x ∈ (Finset.range m).erase l, V x * b ^ x := by
    apply Finset.sum_congr rfl; intro x hx
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [this, Function.update_self]
  have : (V l - 1) * b ^ l + b ^ l = V l * b ^ l := by
    obtain ⟨v, hv⟩ : ∃ v, V l = v + 1 := ⟨V l - 1, by omega⟩
    rw [hv]; simp; ring
  omega
theorem vsum_dec (m : ℕ) (V : ℕ → ℕ) (l : ℕ) (hl : l < m) (h : 1 ≤ V l) :
    vsum m (dec V l) + 1 = vsum m V := by
  have := bcode_dec 1 m V l hl h
  simp only [bcode, one_pow, mul_one] at this; exact this
theorem valid_dec {m : ℕ} {V : ℕ → ℕ} (hV : Valid m V) (l : ℕ) : Valid m (dec V l) := by
  intro i; unfold dec
  by_cases h : i = l
  · subst h; simp only [Function.update_self]; have := hV i; omega
  · rw [Function.update_of_ne h]; exact hV i
theorem exists_pos_of_vsum {m : ℕ} {V : ℕ → ℕ} (h : 1 ≤ vsum m V) : ∃ l < m, 1 ≤ V l := by
  by_contra hc; push Not at hc
  have : vsum m V = 0 := by
    unfold vsum; apply Finset.sum_eq_zero; intro x hx
    have := hc x (Finset.mem_range.1 hx); omega
  omega
variable (m : ℕ) (cs : ℕ → ℕ → SymbolicCost)
def selStep (c : (ℕ → ℕ) → SymbolicCost) (V : ℕ → ℕ) (t : ℕ)
    (acc : Option (ℕ × SymbolicCost)) (l : ℕ) : Option (ℕ × SymbolicCost) :=
  if 1 ≤ V l then
    match acc with
    | none => some (l, c (dec V l) + cs l t)
    | some (l', y) => if ¬ lexLE y (c (dec V l) + cs l t) then some (l, c (dec V l) + cs l t)
        else some (l', y)
  else acc
def selFold (c : (ℕ → ℕ) → SymbolicCost) (V : ℕ → ℕ) (t : ℕ) (j : ℕ) : Option (ℕ × SymbolicCost) :=
  (List.range j).foldl (selStep cs c V t) none
def sel (c : (ℕ → ℕ) → SymbolicCost) (V : ℕ → ℕ) (t : ℕ) : ℕ :=
  ((selFold cs c V t m).map Prod.fst).getD 0
def costS : ℕ → (ℕ → ℕ) → SymbolicCost
  | 0, _ => 0
  | t + 1, V => costS t (dec V (sel m cs (costS t) V t)) + cs (sel m cs (costS t) V t) t
def gS (t : ℕ) (V : ℕ → ℕ) : ℕ := sel m cs (costS m cs (t - 1)) V (t - 1)
def asgS : ℕ → (ℕ → ℕ) → ℕ → ℕ
  | 0, _ => fun _ => 0
  | t + 1, V => fun r => if r = t then gS m cs (t + 1) V else asgS t (dec V (gS m cs (t + 1) V)) r
theorem costS_succ (t : ℕ) (V : ℕ → ℕ) :
    costS m cs (t + 1) V = costS m cs t (dec V (gS m cs (t + 1) V)) + cs (gS m cs (t + 1) V) t := by
  rfl
theorem selFold_succ (c : (ℕ → ℕ) → SymbolicCost) (V : ℕ → ℕ) (t j : ℕ) :
    selFold cs c V t (j + 1) = selStep cs c V t (selFold cs c V t j) j := by
  simp [selFold, List.range_succ, List.foldl_append]
theorem selFold_spec (c : (ℕ → ℕ) → SymbolicCost) (V : ℕ → ℕ) (t : ℕ) (j : ℕ) :
    match selFold cs c V t j with
    | none => ∀ l < j, ¬ 1 ≤ V l
    | some (l', y) => l' < j ∧ 1 ≤ V l' ∧ y = c (dec V l') + cs l' t ∧
        ∀ l < j, 1 ≤ V l → lexLE y (c (dec V l) + cs l t) := by
  induction j with
  | zero => simp [selFold]
  | succ j ih =>
    rw [selFold_succ]
    unfold selStep
    rcases hj : selFold cs c V t j with _ | ⟨l', y⟩ <;> rw [hj] at ih <;> simp only at ih ⊢
    · by_cases hv : 1 ≤ V j
      · simp only [hv, if_true]
        refine ⟨by omega, by first | exact hv | trivial, by first | rfl | trivial, ?_⟩
        intro l hl hvl
        rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hl | hl
        · exact absurd hvl (ih l hl)
        · subst hl; exact lexLE_refl _
      · simp only [hv, if_false]
        intro l hl
        rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hl | hl
        · exact ih l hl
        · subst hl; exact hv
    · obtain ⟨h1, h2, h3, h4⟩ := ih
      by_cases hv : 1 ≤ V j
      · simp only [hv, if_true]
        by_cases hlt : lexLE y (c (dec V j) + cs j t)
        · simp only [hlt, not_true_eq_false, if_false]
          refine ⟨by omega, by first | exact h2 | trivial, by first | exact h3 | trivial, ?_⟩
          intro l hl hvl
          rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hl | hl
          · exact h4 l hl hvl
          · subst hl; exact hlt
        · simp only [hlt, not_false_eq_true, if_true]
          refine ⟨by omega, by first | exact hv | trivial, by first | rfl | trivial, ?_⟩
          intro l hl hvl
          rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hl | hl
          · exact lexLE_trans (lexLE_of_not hlt) (h4 l hl hvl)
          · subst hl; exact lexLE_refl _
      · simp only [hv, if_false]
        refine ⟨by omega, by first | exact h2 | trivial, by first | exact h3 | trivial, ?_⟩
        intro l hl hvl
        rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hl | hl
        · exact h4 l hl hvl
        · subst hl; exact absurd hvl hv
theorem sel_spec (c : (ℕ → ℕ) → SymbolicCost) (V : ℕ → ℕ) (t : ℕ) (h : ∃ l < m, 1 ≤ V l) :
    sel m cs c V t < m ∧ 1 ≤ V (sel m cs c V t) ∧
      ∀ l < m, 1 ≤ V l → lexLE (c (dec V (sel m cs c V t)) + cs (sel m cs c V t) t)
        (c (dec V l) + cs l t) := by
  have hs := selFold_spec cs c V t m
  unfold sel
  rcases hj : selFold cs c V t m with _ | ⟨l', y⟩ <;> rw [hj] at hs <;> simp only at hs ⊢
  · obtain ⟨l, hl, hv⟩ := h; exact absurd hv (hs l hl)
  · obtain ⟨h1, h2, h3, h4⟩ := hs
    subst h3
    exact ⟨h1, h2, h4⟩
def ldp (t : ℕ) (B : ℕ → ℕ) (l : ℕ) : ℕ := ((Finset.range t).filter (fun r => B r = l)).card
def pcost (t : ℕ) (B : ℕ → ℕ) : SymbolicCost := ∑ r ∈ Finset.range t, cs (B r) r
theorem asgS_spec (t : ℕ) : ∀ V : ℕ → ℕ, Valid m V → vsum m V = t →
    (∀ r < t, asgS m cs t V r < m) ∧ (∀ l, ldp t (asgS m cs t V) l = V l) ∧
    costS m cs t V = pcost cs t (asgS m cs t V) := by
  induction t with
  | zero =>
    intro V hV hs
    refine ⟨fun r hr => by omega, ?_, by simp [costS, pcost]⟩
    intro l
    simp only [ldp, Finset.range_zero, Finset.filter_empty, Finset.card_empty]
    by_cases hl : l < m
    · have : V l ≤ vsum m V := by
        unfold vsum; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hl)
      omega
    · exact ((hV l).2 (by omega)).symm
  | succ t ih =>
    intro V hV hs
    have hex := exists_pos_of_vsum (m := m) (V := V) (by omega)
    obtain ⟨g1, g2, -⟩ := sel_spec m cs (costS m cs t) V t hex
    set g := gS m cs (t + 1) V with hg
    have hg' : g = sel m cs (costS m cs t) V t := by simp [hg, gS]
    rw [← hg'] at g1 g2
    have hV' := valid_dec hV g
    have hs' : vsum m (dec V g) = t := by have := vsum_dec m V g g1 g2; omega
    obtain ⟨i1, i2, i3⟩ := ih (dec V g) hV' hs'
    have hasg : ∀ r, asgS m cs (t + 1) V r = if r = t then g else asgS m cs t (dec V g) r := by
      intro r; simp [asgS, hg]
    refine ⟨?_, ?_, ?_⟩
    · intro r hr; rw [hasg]; split_ifs with h
      · exact g1
      · exact i1 r (by omega)
    · intro l
      unfold ldp
      rw [Finset.range_add_one, Finset.filter_insert]
      have hfil : (Finset.range t).filter (fun r => asgS m cs (t + 1) V r = l) =
          (Finset.range t).filter (fun r => asgS m cs t (dec V g) r = l) := by
        apply Finset.filter_congr; intro r hr
        rw [hasg]; simp [show r ≠ t from by have := Finset.mem_range.1 hr; omega]
      rw [hfil]
      have hc := i2 l; unfold ldp at hc
      rw [hasg]; simp only [if_true]
      split_ifs with hgl
      · subst hgl
        rw [Finset.card_insert_of_notMem (by simp)]
        rw [hc]; unfold dec; simp only [Function.update_self]; omega
      · rw [hc]; unfold dec; rw [Function.update_of_ne (Ne.symm hgl)]
    · rw [costS_succ, i3]
      unfold pcost
      rw [Finset.sum_range_succ]
      congr 1
      · apply Finset.sum_congr rfl; intro r hr
        rw [hasg]; simp [show r ≠ t from by have := Finset.mem_range.1 hr; omega]
      · rw [hasg]; simp [hg]
theorem costS_min (t : ℕ) : ∀ V : ℕ → ℕ, Valid m V → vsum m V = t →
    ∀ B : ℕ → ℕ, (∀ r < t, B r < m) → (∀ l < m, ldp t B l = V l) →
    lexLE (costS m cs t V) (pcost cs t B) := by
  induction t with
  | zero => intro V _ _ B _ _; simp [costS, pcost, lexLE_refl]
  | succ t ih =>
    intro V hV hs B hB hl
    have hex := exists_pos_of_vsum (m := m) (V := V) (by omega)
    obtain ⟨g1, g2, g3⟩ := sel_spec m cs (costS m cs t) V t hex
    obtain ⟨l0, hl0d⟩ : ∃ l0, B t = l0 := ⟨_, rfl⟩
    have hl0 : l0 < m := hl0d ▸ hB t (by omega)
    have hV0 : 1 ≤ V l0 := by
      rw [← hl l0 hl0]; unfold ldp
      exact Finset.card_pos.2 ⟨t, by simp [hl0d]⟩
    have hV' := valid_dec hV l0
    have hs' : vsum m (dec V l0) = t := by have := vsum_dec m V l0 hl0 hV0; omega
    have hB' : ∀ l < m, ldp t B l = dec V l0 l := by
      intro l hlm
      have := hl l hlm
      unfold ldp at this ⊢
      rw [Finset.range_add_one, Finset.filter_insert] at this
      unfold dec
      by_cases h : l = l0
      · subst h
        simp only [hl0d, if_true] at this
        rw [Finset.card_insert_of_notMem (by simp)] at this
        simp only [Function.update_self]; omega
      · rw [Function.update_of_ne h]
        have hne : ¬ B t = l := fun h' => h (h'.symm.trans hl0d)
        simp only [hne, if_false] at this; exact this
    have h1 := ih (dec V l0) hV' hs' B (fun r hr => hB r (by omega)) hB'
    have h2 := lexLE_add_right (cs l0 t) h1
    have h3 := g3 l0 hl0 hV0
    have : pcost cs (t + 1) B = pcost cs t B + cs l0 t := by
      unfold pcost; rw [Finset.sum_range_succ, hl0d]
    rw [this]
    have hc : costS m cs (t + 1) V =
        costS m cs t (dec V (sel m cs (costS m cs t) V t)) + cs (sel m cs (costS m cs t) V t) t := rfl
    rw [hc]
    exact lexLE_trans h3 h2
end
end PTSP.P3

end
section
namespace PTSP.P3
open ProportionalTSP.Exact PTSP HState Stmt
open scoped Classical
noncomputable section
def pairCost : Stmt :=
  seq (ncopy 342 340) <| seq (nadd 342 342 342) <| seq (nget 343 13 342) <|
  seq (nadd 343 343 2) <| seq (nadd 343 343 341) <| seq (nget 321 12 343) <|
  seq (naddi 342 342 1) <| seq (nget 344 13 342) <| seq (nget 345 2 341) <|
  seq (nadd 346 344 345) <| seq (naddi 347 346 1) <| seq (nin 348 347) <|
  seq (nconst 320 1) <| seq (nsub 320 320 348) <| rin 320 346
def btBody : Stmt :=
  seq (nsubi 331 331 1) <| seq (nget 332 10 330) <| seq (ncopy 340 332) <| seq (ncopy 341 331) <|
  seq pairCost <| seq (nadd 318 318 320) <| seq (radd 318 318 320) <| seq (nadd 319 319 321) <|
  seq (nget 334 11 332) <| nsub 330 330 334
def btcost : Stmt :=
  seq (nconst 318 0) <| seq (nconst 319 0) <| seq (rzero 318) <| seq (ncopy 330 317) <|
  seq (ncopy 331 324) <| seq (nconst 333 0) <| loop (.nlt 333 331) btBody
def upd : Stmt :=
  seq (ncopy 312 322) <| seq (rcopy 312 322) <| seq (ncopy 313 323) <| seq (ncopy 314 310) <|
  nconst 311 1
def lexUpd : Stmt :=
  ite (.nlt 322 312) upd <| ite (.nlt 312 322) skip <| ite (.rlt 322 312) upd <|
  ite (.rlt 312 322) skip <| ite (.nlt 323 313) upd skip
def candBody : Stmt :=
  seq (nget 316 11 310) <| seq (nsub 317 307 316) <| seq btcost <| seq (ncopy 340 310) <|
  seq (ncopy 341 324) <| seq pairCost <| seq (nadd 322 318 320) <| seq (radd 322 318 320) <|
  seq (nadd 323 319 321) <| ite (.nlt 303 311) lexUpd upd
def procBody : Stmt :=
  seq (nget 315 14 310) <| seq (ite (.nlt 303 315) candBody skip) <| naddi 310 310 1
def process : Stmt :=
  seq (nsubi 324 306 1) <| seq (nconst 311 0) <| seq (nconst 310 0) <| seq (nconst 303 0) <|
  seq (loop (.nlt 310 2) procBody) <| nset 10 307 314
def incBody : Stmt :=
  ite (.nlt 350 2)
    (seq (nget 352 14 350) <|
      ite (.nle 353 352)
        (seq (nconst 356 0) <| seq (nset 14 350 356) <| seq (nget 357 11 350) <|
          seq (nsub 307 307 357) <| seq (nsub 307 307 357) <| seq (nsubi 308 308 2) <|
          naddi 350 350 1)
        (seq (naddi 352 352 1) <| seq (nset 14 350 352) <| seq (nget 357 11 350) <|
          seq (nadd 307 307 357) <| seq (naddi 308 308 1) <| nconst 351 0))
    (nconst 351 0)
def inc : Stmt :=
  seq (nconst 350 0) <| seq (nconst 351 1) <| seq (nconst 353 2) <| seq (nconst 354 0) <|
  loop (.nlt 354 351) incBody
def passBody : Stmt :=
  seq (ite (.nle 308 306) (ite (.nle 306 308) process skip) skip) <| seq inc <| naddi 309 309 1
def layerBody : Stmt :=
  seq (nconst 360 0) <| seq (nconst 369 0) <|
  seq (loop (.nlt 360 2) (seq (nset 14 360 369) (naddi 360 360 1))) <|
  seq (nconst 307 0) <| seq (nconst 308 0) <| seq (nconst 309 0) <|
  seq (loop (.nlt 309 304) passBody) <| naddi 306 306 1
def dp : Stmt := seq (nconst 306 1) <| loop (.nle 306 1) layerBody
def initP4 : Stmt :=
  seq (nconst 360 0) <| seq (nconst 361 1) <|
  loop (.nlt 360 2) (seq (nset 11 360 361) <| seq (nadd 361 361 361) <| seq (nadd 361 361 361) <|
    naddi 360 360 1)
def initRow : Stmt :=
  seq (nconst 360 0) <| seq (nconst 362 0) <| seq (nadd 363 2 1) <|
  loop (.nle 360 2) (seq (ncopy 364 360) <| seq (nadd 364 364 364) <| seq (nset 13 364 362) <|
    seq (nadd 362 362 363) <| naddi 360 360 1)
def lnBody : Stmt :=
  seq (nget 365 3 360) <| seq (nconst 366 0) <| seq (nconst 367 0) <|
  seq (loop (.nlt 367 0) (seq (nadd 366 366 365) (naddi 367 367 1))) <|
  seq (ncopy 364 360) <| seq (nadd 364 364 364) <| seq (naddi 364 364 1) <| seq (nset 13 364 366) <|
  naddi 360 360 1
def initLN : Stmt := seq (nconst 360 0) <| loop (.nlt 360 2) lnBody
def initP2 : Stmt :=
  seq (ncopy 364 2) <| seq (nadd 364 364 364) <| seq (nget 305 13 364) <|
  seq (nconst 360 0) <| seq (nconst 361 1) <|
  loop (.nlt 360 305) (seq (nset 12 360 361) <| seq (nadd 361 361 361) <| naddi 360 360 1)
def initP3 : Stmt :=
  seq (nconst 360 0) <| seq (nconst 304 1) <|
  loop (.nlt 360 2) (seq (ncopy 368 304) <| seq (nadd 304 304 368) <| seq (nadd 304 304 368) <|
    naddi 360 360 1)
def phase3P : Stmt :=
  seq initP4 <| seq initRow <| seq initLN <| seq initP2 <| seq initP3 dp
def btP : Stmt :=
  seq (ncopy 401 400) <| seq (ncopy 402 1) <| seq (nconst 405 0) <|
  loop (.nlt 405 402) (seq (nsubi 402 402 1) <| seq (nget 403 10 401) <| seq (nset 15 402 403) <|
    seq (nget 404 11 403) <| nsub 401 401 404)
end
end PTSP.P3

end
section
namespace PTSP.P3
open ProportionalTSP.Exact PTSP HState Stmt
open scoped Classical
noncomputable section
def Bd (n : ℕ) : ℕ := 4 ^ ((n + 2) ^ 2)
theorem two_Bd_le (n : ℕ) : 2 * Bd n ≤ Mb n := by
  unfold Bd Mb
  have h4 : (4 : ℕ) ^ ((n + 2) ^ 2) = 2 ^ (2 * (n + 2) ^ 2) := by rw [pow_mul]; norm_num
  rw [h4, ← pow_succ']
  have h1 : (n + 2) ^ 2 ≤ (n + 4) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h2 : 1 ≤ (n + 4) ^ 2 := Nat.one_le_pow _ _ (by omega)
  exact Nat.pow_le_pow_right (by norm_num) (by linarith)
theorem le_Mb {x n : ℕ} (h : x ≤ Bd n) : x ≤ Mb n := by
  have := two_Bd_le n; omega
theorem add_le_Mb {x y n : ℕ} (hx : x ≤ Bd n) (hy : y ≤ Bd n) : x + y ≤ Mb n := by
  have := two_Bd_le n; omega
theorem pow4_le_Bd {n e : ℕ} (h : e ≤ n * n + 4 * n + 4) : 4 ^ e ≤ Bd n := by
  unfold Bd; exact Nat.pow_le_pow_right (by norm_num) (by nlinarith)
theorem lt_pow4 (e : ℕ) : e < 4 ^ e := by
  have := Nat.lt_two_pow_self (n := e)
  have : 2 ^ e ≤ 4 ^ e := Nat.pow_le_pow_left (by norm_num) e
  omega
theorem small_le_Bd {n x : ℕ} (h : x ≤ n * n + 4 * n + 4) : x ≤ Bd n :=
  le_trans (le_of_lt (lt_pow4 x)) (pow4_le_Bd h) |>.trans' le_rfl
theorem pow2_le_pow4 (e : ℕ) : 2 ^ e ≤ 4 ^ e := Nat.pow_le_pow_left (by norm_num) e
theorem mul_pow2_le_Bd {n c : ℕ} (hc : c ≤ n + 2) : c * 2 ^ (n * n) ≤ Bd n := by
  have h1 : c ≤ 2 ^ (n + 2) := le_trans hc (le_of_lt (Nat.lt_two_pow_self))
  calc c * 2 ^ (n * n) ≤ 2 ^ (n + 2) * 2 ^ (n * n) := Nat.mul_le_mul_right _ h1
    _ = 2 ^ (n * n + n + 2) := by rw [← pow_add]; ring_nf
    _ ≤ 4 ^ (n * n + n + 2) := pow2_le_pow4 _
    _ ≤ Bd n := pow4_le_Bd (by nlinarith)
theorem pair_bounds {n m k l r i j : ℕ} (hl : l < m) (hr : r < k) (hn : n = m + k) (hi : i < n)
    (hj : j < n) :
    l + l ≤ n * n + 4 * n + 4 ∧ l * (m + k) ≤ n * n + 4 * n + 4 ∧ m ≤ n * n + 4 * n + 4 ∧
    l * (m + k) + m ≤ n * n + 4 * n + 4 ∧ r ≤ n * n + 4 * n + 4 ∧
    l * (m + k) + m + r < m * (m + k) ∧ l * (m + k) + m + r ≤ n * n ∧
    i * n ≤ n * n + 4 * n + 4 ∧ j ≤ n * n + 4 * n + 4 ∧ i * n + j ≤ n * n + 4 * n + 4 ∧
    i * n + j + 1 ≤ n * n + 4 * n + 4 ∧ 1 ≤ n * n + 4 * n + 4 := by
  subst hn
  have h1 : (l + 1) * (m + k) ≤ m * (m + k) := Nat.mul_le_mul_right _ hl
  have h2 : i * (m + k) ≤ (m + k) * (m + k) := Nat.mul_le_mul_right _ (le_of_lt hi)
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith,
    by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
section inst
variable {n m k : ℕ} (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ) (ρ : Vertex m k ≃ Fin n)
theorem n_eq (ρ : Vertex m k ≃ Fin n) : n = m + k := by
  have := Fintype.card_congr ρ; simpa [add_comm] using this.symm
def csN (l r : ℕ) : SymbolicCost :=
  if h : l < m ∧ r < k then symCross G w ρ ⟨l, h.1⟩ ⟨r, h.2⟩ else 0
theorem symCross_eq (l : Fin m) (r : Fin k) :
    symCross G w ρ l r = if G.Adj (ρ (.inl l)) (ρ (.inr r)) then
      ((0 : ℤ), w s(ρ (.inl l), ρ (.inr r)), (2 : ℤ) ^ ((l : ℕ) * (m + k) + m + r))
      else ((1 : ℤ), 0, (2 : ℤ) ^ ((l : ℕ) * (m + k) + m + r)) := by
  have hid : edgeId (s(Sum.inl l, Sum.inr r) : Sym2 (Vertex m k)) = (l : ℕ) * (m + k) + m + r := by
    simp only [edgeId, Sym2.lift_mk, vertexIndex]
    rw [min_eq_left (by omega), max_eq_right (by omega)]; ring
  simp only [symCross, cross, symbolicCosts, G', w', SimpleGraph.mem_edgeSet,
    SimpleGraph.comap_adj, Sym2.map_pair_eq, hid]
def CostTabs (σ : HState) : Prop :=
  (∀ l ≤ m, σ.arr 13 (2 * l) = l * (m + k)) ∧
  (∀ l : Fin m, σ.arr 13 (2 * l + 1) = (ρ (.inl l) : ℕ) * n) ∧
  (∀ e < m * (m + k), σ.arr 12 e = 2 ^ e)
def Base (σ : HState) : Prop :=
  σ.nat 0 = n ∧ σ.nat 1 = k ∧ σ.nat 2 = m ∧ (∀ r : Fin k, σ.arr 2 r = ρ (.inr r)) ∧
  (∀ l : Fin m, σ.arr 3 l = ρ (.inl l))
theorem pairCost_spec (σ : HState) (l r : ℕ) (hl : l < m) (hr : r < k)
    (h340 : σ.nat 340 = l) (h341 : σ.nat 341 = r) (hB : Base ρ σ) (hT : CostTabs ρ σ) :
    Sp (ctxOf G w) pairCost σ (fun σ' =>
      ((σ'.nat 320 : ℤ), σ'.reg 320, (σ'.nat 321 : ℤ)) = csN G w ρ l r ∧
      σ'.wt 320 = 1 ∧ σ'.nat 320 ≤ 1 ∧ σ'.nat 321 ≤ 2 ^ (n * n) ∧ σ'.clk = σ.clk + 15) := by
  obtain ⟨hb0, hb1, hb2, hbR, hbL⟩ := hB
  obtain ⟨hT1, hT2, hT3⟩ := hT
  have hn := n_eq ρ
  have hrow := hT1 l hl.le
  have hln := hT2 ⟨l, hl⟩
  have hR := hbR ⟨r, hr⟩
  simp only at hln hR
  set i := ρ (.inl ⟨l, hl⟩) with hi
  set j := ρ (.inr ⟨r, hr⟩) with hj
  obtain ⟨b1, b2, b3, b4, b5, hid, hidn, b6, b7, b8, b9, b10⟩ :=
    pair_bounds hl hr hn i.isLt j.isLt
  have hp2 := hT3 _ hid
  have gn := gi_nat G w i j
  have gv := gi_val G w i j
  rw [add_comm] at gn
  simp only [List.getD_eq_getElem?_getD] at gn gv
  simp only [arr_def] at hrow hln hR hp2
  rw [two_mul] at hrow hln
  have hM : (ctxOf G w).M = Mb n := rfl
  have hW : (ctxOf G w).W = Wb n := rfl
  have hI : (ctxOf G w).I = graphInput G w := rfl
  unfold pairCost
  refine sp_seq (sp_ncopy (by norm_num) (by norm_num) ?_)
  refine sp_seq (sp_nadd (by norm_num) (by norm_num) (by norm_num) ?_ ?_)
  · simp [h340, hM]; exact le_Mb (small_le_Bd b1)
  refine sp_seq (sp_nget (by norm_num) (by norm_num) (by norm_num) ?_)
  refine sp_seq (sp_nadd (by norm_num) (by norm_num) (by norm_num) ?_ ?_)
  · simp [arrAddr_ne_small', h340, hb2, hrow, hM]
    exact add_le_Mb (small_le_Bd b2) (small_le_Bd b3)
  refine sp_seq (sp_nadd (by norm_num) (by norm_num) (by norm_num) ?_ ?_)
  · simp [arrAddr_ne_small', h340, h341, hb2, hrow, hM]
    exact add_le_Mb (small_le_Bd b4) (small_le_Bd b5)
  refine sp_seq (sp_nget (by norm_num) (by norm_num) (by norm_num) ?_)
  refine sp_seq (sp_naddi (by norm_num) (by norm_num) ?_ ?_)
  · simp [h340, hM]; exact add_le_Mb (small_le_Bd b1) (small_le_Bd b10)
  refine sp_seq (sp_nget (by norm_num) (by norm_num) (by norm_num) ?_)
  refine sp_seq (sp_nget (by norm_num) (by norm_num) (by norm_num) ?_)
  refine sp_seq (sp_nadd (by norm_num) (by norm_num) (by norm_num) ?_ ?_)
  · simp [arrAddr_ne_small', h340, h341, hln, hR, hM]
    exact add_le_Mb (small_le_Bd b6) (small_le_Bd b7)
  refine sp_seq (sp_naddi (by norm_num) (by norm_num) ?_ ?_)
  · simp [arrAddr_ne_small', h340, h341, hln, hR, hM]
    exact add_le_Mb (small_le_Bd b8) (small_le_Bd b10)
  refine sp_seq (sp_nin (by norm_num) (by norm_num) ?_ ?_)
  · simp [arrAddr_ne_small', h340, h341, hln, hR, hM, hI, gn]
    split_ifs <;> exact le_Mb (small_le_Bd (by omega))
  refine sp_seq (sp_nconst (by norm_num) (le_Mb (small_le_Bd b10)) ?_)
  refine sp_seq (sp_nsub (by norm_num) (by norm_num) (by norm_num) ?_)
  refine sp_rin (by norm_num) (by norm_num) (by simp [hW, Wb]) ?_
  simp [arrAddr_ne_small', h340, h341, hln, hR, hrow, hb2, hp2, hI, gn, gv]
  have hcs : csN G w ρ l r = symCross G w ρ ⟨l, hl⟩ ⟨r, hr⟩ := by simp [csN, hl, hr]
  refine ⟨?_, Nat.pow_le_pow_right (by norm_num) hidn⟩
  rw [hcs, symCross_eq]
  by_cases hadj : G.Adj i j
  · simp [hadj, ← hi, ← hj]
  · simp [hadj, ← hi, ← hj]
end inst
end
end PTSP.P3

end
section
namespace PTSP.P3
open ProportionalTSP.Exact PTSP
open scoped Classical
noncomputable section
def ext {m : ℕ} (d : Load m) : ℕ → ℕ := fun l => if h : l < m then d ⟨l, h⟩ else 0
theorem ext_valid {m k : ℕ} {d : Load m} (hd : FeasBal k d) : Valid m (ext d) := by
  intro l; constructor
  · intro hl; simp [ext, hl, hd.2]
  · intro hl; simp [ext, show ¬ l < m by omega]
theorem ext_vsum {m k : ℕ} {d : Load m} (hd : FeasBal k d) : vsum m (ext d) = k := by
  rw [← hd.1, vsum, ← Fin.sum_univ_eq_sum_range]
  simp [ext]
theorem card_fin_filter (k : ℕ) (p : ℕ → Prop) :
    ((Finset.univ : Finset (Fin k)).filter (fun r : Fin k => p r.val)).card =
      ((Finset.range k).filter p).card := by
  rw [Finset.card_filter, Finset.card_filter]
  exact Fin.sum_univ_eq_sum_range (fun r => if p r then 1 else 0) k
theorem loadCode_eq {m : ℕ} (d : Load m) : loadCode d = bcode 4 m (ext d) := by
  rw [loadCode, bcode, ← Fin.sum_univ_eq_sum_range (fun l => ext d l * 4 ^ l)]
  simp [ext]
section inst
variable {n m k : ℕ} [NeZero m] (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ)
  (ρ : Vertex m k ≃ Fin n)
theorem asg_canon (d : Load m) (hd : FeasBal k d) (r : Fin k) :
    asgS m (csN G w ρ) k (ext d) r = (Canon G w ρ d r : ℕ) := by
  obtain ⟨hlt, hld, hcost⟩ := asgS_spec m (csN G w ρ) k (ext d) (ext_valid hd) (ext_vsum hd)
  set a := asgS m (csN G w ρ) k (ext d)
  let A : Assignment m k := fun r : Fin k => ⟨a r, hlt r r.isLt⟩
  have hA : load A = d := by
    funext l
    simp only [load, A]
    have h1 : ((Finset.univ : Finset (Fin k)).filter (fun r : Fin k => (⟨a r, hlt r r.isLt⟩ : Fin m) = l)) =
        (Finset.univ : Finset (Fin k)).filter (fun r : Fin k => a r.val = l) := by
      apply Finset.filter_congr; intro r _; simp [Fin.ext_iff]
    rw [h1]
    have := hld l
    simp only [ldp] at this
    have e := card_fin_filter k (fun r => a r = l)
    calc _ = ((Finset.range k).filter (fun r => a r = l)).card := by convert e
      _ = ext d l := by convert this
      _ = d l := by simp [ext]
  have hcs : ∀ (B : Assignment m k), assignmentCost (cross (symbolicCosts (G' G ρ) (w' w ρ))) B =
      pcost (csN G w ρ) k (fun r => if h : r < k then (B ⟨r, h⟩ : ℕ) else 0) := by
    intro B
    rw [assignmentCost, pcost, ← Fin.sum_univ_eq_sum_range
      (fun r => csN G w ρ (if h : r < k then (B ⟨r, h⟩ : ℕ) else 0) r)]
    apply Finset.sum_congr rfl; intro r _
    simp [csN, symCross]
  have hmin : ∀ B : Assignment m k, load B = d →
      lexLE (assignmentCost (cross (symbolicCosts (G' G ρ) (w' w ρ))) A)
        (assignmentCost (cross (symbolicCosts (G' G ρ) (w' w ρ))) B) := by
    intro B hB
    have hAc : assignmentCost (cross (symbolicCosts (G' G ρ) (w' w ρ))) A = costS m (csN G w ρ) k (ext d) := by
      rw [hcs, hcost, pcost, pcost]
      apply Finset.sum_congr rfl; intro r hr
      simp at hr; simp [hr, A]
    rw [hAc, hcs]
    apply costS_min m (csN G w ρ) k (ext d) (ext_valid hd) (ext_vsum hd)
    · intro r hr; simp [hr]
    · intro l hl
      have := congrFun hB ⟨l, hl⟩
      simp only [load] at this
      have h1 : ((Finset.univ : Finset (Fin k)).filter (fun r : Fin k => B r = ⟨l, hl⟩)) =
          (Finset.univ : Finset (Fin k)).filter
            (fun r : Fin k => (fun r : ℕ => (if h : r < k then (B ⟨r, h⟩ : ℕ) else 0) = l) r.val) := by
        apply Finset.filter_congr; intro r _; simp [Fin.ext_iff]
      rw [h1] at this
      have e := card_fin_filter k (fun r : ℕ => (if h : r < k then (B ⟨r, h⟩ : ℕ) else 0) = l)
      rw [ldp]
      have e2 : ext d l = d ⟨l, hl⟩ := by simp [ext, hl]
      rw [e2, ← this]
      convert e.symm
  have := canonBy_eq_of_lexmin_pf (G' G ρ) (w' w ρ) d A hA hmin
  rw [Canon, symCross, ← this]
end inst
end
end PTSP.P3

end
section
namespace PTSP.P3
open ProportionalTSP.Exact PTSP HState Stmt
open scoped Classical
noncomputable section
theorem Sp.frame {ctx : Ctx} {s : Stmt} {σ : HState} {Q : HState → Prop} (h : Sp ctx s σ Q) :
    Sp ctx s σ (fun σ' => Q σ' ∧ (∀ a, NW s a → σ'.nat a = σ.nat a) ∧
      (∀ a, a ∉ wrR s → σ'.reg a = σ.reg a ∧ σ'.wt a = σ.wt a) ∧ (noEmit s → σ'.out = σ.out)) := by
  obtain ⟨σ', e, q⟩ := h
  exact ⟨σ', e, q, exec_frame e⟩
theorem NW_small {s : Stmt} {a : ℕ} (ha : a < 1024) (h : a ∉ wrN s) : NW s a :=
  ⟨h, fun A _ i e => by subst e; unfold arrAddr at ha; omega⟩
theorem NW_arr {s : Stmt} {A i : ℕ} (hN : ∀ x ∈ wrN s, x < 1024) (hA : ∀ A' ∈ wrA s, A' ≠ A ∧ A' < 64)
    (hA64 : A < 64) : NW s (arrAddr A i) := by
  refine ⟨fun hm => ?_, fun A' hA' i' e => ?_⟩
  · have := hN _ hm; unfold arrAddr at this; omega
  · obtain ⟨h1, h2⟩ := hA A' hA'
    exact h1 ((arrAddr_inj hA64 h2).1 e).1.symm
def trip (σ : HState) (a b c : ℕ) : SymbolicCost := ((σ.nat a : ℤ), σ.reg b, (σ.nat c : ℤ))
def FixC (a : ℕ) : Prop :=
  a < 300 ∨ a = 304 ∨ ∃ A i, (A = 2 ∨ A = 3 ∨ A = 11 ∨ A = 12 ∨ A = 13) ∧ a = arrAddr A i
theorem fixC_NW {s : Stmt} (hN : ∀ x ∈ wrN s, 300 ≤ x ∧ x ≠ 304 ∧ x < 1024)
    (hA : ∀ A ∈ wrA s, A = 10 ∨ A = 14 ∨ A = 15) {a : ℕ} (ha : FixC a) : NW s a := by
  refine ⟨fun hm => ?_, fun A hA' i e => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hN a hm
    rcases ha with ha | ha | ⟨A, i, _, rfl⟩
    · omega
    · omega
    · unfold arrAddr at h3; omega
  · have hA'' := hA A hA'
    rcases ha with ha | ha | ⟨A', i', hA', rfl⟩
    · subst e; unfold arrAddr at ha; omega
    · subst e; unfold arrAddr at ha; omega
    · have := ((arrAddr_inj (by omega) (by omega)).1 e).1; omega
section inst
variable {n m k : ℕ} (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ) (ρ : Vertex m k ≃ Fin n)
def P4ok (σ : HState) : Prop := ∀ l < m, σ.arr 11 l = 4 ^ l
def Fz (σ : HState) : Prop := Base ρ σ ∧ CostTabs ρ σ ∧ P4ok (m := m) σ ∧ σ.nat 304 = 3 ^ m
theorem Fz_congr {σ σ' : HState} (h : Fz ρ σ) (hc : ∀ a, FixC a → σ'.nat a = σ.nat a) : Fz ρ σ' := by
  obtain ⟨⟨b0, b1, b2, bR, bL⟩, ⟨c1, c2, c3⟩, p4, h304⟩ := h
  have hA : ∀ A i, (A = 2 ∨ A = 3 ∨ A = 11 ∨ A = 12 ∨ A = 13) → σ'.arr A i = σ.arr A i :=
    fun A i hA => hc _ (Or.inr (Or.inr ⟨A, i, hA, rfl⟩))
  have hs : ∀ a, a < 300 → σ'.nat a = σ.nat a := fun a ha => hc a (Or.inl ha)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [hs 0 (by norm_num), b0]
  · rw [hs 1 (by norm_num), b1]
  · rw [hs 2 (by norm_num), b2]
  · intro r; rw [hA 2 _ (by simp), bR]
  · intro l; rw [hA 3 _ (by simp), bL]
  · intro l hl; rw [hA 13 _ (by simp), c1 l hl]
  · intro l; rw [hA 13 _ (by simp), c2]
  · intro e he; rw [hA 12 _ (by simp), c3 e he]
  · intro l hl; rw [hA 11 _ (by simp), p4 l hl]
  · rw [hc 304 (Or.inr (Or.inl rfl)), h304]
def TabP (σ : HState) (S : (ℕ → ℕ) → Prop) : Prop :=
  ∀ V, Valid m V → 1 ≤ vsum m V → S V → σ.arr 10 (bcode 4 m V) = gS m (csN G w ρ) (vsum m V) V
theorem TabP_congr {σ σ' : HState} {S : (ℕ → ℕ) → Prop} (h : TabP G w ρ σ S)
    (hc : ∀ i, σ'.arr 10 i = σ.arr 10 i) : TabP G w ρ σ' S := by
  intro V h1 h2 h3; rw [hc]; exact h V h1 h2 h3
theorem TabP_mono {σ : HState} {S S' : (ℕ → ℕ) → Prop} (h : TabP G w ρ σ S)
    (hS : ∀ V, S' V → S V) : TabP G w ρ σ S' := fun V h1 h2 h3 => h V h1 h2 (hS V h3)
def Out (a : ℕ) : Prop := a < 300 ∨ a = 304 ∨ 1024 ≤ a
theorem Out_NW {s : Stmt} (hN : ∀ x ∈ wrN s, 300 ≤ x ∧ x ≠ 304 ∧ x < 1024) (hA : wrA s = [])
    {a : ℕ} (ha : Out a) : NW s a := by
  refine ⟨fun hm => ?_, fun A hA' => by simp [hA] at hA'⟩
  have := hN a hm; unfold Out at ha; omega
theorem Out_ne {a x : ℕ} (ha : Out a) (h1 : 300 ≤ x) (h2 : x ≠ 304) (h3 : x < 1024) : a ≠ x := by
  unfold Out at ha; omega
theorem Out_of_FixC {a : ℕ} (h : FixC a) : Out a := by
  rcases h with h | h | ⟨A, i, _, rfl⟩
  · left; exact h
  · right; left; exact h
  · right; right; unfold arrAddr; omega
theorem Out_arr (A i : ℕ) : Out (arrAddr A i) := by right; right; unfold arrAddr; omega
theorem Fz_out {σ σ' : HState} (h : Fz ρ σ) (hc : ∀ a, Out a → σ'.nat a = σ.nat a) : Fz ρ σ' :=
  Fz_congr ρ h (fun a ha => hc a (Out_of_FixC ha))
theorem TabP_out {σ σ' : HState} {S : (ℕ → ℕ) → Prop} (h : TabP G w ρ σ S)
    (hc : ∀ a, Out a → σ'.nat a = σ.nat a) : TabP G w ρ σ' S :=
  TabP_congr G w ρ h (fun i => hc _ (Out_arr 10 i))
theorem sp_gen {ctx : Ctx} {s : Stmt} {Q : HState → Prop} (P : HState → Prop) {σ : HState}
    (hP : P σ) (h : ∀ τ, P τ → Sp ctx s τ Q) : Sp ctx s σ Q := h σ hP
theorem one_le_Mb (n : ℕ) : 1 ≤ Mb n := Nat.one_le_two_pow
theorem pow_nn_le_Bd (n : ℕ) : 2 ^ (n * n) ≤ Bd n := by
  have := mul_pow2_le_Bd (n := n) (c := 1) (by omega); simpa using this
theorem pairCost_wrN : ∀ x ∈ wrN pairCost, 300 ≤ x ∧ x ≠ 304 ∧ x < 1024 := by decide
theorem pairCost_wrA : wrA pairCost = [] := by decide
theorem btcost_wrN : ∀ x ∈ wrN btcost, 300 ≤ x ∧ x ≠ 304 ∧ x < 1024 := by decide
theorem btcost_wrA : wrA btcost = [] := by decide
def BtInv (σ : HState) (s : ℕ) (V : ℕ → ℕ) (τ : HState) : Prop :=
  ∃ V', Valid m V' ∧ vsum m V' = τ.nat 331 ∧ τ.nat 330 = bcode 4 m V' ∧
    trip τ 318 318 319 + costS m (csN G w ρ) (τ.nat 331) V' = costS m (csN G w ρ) s V ∧
    τ.wt 318 + τ.nat 331 ≤ s ∧ τ.nat 318 + τ.nat 331 ≤ s ∧
    τ.nat 319 ≤ (s - τ.nat 331) * 2 ^ (n * n) ∧ τ.nat 331 ≤ s ∧ τ.nat 333 = 0 ∧
    τ.clk + 26 * τ.nat 331 ≤ σ.clk + 6 + 26 * s ∧ (∀ a, Out a → τ.nat a = σ.nat a)
theorem le_sq4 (n : ℕ) : n ≤ n * n + 4 * n + 4 := by nlinarith
theorem btBody_step (σ : HState) (tb s : ℕ) (V : ℕ → ℕ) (hF : Fz ρ σ)
    (hT : TabP G w ρ σ (fun V => vsum m V ≤ tb)) (hstb : s ≤ tb) (hsk : s < k) (τ : HState)
    (hI : BtInv G w ρ σ s V τ) (hc : (Cond.nlt 333 331).eval τ) :
    Sp (ctxOf G w) btBody τ.tick (fun τ' => BtInv G w ρ σ s V τ' ∧ τ'.nat 331 < τ.nat 331) := by
  have hn := n_eq ρ
  have hM : (ctxOf G w).M = Mb n := rfl
  have hW : (ctxOf G w).W = Wb n := rfl
  have hpow := pow_nn_le_Bd n
  have hsq := le_sq4 n
  obtain ⟨V', hV', hvs, h330, hacc, hwt, h318, h319, h331, h333, hclk, hout⟩ := hI
  simp only [Cond.eval, h333] at hc
  have hFz : Fz ρ τ := Fz_out ρ hF hout
  have hTb : TabP G w ρ τ (fun V => vsum m V ≤ tb) := TabP_out G w ρ hT hout
  obtain ⟨⟨b0, b1, b2, bR, bL⟩, hCT, p4, h304⟩ := hFz
  obtain ⟨r', hr'⟩ : ∃ r', τ.nat 331 = r' + 1 := ⟨τ.nat 331 - 1, by omega⟩
  have hpos : 1 ≤ vsum m V' := by omega
  obtain ⟨hgm, hg1, -⟩ := sel_spec m (csN G w ρ) (costS m (csN G w ρ) r') V' r'
    (exists_pos_of_vsum hpos)
  set g := sel m (csN G w ρ) (costS m (csN G w ρ) r') V' r' with hg
  have hgS : gS m (csN G w ρ) (r' + 1) V' = g := by simp [gS, hg]
  have hTg : τ.nat (arrAddr 10 (τ.nat 330)) = g := by
    have := hTb V' hV' hpos (by omega); simp only [arr_def] at this
    rw [h330, this, hvs, hr', hgS]
  have hr'k : r' < k := by omega
  unfold btBody
  refine sp_seq (sp_nsubi (by norm_num) (by norm_num) (by rw [hM]; exact one_le_Mb n) ?_)
  refine sp_seq (sp_nget (by norm_num) (by norm_num) (by norm_num) ?_)
  refine sp_seq (sp_ncopy (by norm_num) (by norm_num) ?_)
  refine sp_seq (sp_ncopy (by norm_num) (by norm_num) ?_)
  refine sp_gen (fun τ1 => τ1.nat 332 = g ∧ τ1.nat 340 = g ∧ τ1.nat 341 = r' ∧ τ1.nat 331 = r' ∧
    τ1.nat 330 = τ.nat 330 ∧ τ1.nat 318 = τ.nat 318 ∧ τ1.nat 319 = τ.nat 319 ∧
    τ1.nat 333 = 0 ∧ τ1.reg 318 = τ.reg 318 ∧ τ1.wt 318 = τ.wt 318 ∧ τ1.clk = τ.clk + 5 ∧
    ∀ a, Out a → τ1.nat a = τ.nat a) ?_ ?_
  · refine ⟨by simp [arrAddr_ne_small', hTg], by simp [arrAddr_ne_small', hTg], by simp [hr'], by simp [hr'], by simp, by simp,
      by simp, by simp [h333], by simp, by simp, by simp, ?_⟩
    intro a ha
    simp [Out_ne ha (x := 331) (by norm_num) (by norm_num) (by norm_num),
      Out_ne ha (x := 332) (by norm_num) (by norm_num) (by norm_num),
      Out_ne ha (x := 340) (by norm_num) (by norm_num) (by norm_num),
      Out_ne ha (x := 341) (by norm_num) (by norm_num) (by norm_num)]
  rintro τ1 ⟨e332, e340, e341, e331, e330, e318, e319, e333, er318, ew318, eclk, eout⟩
  have eB : Base ρ τ1 := by
    refine ⟨?_, ?_, ?_, fun r => ?_, fun l => ?_⟩
    · rw [eout 0 (by left; norm_num), b0]
    · rw [eout 1 (by left; norm_num), b1]
    · rw [eout 2 (by left; norm_num), b2]
    · simp only [arr_def] at bR ⊢; rw [eout _ (Out_arr _ _), bR]
    · simp only [arr_def] at bL ⊢; rw [eout _ (Out_arr _ _), bL]
  have eCT : CostTabs ρ τ1 := by
    obtain ⟨c1, c2, c3⟩ := hCT
    simp only [CostTabs, arr_def] at c1 c2 c3 ⊢
    exact ⟨fun l hl => by rw [eout _ (Out_arr _ _), c1 l hl], fun l => by rw [eout _ (Out_arr _ _), c2],
      fun e he => by rw [eout _ (Out_arr _ _), c3 e he]⟩
  refine sp_seq (Sp.mono (Sp.frame (pairCost_spec G w ρ τ1 g r' hgm hr'k e340 e341 eB eCT)) ?_)
  rintro σp ⟨⟨hpc, hpw, hp320, hp321, hpclk⟩, hpN, hpR, -⟩
  have hpN' : ∀ a, a < 1024 → a ∉ wrN pairCost → σp.nat a = τ1.nat a :=
    fun a ha hm => hpN a (NW_small ha hm)
  have hpout : ∀ a, Out a → σp.nat a = τ1.nat a := fun a ha => hpN a (Out_NW pairCost_wrN pairCost_wrA ha)
  have p318 := hpN' 318 (by norm_num) (by decide)
  have p319 := hpN' 319 (by norm_num) (by decide)
  have p330 := hpN' 330 (by norm_num) (by decide)
  have p331 := hpN' 331 (by norm_num) (by decide)
  have p333 := hpN' 333 (by norm_num) (by decide)
  have p332 := hpN' 332 (by norm_num) (by decide)
  have pr318 := hpR 318 (by decide)
  have h4g : σp.nat (arrAddr 11 g) = 4 ^ g := by
    have := p4 g hgm; simp only [arr_def] at this
    rw [hpout _ (Out_arr _ _), eout _ (Out_arr _ _), this]
  have hsn : s ≤ n := by omega
  refine sp_seq (sp_nadd (by norm_num) (by norm_num) (by norm_num) ?_ ?_)
  · rw [hM, p318, e318]
    exact add_le_Mb (small_le_Bd (by omega)) (small_le_Bd (by omega))
  refine sp_seq (sp_radd (by norm_num) (by norm_num) (by norm_num) ?_ ?_)
  · simp only [setN_wt, tick_wt]
    rw [hW, pr318.2, hpw, ew318]; unfold Wb; omega
  refine sp_seq (sp_nadd (by norm_num) (by norm_num) (by norm_num) ?_ ?_)
  · simp only [setR_nat, tick_nat, setN_nat]
    rw [hM, p319, e319]
    simp only [show (319 : ℕ) = 318 ↔ False by decide, if_false]
    apply add_le_Mb _ (le_trans hp321 hpow)
    calc τ.nat 319 ≤ (s - τ.nat 331) * 2 ^ (n * n) := h319
      _ ≤ (n + 2) * 2 ^ (n * n) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ Bd n := mul_pow2_le_Bd le_rfl
  refine sp_seq (sp_nget (by norm_num) (by norm_num) (by norm_num) ?_)
  refine sp_nsub (by norm_num) (by norm_num) (by norm_num) ?_
  have hbc := bcode_dec 4 m V' g hgm hg1
  have hvd := vsum_dec m V' g hgm hg1
  refine ⟨⟨dec V' g, valid_dec hV' g, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp [p331, e331]; omega
  · simp [arrAddr_ne_small', p330, e330, h330, p332, e332, h4g]; omega
  · have hcs := costS_succ m (csN G w ρ) r' V'
    rw [hgS] at hcs
    rw [← hacc, hr', hcs]
    simp only [trip, setN_nat, setN_reg, setR_nat, setR_reg, tick_nat, tick_reg, arrAddr_ne_small']
    simp only [show (318 : ℕ) = 334 ↔ False by decide, show (318 : ℕ) = 330 ↔ False by decide,
      show (318 : ℕ) = 319 ↔ False by decide, show (319 : ℕ) = 334 ↔ False by decide,
      show (319 : ℕ) = 330 ↔ False by decide, show (331 : ℕ) = 334 ↔ False by decide,
      show (331 : ℕ) = 330 ↔ False by decide, show (331 : ℕ) = 319 ↔ False by decide,
      show (331 : ℕ) = 318 ↔ False by decide, if_false, if_true, p318, p319, p331, e318, e319,
      e331, pr318.1, er318]
    rw [← hpc]
    simp only [Prod.mk_add_mk, Prod.ext_iff]
    push_cast
    refine ⟨?_, ?_, ?_⟩ <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring
  · simp [p331, e331, pr318.2, hpw, ew318]; omega
  · simp [p331, e331, p318, e318]; omega
  · simp [p331, e331, p319, e319]
    calc τ.nat 319 + σp.nat 321 ≤ (s - τ.nat 331) * 2 ^ (n * n) + 2 ^ (n * n) := by omega
      _ = (s - r') * 2 ^ (n * n) := by
        rw [hr', show s - r' = (s - (r' + 1)) + 1 by omega, add_mul, one_mul]
  · simp [p331, e331]; omega
  · simp [p333, e333]
  · simp [p331, e331, hpclk, eclk]; omega
  · intro a ha
    simp [Out_ne ha (x := 330) (by norm_num) (by norm_num) (by norm_num),
      Out_ne ha (x := 318) (by norm_num) (by norm_num) (by norm_num),
      Out_ne ha (x := 319) (by norm_num) (by norm_num) (by norm_num),
      Out_ne ha (x := 334) (by norm_num) (by norm_num) (by norm_num), hpout a ha, eout a ha, hout a ha]
  · simp [p331, e331]; omega
theorem btcost_spec (σ : HState) (tb s : ℕ) (V : ℕ → ℕ) (hF : Fz ρ σ)
    (hT : TabP G w ρ σ (fun V => vsum m V ≤ tb)) (hV : Valid m V) (hs : vsum m V = s) (hstb : s ≤ tb)
    (hsk : s < k) (h317 : σ.nat 317 = bcode 4 m V) (h324 : σ.nat 324 = s) :
    Sp (ctxOf G w) btcost σ (fun σ' =>
      trip σ' 318 318 319 = costS m (csN G w ρ) s V ∧ σ'.wt 318 ≤ s ∧ σ'.nat 318 ≤ s ∧
      σ'.nat 319 ≤ s * 2 ^ (n * n) ∧ σ'.clk ≤ σ.clk + 7 + 26 * s) := by
  have hn := n_eq ρ
  have hM : (ctxOf G w).M = Mb n := rfl
  have hW : (ctxOf G w).W = Wb n := rfl
  have hpow := pow_nn_le_Bd n
  unfold btcost
  refine sp_seq (sp_nconst (by norm_num) (by simp [hM]) ?_)
  refine sp_seq (sp_nconst (by norm_num) (by simp [hM]) ?_)
  refine sp_seq (sp_rzero (by norm_num) ?_)
  refine sp_seq (sp_ncopy (by norm_num) (by norm_num) ?_)
  refine sp_seq (sp_ncopy (by norm_num) (by norm_num) ?_)
  refine sp_seq (sp_nconst (by norm_num) (by simp [hM]) ?_)
  refine sp_gen (fun τ => τ.nat 318 = 0 ∧ τ.nat 319 = 0 ∧ τ.reg 318 = 0 ∧ τ.wt 318 = 0 ∧
    τ.nat 330 = bcode 4 m V ∧ τ.nat 331 = s ∧ τ.nat 333 = 0 ∧ τ.clk = σ.clk + 6 ∧
    ∀ a, Out a → τ.nat a = σ.nat a) ?_ ?_
  · refine ⟨by simp, by simp, by simp, by simp, by simp [h317], by simp [h324], by simp, by simp, ?_⟩
    intro a ha
    simp [Out_ne ha (x := 318) (by norm_num) (by norm_num) (by norm_num),
      Out_ne ha (x := 319) (by norm_num) (by norm_num) (by norm_num),
      Out_ne ha (x := 330) (by norm_num) (by norm_num) (by norm_num),
      Out_ne ha (x := 331) (by norm_num) (by norm_num) (by norm_num),
      Out_ne ha (x := 333) (by norm_num) (by norm_num) (by norm_num)]
  rintro σ0 ⟨i318, i319, ir318, iw318, i330, i331, i333, iclk, iout⟩
  refine sp_loop (BtInv G w ρ σ s V) (fun τ => τ.nat 331) (by simp [Cond.wf]) ?_ ?_ ?_
  · refine ⟨V, hV, by rw [i331, hs], i330, ?_, by omega, by omega, by simp [i319, i331], by omega,
      i333, by omega, iout⟩
    rw [i331]; simp [trip, i318, i319, ir318]
  · exact fun τ hI hc => btBody_step G w ρ σ tb s V hF hT hstb hsk τ hI hc
  · rintro τ ⟨V', hV', hvs, h330, hacc, hwt, h318, h319, h331, h333, hclk, hout⟩ hc
    simp only [Cond.eval, h333, not_lt, Nat.le_zero] at hc
    rw [hc] at hacc hwt h318 h319 hclk
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa [trip, costS] using hacc
    · simp; omega
    · simp; omega
    · simpa using h319
    · simp; omega
end inst
end
end PTSP.P3

end
section
namespace PTSP.P3
open ProportionalTSP.Exact PTSP HState Stmt
open scoped Classical
noncomputable section
def UpdPost (τ τ' : HState) (b : Prop) : Prop :=
  (b → trip τ' 312 312 313 = trip τ 322 322 323 ∧ τ'.nat 314 = τ.nat 310 ∧ τ'.nat 311 = 1) ∧
  (¬ b → trip τ' 312 312 313 = trip τ 312 312 313 ∧ τ'.nat 314 = τ.nat 314 ∧ τ'.nat 311 = τ.nat 311) ∧
  (∀ a, a ≠ 311 → a ≠ 312 → a ≠ 313 → a ≠ 314 → τ'.nat a = τ.nat a) ∧ τ'.clk ≤ τ.clk + 11
theorem upd_spec {ctx : Ctx} (hM : 1 ≤ ctx.M) (τ0 τ : HState) (hnat : τ.nat = τ0.nat)
    (hreg : τ.reg = τ0.reg) (hclk : τ.clk ≤ τ0.clk + 6) (b : Prop) (hb : b) :
    Sp ctx upd τ (fun τ' => UpdPost τ0 τ' b) := by
  unfold upd
  refine sp_seq (sp_ncopy (by norm_num) (by norm_num) ?_)
  refine sp_seq (sp_rcopy (by norm_num) (by norm_num) ?_)
  refine sp_seq (sp_ncopy (by norm_num) (by norm_num) ?_)
  refine sp_seq (sp_ncopy (by norm_num) (by norm_num) ?_)
  refine sp_nconst (by norm_num) hM ?_
  refine ⟨fun _ => ⟨?_, ?_, ?_⟩, fun h => absurd hb h, ?_, ?_⟩
  · simp [trip, hnat, hreg]
  · simp [hnat]
  · simp
  · intro a h1 h2 h3 h4; simp [h1, h2, h3, h4, hnat]
  · simp; omega
theorem skip_upd {ctx : Ctx} (τ0 τ : HState) (hnat : τ.nat = τ0.nat)
    (hreg : τ.reg = τ0.reg) (hclk : τ.clk ≤ τ0.clk + 10) (b : Prop) (hb : ¬ b) :
    Sp ctx skip τ (fun τ' => UpdPost τ0 τ' b) := by
  refine sp_skip ⟨fun h => absurd h hb, fun _ => ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · simp [trip, hnat, hreg]
  · simp [hnat]
  · simp [hnat]
  · intro a _ _ _ _; simp [hnat]
  · omega
theorem lexUpd_spec {ctx : Ctx} (hM : 1 ≤ ctx.M) (τ : HState) :
    Sp ctx lexUpd τ (fun τ' => UpdPost τ τ' (¬ lexLE (trip τ 312 312 313) (trip τ 322 322 323))) := by
  unfold lexUpd
  have L : lexLE (trip τ 312 312 313) (trip τ 322 322 323) ↔
      (τ.nat 312 < τ.nat 322 ∨ (τ.nat 312 = τ.nat 322 ∧ (τ.reg 312 < τ.reg 322 ∨
        (τ.reg 312 = τ.reg 322 ∧ τ.nat 313 ≤ τ.nat 323)))) := by
    simp only [lexLE, trip, Nat.cast_lt, Nat.cast_inj, Nat.cast_le]
  refine sp_ite (by simp [Cond.wf]) (fun h => upd_spec hM τ τ.tick rfl rfl (by simp) _ ?_) (fun h => ?_)
  · simp only [Cond.eval] at h; rw [L]; omega
  simp only [Cond.eval, not_lt] at h
  refine sp_ite (by simp [Cond.wf]) (fun h' => skip_upd τ τ.tick.tick rfl rfl (by simp) _ ?_) (fun h' => ?_)
  · simp only [Cond.eval, tick_nat] at h'; rw [L, not_not]; omega
  simp only [Cond.eval, not_lt, tick_nat] at h'
  have he : τ.nat 312 = τ.nat 322 := by omega
  refine sp_ite (by simp [Cond.wf]) (fun h' => upd_spec hM τ τ.tick.tick.tick rfl rfl (by simp) _ ?_) (fun h' => ?_)
  · simp only [Cond.eval, tick_reg] at h'; rw [L]; intro hc
    rcases hc with hc | ⟨-, hc | ⟨hc, -⟩⟩
    · omega
    · linarith
    · linarith
  simp only [Cond.eval, not_lt, tick_reg] at h'
  refine sp_ite (by simp [Cond.wf]) (fun h'' => skip_upd τ τ.tick.tick.tick.tick rfl rfl (by simp) _ ?_) (fun h'' => ?_)
  · simp only [Cond.eval, tick_reg] at h''; rw [L, not_not]; right; exact ⟨he, Or.inl h''⟩
  simp only [Cond.eval, not_lt, tick_reg] at h''
  have hr : τ.reg 312 = τ.reg 322 := le_antisymm h'' h' |>.symm
  refine sp_ite (by simp [Cond.wf]) (fun h3 => upd_spec hM τ τ.tick.tick.tick.tick.tick rfl rfl (by simp) _ ?_)
    (fun h3 => skip_upd τ τ.tick.tick.tick.tick.tick rfl rfl (by simp) _ ?_)
  · simp only [Cond.eval, tick_nat] at h3; rw [L]; intro hc
    rcases hc with hc | ⟨-, hc | ⟨-, hc⟩⟩
    · omega
    · rw [hr] at hc; exact lt_irrefl _ hc
    · omega
  · simp only [Cond.eval, not_lt, tick_nat] at h3; rw [L, not_not]; right; exact ⟨he, Or.inr ⟨hr, h3⟩⟩
def Sel (τ : HState) : Option (ℕ × SymbolicCost) → Prop
  | none => τ.nat 311 = 0
  | some (l', y) => τ.nat 311 = 1 ∧ τ.nat 314 = l' ∧ trip τ 312 312 313 = y
theorem candBody_wrN : ∀ x ∈ wrN candBody, 300 ≤ x ∧ x ≠ 304 ∧ x < 1024 := by decide
theorem candBody_wrA : wrA candBody = [] := by decide
section inst
variable {n m k : ℕ} (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ) (ρ : Vertex m k ≃ Fin n)
theorem candBody_spec (τ : HState) (t l : ℕ) (D : ℕ → ℕ) (acc : Option (ℕ × SymbolicCost))
    (hF : Fz ρ τ) (hT : TabP G w ρ τ (fun V => vsum m V ≤ t - 1)) (hD : Valid m D)
    (hDs : vsum m D = t) (ht1 : 1 ≤ t) (htk : t ≤ k) (hl : l < m) (hDl : 1 ≤ D l)
    (h310 : τ.nat 310 = l) (h307 : τ.nat 307 = bcode 4 m D) (h324 : τ.nat 324 = t - 1)
    (h303 : τ.nat 303 = 0) (hS : Sel τ acc) :
    Sp (ctxOf G w) candBody τ (fun τ' =>
      Sel τ' (selStep (csN G w ρ) (costS m (csN G w ρ) (t - 1)) D (t - 1) acc l) ∧
      τ'.clk ≤ τ.clk + 50 + 26 * t) := by
  have hn := n_eq ρ
  have hM : (ctxOf G w).M = Mb n := rfl
  have hW : (ctxOf G w).W = Wb n := rfl
  have hpow := pow_nn_le_Bd n
  have hsq := le_sq4 n
  have hF' := hF
  obtain ⟨⟨b0, b1, b2, bR, bL⟩, hCT, p4, h304⟩ := hF'
  have h4l : τ.nat (arrAddr 11 l) = 4 ^ l := by have := p4 l hl; simpa using this
  have hbc := bcode_dec 4 m D l hl hDl
  have hvd := vsum_dec m D l hl hDl
  unfold candBody
  refine sp_seq (sp_nget (by norm_num) (by norm_num) (by norm_num) ?_)
  refine sp_seq (sp_nsub (by norm_num) (by norm_num) (by norm_num) ?_)
  refine sp_gen (fun τ1 => τ1.nat 317 = bcode 4 m (dec D l) ∧ τ1.nat 324 = t - 1 ∧
    τ1.nat 310 = l ∧ τ1.nat 303 = 0 ∧ Sel τ1 acc ∧ τ1.clk = τ.clk + 2 ∧
    (∀ a, Out a → τ1.nat a = τ.nat a)) ?_ ?_
  · refine ⟨by simp [arrAddr_ne_small', h307, h310, h4l]; omega, by simp [h324], by simp [h310],
      by simp [h303], ?_, by simp, ?_⟩
    · cases acc with
      | none => simpa [Sel] using hS
      | some p => obtain ⟨l', y⟩ := p; simpa [Sel, trip] using hS
    · intro a ha
      simp [Out_ne ha (x := 316) (by norm_num) (by norm_num) (by norm_num),
        Out_ne ha (x := 317) (by norm_num) (by norm_num) (by norm_num)]
  rintro τ1 ⟨e317, e324, e310, e303, eS, eclk, eout⟩
  have hF1 := Fz_out ρ hF eout
  have hT1 := TabP_out G w ρ hT eout
  refine sp_seq (Sp.mono (Sp.frame (btcost_spec G w ρ τ1 (t - 1) (t - 1) (dec D l) hF1 hT1
    (valid_dec hD l) (by omega) le_rfl (by omega) e317 e324)) ?_)
  rintro σb ⟨⟨bc, bw, b318, b319, bclk⟩, bN, bR, -⟩
  have bN' : ∀ a, a < 1024 → a ∉ wrN btcost → σb.nat a = τ1.nat a :=
    fun a ha hm => bN a (NW_small ha hm)
  have bout : ∀ a, Out a → σb.nat a = τ1.nat a := fun a ha => bN a (Out_NW btcost_wrN btcost_wrA ha)
  have q310 := bN' 310 (by norm_num) (by decide)
  have q324 := bN' 324 (by norm_num) (by decide)
  have q303 := bN' 303 (by norm_num) (by decide)
  have q311 := bN' 311 (by norm_num) (by decide)
  have q312 := bN' 312 (by norm_num) (by decide)
  have q313 := bN' 313 (by norm_num) (by decide)
  have q314 := bN' 314 (by norm_num) (by decide)
  have qr312 := bR 312 (by decide)
  refine sp_seq (sp_ncopy (by norm_num) (by norm_num) ?_)
  refine sp_seq (sp_ncopy (by norm_num) (by norm_num) ?_)
  refine sp_gen (fun τ2 => τ2.nat 340 = l ∧ τ2.nat 341 = t - 1 ∧ τ2.nat 318 = σb.nat 318 ∧
    τ2.nat 319 = σb.nat 319 ∧ τ2.reg = σb.reg ∧ τ2.wt = σb.wt ∧ τ2.clk = σb.clk + 2 ∧
    (∀ a, a ≠ 340 → a ≠ 341 → τ2.nat a = σb.nat a)) ?_ ?_
  · refine ⟨by simp [q310, e310], by simp [q324, e324], by simp, by simp, by simp, by simp, by simp, ?_⟩
    intro a h1 h2; simp [h1, h2]
  rintro τ2 ⟨f340, f341, f318, f319, freg, fwt, fclk, fother⟩
  have fout : ∀ a, Out a → τ2.nat a = τ.nat a := fun a ha => by
    rw [fother a (Out_ne ha (by norm_num) (by norm_num) (by norm_num))
      (Out_ne ha (by norm_num) (by norm_num) (by norm_num)), bout a ha, eout a ha]
  have hF2 := Fz_out ρ hF fout
  obtain ⟨hB2, hCT2, -, -⟩ := hF2
  refine sp_seq (Sp.mono (Sp.frame (pairCost_spec G w ρ τ2 l (t - 1) hl (by omega) f340 f341 hB2 hCT2)) ?_)
  rintro σp ⟨⟨pc, pw, p320, p321, pclk⟩, pN, pR, -⟩
  have pN' : ∀ a, a < 1024 → a ∉ wrN pairCost → σp.nat a = τ2.nat a :=
    fun a ha hm => pN a (NW_small ha hm)
  have r318 := pN' 318 (by norm_num) (by decide)
  have r319 := pN' 319 (by norm_num) (by decide)
  have r310 := pN' 310 (by norm_num) (by decide)
  have r303 := pN' 303 (by norm_num) (by decide)
  have r311 := pN' 311 (by norm_num) (by decide)
  have r312 := pN' 312 (by norm_num) (by decide)
  have r313 := pN' 313 (by norm_num) (by decide)
  have r314 := pN' 314 (by norm_num) (by decide)
  have rr318 := pR 318 (by decide)
  have rr312 := pR 312 (by decide)
  have o311 : σp.nat 311 = τ1.nat 311 := by
    rw [r311, fother 311 (by norm_num) (by norm_num), q311]
  have o312 : σp.nat 312 = τ1.nat 312 := by
    rw [r312, fother 312 (by norm_num) (by norm_num), q312]
  have o313 : σp.nat 313 = τ1.nat 313 := by
    rw [r313, fother 313 (by norm_num) (by norm_num), q313]
  have o314 : σp.nat 314 = τ1.nat 314 := by
    rw [r314, fother 314 (by norm_num) (by norm_num), q314]
  have o310 : σp.nat 310 = l := by
    rw [r310, fother 310 (by norm_num) (by norm_num), q310, e310]
  have o303 : σp.nat 303 = 0 := by
    rw [r303, fother 303 (by norm_num) (by norm_num), q303, e303]
  have or312 : σp.reg 312 = τ1.reg 312 := by rw [rr312.1, freg, qr312.1]
  have hsn : t ≤ n := by omega
  refine sp_seq (sp_nadd (by norm_num) (by norm_num) (by norm_num) ?_ ?_)
  · rw [hM, r318, f318]
    exact add_le_Mb (small_le_Bd (by omega)) (small_le_Bd (by omega))
  refine sp_seq (sp_radd (by norm_num) (by norm_num) (by norm_num) ?_ ?_)
  · simp only [setN_wt, tick_wt]
    rw [hW, rr318.2, pw, fwt]; unfold Wb; omega
  refine sp_seq (sp_nadd (by norm_num) (by norm_num) (by norm_num) ?_ ?_)
  · simp only [setR_nat, tick_nat, setN_nat]
    rw [hM, r319, f319]
    simp only [show (319 : ℕ) = 322 ↔ False by decide, show (321 : ℕ) = 322 ↔ False by decide, if_false]
    apply add_le_Mb _ (le_trans p321 hpow)
    calc σb.nat 319 ≤ (t - 1) * 2 ^ (n * n) := b319
      _ ≤ (n + 2) * 2 ^ (n * n) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ Bd n := mul_pow2_le_Bd le_rfl
  set cand := costS m (csN G w ρ) (t - 1) (dec D l) + csN G w ρ l (t - 1) with hcand
  refine sp_gen (fun τc => trip τc 322 322 323 = cand ∧ trip τc 312 312 313 = trip τ1 312 312 313 ∧
    τc.nat 311 = τ1.nat 311 ∧ τc.nat 314 = τ1.nat 314 ∧ τc.nat 310 = l ∧ τc.nat 303 = 0 ∧
    τc.clk ≤ τ.clk + 38 + 26 * t) ?_ ?_
  · refine ⟨?_, ?_, by simp [o311], by simp [o314], by simp [o310], by simp [o303], ?_⟩
    · rw [hcand, ← bc, ← pc]
      simp only [trip, setN_nat, setN_reg, setR_nat, setR_reg, tick_nat, tick_reg]
      simp only [show (322 : ℕ) = 322 ↔ True by decide, show (323 : ℕ) = 322 ↔ False by decide,
        show (323 : ℕ) = 323 ↔ True by decide, if_true, if_false, r318, r319, f318, f319, rr318.1, freg]
      simp only [Prod.mk_add_mk]; push_cast; rfl
    · simp only [trip, setN_nat, setN_reg, setR_nat, setR_reg, tick_nat, tick_reg]
      simp only [show (312 : ℕ) = 322 ↔ False by decide, show (313 : ℕ) = 322 ↔ False by decide,
        show (312 : ℕ) = 323 ↔ False by decide, show (313 : ℕ) = 323 ↔ False by decide,
        if_false, o312, o313, or312]
    · simp [pclk, fclk]; omega
  rintro τc ⟨c322, c312, c311, c314, c310, c303, cclk⟩
  simp only [selStep, hDl, if_true]
  have hM1 : 1 ≤ (ctxOf G w).M := by rw [hM]; exact one_le_Mb n
  cases acc with
  | none =>
    simp only [Sel] at eS
    refine sp_ite (by simp [Cond.wf]) (fun h => ?_) (fun _ => ?_)
    · simp only [Cond.eval, tick_nat, c311, c303, eS] at h; omega
    · refine Sp.mono (upd_spec hM1 τc τc.tick rfl rfl (by simp) True trivial) ?_
      rintro τ' ⟨hu, -, -, hclk'⟩
      obtain ⟨u1, u2, u3⟩ := hu trivial
      exact ⟨⟨u3, by rw [u2, c310], by rw [u1, c322]⟩, by omega⟩
  | some p =>
    obtain ⟨l', y⟩ := p
    obtain ⟨s311, s314, s312⟩ := eS
    refine sp_ite (by simp [Cond.wf]) (fun _ => ?_) (fun h => ?_)
    · refine Sp.mono (lexUpd_spec hM1 τc.tick) ?_
      rintro τ' ⟨hu, hnu, -, hclk'⟩
      have e1 : trip τc.tick 312 312 313 = y := by rw [← s312, ← c312]; rfl
      have e2 : trip τc.tick 322 322 323 = cand := by rw [← c322]; rfl
      rw [e1, e2] at hu hnu
      show Sel τ' (if ¬ lexLE y cand then some (l, cand) else some (l', y)) ∧
        τ'.clk ≤ τ.clk + 50 + 26 * t
      by_cases hb : ¬ lexLE y cand
      · obtain ⟨u1, u2, u3⟩ := hu hb
        rw [if_pos hb]
        exact ⟨⟨u3, by rw [u2]; simpa using c310, by rw [u1]⟩, by simp at hclk'; omega⟩
      · obtain ⟨u1, u2, u3⟩ := hnu hb
        rw [if_neg hb]
        refine ⟨⟨by rw [u3]; simpa [c311] using s311, by rw [u2]; simpa [c314] using s314, ?_⟩,
          by simp at hclk'; omega⟩
        rw [u1, ← s312, ← c312]
    · simp only [Cond.eval, tick_nat, c311, c303, s311] at h; omega
end inst
end
end PTSP.P3

end
section
namespace PTSP.P3
open ProportionalTSP.Exact PTSP HState Stmt
open scoped Classical
noncomputable section
section inst
variable {n m k : ℕ} (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ) (ρ : Vertex m k ≃ Fin n)
def ProcInv (σ : HState) (t : ℕ) (D : ℕ → ℕ) (τ : HState) : Prop :=
  τ.nat 310 ≤ m ∧ Sel τ (selFold (csN G w ρ) (costS m (csN G w ρ) (t - 1)) D (t - 1) (τ.nat 310)) ∧
  τ.nat 303 = 0 ∧ τ.nat 324 = t - 1 ∧ τ.nat 306 = σ.nat 306 ∧ τ.nat 307 = σ.nat 307 ∧
  τ.nat 308 = σ.nat 308 ∧ τ.nat 309 = σ.nat 309 ∧ (∀ a, Out a → τ.nat a = σ.nat a) ∧
  τ.clk + (60 + 26 * t) * (m - τ.nat 310) ≤ σ.clk + 4 + (60 + 26 * t) * m
theorem procBody_step (σ : HState) (t : ℕ) (D : ℕ → ℕ) (hF : Fz ρ σ)
    (hT : TabP G w ρ σ (fun V => vsum m V ≤ t - 1)) (hD : Valid m D) (hDs : vsum m D = t)
    (ht1 : 1 ≤ t) (htk : t ≤ k) (h307 : σ.nat 307 = bcode 4 m D)
    (hDa : ∀ l < m, σ.arr 14 l = D l) (τ : HState) (hI : ProcInv G w ρ σ t D τ)
    (hc : (Cond.nlt 310 2).eval τ) :
    Sp (ctxOf G w) procBody τ.tick (fun τ' => ProcInv G w ρ σ t D τ' ∧ m - τ'.nat 310 < m - τ.nat 310) := by
  obtain ⟨i310, iS, i303, i324, i306, i307, i308, i309, iout, iclk⟩ := hI
  have hFz := hF
  obtain ⟨⟨b0, b1, b2, bR, bL⟩, -, -, -⟩ := hFz
  simp only [Cond.eval, iout 2 (by left; norm_num), b2] at hc
  set l := τ.nat 310 with hl
  have hM : (ctxOf G w).M = Mb n := rfl
  have hn := n_eq ρ
  have hsq := le_sq4 n
  have hDl : τ.nat (arrAddr 14 l) = D l := by
    rw [iout _ (Out_arr _ _)]; have := hDa l hc; simpa using this
  unfold procBody
  refine sp_seq (sp_nget (by norm_num) (by norm_num) (by norm_num) ?_)
  refine sp_seq ?_
  refine sp_gen (fun τ1 => τ1.nat 315 = D l ∧ τ1.nat 310 = l ∧ τ1.clk = τ.clk + 2 ∧
    τ1.reg = τ.reg ∧ ∀ a, a ≠ 315 → τ1.nat a = τ.nat a) ?_ ?_
  · refine ⟨by simp [← hl, arrAddr_ne_small', hDl], by simp [hl], by simp, by simp,
      fun a ha => by simp [ha]⟩
  rintro τ1 ⟨e315, e310, eclk, ereg, eo⟩
  have eS : Sel τ1 (selFold (csN G w ρ) (costS m (csN G w ρ) (t - 1)) D (t - 1) l) := by
    rcases hsf : selFold (csN G w ρ) (costS m (csN G w ρ) (t - 1)) D (t - 1) l with _ | ⟨l', y⟩
    · rw [hsf] at iS; simp only [Sel] at iS ⊢; rw [eo 311 (by norm_num), iS]
    · rw [hsf] at iS; simp only [Sel, trip] at iS ⊢
      rw [eo 311 (by norm_num), eo 314 (by norm_num), eo 312 (by norm_num), eo 313 (by norm_num), ereg]
      exact iS
  have eout : ∀ a, Out a → τ1.nat a = σ.nat a := fun a ha => by
    rw [eo a (Out_ne ha (by norm_num) (by norm_num) (by norm_num)), iout a ha]
  refine sp_ite (by simp [Cond.wf]) (fun h => ?_) (fun h => ?_)
  · simp only [Cond.eval, tick_nat, eo 303 (by norm_num), i303, e315] at h
    refine Sp.mono (Sp.frame (candBody_spec G w ρ τ1.tick t l D _ (Fz_out ρ hF eout)
      (TabP_out G w ρ hT eout) hD hDs ht1 htk hc h ?_ ?_ ?_ ?_ eS)) ?_
    · simpa using e310
    · simp [eo 307 (by norm_num), i307, h307]
    · simp [eo 324 (by norm_num), i324]
    · simp [eo 303 (by norm_num), i303]
    rintro τ2 ⟨⟨cS, cclk⟩, cN, -, -⟩
    have cN' : ∀ a, a < 1024 → a ∉ wrN candBody → τ2.nat a = τ1.nat a :=
      fun a ha hm => cN a (NW_small ha hm)
    have cout : ∀ a, Out a → τ2.nat a = τ1.nat a := fun a ha => cN a (Out_NW candBody_wrN candBody_wrA ha)
    refine sp_naddi (by norm_num) (by norm_num) ?_ ?_
    · rw [hM, cN' 310 (by norm_num) (by decide), e310]
      exact add_le_Mb (small_le_Bd (by omega)) (small_le_Bd (by omega))
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · simp [cN' 310 (by norm_num) (by decide), e310]; omega
    · simp only [Sel, tick_nat, setN_nat, if_true, cN' 310 (by norm_num) (by decide), e310]
      rw [selFold_succ]
      rcases hs : selStep (csN G w ρ) (costS m (csN G w ρ) (t - 1)) D (t - 1)
        (selFold (csN G w ρ) (costS m (csN G w ρ) (t - 1)) D (t - 1) l) l with _ | ⟨l', y⟩
      · rw [hs] at cS; simpa [Sel] using cS
      · rw [hs] at cS; simpa [Sel, trip] using cS
    · simp [cN' 303 (by norm_num) (by decide), eo 303 (by norm_num), i303]
    · simp [cN' 324 (by norm_num) (by decide), eo 324 (by norm_num), i324]
    · simp [cN' 306 (by norm_num) (by decide), eo 306 (by norm_num), i306]
    · simp [cN' 307 (by norm_num) (by decide), eo 307 (by norm_num), i307]
    · simp [cN' 308 (by norm_num) (by decide), eo 308 (by norm_num), i308]
    · simp [cN' 309 (by norm_num) (by decide), eo 309 (by norm_num), i309]
    · intro a ha
      simp [Out_ne ha (x := 310) (by norm_num) (by norm_num) (by norm_num), cout a ha, eout a ha]
    · simp only [tick_clk, setN_clk, tick_nat, setN_nat, if_true, cN' 310 (by norm_num) (by decide),
        e310]
      simp only [tick_clk] at cclk
      have : m - (l + 1) + 1 = m - l := by omega
      have h2 : (60 + 26 * t) * (m - l) = (60 + 26 * t) * (m - (l + 1)) + (60 + 26 * t) := by
        rw [← this, mul_add, mul_one]
      omega
    · simp [cN' 310 (by norm_num) (by decide), e310]; omega
  · simp only [Cond.eval, tick_nat, eo 303 (by norm_num), i303, e315, not_lt, Nat.le_zero] at h
    refine sp_skip ?_
    refine sp_naddi (by norm_num) (by norm_num) ?_ ?_
    · rw [hM]; simp only [tick_nat, e310]
      exact add_le_Mb (small_le_Bd (by omega)) (small_le_Bd (by omega))
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · simp [e310]; omega
    · simp only [Sel, tick_nat, setN_nat, if_true, e310]
      rw [selFold_succ]
      have hss : selStep (csN G w ρ) (costS m (csN G w ρ) (t - 1)) D (t - 1)
          (selFold (csN G w ρ) (costS m (csN G w ρ) (t - 1)) D (t - 1) l) l =
          selFold (csN G w ρ) (costS m (csN G w ρ) (t - 1)) D (t - 1) l := by
        simp [selStep, h]
      rw [hss]
      rcases hs : selFold (csN G w ρ) (costS m (csN G w ρ) (t - 1)) D (t - 1) l with _ | ⟨l', y⟩
      · rw [hs] at eS; simpa [Sel] using eS
      · rw [hs] at eS; simpa [Sel, trip] using eS
    · simp [eo 303 (by norm_num), i303]
    · simp [eo 324 (by norm_num), i324]
    · simp [eo 306 (by norm_num), i306]
    · simp [eo 307 (by norm_num), i307]
    · simp [eo 308 (by norm_num), i308]
    · simp [eo 309 (by norm_num), i309]
    · intro a ha
      simp [Out_ne ha (x := 310) (by norm_num) (by norm_num) (by norm_num), eout a ha]
    · simp only [tick_clk, setN_clk, tick_nat, setN_nat, if_true, e310, eclk]
      have : m - (l + 1) + 1 = m - l := by omega
      have h2 : (60 + 26 * t) * (m - l) = (60 + 26 * t) * (m - (l + 1)) + (60 + 26 * t) := by
        rw [← this, mul_add, mul_one]
      omega
    · simp [e310]; omega
theorem process_wrN : ∀ x ∈ wrN process, 300 ≤ x ∧ x ≠ 304 ∧ x < 1024 := by decide
theorem process_spec (σ : HState) (t : ℕ) (D : ℕ → ℕ) (hF : Fz ρ σ)
    (hT : TabP G w ρ σ (fun V => vsum m V ≤ t - 1)) (hD : Valid m D) (hDs : vsum m D = t)
    (ht1 : 1 ≤ t) (htk : t ≤ k) (h306 : σ.nat 306 = t) (h307 : σ.nat 307 = bcode 4 m D)
    (hDa : ∀ l < m, σ.arr 14 l = D l) :
    Sp (ctxOf G w) process σ (fun σ' =>
      σ'.arr 10 (bcode 4 m D) = gS m (csN G w ρ) t D ∧
      (∀ a, Out a → a ≠ arrAddr 10 (bcode 4 m D) → σ'.nat a = σ.nat a) ∧
      σ'.nat 306 = σ.nat 306 ∧ σ'.nat 307 = σ.nat 307 ∧ σ'.nat 308 = σ.nat 308 ∧
      σ'.nat 309 = σ.nat 309 ∧ σ'.clk ≤ σ.clk + 6 + (60 + 26 * t) * m) := by
  have hM : (ctxOf G w).M = Mb n := rfl
  have hM1 : 1 ≤ (ctxOf G w).M := by rw [hM]; exact one_le_Mb n
  unfold process
  refine sp_seq (sp_nsubi (by norm_num) (by norm_num) hM1 ?_)
  refine sp_seq (sp_nconst (by norm_num) (by simp) ?_)
  refine sp_seq (sp_nconst (by norm_num) (by simp) ?_)
  refine sp_seq (sp_nconst (by norm_num) (by simp) ?_)
  refine sp_seq (sp_loop (ProcInv G w ρ σ t D) (fun τ => m - τ.nat 310) (by simp [Cond.wf]) ?_
    (fun τ hI hc => procBody_step G w ρ σ t D hF hT hD hDs ht1 htk h307 hDa τ hI hc) ?_)
  · refine ⟨by simp, by simp [selFold, Sel], by simp, by simp [h306], by simp, by simp, by simp,
      by simp, ?_, by simp⟩
    intro a ha
    simp [Out_ne ha (x := 324) (by norm_num) (by norm_num) (by norm_num),
      Out_ne ha (x := 311) (by norm_num) (by norm_num) (by norm_num),
      Out_ne ha (x := 310) (by norm_num) (by norm_num) (by norm_num),
      Out_ne ha (x := 303) (by norm_num) (by norm_num) (by norm_num)]
  rintro τ ⟨i310, iS, i303, i324, i306, i307, i308, i309, iout, iclk⟩ hc
  have hFz := hF
  obtain ⟨⟨b0, b1, b2, bR, bL⟩, -, -, -⟩ := hFz
  simp only [Cond.eval, iout 2 (by left; norm_num), b2, not_lt] at hc
  have hj : τ.nat 310 = m := by omega
  rw [hj] at iS
  have hpos : 1 ≤ vsum m D := by omega
  have hsf := selFold_spec (csN G w ρ) (costS m (csN G w ρ) (t - 1)) D (t - 1) m
  rcases hs : selFold (csN G w ρ) (costS m (csN G w ρ) (t - 1)) D (t - 1) m with _ | ⟨l', y⟩
  · rw [hs] at hsf
    obtain ⟨l, hl, hl1⟩ := exists_pos_of_vsum hpos
    exact absurd hl1 (hsf l hl)
  rw [hs] at iS
  obtain ⟨s311, s314, -⟩ := iS
  have hgS : gS m (csN G w ρ) t D = l' := by
    simp [gS, sel, hs]
  refine sp_nset (by norm_num) (by norm_num) (by norm_num) ?_
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [tick_nat, i307, h307, s314, hgS]
  · intro a ha hne
    simp only [tick_nat, setN_nat, i307, h307, tick_nat]
    rw [if_neg (by simpa using hne)]
    exact iout a ha
  · simp [small_ne_arrAddr, i306]
  · simp [small_ne_arrAddr, i307]
  · simp [small_ne_arrAddr, i308]
  · simp [small_ne_arrAddr, i309]
  · simp only [tick_clk, setN_clk, hj, Nat.sub_self, mul_zero, add_zero] at iclk ⊢; omega
end inst
end
end PTSP.P3

end


