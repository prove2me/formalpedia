-- Prove2me | Definitions.hex_43.hex_af.Def_HRC_AS1
-- name    : HRC_AS1
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T15:56:17.39912+00:00
-- url     : https://prove2.me/theorems/43af785a-c5da-5163-a1bc-9c4b46071901
-- title:
--   Hypergraph recovery library, part AS1 (Assadi–Shah certificate)
-- statement:
--   Part `HRC_AS1` of the Lean library behind the formalization of the main theorem (Theorem 1.1) of *Hypergraph Recovery from Anonymous Projection Streams* (Zhang, Chen, Shen; STOC 2027). The library implements the paper's linear sketches and decoders as explicit, computable algorithms on lists, bits and naturals, and proves their correctness, resource bounds and success probabilities. This file contains only definitions and fully proved lemmas (no axioms, no `sorry`).
--
--   **Component AS (Assadi–Shah certificate).** This part contains modules of a component that, as a whole (possibly spread over several parts), provides the following. The Assadi–Shah vertex-connectivity certificate in its grouped-colouring version: elementary colouring probabilities, tail bounds, the path-preservation Lemma 3.4, the deterministic certificate lemmas (via Menger), and the main certificate theorem by a union bound over pairs and deletion sets.
--
--   Modules contained in this part, in dependency order (each in its own `section`):
--
--   - `Solutions.AS.Defs`: Assadi–Shah vertex-sampling certificate, grouped-colouring version: definitions.
--
--   - `Solutions.AS.Prob`: Generic counting lemmas for uniform coins (`PunctSketch.coinProb`).
--
--   - `Solutions.AS.Tail`: Coin facts on `Fin h` and exponential-moment tail bounds (no Chernoff library needed).
--
--   - `Solutions.AS.Calc`: Exact probabilities of the elementary colouring events (one group = one row `r : Fin n → Fin h` of uniform colours).
--
--   - `Solutions.AS.L34`: Assadi–Shah Lemma 3.4, grouped-colouring version (one fixed pair `u, v`, one fixed deletion set `X`): given `m` internally disjoint `u–v` paths avoiding `X`, with high probability one of them is *preserved*: each of its edges lies in a colour class avoiding …
--
--   - `Solutions.AS.L34b`: Lemma 3.4 (grouped colourings): conditional edge bounds and the main path-preservation bound.
--
--   - `Solutions.AS.CertGraph`: Deterministic graph lemmas for the certificate (AS Claim 3.9 and the bridge argument of Lemma 3.5), and the `IntDisjointPaths` form via Menger.
--
--   - `Solutions.AS.Cert`: Assadi–Shah certificate theorem (grouped colourings): union bound over pairs and deletion sets.
--
--   - `Solutions.AS.Main`: Assadi–Shah vertex-connectivity certificate, grouped colourings.
-- source:
--   Zhang–Chen–Shen, Hypergraph Recovery from Anonymous Projection Streams, STOC 2027 #167, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/167.pdf; Appendix D (Assadi–Shah certificate used for k = 2)

import Mathlib
import Definitions.hex_44.hex_d8.Def_HypRecov_incident
import Definitions.hex_a8.hex_9f.Def_PunctSketch_coinProb
import Theorems.hex_4f.hex_01.Thm_Menger_exists_separator_and_paths_of_not_adj

section
namespace HypRecov.AS
def sampleSet {L n h : ℕ} (ω : Fin L → Fin n → Fin h) (i : Fin L) (c : Fin h) : Finset (Fin n) :=
  Finset.univ.filter (fun a => ω i a = c)
def cert {L n h : ℕ} (forest : Fin L → Fin h → Finset (Fin n) → SimpleGraph (Fin n))
    (ω : Fin L → Fin n → Fin h) : SimpleGraph (Fin n) :=
  ⨆ i, ⨆ c, forest i c (sampleSet ω i c)
def CertGood {n : ℕ} (G C : SimpleGraph (Fin n)) (h : ℕ) : Prop :=
  ∀ u v : Fin n, G.Adj u v → ¬ C.Adj u v → ∀ X : Finset (Fin n), u ∉ X → v ∉ X → X.card < h →
    ∃ p : C.Walk u v, ∀ w ∈ p.support, w ∉ X
def asL (h Z : ℕ) : ℕ := 72 * h * (Nat.log 2 Z + 1)
end HypRecov.AS

end
section
open PunctSketch Finset
namespace HypRecov.AS
noncomputable def avg {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) : ℝ :=
  (∑ ω, f ω) / (Fintype.card Ω : ℝ)
section basic
variable {Ω : Type*} [Fintype Ω]
lemma coinProb_eq_avg (A : Ω → Prop) [DecidablePred A] :
    coinProb A = avg (fun ω => if A ω then (1 : ℝ) else 0) := by
  unfold coinProb avg
  rw [Finset.sum_boole]
  congr
lemma coinProb_eq_card (A : Ω → Prop) [DecidablePred A] :
    coinProb A = ((Finset.univ.filter A).card : ℝ) / (Fintype.card Ω : ℝ) := by
  unfold coinProb; congr
lemma coinProb_nonneg (A : Ω → Prop) : 0 ≤ coinProb A := by
  unfold coinProb; positivity
lemma coinProb_le_one (A : Ω → Prop) : coinProb A ≤ 1 := by
  classical
  unfold coinProb
  rcases Nat.eq_zero_or_pos (Fintype.card Ω) with h | h
  · simp [h]
  · have hc : (0:ℝ) < Fintype.card Ω := Nat.cast_pos.mpr h
    rw [div_le_one hc]
    have : (Finset.univ.filter A).card ≤ Fintype.card Ω :=
      (Finset.card_filter_le _ _).trans (le_of_eq Finset.card_univ)
    exact_mod_cast this
lemma coinProb_mono {A B : Ω → Prop} (hAB : ∀ ω, A ω → B ω) : coinProb A ≤ coinProb B := by
  classical
  unfold coinProb
  apply div_le_div_of_nonneg_right _ (by positivity)
  have : (Finset.univ.filter A).card ≤ (Finset.univ.filter B).card :=
    Finset.card_le_card (fun ω hω => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢; exact hAB ω hω)
  exact_mod_cast this
lemma coinProb_congr {A B : Ω → Prop} (hAB : ∀ ω, A ω ↔ B ω) : coinProb A = coinProb B :=
  le_antisymm (coinProb_mono fun ω => (hAB ω).1) (coinProb_mono fun ω => (hAB ω).2)
lemma coinProb_false : coinProb (fun _ : Ω => False) = 0 := by
  unfold coinProb; simp
lemma coinProb_true [Nonempty Ω] : coinProb (fun _ : Ω => True) = 1 := by
  classical
  rw [coinProb_eq_card, Finset.filter_true_of_mem (fun _ _ => trivial), Finset.card_univ]
  exact div_self (by exact_mod_cast Fintype.card_ne_zero)
lemma coinProb_or_le (A B : Ω → Prop) :
    coinProb (fun ω => A ω ∨ B ω) ≤ coinProb A + coinProb B := by
  classical
  rw [coinProb_eq_card, coinProb_eq_card A, coinProb_eq_card B, ← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have : (Finset.univ.filter (fun ω => A ω ∨ B ω)).card ≤
      (Finset.univ.filter A ∪ Finset.univ.filter B).card :=
    Finset.card_le_card (fun ω => by simp)
  exact_mod_cast this.trans (Finset.card_union_le _ _)
lemma coinProb_not [Nonempty Ω] (A : Ω → Prop) : coinProb (fun ω => ¬ A ω) = 1 - coinProb A := by
  classical
  rw [coinProb_eq_card, coinProb_eq_card A]
  have hc : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hc.ne']
  have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset Ω)) A
  rw [Finset.card_univ] at this
  rw [add_comm]
  exact_mod_cast this
lemma coinProb_exists_finset_le {κ : Type*} (s : Finset κ) (A : κ → Ω → Prop) :
    coinProb (fun ω => ∃ k ∈ s, A k ω) ≤ ∑ k ∈ s, coinProb (A k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coinProb_false]
  | insert k s hk ih =>
    rw [Finset.sum_insert hk]
    calc coinProb (fun ω => ∃ k' ∈ insert k s, A k' ω)
        ≤ coinProb (fun ω => A k ω ∨ ∃ k' ∈ s, A k' ω) :=
          coinProb_mono (fun ω h => by simpa using h)
      _ ≤ _ := (coinProb_or_le _ _).trans (by linarith)
lemma coinProb_exists_list_le {κ : Type*} (l : List κ) (A : κ → Ω → Prop) (b : ℝ)
    (hb : ∀ k ∈ l, coinProb (A k) ≤ b) :
    coinProb (fun ω => ∃ k ∈ l, A k ω) ≤ l.length * b := by
  induction l with
  | nil => simp [coinProb_false]
  | cons k l ih =>
    have h1 := hb k (by simp)
    have h2 := ih (fun k' hk' => hb k' (by simp [hk']))
    calc coinProb (fun ω => ∃ k' ∈ k :: l, A k' ω)
        ≤ coinProb (fun ω => A k ω ∨ ∃ k' ∈ l, A k' ω) :=
          coinProb_mono (fun ω h => by simpa using h)
      _ ≤ _ := by
        have e : ((k :: l).length : ℝ) * b = l.length * b + b := by simp; ring
        rw [e]; exact (coinProb_or_le _ _).trans (by linarith)
lemma coinProb_equiv {Ω' : Type*} [Fintype Ω'] (e : Ω ≃ Ω') (A : Ω' → Prop) :
    coinProb (fun ω => A (e ω)) = coinProb A := by
  classical
  unfold coinProb
  rw [Fintype.card_congr e]
  congr 2
  apply Finset.card_bij (fun ω _ => e ω)
  · intro ω hω; simpa using hω
  · intro a _ b _ h; exact e.injective h
  · intro b hb; exact ⟨e.symm b, by simpa using hb, by simp⟩
lemma coinProb_le_avg (A : Ω → Prop) (f : Ω → ℝ) (hf0 : ∀ ω, 0 ≤ f ω)
    (hf1 : ∀ ω, A ω → 1 ≤ f ω) : coinProb A ≤ avg f := by
  classical
  rw [coinProb_eq_avg]
  unfold avg
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro ω _
  split_ifs with h
  · exact hf1 ω h
  · exact hf0 ω
lemma avg_const [Nonempty Ω] (c : ℝ) : avg (fun _ : Ω => c) = c := by
  unfold avg
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [show (Fintype.card Ω : ℝ) ≠ 0 by exact_mod_cast Fintype.card_ne_zero]
lemma avg_mul_const (f : Ω → ℝ) (c : ℝ) : avg (fun ω => c * f ω) = c * avg f := by
  unfold avg; rw [← Finset.mul_sum]; ring
lemma avg_add (f g : Ω → ℝ) : avg (fun ω => f ω + g ω) = avg f + avg g := by
  unfold avg; rw [Finset.sum_add_distrib]; ring
lemma avg_mono {f g : Ω → ℝ} (h : ∀ ω, f ω ≤ g ω) : avg f ≤ avg g := by
  unfold avg
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ => h ω) (by positivity)
lemma avg_ite [Nonempty Ω] (A : Ω → Prop) [DecidablePred A] (a b : ℝ) :
    avg (fun ω => if A ω then a else b) = a * coinProb A + b * (1 - coinProb A) := by
  rw [← coinProb_not, coinProb_eq_avg, coinProb_eq_avg, ← avg_mul_const, ← avg_mul_const,
    ← avg_add]
  congr 1; funext ω; split_ifs <;> simp
lemma avg_sum {κ : Type*} (s : Finset κ) (f : κ → Ω → ℝ) :
    avg (fun ω => ∑ k ∈ s, f k ω) = ∑ k ∈ s, avg (f k) := by
  unfold avg; rw [Finset.sum_comm, Finset.sum_div]
lemma coinProb_or_eq (A B : Ω → Prop) (hd : ∀ ω, A ω → ¬ B ω) :
    coinProb (fun ω => A ω ∨ B ω) = coinProb A + coinProb B := by
  classical
  rw [coinProb_eq_avg, coinProb_eq_avg A, coinProb_eq_avg B, ← avg_add]
  congr 1; funext ω
  by_cases ha : A ω
  · have hb := hd ω ha; simp [ha, hb]
  · by_cases hb : B ω <;> simp [ha, hb]
lemma coinProb_exists_disjoint {κ : Type*} [DecidableEq κ] (s : Finset κ) (A : κ → Ω → Prop)
    (hd : ∀ k ∈ s, ∀ k' ∈ s, k ≠ k' → ∀ ω, A k ω → ¬ A k' ω) :
    coinProb (fun ω => ∃ k ∈ s, A k ω) = ∑ k ∈ s, coinProb (A k) := by
  induction s using Finset.induction_on with
  | empty => simp [coinProb_false]
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, ← ih (fun a ha b hb hab => hd a (Finset.mem_insert_of_mem ha) b
      (Finset.mem_insert_of_mem hb) hab), ← coinProb_or_eq]
    · exact coinProb_congr (fun ω => by simp)
    · rintro ω h1 ⟨k', hk', h2⟩
      exact hd k (Finset.mem_insert_self _ _) k' (Finset.mem_insert_of_mem hk')
        (fun h => hk (h ▸ hk')) ω h1 h2
end basic
section pi
variable {κ : Type*} [Fintype κ] [DecidableEq κ] {β : κ → Type*} [∀ k, Fintype (β k)]
lemma avg_pi_prod (f : ∀ k, β k → ℝ) :
    avg (fun ω : (∀ k, β k) => ∏ k, f k (ω k)) = ∏ k, avg (f k) := by
  unfold avg
  rw [Finset.prod_div_distrib, ← Fintype.prod_sum, Fintype.card_pi]
  push_cast; rfl
lemma coinProb_pi (A : ∀ k, β k → Prop) :
    coinProb (fun ω : (∀ k, β k) => ∀ k, A k (ω k)) = ∏ k, coinProb (A k) := by
  classical
  simp only [coinProb_eq_avg]
  rw [← avg_pi_prod]
  congr 1; funext ω
  by_cases h : ∀ k, A k (ω k)
  · rw [if_pos h]; symm; apply Finset.prod_eq_one; intro k _; rw [if_pos (h k)]
  · rw [if_neg h]; push Not at h; obtain ⟨k, hk⟩ := h
    symm; apply Finset.prod_eq_zero (Finset.mem_univ k); rw [if_neg hk]
end pi
section mix
variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β]
def mix (T : ι → Prop) [DecidablePred T] (σ ω : ι → β) : ι → β := fun i => if T i then σ i else ω i
def Dep (A : (ι → β) → Prop) (p : ι → Prop) : Prop :=
  ∀ ω ω' : ι → β, (∀ i, p i → ω i = ω' i) → (A ω ↔ A ω')
lemma Dep.mono {A : (ι → β) → Prop} {p q : ι → Prop} (h : Dep A p) (hpq : ∀ i, p i → q i) :
    Dep A q := fun ω ω' hw => h ω ω' (fun i hi => hw i (hpq i hi))
lemma coinProb_eq_avg_mix (T : ι → Prop) [DecidablePred T] (A : (ι → β) → Prop) :
    coinProb A = avg (fun σ : ι → β => coinProb (fun ω => A (mix T σ ω))) := by
  classical
  let Φ : (ι → β) × (ι → β) → (ι → β) × (ι → β) := fun p => (mix T p.1 p.2, mix T p.2 p.1)
  have hΦ : Function.Involutive Φ := by
    intro p; ext i <;> simp only [Φ, mix] <;> split_ifs <;> rfl
  have key : ∑ p : (ι → β) × (ι → β), (if A (Φ p).1 then (1 : ℝ) else 0)
      = ∑ p : (ι → β) × (ι → β), (if A p.1 then (1 : ℝ) else 0) :=
    Fintype.sum_equiv hΦ.toPerm _ _ (fun p => rfl)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at key
  simp only [Φ] at key
  simp only [coinProb_eq_avg]
  unfold avg
  rw [← Finset.sum_div, key]
  have hconst : ∀ x : ι → β, ∑ _x1 : ι → β, (if A x then (1:ℝ) else 0)
      = (Fintype.card (ι → β) : ℝ) * (if A x then (1:ℝ) else 0) := fun x => by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp_rw [hconst]
  rw [← Finset.mul_sum]
  rcases eq_or_ne (Fintype.card (ι → β) : ℝ) 0 with hc | hc
  · rw [hc]; simp
  · field_simp
lemma coinProb_le_of_cond (T : ι → Prop) [DecidablePred T] (A : (ι → β) → Prop)
    (Good : (ι → β) → Prop) (q : ℝ) (hq : 0 ≤ q)
    (h : ∀ σ, Good σ → coinProb (fun ω => A (mix T σ ω)) ≤ q) :
    coinProb A ≤ coinProb (fun σ => ¬ Good σ) + q := by
  classical
  rcases isEmpty_or_nonempty (ι → β) with hE | hE
  · unfold coinProb; simp [Fintype.card_eq_zero]; exact hq
  rw [coinProb_eq_avg_mix T A]
  calc avg (fun σ : ι → β => coinProb (fun ω => A (mix T σ ω)))
      ≤ avg (fun σ => if Good σ then q else 1) := by
        apply avg_mono; intro σ; split_ifs with hg
        · exact h σ hg
        · exact coinProb_le_one _
    _ = q * coinProb Good + 1 * (1 - coinProb Good) := avg_ite _ _ _
    _ ≤ _ := by
        rw [coinProb_not]
        have := coinProb_le_one Good; have := coinProb_nonneg Good
        nlinarith
lemma coinProb_and_of_dep (p : ι → Prop) [DecidablePred p] (A B : (ι → β) → Prop)
    (hA : Dep A p) (hB : Dep B (fun i => ¬ p i)) :
    coinProb (fun ω => A ω ∧ B ω) = coinProb A * coinProb B := by
  classical
  rcases isEmpty_or_nonempty (ι → β) with hE | hE
  · unfold coinProb; simp [Fintype.card_eq_zero]
  rw [coinProb_eq_avg_mix p]
  have : ∀ σ : ι → β, coinProb (fun ω => A (mix p σ ω) ∧ B (mix p σ ω))
      = (if A σ then (1:ℝ) else 0) * coinProb B := by
    intro σ
    have hAσ : ∀ ω, A (mix p σ ω) ↔ A σ := fun ω =>
      hA _ _ (fun i hi => by simp [mix, hi])
    have hBω : ∀ ω, B (mix p σ ω) ↔ B ω := fun ω =>
      hB _ _ (fun i hi => by simp [mix, hi])
    by_cases hσ : A σ
    · rw [if_pos hσ, one_mul]; exact coinProb_congr (fun ω => by rw [hAσ, hBω]; simp [hσ])
    · rw [if_neg hσ, zero_mul, ← coinProb_false (Ω := ι → β)]
      exact coinProb_congr (fun ω => by rw [hAσ]; simp [hσ])
  simp_rw [this]
  unfold avg
  rw [← Finset.sum_mul, mul_div_right_comm, coinProb_eq_avg A]
  unfold avg
  rfl
lemma coinProb_forall_of_dep [Nonempty β] {κ : Type*} (s : Finset κ) (W : κ → ι → Prop)
    (E : κ → (ι → β) → Prop) (hE : ∀ k ∈ s, Dep (E k) (W k))
    (hW : ∀ k ∈ s, ∀ k' ∈ s, k ≠ k' → ∀ i, W k i → ¬ W k' i) :
    coinProb (fun ω => ∀ k ∈ s, E k ω) = ∏ k ∈ s, coinProb (E k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coinProb_true]
  | insert k s hk ih =>
    rw [Finset.prod_insert hk]
    have ih' := ih (fun k' hk' => hE k' (Finset.mem_insert_of_mem hk'))
      (fun a ha b hb hab => hW a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb) hab)
    rw [← ih']
    have hdep : Dep (fun ω => ∀ k' ∈ s, E k' ω) (fun i => ¬ W k i) := by
      intro ω ω' hw
      have : ∀ k' ∈ s, (E k' ω ↔ E k' ω') := fun k' hk' =>
        hE k' (Finset.mem_insert_of_mem hk') ω ω' (fun i hi =>
          hw i (hW k' (Finset.mem_insert_of_mem hk') k (Finset.mem_insert_self _ _)
            (fun h => hk (h ▸ hk')) i hi))
      exact ⟨fun h k' hk' => (this k' hk').1 (h k' hk'), fun h k' hk' => (this k' hk').2 (h k' hk')⟩
    rw [← coinProb_and_of_dep (W k) _ _ (hE k (Finset.mem_insert_self _ _)) hdep]
    exact coinProb_congr (fun ω => by simp)
end mix
end HypRecov.AS

end
section
open PunctSketch Finset Real
namespace HypRecov.AS
lemma card_fin_val_zero {h : ℕ} (hh : 0 < h) :
    (Finset.univ.filter (fun x : Fin h => x.val = 0)).card = 1 := by
  rw [Finset.card_eq_one]
  exact ⟨⟨0, hh⟩, by ext x; simp [Fin.ext_iff]⟩
lemma coinProb_fin_zero {h : ℕ} (hh : 0 < h) :
    coinProb (fun x : Fin h => x.val = 0) = 1 / h := by
  rw [coinProb_eq_card, card_fin_val_zero hh, Fintype.card_fin]; simp
lemma coinProb_fin_ne_zero {h : ℕ} (hh : 0 < h) :
    coinProb (fun x : Fin h => x.val ≠ 0) = 1 - 1 / h := by
  have : Nonempty (Fin h) := ⟨⟨0, hh⟩⟩
  rw [coinProb_not, coinProb_fin_zero hh]
lemma prod_ite_exp {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] (c : ℝ) :
    ∏ i, (if P i then exp c else 1) = exp (c * (Finset.univ.filter P).card) := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, ← Real.exp_nat_mul]
  ring_nf
lemma two_le_exp_one : (2 : ℝ) ≤ exp 1 := by
  have := Real.add_one_le_exp (1 : ℝ); linarith
lemma lowerTail {β : Type*} [Fintype β] [Nonempty β] (L : ℕ) (P : β → Prop) [DecidablePred P]
    (t : ℝ) :
    coinProb (fun ω : Fin L → β => ((Finset.univ.filter (fun i => P (ω i))).card : ℝ) < t)
      ≤ exp (t - coinProb P * L / 2) := by
  classical
  set p := coinProb P with hp
  have hp0 : 0 ≤ p := coinProb_nonneg P
  have hp1 : p ≤ 1 := coinProb_le_one P
  let f : (Fin L → β) → ℝ := fun ω => exp t * ∏ i, (if P (ω i) then exp (-1) else 1)
  have hf : ∀ ω : Fin L → β, f ω = exp (t - (Finset.univ.filter (fun i => P (ω i))).card) := by
    intro ω
    simp only [f]
    rw [prod_ite_exp (fun i => P (ω i)) (-1), ← Real.exp_add]; ring_nf
  calc _ ≤ avg f := by
        apply coinProb_le_avg
        · intro ω; rw [hf]; positivity
        · intro ω hω; rw [hf]; apply Real.one_le_exp; linarith
    _ = exp t * (exp (-1) * p + 1 * (1 - p)) ^ L := by
        simp only [f]
        rw [avg_mul_const]
        congr 1
        rw [avg_pi_prod (β := fun _ : Fin L => β) (fun _ b => if P b then exp (-1) else 1)]
        simp only [avg_ite, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← hp]
    _ ≤ exp t * (exp (-(p / 2))) ^ L := by
        have : 0 ≤ exp (-1) := (exp_pos _).le
        gcongr
        have he : exp (-1) ≤ 1 / 2 := by
          rw [Real.exp_neg, inv_eq_one_div]
          exact one_div_le_one_div_of_le (by norm_num) two_le_exp_one
        have := Real.add_one_le_exp (-(p/2))
        have := mul_nonneg hp0 (by linarith : (0:ℝ) ≤ 1/2 - exp (-1))
        nlinarith
    _ = _ := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
end HypRecov.AS
namespace HypRecov.AS
lemma exp_neg_le_one_sub_half {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) : exp (-y) ≤ 1 - y / 2 := by
  have hc := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ (-1)) (by linarith : 0 ≤ 1 - y) h0
    (by ring : (1 - y) + y = 1)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hc
  have he : exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) two_le_exp_one
  have : y * -1 = -y := by ring
  rw [this] at hc
  nlinarith
lemma lowerTailSum {β : Type*} [Fintype β] [Nonempty β] (L : ℕ) (f : β → ℝ)
    (hf0 : ∀ b, 0 ≤ f b) (hf1 : ∀ b, f b ≤ 1) (t : ℝ) :
    coinProb (fun ω : Fin L → β => ∑ i, f (ω i) < t) ≤ exp (t - avg f * L / 2) := by
  let F : (Fin L → β) → ℝ := fun ω => exp t * ∏ i, exp (-f (ω i))
  have hF : ∀ ω : Fin L → β, F ω = exp (t - ∑ i, f (ω i)) := by
    intro ω
    simp only [F]
    rw [← Real.exp_sum, ← Real.exp_add, Finset.sum_neg_distrib]; ring_nf
  have hA : avg (fun b => exp (-f b)) ≤ exp (-(avg f / 2)) := by
    calc avg (fun b => exp (-f b)) ≤ avg (fun b => 1 + (-1/2) * f b) :=
          avg_mono (fun b => by have := exp_neg_le_one_sub_half (hf0 b) (hf1 b); linarith)
      _ = 1 + -(avg f / 2) := by rw [avg_add, avg_const, avg_mul_const]; ring
      _ ≤ _ := by have := Real.add_one_le_exp (-(avg f / 2)); linarith
  have hA0 : 0 ≤ avg (fun b => exp (-f b)) := by
    unfold avg; apply div_nonneg _ (by positivity); apply Finset.sum_nonneg
    intro b _; positivity
  calc _ ≤ avg F := by
        apply coinProb_le_avg
        · intro ω; rw [hF]; positivity
        · intro ω hω; rw [hF]; apply Real.one_le_exp; linarith
    _ = exp t * avg (fun b => exp (-f b)) ^ L := by
        simp only [F]
        rw [avg_mul_const]
        congr 1
        rw [avg_pi_prod (β := fun _ : Fin L => β) (fun _ b => exp (-f b))]
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ exp t * exp (-(avg f / 2)) ^ L := by gcongr
    _ = _ := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
end HypRecov.AS

end
section
open PunctSketch Finset Real
namespace HypRecov.AS
lemma prod_ite_mem_const {α : Type*} [Fintype α] [DecidableEq α] (s : Finset α) (c : ℝ) :
    ∏ a : α, (if a ∈ s then c else 1) = c ^ s.card := by
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
lemma coinProb_imp {Ω : Type*} [Fintype Ω] [Nonempty Ω] (P : Prop) [Decidable P] (Q : Ω → Prop) :
    coinProb (fun ω => P → Q ω) = if P then coinProb Q else 1 := by
  split_ifs with hP
  · exact coinProb_congr (fun ω => by simp [hP])
  · rw [← coinProb_true (Ω := Ω)]; exact coinProb_congr (fun ω => by simp [hP])
lemma coinProb_fin_eq {h : ℕ} (c : Fin h) : coinProb (fun x : Fin h => x = c) = 1 / h := by
  rw [coinProb_eq_card, Fintype.card_fin]
  have : (Finset.univ.filter (fun x : Fin h => x = c)).card = 1 := by
    rw [Finset.card_eq_one]; exact ⟨c, by ext x; simp⟩
  rw [this]; simp
lemma coinProb_fin_ne {h : ℕ} (c : Fin h) : coinProb (fun x : Fin h => x ≠ c) = 1 - 1 / h := by
  have : Nonempty (Fin h) := ⟨c⟩
  rw [coinProb_not, coinProb_fin_eq]
lemma coinProb_row {n h : ℕ} (c : Fin h) (Z0 N0 : Finset (Fin n)) (hd : Disjoint Z0 N0) :
    coinProb (fun r : Fin n → Fin h => ∀ a, (a ∈ Z0 → r a = c) ∧ (a ∈ N0 → r a ≠ c))
      = (1 / h : ℝ) ^ Z0.card * (1 - 1 / h) ^ N0.card := by
  have : Nonempty (Fin h) := ⟨c⟩
  rw [coinProb_pi (β := fun _ : Fin n => Fin h)
    (fun a x => (a ∈ Z0 → x = c) ∧ (a ∈ N0 → x ≠ c))]
  have hA : ∀ a : Fin n, coinProb (fun x : Fin h => (a ∈ Z0 → x = c) ∧ (a ∈ N0 → x ≠ c))
      = (if a ∈ Z0 then (1 / h : ℝ) else 1) * (if a ∈ N0 then (1 - 1 / h : ℝ) else 1) := by
    intro a
    by_cases h1 : a ∈ Z0
    · have h2 : a ∉ N0 := Finset.disjoint_left.mp hd h1
      rw [if_pos h1, if_neg h2, mul_one, ← coinProb_fin_eq c]
      exact coinProb_congr (fun x => by simp [h1, h2])
    · by_cases h2 : a ∈ N0
      · rw [if_neg h1, if_pos h2, one_mul, ← coinProb_fin_ne c]
        exact coinProb_congr (fun x => by simp [h1, h2])
      · rw [if_neg h1, if_neg h2, one_mul, ← coinProb_true (Ω := Fin h)]
        exact coinProb_congr (fun x => by simp [h1, h2])
  simp_rw [hA]
  rw [Finset.prod_mul_distrib, prod_ite_mem_const, prod_ite_mem_const]
lemma coinProb_avoid {n h : ℕ} (c : Fin h) (X : Finset (Fin n)) :
    coinProb (fun r : Fin n → Fin h => ∀ x ∈ X, r x ≠ c) = (1 - 1 / h : ℝ) ^ X.card := by
  have := coinProb_row c ∅ X (Finset.disjoint_empty_left _)
  simp only [Finset.card_empty, pow_zero, one_mul] at this
  rw [← this]; exact coinProb_congr (fun r => by simp)
lemma coinProb_with {n h : ℕ} (c : Fin h) (Z0 X : Finset (Fin n)) (hd : Disjoint Z0 X) :
    coinProb (fun r : Fin n → Fin h => (∀ a ∈ Z0, r a = c) ∧ ∀ x ∈ X, r x ≠ c)
      = (1 / h : ℝ) ^ Z0.card * (1 - 1 / h) ^ X.card := by
  rw [← coinProb_row c Z0 X hd]
  exact coinProb_congr (fun r => ⟨fun ⟨h1, h2⟩ a => ⟨h1 a, h2 a⟩,
    fun H => ⟨fun a ha => (H a).1 ha, fun x hx => (H x).2 hx⟩⟩)
lemma coinProb_endfree {n h : ℕ} (hh : 0 < h) (u : Fin n) (X : Finset (Fin n)) (hu : u ∉ X) :
    coinProb (fun r : Fin n → Fin h => ∀ x ∈ X, r x ≠ r u) = (1 - 1 / h : ℝ) ^ X.card := by
  have hd : Disjoint ({u} : Finset (Fin n)) X := Finset.disjoint_singleton_left.mpr hu
  rw [coinProb_congr (B := fun r : Fin n → Fin h => ∃ c ∈ (Finset.univ : Finset (Fin h)),
      (∀ a ∈ ({u} : Finset (Fin n)), r a = c) ∧ ∀ x ∈ X, r x ≠ c)]
  · rw [coinProb_exists_disjoint]
    · simp_rw [coinProb_with _ _ _ hd]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.card_singleton,
        pow_one, ← mul_assoc, mul_one_div_cancel (by exact_mod_cast hh.ne'), one_mul]
    · intro k _ k' _ hkk' r h1 h2
      exact hkk' ((h1.1 u (Finset.mem_singleton_self u)).symm.trans (h2.1 u (Finset.mem_singleton_self u)))
  · intro r; constructor
    · intro H; exact ⟨r u, Finset.mem_univ _, fun a ha => by rw [Finset.mem_singleton.mp ha], H⟩
    · rintro ⟨c, -, h1, h2⟩; rw [h1 u (Finset.mem_singleton_self u)]; exact h2
lemma coinProb_pairfree {n h : ℕ} (hh : 0 < h) (u v : Fin n) (huv : u ≠ v)
    (X : Finset (Fin n)) (hu : u ∉ X) (hv : v ∉ X) :
    coinProb (fun r : Fin n → Fin h => r u = r v ∧ ∀ x ∈ X, r x ≠ r u)
      = (1 / h : ℝ) * (1 - 1 / h) ^ X.card := by
  have hd : Disjoint ({u, v} : Finset (Fin n)) X := by
    rw [Finset.disjoint_left]; intro a ha; simp at ha; rcases ha with rfl | rfl <;> assumption
  rw [coinProb_congr (B := fun r : Fin n → Fin h => ∃ c ∈ (Finset.univ : Finset (Fin h)),
      (∀ a ∈ ({u, v} : Finset (Fin n)), r a = c) ∧ ∀ x ∈ X, r x ≠ c)]
  · rw [coinProb_exists_disjoint]
    · simp_rw [coinProb_with _ _ _ hd]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.card_pair huv]
      have : (h : ℝ) ≠ 0 := by exact_mod_cast hh.ne'
      field_simp
    · intro k _ k' _ hkk' r h1 h2
      exact hkk' ((h1.1 u (by simp)).symm.trans (h2.1 u (by simp)))
  · intro r; constructor
    · rintro ⟨h1, h2⟩
      refine ⟨r u, Finset.mem_univ _, fun a ha => ?_, h2⟩
      simp at ha; rcases ha with rfl | rfl
      · rfl
      · exact h1.symm
    · rintro ⟨c, -, h1, h2⟩
      have e1 := h1 u (by simp); have e2 := h1 v (by simp)
      exact ⟨e1.trans e2.symm, by rw [e1]; exact h2⟩
lemma coinProb_pairF {n h : ℕ} (a b : Fin n) (hab : a ≠ b) (F : Finset (Fin h)) :
    coinProb (fun r : Fin n → Fin h => r a = r b ∧ r a ∈ F) = (F.card : ℝ) / (h : ℝ) ^ 2 := by
  rw [coinProb_congr (B := fun r : Fin n → Fin h => ∃ c ∈ F,
      (∀ x ∈ ({a, b} : Finset (Fin n)), r x = c) ∧ ∀ x ∈ (∅ : Finset (Fin n)), r x ≠ c)]
  · rw [coinProb_exists_disjoint]
    · simp_rw [coinProb_with _ _ _ (Finset.disjoint_empty_right _)]
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_pair hab]; simp; ring
    · intro k _ k' _ hkk' r h1 h2
      exact hkk' ((h1.1 a (by simp)).symm.trans (h2.1 a (by simp)))
  · intro r; constructor
    · rintro ⟨h1, h2⟩
      refine ⟨r a, h2, fun x hx => ?_, by simp⟩
      simp at hx; rcases hx with rfl | rfl
      · rfl
      · exact h1.symm
    · rintro ⟨c, hc, h1, -⟩
      have e1 := h1 a (by simp); have e2 := h1 b (by simp)
      exact ⟨e1.trans e2.symm, by rw [e1]; exact hc⟩
lemma coinProb_rows {L n h : ℕ} [Nonempty (Fin h)] (E : Fin L → (Fin n → Fin h) → Prop) :
    coinProb (fun ω : Fin n → Fin L → Fin h => ∀ i, E i (fun a => ω a i))
      = ∏ i, coinProb (E i) := by
  rw [← coinProb_equiv (Equiv.piComm (fun (_ : Fin L) (_ : Fin n) => Fin h))]
  exact coinProb_pi (β := fun _ : Fin L => Fin n → Fin h) E
lemma coinProb_no_good_group {L n h : ℕ} (hh : 0 < h) (u v : Fin n) (huv : u ≠ v)
    (X' : Finset (Fin n)) (hu : u ∉ X') (hv : v ∉ X') :
    coinProb (fun ω : Fin L → Fin n → Fin h => ∀ i, ¬ (ω i u = ω i v ∧ ∀ x ∈ X', ω i x ≠ ω i u))
      = (1 - (1 / h : ℝ) * (1 - 1 / h) ^ X'.card) ^ L := by
  have : Nonempty (Fin h) := ⟨⟨0, hh⟩⟩
  rw [coinProb_pi (β := fun _ : Fin L => Fin n → Fin h)
    (fun _ r => ¬ (r u = r v ∧ ∀ x ∈ X', r x ≠ r u))]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [coinProb_not, coinProb_pairfree hh u v huv X' hu hv]
end HypRecov.AS

end
section
open PunctSketch Finset Real
namespace HypRecov.AS
lemma one_sub_pow_le_exp {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (k : ℕ) :
    (1 - x) ^ k ≤ exp (-(x * k)) := by
  calc (1 - x) ^ k ≤ exp (-x) ^ k := by
        have := Real.add_one_le_exp (-x)
        gcongr
        linarith
    _ = _ := by rw [← Real.exp_nat_mul]; ring_nf
lemma exp_neg_one_le_pow {h : ℕ} (hh : 2 ≤ h) :
    exp (-1) ≤ (1 - 1 / (h : ℝ)) ^ (h - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, h = m + 1 := ⟨h - 1, by omega⟩
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  simp only [Nat.add_sub_cancel]
  have e1 : (1 - 1 / ((m + 1 : ℕ) : ℝ)) = 1 / (1 + 1 / (m : ℝ)) := by
    push_cast; field_simp; ring
  rw [e1, div_pow, one_pow]
  have h2 : (1 + 1 / (m : ℝ)) ^ m ≤ exp 1 := by
    calc (1 + 1 / (m : ℝ)) ^ m ≤ exp (1 / m) ^ m := by
          have := Real.add_one_le_exp (1 / (m : ℝ))
          gcongr
          linarith
      _ = exp 1 := by rw [← Real.exp_nat_mul]; congr 1; field_simp
  rw [Real.exp_neg, inv_eq_one_div]
  exact one_div_le_one_div_of_le (by positivity) h2
lemma third_le_pow {h k : ℕ} (hh : 2 ≤ h) (hk : k + 1 ≤ h) :
    (1 / 3 : ℝ) ≤ (1 - 1 / (h : ℝ)) ^ k := by
  have hh' : (2 : ℝ) ≤ h := by exact_mod_cast hh
  have h0 : (0 : ℝ) ≤ 1 - 1 / h := by
    rw [sub_nonneg, div_le_one (by linarith)]; linarith
  have h1 : 1 - 1 / (h : ℝ) ≤ 1 := by
    have : (0:ℝ) ≤ 1 / h := by positivity
    linarith
  calc (1 / 3 : ℝ) ≤ exp (-1) := by
        rw [Real.exp_neg, inv_eq_one_div]
        apply one_div_le_one_div_of_le (by positivity)
        have := Real.exp_one_lt_d9; norm_num at this ⊢; linarith
    _ ≤ (1 - 1 / (h : ℝ)) ^ (h - 1) := exp_neg_one_le_pow hh
    _ ≤ _ := pow_le_pow_of_le_one h0 h1 (by omega)
variable {n L h : ℕ}
def Cov (X : Finset (Fin n)) (ω : Fin n → Fin L → Fin h) (a b : Fin n) : Prop :=
  ∃ i, ω a i = ω b i ∧ ∀ x ∈ X, ω x i ≠ ω a i
def Pres {G : SimpleGraph (Fin n)} {u v : Fin n} (X : Finset (Fin n))
    (ω : Fin n → Fin L → Fin h) (p : G.Walk u v) : Prop :=
  ∀ d ∈ p.darts, Cov X ω d.fst d.snd
lemma Cov_congr {X : Finset (Fin n)} {ω₁ ω₂ : Fin n → Fin L → Fin h} {a b : Fin n}
    (hX : ∀ x ∈ X, ω₁ x = ω₂ x) (ha : ω₁ a = ω₂ a) (hb : ω₁ b = ω₂ b) :
    Cov X ω₁ a b ↔ Cov X ω₂ a b := by
  unfold Cov
  rw [ha, hb]
  constructor
  · rintro ⟨i, h1, h2⟩; exact ⟨i, h1, fun x hx => by rw [← hX x hx]; exact h2 x hx⟩
  · rintro ⟨i, h1, h2⟩; exact ⟨i, h1, fun x hx => by rw [hX x hx]; exact h2 x hx⟩
lemma Pres_congr {G : SimpleGraph (Fin n)} {u v : Fin n} {X : Finset (Fin n)}
    {ω₁ ω₂ : Fin n → Fin L → Fin h} (p : G.Walk u v)
    (hX : ∀ x ∈ X, ω₁ x = ω₂ x) (hs : ∀ a ∈ p.support, ω₁ a = ω₂ a) :
    Pres X ω₁ p ↔ Pres X ω₂ p := by
  unfold Pres
  constructor
  · intro H d hd
    exact (Cov_congr hX (hs _ (p.dart_fst_mem_support_of_mem_darts hd))
      (hs _ (p.dart_snd_mem_support_of_mem_darts hd))).1 (H d hd)
  · intro H d hd
    exact (Cov_congr hX (hs _ (p.dart_fst_mem_support_of_mem_darts hd))
      (hs _ (p.dart_snd_mem_support_of_mem_darts hd))).2 (H d hd)
noncomputable def freeW (X : Finset (Fin n)) (r : Fin n → Fin h) : ℝ :=
  ∑ c : Fin h, (if ∀ x ∈ X, r x ≠ c then (1 : ℝ) / h else 0)
def Ffree (X : Finset (Fin n)) (σ : Fin n → Fin L → Fin h) (i : Fin L) : Finset (Fin h) :=
  Finset.univ.filter (fun c => ∀ x ∈ X, σ x i ≠ c)
lemma freeW_eq (X : Finset (Fin n)) (σ : Fin n → Fin L → Fin h) (i : Fin L) :
    freeW X (fun a => σ a i) = ((Ffree X σ i).card : ℝ) / h := by
  unfold freeW Ffree
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  ring
def Iend (X : Finset (Fin n)) (σ : Fin n → Fin L → Fin h) (a : Fin n) : Finset (Fin L) :=
  Finset.univ.filter (fun i => ∀ x ∈ X, σ x i ≠ σ a i)
def Tset (X : Finset (Fin n)) (u v : Fin n) (a : Fin n) : Prop := a ∈ X ∨ a = u ∨ a = v
instance (X : Finset (Fin n)) (u v : Fin n) : DecidablePred (Tset X u v) :=
  fun a => by unfold Tset; infer_instance
def Good (X : Finset (Fin n)) (u v : Fin n) (σ : Fin n → Fin L → Fin h) : Prop :=
  (L : ℝ) / 12 ≤ ∑ i, freeW X (fun a => σ a i) ∧ (L : ℝ) / 12 ≤ (Iend X σ u).card ∧
    (L : ℝ) / 12 ≤ (Iend X σ v).card
lemma coinProb_not_good (hh : 2 ≤ h) (X : Finset (Fin n)) (u v : Fin n) (hu : u ∉ X)
    (hv : v ∉ X) (hX : X.card + 1 ≤ h) :
    coinProb (fun σ : Fin n → Fin L → Fin h => ¬ Good X u v σ) ≤ 3 * exp (-((L : ℝ) / 12)) := by
  have hh0 : 0 < h := by omega
  have : Nonempty (Fin h) := ⟨⟨0, hh0⟩⟩
  have hhR : (0 : ℝ) < h := by exact_mod_cast hh0
  let e := Equiv.piComm (fun (_ : Fin L) (_ : Fin n) => Fin h)
  have tr : ∀ A : (Fin n → Fin L → Fin h) → Prop,
      coinProb A = coinProb (fun ω : Fin L → Fin n → Fin h => A (e ω)) :=
    fun A => (coinProb_equiv e A).symm
  have p3 := third_le_pow hh hX
  have hW : coinProb (fun σ : Fin n → Fin L → Fin h => ∑ i, freeW X (fun a => σ a i) < L / 12)
      ≤ exp (-((L : ℝ) / 12)) := by
    rw [tr]
    have hf0 : ∀ r, 0 ≤ freeW X r := fun r => Finset.sum_nonneg (fun c _ => by
      split_ifs <;> positivity)
    have hf1 : ∀ r, freeW X r ≤ 1 := fun r => by
      calc freeW X r ≤ ∑ _c : Fin h, (1 : ℝ) / h :=
            Finset.sum_le_sum (fun c _ => by split_ifs <;> [exact le_rfl; positivity])
        _ = 1 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                    field_simp
    have havg : avg (freeW (h := h) X) = (1 - 1 / h : ℝ) ^ X.card := by
      unfold freeW
      rw [avg_sum]
      have : ∀ c : Fin h, avg (fun r : Fin n → Fin h => if ∀ x ∈ X, r x ≠ c then (1:ℝ) / h else 0)
          = 1 / h * (1 - 1 / h) ^ X.card := by
        intro c
        rw [avg_ite, coinProb_avoid]; ring
      simp_rw [this]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    calc _ ≤ exp ((L : ℝ) / 12 - avg (freeW X) * L / 2) :=
          lowerTailSum L (freeW X) hf0 hf1 _
      _ ≤ _ := by
          apply Real.exp_le_exp.mpr; rw [havg]
          have : (0:ℝ) ≤ L := by positivity
          nlinarith
  have hE : ∀ a, a ∉ X → coinProb (fun σ : Fin n → Fin L → Fin h =>
      ((Iend X σ a).card : ℝ) < L / 12) ≤ exp (-((L : ℝ) / 12)) := by
    intro a ha
    rw [tr]
    calc _ ≤ exp ((L : ℝ) / 12 - coinProb (fun r : Fin n → Fin h => ∀ x ∈ X, r x ≠ r a) * L / 2) :=
          lowerTail L (fun r : Fin n → Fin h => ∀ x ∈ X, r x ≠ r a) _
      _ ≤ _ := by
          apply Real.exp_le_exp.mpr; rw [coinProb_endfree hh0 a X ha]
          have : (0:ℝ) ≤ L := by positivity
          nlinarith
  calc coinProb (fun σ : Fin n → Fin L → Fin h => ¬ Good X u v σ)
      ≤ coinProb (fun σ : Fin n → Fin L → Fin h => ∑ i, freeW X (fun a => σ a i) < L / 12 ∨
          (((Iend X σ u).card : ℝ) < L / 12 ∨ ((Iend X σ v).card : ℝ) < L / 12)) :=
        coinProb_mono (fun σ hσ => by
          unfold Good at hσ
          rcases lt_or_ge (∑ i, freeW X (fun a => σ a i)) (L / 12) with h1 | h1
          · exact Or.inl h1
          rcases lt_or_ge ((Iend X σ u).card : ℝ) (L / 12) with h2 | h2
          · exact Or.inr (Or.inl h2)
          rcases lt_or_ge ((Iend X σ v).card : ℝ) (L / 12) with h3 | h3
          · exact Or.inr (Or.inr h3)
          exact absurd ⟨h1, h2, h3⟩ hσ)
    _ ≤ _ := (coinProb_or_le _ _).trans (add_le_add hW ((coinProb_or_le _ _).trans
          (add_le_add (hE u hu) (hE v hv))))
    _ = _ := by ring
lemma coinProb_coord {β : Type*} [Fintype β] [Nonempty β] (w : Fin n) (A : β → Prop) :
    coinProb (fun r : Fin n → β => A (r w)) = coinProb A := by
  classical
  rw [coinProb_congr (B := fun r : Fin n → β => ∀ a, a = w → A (r a))
    (fun r => ⟨fun h a ha => ha ▸ h, fun h => h w rfl⟩)]
  rw [coinProb_pi (β := fun _ : Fin n => β) (fun a x => a = w → A x)]
  simp_rw [coinProb_imp]
  rw [Finset.prod_ite_eq']; simp
lemma coinProb_avoid_col (w : Fin n) (κ : Fin L → Fin h) (J : Finset (Fin L)) [Nonempty (Fin h)] :
    coinProb (fun ω : Fin n → Fin L → Fin h => ∀ i, i ∈ J → ω w i ≠ κ i)
      = (1 - 1 / h : ℝ) ^ J.card := by
  rw [coinProb_rows (fun i r => i ∈ J → r w ≠ κ i)]
  simp_rw [coinProb_imp]
  have : ∀ i, coinProb (fun r : Fin n → Fin h => r w ≠ κ i) = 1 - 1 / h := by
    intro i
    rw [← coinProb_fin_ne (κ i)]
    exact coinProb_coord w (fun x => x ≠ κ i)
  simp_rw [this]
  exact prod_ite_mem_const J _
end HypRecov.AS

end
section
open PunctSketch Finset Real
namespace HypRecov.AS
variable {n L h : ℕ}
lemma mix_eval (X : Finset (Fin n)) (u v a : Fin n) (σ ω : Fin n → Fin L → Fin h) :
    mix (Tset X u v) σ ω a = if Tset X u v a then σ a else ω a := rfl
lemma dart_bound (hh : 2 ≤ h) (G : SimpleGraph (Fin n)) (u v : Fin n) (hnadj : ¬ G.Adj u v)
    (X : Finset (Fin n)) (σ : Fin n → Fin L → Fin h) (hg : Good X u v σ) (a b : Fin n)
    (hab : G.Adj a b) (ha : a ∉ X) (hb : b ∉ X) :
    coinProb (fun ω : Fin n → Fin L → Fin h => ¬ Cov X (mix (Tset X u v) σ ω) a b)
      ≤ exp (-((L : ℝ) / 12 / h)) := by
  have hh0 : 0 < h := by omega
  have : Nonempty (Fin h) := ⟨⟨0, hh0⟩⟩
  have hhR : (0 : ℝ) < h := by exact_mod_cast hh0
  have hTX : ∀ x ∈ X, Tset X u v x := fun x hx => Or.inl hx
  have hne : a ≠ b := G.ne_of_adj hab
  obtain ⟨g1, g2, g3⟩ := hg
  have hIend : ∀ c, Tset X u v c → c ∉ X → (L : ℝ) / 12 ≤ (Iend X σ c).card := by
    intro c hc hcX
    rcases hc with hc | rfl | rfl
    · exact absurd hc hcX
    · exact g2
    · exact g3
  have h1h : (0 : ℝ) ≤ 1 / h := by positivity
  have h1h' : (1 : ℝ) / h ≤ 1 := by
    rw [div_le_one hhR]; exact_mod_cast (by omega : 1 ≤ h)
  have endcase : ∀ c w : Fin n, Tset X u v c → c ∉ X → ¬ Tset X u v w →
      coinProb (fun ω : Fin n → Fin L → Fin h => ∀ i, i ∈ Iend X σ c → ω w i ≠ σ c i)
        ≤ exp (-((L : ℝ) / 12 / h)) := by
    intro c w hc hcX _
    rw [coinProb_avoid_col w (fun i => σ c i) (Iend X σ c)]
    calc (1 - 1 / (h : ℝ)) ^ (Iend X σ c).card ≤ exp (-(1 / h * (Iend X σ c).card)) :=
          one_sub_pow_le_exp h1h h1h' _
      _ ≤ _ := by
          apply Real.exp_le_exp.mpr
          have := hIend c hc hcX
          have e : (L : ℝ) / 12 / h = 1 / h * (L / 12) := by ring
          rw [e]
          linarith [mul_le_mul_of_nonneg_left this h1h]
  by_cases ha' : Tset X u v a <;> by_cases hb' : Tset X u v b
  ·
    exfalso
    rcases ha' with h1 | rfl | rfl
    · exact ha h1
    · rcases hb' with h2 | rfl | rfl
      · exact hb h2
      · exact hne rfl
      · exact hnadj hab
    · rcases hb' with h2 | rfl | rfl
      · exact hb h2
      · exact hnadj hab.symm
      · exact hne rfl
  · refine le_trans (coinProb_mono ?_) (endcase a b ha' ha hb')
    intro ω hω i hi hcol
    apply hω
    refine ⟨i, ?_, ?_⟩
    · rw [mix_eval, mix_eval, if_pos ha', if_neg hb']; exact hcol.symm
    · intro x hx
      rw [mix_eval, mix_eval, if_pos (hTX x hx), if_pos ha']
      exact (Finset.mem_filter.mp hi).2 x hx
  · refine le_trans (coinProb_mono ?_) (endcase b a hb' hb ha')
    intro ω hω i hi hcol
    apply hω
    refine ⟨i, ?_, ?_⟩
    · rw [mix_eval, mix_eval, if_neg ha', if_pos hb']; exact hcol
    · intro x hx
      rw [mix_eval, mix_eval, if_pos (hTX x hx), if_neg ha', hcol]
      exact (Finset.mem_filter.mp hi).2 x hx
  ·
    calc coinProb (fun ω : Fin n → Fin L → Fin h => ¬ Cov X (mix (Tset X u v) σ ω) a b)
        ≤ coinProb (fun ω : Fin n → Fin L → Fin h =>
            ∀ i, (fun r : Fin n → Fin h => ¬ (r a = r b ∧ r a ∈ Ffree X σ i)) (fun c => ω c i)) := by
          apply coinProb_mono
          intro ω hω i ⟨hc, hF⟩
          apply hω
          refine ⟨i, ?_, ?_⟩
          · rw [mix_eval, mix_eval, if_neg ha', if_neg hb']; exact hc
          · intro x hx
            rw [mix_eval, mix_eval, if_pos (hTX x hx), if_neg ha']
            exact (Finset.mem_filter.mp hF).2 x hx
      _ = ∏ i, (1 - ((Ffree X σ i).card : ℝ) / (h : ℝ) ^ 2) := by
          rw [coinProb_rows (fun i r => ¬ (r a = r b ∧ r a ∈ Ffree X σ i))]
          congr 1; funext i
          rw [coinProb_not, coinProb_pairF a b hne]
      _ ≤ ∏ i, exp (-(((Ffree X σ i).card : ℝ) / (h : ℝ) ^ 2)) := by
          apply Finset.prod_le_prod
          · intro i _
            have : ((Ffree X σ i).card : ℝ) ≤ (h : ℝ) ^ 2 := by
              have h1 : (Ffree X σ i).card ≤ h := (Finset.card_le_univ _).trans (by simp)
              have h2 : (h : ℝ) ≤ (h : ℝ) ^ 2 := by
                have : (1 : ℝ) ≤ h := by exact_mod_cast (by omega : 1 ≤ h)
                nlinarith
              exact le_trans (by exact_mod_cast h1) h2
            rw [sub_nonneg, div_le_one (by positivity)]; exact this
          · intro i _
            have := Real.add_one_le_exp (-(((Ffree X σ i).card : ℝ) / (h : ℝ) ^ 2)); linarith
      _ = exp (-((∑ i, freeW X (fun c => σ c i)) / h)) := by
          rw [← Real.exp_sum]; congr 1
          simp_rw [freeW_eq]
          rw [Finset.sum_neg_distrib, Finset.sum_div]
          congr 2; funext i; ring
      _ ≤ _ := by
          apply Real.exp_le_exp.mpr
          rw [neg_le_neg_iff]
          exact div_le_div_of_nonneg_right g1 hhR.le
lemma path_bound (hh : 2 ≤ h) (G : SimpleGraph (Fin n)) (u v : Fin n) (hnadj : ¬ G.Adj u v)
    (X : Finset (Fin n)) (σ : Fin n → Fin L → Fin h) (hg : Good X u v σ) (p : G.Walk u v)
    (hp : p.IsPath) (hav : ∀ w ∈ p.support, w ∉ X) :
    coinProb (fun ω : Fin n → Fin L → Fin h => ¬ Pres X (mix (Tset X u v) σ ω) p)
      ≤ n * exp (-((L : ℝ) / 12 / h)) := by
  have hlen : p.darts.length ≤ n := by
    rw [SimpleGraph.Walk.length_darts]
    have := hp.length_lt; simp at this; omega
  calc _ ≤ coinProb (fun ω : Fin n → Fin L → Fin h =>
        ∃ d ∈ p.darts, ¬ Cov X (mix (Tset X u v) σ ω) d.fst d.snd) :=
        coinProb_mono (fun ω hω => by unfold Pres at hω; push Not at hω; exact hω)
    _ ≤ p.darts.length * exp (-((L : ℝ) / 12 / h)) := by
        apply coinProb_exists_list_le
        intro d hd
        exact dart_bound hh G u v hnadj X σ hg d.fst d.snd d.adj
          (hav _ (p.dart_fst_mem_support_of_mem_darts hd))
          (hav _ (p.dart_snd_mem_support_of_mem_darts hd))
    _ ≤ _ := by gcongr
theorem coinProb_no_pres (hh : 2 ≤ h) (G : SimpleGraph (Fin n)) (u v : Fin n)
    (hnadj : ¬ G.Adj u v) (X : Finset (Fin n)) (hu : u ∉ X) (hv : v ∉ X) (hX : X.card + 1 ≤ h)
    (m : ℕ) (P : Fin m → G.Walk u v) (hP : ∀ j, (P j).IsPath)
    (hdisj : ∀ j j', j ≠ j' → ∀ w ∈ (P j).support, w ∈ (P j').support → w = u ∨ w = v)
    (hav : ∀ j, ∀ w ∈ (P j).support, w ∉ X) :
    coinProb (fun ω : Fin n → Fin L → Fin h => ∀ j, ¬ Pres X ω (P j))
      ≤ 3 * exp (-((L : ℝ) / 12)) + (n * exp (-((L : ℝ) / 12 / h))) ^ m := by
  have hh0 : 0 < h := by omega
  have : Nonempty (Fin h) := ⟨⟨0, hh0⟩⟩
  have hB : 0 ≤ (n : ℝ) * exp (-((L : ℝ) / 12 / h)) := by positivity
  refine (coinProb_le_of_cond (Tset X u v) _ (Good X u v) _ (pow_nonneg hB m) ?_).trans
    (add_le_add (coinProb_not_good hh X u v hu hv hX) le_rfl)
  intro σ hg
  let W : Fin m → Fin n → Prop := fun j w => w ∈ (P j).support ∧ ¬ Tset X u v w
  have hdep : ∀ j ∈ (Finset.univ : Finset (Fin m)),
      Dep (fun ω => ¬ Pres X (mix (Tset X u v) σ ω) (P j)) (W j) := by
    intro j _ ω₁ ω₂ hw
    have : Pres X (mix (Tset X u v) σ ω₁) (P j) ↔ Pres X (mix (Tset X u v) σ ω₂) (P j) := by
      apply Pres_congr
      · intro x hx; simp [mix, show Tset X u v x from Or.inl hx]
      · intro a ha
        by_cases hT : Tset X u v a
        · simp [mix, hT]
        · simp only [mix, hT, if_false]; exact hw a ⟨ha, hT⟩
    exact not_congr this
  have hW : ∀ j ∈ (Finset.univ : Finset (Fin m)), ∀ j' ∈ (Finset.univ : Finset (Fin m)), j ≠ j' →
      ∀ w, W j w → ¬ W j' w := by
    intro j _ j' _ hjj w h1 h2
    rcases hdisj j j' hjj w h1.1 h2.1 with rfl | rfl
    · exact h1.2 (Or.inr (Or.inl rfl))
    · exact h1.2 (Or.inr (Or.inr rfl))
  calc coinProb (fun ω => ∀ j, ¬ Pres X (mix (Tset X u v) σ ω) (P j))
      = coinProb (fun ω => ∀ j ∈ (Finset.univ : Finset (Fin m)),
          ¬ Pres X (mix (Tset X u v) σ ω) (P j)) := coinProb_congr (fun ω => by simp)
    _ = ∏ j : Fin m, coinProb (fun ω => ¬ Pres X (mix (Tset X u v) σ ω) (P j)) :=
        coinProb_forall_of_dep Finset.univ W _ hdep hW
    _ ≤ ∏ _j : Fin m, (n : ℝ) * exp (-((L : ℝ) / 12 / h)) := by
        apply Finset.prod_le_prod
        · intro j _; exact coinProb_nonneg _
        · intro j _; exact path_bound hh G u v hnadj X σ hg (P j) (hP j) (hav j)
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
end HypRecov.AS

end
section
open PunctSketch Finset Real
namespace HypRecov.AS
variable {n L h : ℕ}
lemma support_sub_of_adj {H : SimpleGraph (Fin n)} {R : Finset (Fin n)}
    (hH : ∀ x y, H.Adj x y → x ∈ R ∧ y ∈ R) {a b : Fin n} (ha : a ∈ R) (p : H.Walk a b) :
    ∀ w ∈ p.support, w ∈ R := by
  induction p with
  | nil => intro w hw; simp at hw; exact hw ▸ ha
  | cons hadj q ih =>
    intro w hw
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact ha
    · exact ih (hH _ _ hadj).2 w hw
lemma forest_le_cert (forest : Fin L → Fin h → Finset (Fin n) → SimpleGraph (Fin n))
    (ω : Fin L → Fin n → Fin h) (i : Fin L) (c : Fin h) :
    forest i c (sampleSet ω i c) ≤ cert forest ω := by
  intro a b hab
  unfold cert
  rw [SimpleGraph.iSup_adj]; refine ⟨i, ?_⟩
  rw [SimpleGraph.iSup_adj]; exact ⟨c, hab⟩
lemma mem_sampleSet {ω : Fin L → Fin n → Fin h} {i : Fin L} {c : Fin h} {a : Fin n} :
    a ∈ sampleSet ω i c ↔ ω i a = c := by
  simp [sampleSet]
lemma cert_adj_of_good_group (G : SimpleGraph (Fin n))
    (forest : Fin L → Fin h → Finset (Fin n) → SimpleGraph (Fin n))
    (hsub : ∀ i c R a b, (forest i c R).Adj a b → G.Adj a b ∧ a ∈ R ∧ b ∈ R)
    (hconn : ∀ i c R a b, G.Adj a b → a ∈ R → b ∈ R → (forest i c R).Reachable a b)
    (u v : Fin n) (huv : G.Adj u v) (X0 : Finset (Fin n))
    (hsep : ∀ p : (G.deleteEdges {s(u, v)}).Walk u v, ∃ x ∈ X0, x ∈ p.support)
    (ω : Fin L → Fin n → Fin h) (i : Fin L)
    (hg : ω i u = ω i v ∧ ∀ x ∈ X0, ω i x ≠ ω i u) : (cert forest ω).Adj u v := by
  set c := ω i u
  set R := sampleSet ω i c
  have hu : u ∈ R := mem_sampleSet.mpr rfl
  have hv : v ∈ R := mem_sampleSet.mpr hg.1.symm
  apply forest_le_cert forest ω i c
  by_contra hna
  obtain ⟨p⟩ := hconn i c R u v huv hu hv
  have hedges : ∀ e ∈ p.edges, e ∈ (G.deleteEdges {s(u, v)}).edgeSet := by
    intro e he
    have he' := p.edges_subset_edgeSet he
    induction e using Sym2.ind with
    | h x y =>
      rw [SimpleGraph.mem_edgeSet] at he'
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.deleteEdges_adj]
      refine ⟨(hsub i c R x y he').1, ?_⟩
      intro hxy
      rw [Set.mem_singleton_iff, Sym2.eq_iff] at hxy
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hna he'
      · exact hna he'.symm
  obtain ⟨x, hx, hxs⟩ := hsep (p.transfer _ hedges)
  rw [SimpleGraph.Walk.support_transfer] at hxs
  have hxR := support_sub_of_adj (fun a b hab => (hsub i c R a b hab).2) hu p x hxs
  exact hg.2 x hx (mem_sampleSet.mp hxR)
lemma cert_walk_of_pres (G G' : SimpleGraph (Fin n)) (hG' : ∀ x y, G'.Adj x y → G.Adj x y)
    (forest : Fin L → Fin h → Finset (Fin n) → SimpleGraph (Fin n))
    (hsub : ∀ i c R a b, (forest i c R).Adj a b → G.Adj a b ∧ a ∈ R ∧ b ∈ R)
    (hconn : ∀ i c R a b, G.Adj a b → a ∈ R → b ∈ R → (forest i c R).Reachable a b)
    (X : Finset (Fin n)) (ω : Fin L → Fin n → Fin h) {a b : Fin n} (q : G'.Walk a b)
    (ha : a ∉ X) (hq : Pres X (fun x i => ω i x) q) :
    ∃ p : (cert forest ω).Walk a b, ∀ w ∈ p.support, w ∉ X := by
  induction q with
  | nil => exact ⟨SimpleGraph.Walk.nil, by simpa using ha⟩
  | @cons a b' b hadj q ih =>
    have hcov : Cov X (fun x i => ω i x) a b' :=
      hq ⟨(a, b'), hadj⟩ (by simp [SimpleGraph.Walk.darts_cons])
    obtain ⟨i, hc, hfree⟩ := hcov
    set c := ω i a
    set R := sampleSet ω i c
    have haR : a ∈ R := mem_sampleSet.mpr rfl
    have hbR : b' ∈ R := mem_sampleSet.mpr hc.symm
    have hRX : ∀ w ∈ R, w ∉ X := fun w hw hwX => hfree w hwX (mem_sampleSet.mp hw)
    obtain ⟨r⟩ := hconn i c R a b' (hG' _ _ hadj) haR hbR
    have hb'X : b' ∉ X := hRX b' hbR
    obtain ⟨p', hp'⟩ := ih hb'X (fun d hd => hq d (by simp [hd]))
    refine ⟨(r.mapLe (forest_le_cert forest ω i c)).append p', ?_⟩
    intro w hw
    rw [SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.support_mapLe_eq_support] at hw
    rcases hw with hw | hw
    · exact hRX w (support_sub_of_adj (fun x y hxy => (hsub i c R x y hxy).2) haR r w hw)
    · exact hp' w hw
theorem intDisjointPaths_of_certGood (G C : SimpleGraph (Fin n)) (h : ℕ) (hC : CertGood G C h)
    (u v : Fin n) (huv : G.Adj u v) (hnC : ¬ C.Adj u v) : IntDisjointPaths C u v h := by
  obtain ⟨X, hu, hv, hsep, p, hp, hdisj⟩ :=
    Menger.exists_separator_and_paths_of_not_adj C (G.ne_of_adj huv) hnC
  have hle : h ≤ X.card := by
    by_contra hlt
    obtain ⟨q, hq⟩ := hC u v huv hnC X hu hv (by omega)
    obtain ⟨x, hx, hxq⟩ := hsep q
    exact hq x hxq hx
  refine ⟨fun j => p (Fin.castLE hle j), fun j => hp _, ?_⟩
  intro i j hij w hw1 hw2
  exact hdisj _ _ (fun h' => hij (Fin.castLE_injective hle h')) w hw1 hw2
end HypRecov.AS

end
section
open PunctSketch Finset Real
namespace HypRecov.AS
variable {n L h : ℕ}
lemma select_paths {G : SimpleGraph (Fin n)} {u v : Fin n} {N : ℕ} (p : Fin N → G.Walk u v)
    (hp : ∀ j, (p j).IsPath)
    (hdisj : ∀ i j, i ≠ j → ∀ x ∈ (p i).support, x ∈ (p j).support → x = u ∨ x = v)
    (X : Finset (Fin n)) (hu : u ∉ X) (hv : v ∉ X) (hN : X.card + h ≤ N) :
    ∃ P : Fin h → G.Walk u v, (∀ j, (P j).IsPath) ∧
      (∀ j j', j ≠ j' → ∀ w ∈ (P j).support, w ∈ (P j').support → w = u ∨ w = v) ∧
      (∀ j, ∀ w ∈ (P j).support, w ∉ X) := by
  classical
  set J := Finset.univ.filter (fun j => ∀ w ∈ (p j).support, w ∉ X)
  set Jc := Finset.univ.filter (fun j => ¬ ∀ w ∈ (p j).support, w ∉ X)
  have hsplit : J.card + Jc.card = N := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N)))
      (fun j => ∀ w ∈ (p j).support, w ∉ X)
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact this
  have hpick : ∀ j, ∃ x : Fin n, j ∈ Jc → (x ∈ X ∧ x ∈ (p j).support) := by
    intro j
    by_cases hj : j ∈ Jc
    · have := (Finset.mem_filter.mp hj).2
      push Not at this
      obtain ⟨w, hw, hwX⟩ := this
      exact ⟨w, fun _ => ⟨hwX, hw⟩⟩
    · exact ⟨u, fun h' => absurd h' hj⟩
  choose f hf using hpick
  have hfX : ∀ j ∈ Jc, f j ∈ X := fun j hj => (hf j hj).1
  have hfs : ∀ j ∈ Jc, f j ∈ (p j).support := fun j hj => (hf j hj).2
  have hJc : Jc.card ≤ X.card := by
    apply Finset.card_le_card_of_injOn f
    · intro j hj; exact hfX j hj
    · intro j hj j' hj' hjj
      by_contra hne
      rcases hdisj j j' hne (f j) (hfs j hj) (hjj ▸ hfs j' hj') with h1 | h1
      · exact hu (h1 ▸ hfX j hj)
      · exact hv (h1 ▸ hfX j hj)
  obtain ⟨S, hSJ, hS⟩ := Finset.exists_subset_card_eq (s := J) (n := h) (by omega)
  let e := S.orderIsoOfFin hS
  refine ⟨fun k => p (e k), fun k => hp _, ?_, ?_⟩
  · intro k k' hkk w h1 h2
    refine hdisj _ _ ?_ w h1 h2
    intro heq
    exact hkk (e.injective (Subtype.ext heq))
  · intro k
    exact (Finset.mem_filter.mp (hSJ (e k).2)).2
lemma card_small_sets (h W : ℕ) (hW : 2 ≤ W) (hn : n ≤ W) :
    ((Finset.univ : Finset (Finset (Fin n))).filter (fun X => X.card < h)).card ≤ W ^ h := by
  classical
  calc _ ≤ ((Finset.range h).biUnion (fun s => Finset.powersetCard s (Finset.univ : Finset (Fin n)))).card := by
        apply Finset.card_le_card
        intro X hX
        rw [Finset.mem_filter] at hX
        rw [Finset.mem_biUnion]
        exact ⟨X.card, Finset.mem_range.mpr hX.2, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩⟩
    _ ≤ ∑ s ∈ Finset.range h, (Finset.powersetCard s (Finset.univ : Finset (Fin n))).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ s ∈ Finset.range h, W ^ s := by
        apply Finset.sum_le_sum; intro s _
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
        exact (Nat.choose_le_pow n s).trans (Nat.pow_le_pow_left hn s)
    _ ≤ W ^ h := by
        induction h with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ, pow_succ]
          have : W ^ k * 2 ≤ W ^ k * W := Nat.mul_le_mul_left _ hW
          omega
def FailP (G : SimpleGraph (Fin n)) (forest : Fin L → Fin h → Finset (Fin n) → SimpleGraph (Fin n))
    (hh : ℕ) (ω : Fin L → Fin n → Fin h) (u v : Fin n) : Prop :=
  G.Adj u v ∧ ¬ (cert forest ω).Adj u v ∧ ∃ X : Finset (Fin n), u ∉ X ∧ v ∉ X ∧ X.card < hh ∧
    ¬ ∃ p : (cert forest ω).Walk u v, ∀ w ∈ p.support, w ∉ X
lemma low_pow (hh : 2 ≤ h) (k : ℕ) (hk : k + 1 ≤ 2 * h) :
    (1 / 18 : ℝ) ≤ (1 - 1 / (h : ℝ)) ^ k := by
  have hh' : (2 : ℝ) ≤ h := by exact_mod_cast hh
  have h0 : (0 : ℝ) ≤ 1 - 1 / h := by
    rw [sub_nonneg, div_le_one (by linarith)]; linarith
  have h1 : 1 - 1 / (h : ℝ) ≤ 1 := by
    have : (0:ℝ) ≤ 1 / h := by positivity
    linarith
  have hhalf : (1 / 2 : ℝ) ≤ 1 - 1 / h := by
    have : 1 / (h : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hh'
    linarith
  have p1 := third_le_pow hh (k := h - 1) (by omega)
  calc (1 / 18 : ℝ) ≤ (1 - 1 / (h : ℝ)) ^ (h - 1) * (1 - 1 / (h : ℝ)) ^ (h - 1) *
        (1 - 1 / (h : ℝ)) := by
        have : (1 / 9 : ℝ) ≤ (1 - 1 / (h : ℝ)) ^ (h - 1) * (1 - 1 / (h : ℝ)) ^ (h - 1) := by
          nlinarith
        nlinarith
    _ = (1 - 1 / (h : ℝ)) ^ (2 * h - 1) := by
        rw [← pow_add, ← pow_succ]; congr 1; omega
    _ ≤ _ := pow_le_pow_of_le_one h0 h1 (by omega)
lemma pair_bound (hh : 2 ≤ h) (G : SimpleGraph (Fin n))
    (forest : Fin L → Fin h → Finset (Fin n) → SimpleGraph (Fin n))
    (hsub : ∀ i c R a b, (forest i c R).Adj a b → G.Adj a b ∧ a ∈ R ∧ b ∈ R)
    (hconn : ∀ i c R a b, G.Adj a b → a ∈ R → b ∈ R → (forest i c R).Reachable a b)
    (u v : Fin n) :
    coinProb (fun ω : Fin L → Fin n → Fin h => FailP G forest h ω u v)
      ≤ exp (-((L : ℝ) / (18 * h))) +
        ((Finset.univ : Finset (Finset (Fin n))).filter (fun X => X.card < h)).card *
          (3 * exp (-((L : ℝ) / 12)) + (n * exp (-((L : ℝ) / 12 / h))) ^ h) := by
  classical
  have hh0 : 0 < h := by omega
  have hhR : (0 : ℝ) < h := by exact_mod_cast hh0
  have : Nonempty (Fin h) := ⟨⟨0, hh0⟩⟩
  have hB : 0 ≤ 3 * exp (-((L : ℝ) / 12)) + (n * exp (-((L : ℝ) / 12 / h))) ^ h := by positivity
  by_cases huv : G.Adj u v
  swap
  · calc _ ≤ coinProb (fun _ : Fin L → Fin n → Fin h => False) :=
          coinProb_mono (fun ω hω => huv hω.1)
      _ = 0 := coinProb_false
      _ ≤ _ := by positivity
  set G' := G.deleteEdges {s(u, v)}
  have hnadj' : ¬ G'.Adj u v := by simp [G']
  have hG' : ∀ x y, G'.Adj x y → G.Adj x y := fun x y hxy => (SimpleGraph.deleteEdges_adj.mp hxy).1
  obtain ⟨X0, hu0, hv0, hsep, p, hp, hdisj⟩ :=
    Menger.exists_separator_and_paths_of_not_adj G' (G.ne_of_adj huv) hnadj'
  by_cases hsmall : X0.card < 2 * h
  ·
    have hg : (1 / 18 : ℝ) ≤ (1 - 1 / (h : ℝ)) ^ X0.card := low_pow hh _ (by omega)
    calc _ ≤ coinProb (fun ω : Fin L → Fin n → Fin h =>
          ∀ i, ¬ (ω i u = ω i v ∧ ∀ x ∈ X0, ω i x ≠ ω i u)) := by
          apply coinProb_mono
          intro ω hω i hi
          exact hω.2.1 (cert_adj_of_good_group G forest hsub hconn u v huv X0 hsep ω i hi)
      _ = (1 - (1 / h : ℝ) * (1 - 1 / h) ^ X0.card) ^ L :=
          coinProb_no_good_group hh0 u v (G.ne_of_adj huv) X0 hu0 hv0
      _ ≤ exp (-((1 / h : ℝ) * (1 - 1 / h) ^ X0.card * L)) := by
          apply one_sub_pow_le_exp (by positivity)
          have : (1 - 1 / (h : ℝ)) ^ X0.card ≤ 1 := by
            apply pow_le_one₀
            · have : 1 / (h : ℝ) ≤ 1 := by rw [div_le_one hhR]; exact_mod_cast hh0
              linarith
            · have : (0 : ℝ) ≤ 1 / h := by positivity
              linarith
          have : (1 / h : ℝ) ≤ 1 := by rw [div_le_one hhR]; exact_mod_cast hh0
          nlinarith [show (0:ℝ) ≤ 1 / h by positivity]
      _ ≤ exp (-((L : ℝ) / (18 * h))) := by
          apply Real.exp_le_exp.mpr
          rw [neg_le_neg_iff]
          have hL : (0 : ℝ) ≤ L := by positivity
          have e : (L : ℝ) / (18 * h) = (1 / h) * (1 / 18) * L := by field_simp
          rw [e]
          have : (0 : ℝ) ≤ 1 / h := by positivity
          have := mul_le_mul_of_nonneg_left hg this
          nlinarith
      _ ≤ _ := by
          have : (0 : ℝ) ≤ (((Finset.univ : Finset (Finset (Fin n))).filter
            (fun X => X.card < h)).card : ℝ) := by positivity
          nlinarith
  ·
    have hsel : ∀ X : Finset (Fin n), ∃ P : Fin h → G'.Walk u v,
        (u ∉ X ∧ v ∉ X ∧ X.card < h) → ((∀ j, (P j).IsPath) ∧
          (∀ j j', j ≠ j' → ∀ w ∈ (P j).support, w ∈ (P j').support → w = u ∨ w = v) ∧
          (∀ j, ∀ w ∈ (P j).support, w ∉ X)) := by
      intro X
      by_cases hX : u ∉ X ∧ v ∉ X ∧ X.card < h
      · obtain ⟨P, h1, h2, h3⟩ := select_paths (N := X0.card) (h := h) p hp hdisj X hX.1 hX.2.1 (by omega)
        exact ⟨P, fun _ => ⟨h1, h2, h3⟩⟩
      · exact ⟨fun _ => p ⟨0, by omega⟩, fun h' => absurd h' hX⟩
    choose P hP using hsel
    set S := (Finset.univ : Finset (Finset (Fin n))).filter (fun X => u ∉ X ∧ v ∉ X ∧ X.card < h)
    calc _ ≤ coinProb (fun ω : Fin L → Fin n → Fin h =>
          ∃ X ∈ S, ∀ j, ¬ Pres X (fun x i => ω i x) (P X j)) := by
          apply coinProb_mono
          rintro ω ⟨-, -, X, hu, hv, hX, hno⟩
          refine ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, hv, hX⟩, fun j hpres => hno ?_⟩
          exact cert_walk_of_pres G G' hG' forest hsub hconn X ω (P X j) hu hpres
      _ ≤ ∑ X ∈ S, coinProb (fun ω : Fin L → Fin n → Fin h =>
          ∀ j, ¬ Pres X (fun x i => ω i x) (P X j)) := coinProb_exists_finset_le _ _
      _ ≤ ∑ _X ∈ S, (3 * exp (-((L : ℝ) / 12)) + (n * exp (-((L : ℝ) / 12 / h))) ^ h) := by
          apply Finset.sum_le_sum
          intro X hX
          obtain ⟨-, hu, hv, hXc⟩ := Finset.mem_filter.mp hX
          obtain ⟨h1, h2, h3⟩ := hP X ⟨hu, hv, hXc⟩
          have := coinProb_no_pres (L := L) hh G' u v hnadj' X hu hv (by omega) h h1 h2 h3
            (P := P X)
          rw [← coinProb_equiv (Equiv.piComm (fun (_ : Fin L) (_ : Fin n) => Fin h))] at this
          exact this
      _ = S.card * (3 * exp (-((L : ℝ) / 12)) + (n * exp (-((L : ℝ) / 12 / h))) ^ h) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((Finset.univ : Finset (Finset (Fin n))).filter (fun X => X.card < h)).card *
          (3 * exp (-((L : ℝ) / 12)) + (n * exp (-((L : ℝ) / 12 / h))) ^ h) := by
          gcongr
          intro X hX
          simp only [S, Finset.mem_filter] at hX ⊢
          exact ⟨hX.1, hX.2.2.2⟩
      _ ≤ _ := le_add_of_nonneg_left (by positivity)
end HypRecov.AS

end
section
open PunctSketch Finset Real
namespace HypRecov.AS
variable {n L h : ℕ}
theorem as_cert_bound (hh : 2 ≤ h) (G : SimpleGraph (Fin n))
    (forest : Fin L → Fin h → Finset (Fin n) → SimpleGraph (Fin n))
    (hsub : ∀ i c R a b, (forest i c R).Adj a b → G.Adj a b ∧ a ∈ R ∧ b ∈ R)
    (hconn : ∀ i c R a b, G.Adj a b → a ∈ R → b ∈ R → (forest i c R).Reachable a b) :
    coinProb (fun ω : Fin L → Fin n → Fin h => ¬ CertGood G (cert forest ω) h)
      ≤ (n : ℝ) ^ 2 * (exp (-((L : ℝ) / (18 * h))) +
        ((Finset.univ : Finset (Finset (Fin n))).filter (fun X => X.card < h)).card *
          (3 * exp (-((L : ℝ) / 12)) + (n * exp (-((L : ℝ) / 12 / h))) ^ h)) := by
  calc _ ≤ coinProb (fun ω : Fin L → Fin n → Fin h =>
        ∃ uv ∈ (Finset.univ : Finset (Fin n × Fin n)), FailP G forest h ω uv.1 uv.2) := by
        apply coinProb_mono
        intro ω hω
        unfold CertGood at hω
        push Not at hω
        obtain ⟨u, v, h1, h2, X, hu, hv, hX, hno⟩ := hω
        refine ⟨(u, v), Finset.mem_univ _, h1, h2, X, hu, hv, hX, ?_⟩
        rintro ⟨p, hp⟩
        obtain ⟨w, hw, hwX⟩ := hno p
        exact hp w hw hwX
    _ ≤ ∑ uv ∈ (Finset.univ : Finset (Fin n × Fin n)),
          coinProb (fun ω : Fin L → Fin n → Fin h => FailP G forest h ω uv.1 uv.2) :=
        coinProb_exists_finset_le _ _
    _ ≤ ∑ _uv ∈ (Finset.univ : Finset (Fin n × Fin n)), (exp (-((L : ℝ) / (18 * h))) +
        ((Finset.univ : Finset (Finset (Fin n))).filter (fun X => X.card < h)).card *
          (3 * exp (-((L : ℝ) / 12)) + (n * exp (-((L : ℝ) / 12 / h))) ^ h)) :=
        Finset.sum_le_sum (fun uv _ => pair_bound hh G forest hsub hconn uv.1 uv.2)
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring
lemma final_arith (ε W nR NX : ℝ) (h : ℕ) (hh : 2 ≤ h) (hε : 0 ≤ ε) (hW : 2 ≤ W)
    (hWε : W * ε ≤ 1) (hn0 : 0 ≤ nR) (hn : nR ≤ W) (_hNX0 : 0 ≤ NX) (hNX : NX ≤ W ^ h) :
    nR ^ 2 * (ε ^ 4 + NX * (3 * ε ^ (6 * h) + (nR * ε ^ 6) ^ h)) ≤ 1 / (W - 1) := by
  have hε1 : ε ≤ 1 / 2 := by
    rw [le_div_iff₀ (by norm_num)]; nlinarith
  have hε1' : ε ≤ 1 := by linarith
  have ha : nR * ε ^ 6 ≤ ε ^ 5 := by
    have : nR * ε ≤ 1 := le_trans (mul_le_mul_of_nonneg_right hn hε) hWε
    calc nR * ε ^ 6 = (nR * ε) * ε ^ 5 := by ring
      _ ≤ 1 * ε ^ 5 := by gcongr
      _ = _ := one_mul _
  have hah : (nR * ε ^ 6) ^ h ≤ ε ^ (5 * h) := by
    rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) ha h
  have h6 : ε ^ (6 * h) ≤ ε ^ (5 * h) := pow_le_pow_of_le_one hε hε1' (by omega)
  have hWh : W ^ h * ε ^ (5 * h) ≤ ε ^ 8 := by
    calc W ^ h * ε ^ (5 * h) = (W * ε) ^ h * ε ^ (4 * h) := by
          rw [mul_pow, show 5 * h = h + 4 * h by ring, pow_add]; ring
      _ ≤ 1 * ε ^ (4 * h) := by
          gcongr
          exact pow_le_one₀ (by positivity) hWε
      _ ≤ ε ^ 8 := by rw [one_mul]; exact pow_le_pow_of_le_one hε hε1' (by omega)
  have hinner : NX * (3 * ε ^ (6 * h) + (nR * ε ^ 6) ^ h) ≤ 4 * ε ^ 8 := by
    calc NX * (3 * ε ^ (6 * h) + (nR * ε ^ 6) ^ h) ≤ W ^ h * (4 * ε ^ (5 * h)) := by
          gcongr; linarith
      _ = 4 * (W ^ h * ε ^ (5 * h)) := by ring
      _ ≤ 4 * ε ^ 8 := by linarith
  have hε4 : ε ^ 4 ≤ 1 / 16 := by
    calc ε ^ 4 ≤ (1 / 2) ^ 4 := pow_le_pow_left₀ hε hε1 4
      _ = 1 / 16 := by norm_num
  have hnε : (nR * ε) ^ 2 ≤ 1 := by
    have : nR * ε ≤ 1 := le_trans (mul_le_mul_of_nonneg_right hn hε) hWε
    exact pow_le_one₀ (by positivity) this
  have hε2 : ε ^ 2 ≤ 1 / W ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have : (W * ε) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) hWε
    nlinarith
  calc nR ^ 2 * (ε ^ 4 + NX * (3 * ε ^ (6 * h) + (nR * ε ^ 6) ^ h))
      ≤ nR ^ 2 * (ε ^ 4 + 4 * ε ^ 8) := by gcongr
    _ = (nR * ε) ^ 2 * (ε ^ 2 * (1 + 4 * ε ^ 4)) := by ring
    _ ≤ 1 * (ε ^ 2 * (1 + 4 * ε ^ 4)) := by gcongr
    _ ≤ (1 / W ^ 2) * (5 / 4) := by
        rw [one_mul]; gcongr; linarith
    _ ≤ 1 / (W - 1) := by
        rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by linarith)]
        nlinarith
lemma exp_log_bound (Z : ℕ) :
    ((Z + 1 : ℕ) : ℝ) * exp (-((Nat.log 2 Z + 1 : ℕ) : ℝ)) ≤ 1 := by
  have h1 : Z + 1 ≤ 2 ^ (Nat.log 2 Z + 1) := Nat.lt_pow_succ_log_self (by norm_num) Z
  have h2 : ((Z + 1 : ℕ) : ℝ) ≤ exp ((Nat.log 2 Z + 1 : ℕ) : ℝ) := by
    calc ((Z + 1 : ℕ) : ℝ) ≤ ((2 ^ (Nat.log 2 Z + 1) : ℕ) : ℝ) := by exact_mod_cast h1
      _ = (2 : ℝ) ^ (Nat.log 2 Z + 1) := by push_cast; rfl
      _ ≤ exp 1 ^ (Nat.log 2 Z + 1) := pow_le_pow_left₀ (by norm_num) two_le_exp_one _
      _ = exp ((Nat.log 2 Z + 1 : ℕ) : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)]
  exact h2
lemma as_cert_arith (n h Z K : ℕ) (hh : 2 ≤ h) (hZ : 1 ≤ Z) (hnZ : n ≤ Z)
    (hK : ((Z + 1 : ℕ) : ℝ) * exp (-(K : ℝ)) ≤ 1) (NX : ℕ) (hNX : NX ≤ (Z + 1) ^ h) :
    (n : ℝ) ^ 2 * (exp (-(((72 * h * K : ℕ) : ℝ) / (18 * h))) + NX *
      (3 * exp (-(((72 * h * K : ℕ) : ℝ) / 12)) +
        (n * exp (-(((72 * h * K : ℕ) : ℝ) / 12 / h))) ^ h)) ≤ 1 / (Z : ℝ) := by
  have hhR : (0 : ℝ) < h := by exact_mod_cast (by omega : 0 < h)
  set ε := exp (-(K : ℝ)) with hεdef
  have e1 : exp (-(((72 * h * K : ℕ) : ℝ) / (18 * h))) = ε ^ 4 := by
    rw [hεdef, ← Real.exp_nat_mul]; congr 1; push_cast; field_simp; ring
  have e2 : exp (-(((72 * h * K : ℕ) : ℝ) / 12)) = ε ^ (6 * h) := by
    rw [hεdef, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have e3 : exp (-(((72 * h * K : ℕ) : ℝ) / 12 / h)) = ε ^ 6 := by
    rw [hεdef, ← Real.exp_nat_mul]; congr 1; push_cast; field_simp; ring
  rw [e1, e2, e3]
  have hZ1 : (1:ℝ) ≤ Z := by exact_mod_cast hZ
  have hW2 : (2:ℝ) ≤ ((Z + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hnW : (n : ℝ) ≤ ((Z + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ Z + 1)
  have hNXR : (NX : ℝ) ≤ ((Z + 1 : ℕ) : ℝ) ^ h := by exact_mod_cast hNX
  have := final_arith ε ((Z + 1 : ℕ) : ℝ) n NX h hh (exp_pos _).le hW2 hK (by positivity) hnW
    (by positivity) hNXR
  have e4 : ((Z + 1 : ℕ) : ℝ) - 1 = Z := by push_cast; ring
  rw [e4] at this
  exact this
theorem as_cert (n h Z : ℕ) (hh : 2 ≤ h) (hZ : 1 ≤ Z) (hnZ : n ≤ Z) (G : SimpleGraph (Fin n))
    (forest : Fin (asL h Z) → Fin h → Finset (Fin n) → SimpleGraph (Fin n))
    (hsub : ∀ i c R a b, (forest i c R).Adj a b → G.Adj a b ∧ a ∈ R ∧ b ∈ R)
    (hconn : ∀ i c R a b, G.Adj a b → a ∈ R → b ∈ R → (forest i c R).Reachable a b) :
    coinProb (fun ω : Fin (asL h Z) → Fin n → Fin h => ¬ CertGood G (cert forest ω) h)
      ≤ 1 / (Z : ℝ) := by
  refine (as_cert_bound hh G forest hsub hconn).trans ?_
  exact as_cert_arith n h Z (Nat.log 2 Z + 1) hh hZ hnZ (exp_log_bound Z) _
    (card_small_sets (n := n) h (Z + 1) (by omega) (by omega))
theorem as_cert_paths (n h Z : ℕ) (hh : 2 ≤ h) (hZ : 1 ≤ Z) (hnZ : n ≤ Z) (G : SimpleGraph (Fin n))
    (forest : Fin (asL h Z) → Fin h → Finset (Fin n) → SimpleGraph (Fin n))
    (hsub : ∀ i c R a b, (forest i c R).Adj a b → G.Adj a b ∧ a ∈ R ∧ b ∈ R)
    (hconn : ∀ i c R a b, G.Adj a b → a ∈ R → b ∈ R → (forest i c R).Reachable a b) :
    coinProb (fun ω : Fin (asL h Z) → Fin n → Fin h =>
      ¬ ∀ u v : Fin n, G.Adj u v → ¬ (cert forest ω).Adj u v →
        IntDisjointPaths (cert forest ω) u v h) ≤ 1 / (Z : ℝ) := by
  refine le_trans (coinProb_mono ?_) (as_cert n h Z hh hZ hnZ G forest hsub hconn)
  intro ω hω hgood
  exact hω (fun u v huv hnC => intDisjointPaths_of_certGood G _ h hgood u v huv hnC)
end HypRecov.AS

end


