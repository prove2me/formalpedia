-- Prove2me | Definitions.hex_3f.hex_6a.Def_HRC_PR1
-- name    : HRC_PR1
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T16:04:10.602157+00:00
-- url     : https://prove2.me/theorems/3f6a3510-633e-5e28-b35e-3f99f1255756
-- title:
--   Hypergraph recovery library, part PR1 (random primes and coin probability, spanning-forest sketch, capped-cut verifier)
-- statement:
--   Part `HRC_PR1` of the Lean library behind the formalization of the main theorem (Theorem 1.1) of *Hypergraph Recovery from Anonymous Projection Streams* (Zhang, Chen, Shen; STOC 2027). The library implements the paper's linear sketches and decoders as explicit, computable algorithms on lists, bits and naturals, and proves their correctness, resource bounds and success probabilities. This file contains only definitions and fully proved lemmas (no axioms, no `sorry`).
--
--   **Component PR (random primes and coin probability).** This part contains modules of a component that, as a whole (possibly spread over several parts), provides the following. A probability toolkit for uniformly random coin vectors (transfer, products, independent repetition, union bounds) together with deterministic prime generation from coin bits by trial division, prime density in $[P,4P)$ from Chebyshev bounds, and the resulting probability bounds for random primes.
--
--   **Component AGM (spanning-forest sketch).** This part contains modules of a component that, as a whole (possibly spread over several parts), provides the following. The finite-field spanning-forest sketch of Lemma B.1: a pairwise-independent hash over $\mathrm{GF}(2^{d})$, an $\ell_0$-sampler over $\mathbb{Z}/p$ with fingerprint checks, a label-based Borůvka procedure and its correctness, and the high-probability recovery of a spanning forest from flat coin bits.
--
--   **Component VER (capped-cut verifier).** This part contains modules of a component that, as a whole (possibly spread over several parts), provides the following. The certified capped-cut verifier of Lemma E.1: polynomial fingerprints, the cancellation identity, the verifier check, a nonzero crossing moment (Lemma 3.2), a block Schwartz–Zippel lemma for near-uniform coins, the probability bounds, explicit prime-range parameters, and the Boolean degree of the measured polynomials.
--
--   Modules contained in this part, in dependency order (each in its own `section`):
--
--   - `Solutions.PR.Prob`: PR / Prob — probability toolkit for uniform coins (`PunctSketch.coinProb`)
--
--   - `Solutions.PR.Defs`: PR / Defs — computable algorithms for prime generation from coin bits
--
--   - `Solutions.PR.Prime`: PR / Prime — deterministic facts: trial division, bits, candidates, `pickPrime` range, prime density in `[P, 4P)` (Chebyshev), avoidance (B4).
--
--   - `Solutions.PR.PrimeProb`: PR / PrimeProb — probability bounds for random primes from coin bits (B2, B3)
--
--   - `Solutions.AGM.ProbUtil`: AGM / ProbUtil — fiber bounds for `coinProb` on products (conditioning on the other coins)
--
--   - `Solutions.VER.SZ`: VER/SZ — fiber bounds and a block Schwartz–Zippel lemma for near-uniform coins
-- source:
--   Zhang–Chen–Shen, Hypergraph Recovery from Anonymous Projection Streams, STOC 2027 #167, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/167.pdf; random primes used throughout Appendices A, B, C and E; Appendix B, Lemma B.1; Appendix E, Lemma E.1

import Mathlib
import Definitions.hex_a8.hex_9f.Def_PunctSketch_coinProb

section
open PunctSketch
namespace HypRecov.PR
open Finset
section Basics
variable {Ω : Type*} [Fintype Ω]
theorem coinProb_eq (A : Ω → Prop) [DecidablePred A] :
    coinProb A = ((Finset.univ.filter A).card : ℝ) / (Fintype.card Ω : ℝ) := by
  unfold coinProb
  congr
theorem coinProb_eq_card_subtype (A : Ω → Prop) [DecidablePred A] :
    coinProb A = (Fintype.card {ω // A ω} : ℝ) / (Fintype.card Ω : ℝ) := by
  rw [coinProb_eq, Fintype.card_subtype]
theorem coinProb_nonneg (A : Ω → Prop) : 0 ≤ coinProb A := by
  unfold coinProb; positivity
theorem coinProb_mono {A B : Ω → Prop} (h : ∀ ω, A ω → B ω) : coinProb A ≤ coinProb B := by
  classical
  rw [coinProb_eq, coinProb_eq]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Finset.card_le_card (Finset.monotone_filter_right _ (fun ω _ hω => h ω hω))
theorem coinProb_congr {A B : Ω → Prop} (h : ∀ ω, A ω ↔ B ω) : coinProb A = coinProb B := by
  have : A = B := funext fun ω => propext (h ω)
  rw [this]
theorem coinProb_le_one (A : Ω → Prop) : coinProb A ≤ 1 := by
  classical
  rw [coinProb_eq]
  apply div_le_one_of_le₀ _ (by positivity)
  exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
theorem coinProb_false : coinProb (fun _ : Ω => False) = 0 := by
  classical
  rw [coinProb_eq]; simp
theorem coinProb_true [Nonempty Ω] : coinProb (fun _ : Ω => True) = 1 := by
  classical
  rw [coinProb_eq]
  simp only [Finset.filter_true_of_mem (fun _ _ => trivial), Finset.card_univ]
  have : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  field_simp
theorem coinProb_eq_zero_of_forall {A : Ω → Prop} (h : ∀ ω, ¬ A ω) : coinProb A = 0 := by
  rw [coinProb_congr (B := fun _ => False) (fun ω => iff_false_intro (h ω))]
  exact coinProb_false
theorem coinProb_eq_one_of_forall [Nonempty Ω] {A : Ω → Prop} (h : ∀ ω, A ω) : coinProb A = 1 := by
  rw [coinProb_congr (B := fun _ => True) (fun ω => iff_true_intro (h ω))]
  exact coinProb_true
theorem coinProb_not [Nonempty Ω] (A : Ω → Prop) : coinProb (fun ω => ¬ A ω) = 1 - coinProb A := by
  classical
  rw [coinProb_eq, coinProb_eq]
  have hc : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset Ω)) A
  rw [Finset.card_univ] at h
  have h' : ((Finset.univ.filter (fun ω => ¬ A ω)).card : ℝ)
      = (Fintype.card Ω : ℝ) - ((Finset.univ.filter A).card : ℝ) := by
    rw [← h]; push_cast; ring
  rw [h']; field_simp
theorem coinProb_or_le (A B : Ω → Prop) :
    coinProb (fun ω => A ω ∨ B ω) ≤ coinProb A + coinProb B := by
  classical
  rw [coinProb_eq, coinProb_eq, coinProb_eq, ← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [Finset.filter_or]
  exact_mod_cast Finset.card_union_le _ _
theorem coinProb_exists_finset_le {ι : Type*} (s : Finset ι) (A : ι → Ω → Prop) :
    coinProb (fun ω => ∃ i ∈ s, A i ω) ≤ ∑ i ∈ s, coinProb (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coinProb_false]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    calc coinProb (fun ω => ∃ i ∈ insert a s, A i ω)
        = coinProb (fun ω => A a ω ∨ ∃ i ∈ s, A i ω) := by
          apply coinProb_congr; intro ω; simp
      _ ≤ coinProb (A a) + coinProb (fun ω => ∃ i ∈ s, A i ω) := coinProb_or_le _ _
      _ ≤ _ := by linarith
theorem coinProb_exists_le {ι : Type*} [Fintype ι] (A : ι → Ω → Prop) :
    coinProb (fun ω => ∃ i, A i ω) ≤ ∑ i, coinProb (A i) := by
  calc coinProb (fun ω => ∃ i, A i ω) = coinProb (fun ω => ∃ i ∈ Finset.univ, A i ω) := by
        apply coinProb_congr; intro ω; simp
    _ ≤ _ := coinProb_exists_finset_le _ _
theorem coinProb_exists_list_le {ι : Type*} (l : List ι) (A : ι → Ω → Prop) :
    coinProb (fun ω => ∃ i ∈ l, A i ω) ≤ (l.map fun i => coinProb (A i)).sum := by
  induction l with
  | nil => simp [coinProb_false]
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    calc coinProb (fun ω => ∃ i ∈ a :: l, A i ω)
        = coinProb (fun ω => A a ω ∨ ∃ i ∈ l, A i ω) := by
          apply coinProb_congr; intro ω; simp
      _ ≤ coinProb (A a) + coinProb (fun ω => ∃ i ∈ l, A i ω) := coinProb_or_le _ _
      _ ≤ _ := by linarith
theorem coinProb_exists_finset_le_card_mul {ι : Type*} (s : Finset ι) (A : ι → Ω → Prop) (δ : ℝ)
    (h : ∀ i ∈ s, coinProb (A i) ≤ δ) :
    coinProb (fun ω => ∃ i ∈ s, A i ω) ≤ s.card * δ := by
  calc _ ≤ ∑ i ∈ s, coinProb (A i) := coinProb_exists_finset_le _ _
    _ ≤ ∑ _i ∈ s, δ := Finset.sum_le_sum h
    _ = s.card * δ := by simp
end Basics
section Transfer
theorem coinProb_comp_equiv {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] (e : Ω ≃ Ω') (A : Ω' → Prop) :
    coinProb (fun ω => A (e ω)) = coinProb A := by
  classical
  rw [coinProb_eq_card_subtype, coinProb_eq_card_subtype, Fintype.card_congr e]
  congr 2
  exact_mod_cast Fintype.card_congr (e.subtypeEquiv (fun _ => Iff.rfl))
theorem coinProb_prod_and {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂] (A : Ω₁ → Prop) (B : Ω₂ → Prop) :
    coinProb (fun ω : Ω₁ × Ω₂ => A ω.1 ∧ B ω.2) = coinProb A * coinProb B := by
  classical
  rw [coinProb_eq_card_subtype, coinProb_eq_card_subtype, coinProb_eq_card_subtype]
  have e : {ω : Ω₁ × Ω₂ // A ω.1 ∧ B ω.2} ≃ {a // A a} × {b // B b} :=
    { toFun := fun ω => (⟨ω.1.1, ω.2.1⟩, ⟨ω.1.2, ω.2.2⟩)
      invFun := fun p => ⟨(p.1.1, p.2.1), p.1.2, p.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_prod]
  push_cast
  rw [mul_div_mul_comm]
theorem coinProb_fst {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂] [Nonempty Ω₂] (A : Ω₁ → Prop) :
    coinProb (fun ω : Ω₁ × Ω₂ => A ω.1) = coinProb A := by
  have := coinProb_prod_and A (fun _ : Ω₂ => True)
  rw [coinProb_true, mul_one] at this
  rw [← this]; apply coinProb_congr; simp
theorem coinProb_snd {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂] [Nonempty Ω₁] (B : Ω₂ → Prop) :
    coinProb (fun ω : Ω₁ × Ω₂ => B ω.2) = coinProb B := by
  have := coinProb_prod_and (fun _ : Ω₁ => True) B
  rw [coinProb_true, one_mul] at this
  rw [← this]; apply coinProb_congr; simp
theorem coinProb_pi_forall {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}
    [∀ i, Fintype (Ω i)] (P : ∀ i, Ω i → Prop) :
    coinProb (fun ω : (∀ i, Ω i) => ∀ i, P i (ω i)) = ∏ i, coinProb (P i) := by
  classical
  rw [coinProb_eq_card_subtype]
  have e : {ω : (∀ i, Ω i) // ∀ i, P i (ω i)} ≃ (∀ i, {a // P i a}) :=
    { toFun := fun ω i => ⟨ω.1 i, ω.2 i⟩
      invFun := fun f => ⟨fun i => (f i).1, fun i => (f i).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_pi, Fintype.card_pi]
  push_cast
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [coinProb_eq_card_subtype]
theorem coinProb_pi_coord {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω₀ : Type*} [Fintype Ω₀]
    [Nonempty Ω₀] (t : ι) (A : Ω₀ → Prop) :
    coinProb (fun ω : ι → Ω₀ => A (ω t)) = coinProb A := by
  have h := coinProb_pi_forall (Ω := fun _ => Ω₀) (fun i a => i = t → A a)
  have h1 : coinProb (fun ω : ι → Ω₀ => A (ω t))
      = coinProb (fun ω : ι → Ω₀ => ∀ i, i = t → A (ω i)) := by
    apply coinProb_congr; intro ω; simp
  rw [h1, h, Finset.prod_eq_single t]
  · apply coinProb_congr; simp
  · intro i _ hi
    exact coinProb_eq_one_of_forall (fun a h => absurd h hi)
  · simp
theorem coinProb_pi_forall_mem {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω₀ : Type*} [Fintype Ω₀]
    [Nonempty Ω₀] (S : Finset ι) (A : Ω₀ → Prop) :
    coinProb (fun ω : ι → Ω₀ => ∀ i ∈ S, A (ω i)) = coinProb A ^ S.card := by
  have h := coinProb_pi_forall (Ω := fun _ => Ω₀) (fun i a => i ∈ S → A a)
  rw [h, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => i ∈ S)]
  have h2 : ∏ i ∈ Finset.univ.filter (fun i => i ∉ S), coinProb (fun a : Ω₀ => i ∈ S → A a) = 1 := by
    apply Finset.prod_eq_one
    intro i hi
    simp only [Finset.mem_filter] at hi
    exact coinProb_eq_one_of_forall (fun a h => absurd h hi.2)
  rw [h2, mul_one, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [Finset.prod_congr rfl (g := fun _ => coinProb A)]
  · simp
  · intro i hi; apply coinProb_congr; simp [hi]
def splitAppend {α : Type*} (a b : ℕ) (ω : Fin (a + b) → α) : (Fin a → α) × (Fin b → α) :=
  (fun i => ω ⟨i.1, by omega⟩, fun j => ω ⟨a + j.1, by omega⟩)
def splitAppendEquiv (α : Type*) (a b : ℕ) : (Fin (a + b) → α) ≃ (Fin a → α) × (Fin b → α) where
  toFun := splitAppend a b
  invFun p := fun i => if h : i.1 < a then p.1 ⟨i.1, h⟩ else p.2 ⟨i.1 - a, by omega⟩
  left_inv ω := by
    funext i
    simp only [splitAppend]
    split_ifs with h
    · rfl
    · congr 1; ext; simp; omega
  right_inv p := by
    rcases p with ⟨p, q⟩
    simp only [splitAppend, Prod.mk.injEq]
    constructor
    · funext i; simp [i.2]
    · funext j; simp
theorem splitAppendEquiv_apply {α : Type*} (a b : ℕ) (ω : Fin (a + b) → α) :
    splitAppendEquiv α a b ω = splitAppend a b ω := rfl
theorem coinProb_splitAppend_and {α : Type*} [Fintype α] (a b : ℕ)
    (A : (Fin a → α) → Prop) (B : (Fin b → α) → Prop) :
    coinProb (fun ω : Fin (a + b) → α => A (splitAppend a b ω).1 ∧ B (splitAppend a b ω).2)
      = coinProb A * coinProb B := by
  exact (coinProb_comp_equiv (splitAppendEquiv α a b) (fun p => A p.1 ∧ B p.2)).trans (coinProb_prod_and A B)
theorem coinProb_splitAppend_fst {α : Type*} [Fintype α] [Nonempty α] (a b : ℕ)
    (A : (Fin a → α) → Prop) :
    coinProb (fun ω : Fin (a + b) → α => A (splitAppend a b ω).1) = coinProb A := by
  exact (coinProb_comp_equiv (splitAppendEquiv α a b) (fun p => A p.1)).trans (coinProb_fst A)
theorem coinProb_splitAppend_snd {α : Type*} [Fintype α] [Nonempty α] (a b : ℕ)
    (B : (Fin b → α) → Prop) :
    coinProb (fun ω : Fin (a + b) → α => B (splitAppend a b ω).2) = coinProb B := by
  exact (coinProb_comp_equiv (splitAppendEquiv α a b) (fun p => B p.2)).trans (coinProb_snd B)
theorem block_index_lt {T B : ℕ} (t : Fin T) (j : Fin B) : t.1 * B + j.1 < T * B := by
  have := t.2; have := j.2
  calc t.1 * B + j.1 < t.1 * B + B := by omega
    _ = (t.1 + 1) * B := by ring
    _ ≤ T * B := Nat.mul_le_mul_right _ (by omega)
def coinBlock {α : Type*} (T B : ℕ) (ω : Fin (T * B) → α) (t : Fin T) : Fin B → α :=
  fun j => ω ⟨t.1 * B + j.1, block_index_lt t j⟩
def coinBlockEquiv (α : Type*) (T B : ℕ) : (Fin (T * B) → α) ≃ (Fin T → Fin B → α) where
  toFun := coinBlock T B
  invFun f := fun i =>
    have hB : 0 < B := Nat.pos_of_ne_zero (by rintro rfl; simp at i; exact i.elim0)
    f ⟨i.1 / B, (Nat.div_lt_iff_lt_mul hB).2 i.2⟩ ⟨i.1 % B, Nat.mod_lt _ hB⟩
  left_inv ω := by
    funext i
    simp only [coinBlock]
    congr 1; ext; simp only
    exact Nat.div_add_mod' i.1 B
  right_inv f := by
    funext t j
    simp only [coinBlock]
    have hB : 0 < B := lt_of_le_of_lt (Nat.zero_le _) j.2
    have h1 : (t.1 * B + j.1) / B = t.1 := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt j.2, zero_add]
    have h2 : (t.1 * B + j.1) % B = j.1 := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]
    congr 1
    · ext; exact h1
    · ext; exact h2
theorem coinBlockEquiv_apply {α : Type*} (T B : ℕ) (ω : Fin (T * B) → α) :
    coinBlockEquiv α T B ω = coinBlock T B ω := rfl
theorem coinProb_coinBlock {α : Type*} [Fintype α] [Nonempty α] (T B : ℕ) (t : Fin T)
    (A : (Fin B → α) → Prop) :
    coinProb (fun ω : Fin (T * B) → α => A (coinBlock T B ω t)) = coinProb A := by
  exact (coinProb_comp_equiv (coinBlockEquiv α T B) (fun f => A (f t))).trans (coinProb_pi_coord t A)
theorem coinProb_coinBlock_forall {α : Type*} [Fintype α] (T B : ℕ)
    (A : Fin T → (Fin B → α) → Prop) :
    coinProb (fun ω : Fin (T * B) → α => ∀ t, A t (coinBlock T B ω t)) = ∏ t, coinProb (A t) := by
  exact (coinProb_comp_equiv (coinBlockEquiv α T B) (fun f => ∀ t, A t (f t))).trans
    (coinProb_pi_forall (Ω := fun _ => Fin B → α) A)
end Transfer
section Repetition
theorem coinProb_half_bad_le {T : ℕ} {Ω₀ : Type*} [Fintype Ω₀] [Nonempty Ω₀]
    (A : Ω₀ → Prop) [DecidablePred A] (δ : ℝ) (hδ : coinProb A ≤ δ) :
    coinProb (fun ω : Fin T → Ω₀ => T ≤ 2 * (Finset.univ.filter (fun t => A (ω t))).card)
      ≤ 2 ^ T * δ ^ ((T + 1) / 2) := by
  set m := (T + 1) / 2
  have h0 : 0 ≤ coinProb A := coinProb_nonneg A
  have hsub : ∀ ω : Fin T → Ω₀, T ≤ 2 * (Finset.univ.filter (fun t => A (ω t))).card →
      ∃ S ∈ Finset.powersetCard m (Finset.univ : Finset (Fin T)), ∀ i ∈ S, A (ω i) := by
    intro ω hω
    obtain ⟨S, hS, hcard⟩ := Finset.exists_subset_card_eq (s := Finset.univ.filter (fun t => A (ω t)))
      (n := m) (by omega)
    refine ⟨S, Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hcard⟩, fun i hi => ?_⟩
    have := hS hi
    simp only [Finset.mem_filter] at this
    exact this.2
  calc _ ≤ coinProb (fun ω : Fin T → Ω₀ =>
        ∃ S ∈ Finset.powersetCard m (Finset.univ : Finset (Fin T)), ∀ i ∈ S, A (ω i)) :=
        coinProb_mono hsub
    _ ≤ ∑ S ∈ Finset.powersetCard m (Finset.univ : Finset (Fin T)),
          coinProb (fun ω : Fin T → Ω₀ => ∀ i ∈ S, A (ω i)) := coinProb_exists_finset_le _ _
    _ = ∑ S ∈ Finset.powersetCard m (Finset.univ : Finset (Fin T)), coinProb A ^ m := by
        apply Finset.sum_congr rfl
        intro S hS
        rw [coinProb_pi_forall_mem, (Finset.mem_powersetCard.1 hS).2]
    _ = (T.choose m : ℝ) * coinProb A ^ m := by simp
    _ ≤ 2 ^ T * δ ^ m := by
        apply mul_le_mul _ (pow_le_pow_left₀ h0 hδ _) (by positivity) (by positivity)
        exact_mod_cast Nat.choose_le_two_pow T m
theorem majority_bound_arith (L : ℕ) (η : ℝ) (hη : 0 < η) (hL : 1 / η ≤ 2 ^ L) :
    (2 : ℝ) ^ (2 * L + 8) * (1 / 8) ^ ((2 * L + 8 + 1) / 2) ≤ η := by
  have hm : (2 * L + 8 + 1) / 2 = L + 4 := by omega
  rw [hm]
  have h1 : (2 : ℝ) ^ (2 * L + 8) * (1 / 8) ^ (L + 4) = 1 / (16 * 2 ^ L) := by
    rw [show (1 / 8 : ℝ) = 1 / 2 ^ 3 by norm_num, div_pow, one_pow, ← pow_mul]
    have : (2 : ℝ) ^ (3 * (L + 4)) = 2 ^ (2 * L + 8) * (16 * 2 ^ L) := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, ← pow_add, ← pow_add]; ring_nf
    rw [this]; field_simp
  rw [h1]
  have h2 : (0 : ℝ) < 2 ^ L := by positivity
  rw [div_le_iff₀ (by positivity)]
  rw [div_le_iff₀ hη] at hL
  nlinarith
theorem coinProb_majority_le {Ω₀ : Type*} [Fintype Ω₀] [Nonempty Ω₀]
    (A : Ω₀ → Prop) [DecidablePred A] (hA : coinProb A ≤ 1 / 8) (L : ℕ) (η : ℝ) (hη : 0 < η)
    (hL : 1 / η ≤ 2 ^ L) :
    coinProb (fun ω : Fin (2 * L + 8) → Ω₀ =>
        2 * L + 8 ≤ 2 * (Finset.univ.filter (fun t => A (ω t))).card) ≤ η :=
  (coinProb_half_bad_le A (1 / 8) hA).trans (majority_bound_arith L η hη hL)
theorem one_div_le_two_pow_clog (η : ℝ) (hη : 0 < η) :
    1 / η ≤ (2 : ℝ) ^ (Nat.clog 2 ⌈1 / η⌉₊) := by
  calc 1 / η ≤ (⌈1 / η⌉₊ : ℝ) := Nat.le_ceil _
    _ ≤ _ := by exact_mod_cast Nat.le_pow_clog (by norm_num) _
theorem coinProb_majority_le_clog {Ω₀ : Type*} [Fintype Ω₀] [Nonempty Ω₀]
    (A : Ω₀ → Prop) [DecidablePred A] (hA : coinProb A ≤ 1 / 8) (η : ℝ) (hη : 0 < η) :
    coinProb (fun ω : Fin (2 * Nat.clog 2 ⌈1 / η⌉₊ + 8) → Ω₀ =>
        2 * Nat.clog 2 ⌈1 / η⌉₊ + 8 ≤ 2 * (Finset.univ.filter (fun t => A (ω t))).card) ≤ η :=
  coinProb_majority_le A hA _ η hη (one_div_le_two_pow_clog η hη)
end Repetition
section Transcript
variable {Ω : Type*} [Fintype Ω] {Q Ans R : Type*}
theorem coinProb_run_ne_le (queries : (Q → Ans) → List Q) (run : (Q → Ans) → R)
    (hloc : ∀ f g : Q → Ans, (∀ q ∈ queries f, f q = g q) → run f = run g)
    (O : Ω → Q → Ans) (I : Q → Ans) :
    coinProb (fun ω => run (O ω) ≠ run I)
      ≤ ((queries I).map fun q => coinProb (fun ω => O ω q ≠ I q)).sum := by
  calc _ ≤ coinProb (fun ω => ∃ q ∈ queries I, O ω q ≠ I q) := by
        apply coinProb_mono
        intro ω hne
        by_contra hall
        push Not at hall
        exact hne ((hloc I (O ω) (fun q hq => (hall q hq).symm)).symm)
    _ ≤ _ := coinProb_exists_list_le _ _
theorem coinProb_run_ne_le_param {X : Type*} (queries : X → (Q → Ans) → List Q)
    (run : X → (Q → Ans) → R)
    (hloc : ∀ x, ∀ f g : Q → Ans, (∀ q ∈ queries x f, f q = g q) → run x f = run x g)
    (x : X) (O : Ω → Q → Ans) (I : Q → Ans) :
    coinProb (fun ω => run x (O ω) ≠ run x I)
      ≤ ((queries x I).map fun q => coinProb (fun ω => O ω q ≠ I q)).sum :=
  coinProb_run_ne_le (queries x) (run x) (hloc x) O I
theorem coinProb_run_ne_le_mul (queries : (Q → Ans) → List Q) (run : (Q → Ans) → R)
    (hloc : ∀ f g : Q → Ans, (∀ q ∈ queries f, f q = g q) → run f = run g)
    (O : Ω → Q → Ans) (I : Q → Ans) (δ : ℝ) (hδ : ∀ q, coinProb (fun ω => O ω q ≠ I q) ≤ δ) :
    coinProb (fun ω => run (O ω) ≠ run I) ≤ (queries I).length * δ := by
  refine (coinProb_run_ne_le queries run hloc O I).trans ?_
  have : ∀ l : List Q, (l.map fun q => coinProb (fun ω => O ω q ≠ I q)).sum ≤ l.length * δ := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; push_cast
                     linarith [hδ a]
  exact this _
end Transcript
end HypRecov.PR

end
section
namespace HypRecov.PR
def isPrimeB (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range (Nat.sqrt n + 1)).all (fun d => decide (d < 2) || n % d != 0)
def natOfBits : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * natOfBits bs
def bitsOf {B : ℕ} (ω : Fin B → Fin 2) : List Bool :=
  List.ofFn fun i => decide ((ω i).val = 1)
def cand (P : ℕ) (bits : List Bool) : ℕ := P + natOfBits bits % (3 * P)
def nextPrime (P : ℕ) : ℕ :=
  (((List.range (P + 1)).map (P + ·)).find? isPrimeB).getD 2
def pickPrime (P B t : ℕ) (ω : Fin t → Fin B → Fin 2) : ℕ :=
  ((List.ofFn fun i => cand P (bitsOf (ω i))).find? isPrimeB).getD (nextPrime P)
def lenP (P : ℕ) : ℕ := Nat.log 2 (4 * P) + 1
def primeBits (P : ℕ) : ℕ := Nat.log 2 (3 * P) + 1
def primeTrials (P s : ℕ) : ℕ := 6 * lenP P * s
end HypRecov.PR

end
section
namespace HypRecov.PR
theorem isPrimeB_iff (n : ℕ) : isPrimeB n = true ↔ n.Prime := by
  rw [Nat.prime_def_le_sqrt]
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨h2, h⟩
    refine ⟨h2, fun m hm hms hdvd => ?_⟩
    rcases h m (by omega) with h' | h'
    · omega
    · exact h' (Nat.mod_eq_zero_of_dvd hdvd)
  · rintro ⟨h2, h⟩
    refine ⟨h2, fun d hd => ?_⟩
    by_cases hd2 : d < 2
    · left; exact hd2
    · right; intro hmod
      exact h d (by omega) (by omega) (Nat.dvd_of_mod_eq_zero hmod)
theorem isPrimeB_eq_decide (n : ℕ) : isPrimeB n = decide n.Prime := by
  by_cases h : n.Prime
  · simp [h, (isPrimeB_iff n).2 h]
  · simp only [h, decide_false]
    cases hb : isPrimeB n
    · rfl
    · exact absurd ((isPrimeB_iff n).1 hb) h
theorem natOfBits_bitsOf {B : ℕ} (ω : Fin B → Fin 2) :
    natOfBits (bitsOf ω) = ∑ i, (ω i : ℕ) * 2 ^ (i : ℕ) := by
  induction B with
  | zero => simp [bitsOf, natOfBits]
  | succ B ih =>
    have h := ih (fun i => ω i.succ)
    simp only [bitsOf] at h ⊢
    rw [List.ofFn_succ, natOfBits, h, Fin.sum_univ_succ]
    have h0 : (if decide ((ω 0).val = 1) = true then 1 else 0) = (ω 0 : ℕ) := by
      have := (ω 0).2
      by_cases h1 : (ω 0).val = 1 <;> simp [h1]; omega
    rw [h0, Finset.mul_sum]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
    congr 1
    apply Finset.sum_congr rfl; intro i _; ring
theorem natOfBits_bitsOf_eq_equiv {B : ℕ} (ω : Fin B → Fin 2) :
    natOfBits (bitsOf ω) = (finFunctionFinEquiv ω : ℕ) := by
  rw [natOfBits_bitsOf, finFunctionFinEquiv_apply]
theorem natOfBits_bitsOf_lt {B : ℕ} (ω : Fin B → Fin 2) : natOfBits (bitsOf ω) < 2 ^ B := by
  rw [natOfBits_bitsOf_eq_equiv]; exact (finFunctionFinEquiv ω).2
theorem cand_ge (P : ℕ) (bits : List Bool) : P ≤ cand P bits := by
  unfold cand; omega
theorem cand_lt (P : ℕ) (hP : 1 ≤ P) (bits : List Bool) : cand P bits < 4 * P := by
  unfold cand
  have := Nat.mod_lt (natOfBits bits) (show 0 < 3 * P by omega)
  omega
theorem card_range_mod_eq_le (N m r : ℕ) (hm : 0 < m) :
    ((Finset.range N).filter (fun v => v % m = r)).card ≤ N / m + 1 := by
  calc _ ≤ (Finset.range (N / m + 1)).card := by
        apply Finset.card_le_card_of_injOn (fun v => v / m)
        · intro v hv
          simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hv
          simp only [Finset.coe_range, Set.mem_Iio]
          have := Nat.div_le_div_right (c := m) hv.1.le
          omega
        · intro v hv w hw hvw
          simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hv hw
          simp only at hvw
          rw [← Nat.mod_add_div v m, ← Nat.mod_add_div w m, hv.2, hw.2, hvw]
    _ = N / m + 1 := Finset.card_range _
theorem card_range_mod_eq_ge (N m r : ℕ) (hr : r < m) :
    N / m ≤ ((Finset.range N).filter (fun v => v % m = r)).card := by
  calc N / m = (Finset.range (N / m)).card := (Finset.card_range _).symm
    _ ≤ _ := by
        apply Finset.card_le_card_of_injOn (fun q => q * m + r)
        · intro q hq
          simp only [Finset.coe_range, Set.mem_Iio] at hq
          simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq]
          constructor
          · have h1 : (q + 1) * m ≤ N / m * m := Nat.mul_le_mul_right _ hq
            have h2 := Nat.div_mul_le_self N m
            nlinarith
          · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
        · intro q _ w _ hqw
          simp only at hqw
          have hm : 0 < m := by omega
          have := Nat.eq_of_mul_eq_mul_right hm (by omega : q * m = w * m)
          exact this
theorem le_two_mul_div (N m : ℕ) (hm : 0 < m) (hN : m ≤ N) : N ≤ 2 * m * (N / m) := by
  have h1 := Nat.div_add_mod N m
  have h2 := Nat.mod_lt N hm
  have h3 : 1 ≤ N / m := (Nat.one_le_div_iff hm).2 hN
  nlinarith
theorem nextPrime_prime (P : ℕ) : (nextPrime P).Prime := by
  unfold nextPrime
  cases h : ((List.range (P + 1)).map (P + ·)).find? isPrimeB with
  | none => exact Nat.prime_two
  | some x => exact (isPrimeB_iff x).1 (List.find?_some h)
theorem nextPrime_mem (P : ℕ) (hP : 1 ≤ P) : P ≤ nextPrime P ∧ nextPrime P ≤ 2 * P := by
  unfold nextPrime
  cases h : ((List.range (P + 1)).map (P + ·)).find? isPrimeB with
  | none =>
    exfalso
    obtain ⟨q, hq, hPq, hq2⟩ := Nat.exists_prime_lt_and_le_two_mul P (by omega)
    rw [List.find?_eq_none] at h
    have := h q (by
      rw [List.mem_map]; exact ⟨q - P, List.mem_range.2 (by omega), by omega⟩)
    rw [(isPrimeB_iff q).2 hq] at this
    exact this rfl
  | some x =>
    have hm := List.mem_of_find?_eq_some h
    rw [List.mem_map] at hm
    obtain ⟨a, ha, rfl⟩ := hm
    rw [List.mem_range] at ha
    try simp only [Option.getD_some]
    omega
theorem pickPrime_prime (P B t : ℕ) (ω : Fin t → Fin B → Fin 2) : (pickPrime P B t ω).Prime := by
  unfold pickPrime
  cases h : (List.ofFn fun i => cand P (bitsOf (ω i))).find? isPrimeB with
  | none => exact nextPrime_prime P
  | some x => exact (isPrimeB_iff x).1 (List.find?_some h)
theorem pickPrime_mem (P B t : ℕ) (hP : 1 ≤ P) (ω : Fin t → Fin B → Fin 2) :
    P ≤ pickPrime P B t ω ∧ pickPrime P B t ω < 4 * P := by
  unfold pickPrime
  cases h : (List.ofFn fun i => cand P (bitsOf (ω i))).find? isPrimeB with
  | none => have := nextPrime_mem P hP; simp only [Option.getD_none]; omega
  | some x =>
    have hm := List.mem_of_find?_eq_some h
    rw [List.mem_ofFn] at hm
    obtain ⟨i, rfl⟩ := hm
    exact ⟨cand_ge _ _, cand_lt _ hP _⟩
theorem pickPrime_cases (P B t : ℕ) (ω : Fin t → Fin B → Fin 2) :
    (∃ i, pickPrime P B t ω = cand P (bitsOf (ω i))) ∨
      (∀ i, ¬ (cand P (bitsOf (ω i))).Prime) := by
  unfold pickPrime
  cases h : (List.ofFn fun i => cand P (bitsOf (ω i))).find? isPrimeB with
  | none =>
    right
    rw [List.find?_eq_none] at h
    intro i hi
    have := h _ (List.mem_ofFn.2 ⟨i, rfl⟩)
    rw [(isPrimeB_iff _).2 hi] at this
    exact this rfl
  | some x =>
    left
    have hm := List.mem_of_find?_eq_some h
    rw [List.mem_ofFn] at hm
    obtain ⟨i, rfl⟩ := hm
    exact ⟨i, rfl⟩
theorem lenP_spec (P : ℕ) : 4 * P < 2 ^ lenP P := Nat.lt_pow_succ_log_self (by norm_num) _
theorem primeBits_spec (P : ℕ) : 3 * P < 2 ^ primeBits P := Nat.lt_pow_succ_log_self (by norm_num) _
def primesIco (P : ℕ) : Finset ℕ := (Finset.Ico P (4 * P)).filter Nat.Prime
theorem density_arith (u : ℝ) (hu : 32 ≤ u) :
    Real.log (4 * u ^ 4 + 1) + 2 * (2 * u ^ 2) * Real.log (4 * u ^ 4) ≤ u ^ 4 * Real.log 2 := by
  have hu0 : 0 < u := by linarith
  have hlogu : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu0
  have hl2 := Real.log_two_gt_d9
  have hl2' : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hlog16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
  have hu4 : 0 < u ^ 4 := by positivity
  have hA : Real.log (4 * u ^ 4) ≤ 4 * u := by
    rw [Real.log_mul (by norm_num) hu4.ne', Real.log_pow]; push_cast; linarith
  have hB : Real.log (4 * u ^ 4 + 1) ≤ 4 * u := by
    calc Real.log (4 * u ^ 4 + 1) ≤ Real.log (16 * u ^ 4) :=
          Real.log_le_log (by positivity)
            (by nlinarith [one_le_pow₀ (show (1:ℝ) ≤ u by linarith) (n := 4)])
      _ ≤ 4 * u := by
          rw [Real.log_mul (by norm_num) hu4.ne', Real.log_pow, hlog16]; push_cast; linarith
  have hu2 : 0 ≤ 2 * (2 * u ^ 2) := by positivity
  have hC : 2 * (2 * u ^ 2) * Real.log (4 * u ^ 4) ≤ 2 * (2 * u ^ 2) * (4 * u) :=
    mul_le_mul_of_nonneg_left hA hu2
  have hu3 : 32 * u ^ 3 ≤ u ^ 4 := by
    have : 0 ≤ u ^ 3 := by positivity
    nlinarith
  have hD : u ^ 4 * 0.69 ≤ u ^ 4 * Real.log 2 := by
    apply mul_le_mul_of_nonneg_left _ hu4.le; linarith
  have hE : u ≤ u ^ 3 := by nlinarith
  nlinarith
theorem primesIco_card_mul_log (P : ℕ) (hP : 2 ^ 20 ≤ P) :
    (P : ℝ) * Real.log 2 ≤ (primesIco P).card * Real.log (4 * P) := by
  have hPr : (2 : ℝ) ^ 20 ≤ P := by exact_mod_cast hP
  have hP0 : (0 : ℝ) < P := by linarith [show (0:ℝ) < 2 ^ 20 by positivity]
  set u := Real.sqrt (Real.sqrt P) with hu_def
  have hsP : Real.sqrt P ^ 2 = P := Real.sq_sqrt hP0.le
  have hu2 : u ^ 2 = Real.sqrt P := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hu4 : u ^ 4 = P := by rw [show u ^ 4 = (u ^ 2) ^ 2 by ring, hu2, hsP]
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hu32 : 32 ≤ u := by
    apply le_of_pow_le_pow_left₀ (n := 4) (by norm_num) hu0
    rw [hu4]; norm_num at hPr ⊢; linarith
  have hlow := Chebyshev.theta_ge (4 * P)
  have hup := Chebyshev.theta_le_log4_mul_x (x := (P : ℝ)) hP0.le
  have hsq4 : Real.sqrt ((4 * P : ℕ) : ℝ) = 2 * u ^ 2 := by
    push_cast
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num), hu2]
  rw [hsq4] at hlow
  push_cast at hlow
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have harith := density_arith u hu32
  rw [hu4] at harith
  have hdiff : Chebyshev.theta ((4 * P : ℕ) : ℝ) - Chebyshev.theta (P : ℝ)
      ≤ (primesIco P).card * Real.log (4 * P) := by
    rw [Chebyshev.theta_eq_sum_primesLE_log, Chebyshev.theta_eq_sum_primesLE_log]
    have hsub : Nat.primesLE P ⊆ Nat.primesLE (4 * P) := by
      intro p hp
      simp only [Nat.primesLE, Nat.primesBelow, Finset.mem_filter, Finset.mem_range] at hp ⊢
      exact ⟨by omega, hp.2⟩
    rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
    calc ∑ p ∈ Nat.primesLE (4 * P) \ Nat.primesLE P, Real.log p
        ≤ ∑ _p ∈ Nat.primesLE (4 * P) \ Nat.primesLE P, Real.log (4 * P) := by
          apply Finset.sum_le_sum
          intro p hp
          simp only [Nat.primesLE, Nat.primesBelow, Finset.mem_sdiff, Finset.mem_filter,
            Finset.mem_range] at hp
          apply Real.log_le_log
          · exact_mod_cast hp.1.2.pos
          · exact_mod_cast (by omega : p ≤ 4 * P)
      _ = ((Nat.primesLE (4 * P) \ Nat.primesLE P).card : ℝ) * Real.log (4 * P) := by simp
      _ ≤ (primesIco P).card * Real.log (4 * P) := by
          apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by linarith))
          norm_cast
          apply Finset.card_le_card
          intro p hp
          simp only [Nat.primesLE, Nat.primesBelow, Finset.mem_sdiff, Finset.mem_filter,
            Finset.mem_range, not_and] at hp
          simp only [primesIco, Finset.mem_filter, Finset.mem_Ico]
          have hpP : P < p := by
            by_contra hcon; exact hp.2 (by omega) hp.1.2
          refine ⟨⟨by omega, ?_⟩, hp.1.2⟩
          rcases Nat.lt_or_ge p (4 * P) with h | h
          · exact h
          · exfalso
            have hp4 : p = 4 * P := by omega
            have hpr := hp.1.2
            rw [hp4, show 4 * P = 2 * (2 * P) by ring] at hpr
            exact Nat.not_prime_mul (by norm_num) (by omega) hpr
  push_cast at hdiff
  nlinarith
theorem primesIco_card_mul_lenP (P : ℕ) (hP : 2 ^ 20 ≤ P) : P ≤ (primesIco P).card * lenP P := by
  have h := primesIco_card_mul_log P hP
  have hl : Real.log (4 * P) ≤ lenP P * Real.log 2 := by
    rw [← Real.log_pow]
    apply Real.log_le_log
    · have : (0 : ℝ) < P := by exact_mod_cast (show 0 < P by omega)
      positivity
    · exact_mod_cast (lenP_spec P).le
  have hc : (0 : ℝ) ≤ (primesIco P).card := by positivity
  have h2 : (P : ℝ) * Real.log 2 ≤ ((primesIco P).card * lenP P : ℝ) * Real.log 2 := by
    calc _ ≤ _ := h
      _ ≤ (primesIco P).card * (lenP P * Real.log 2) := mul_le_mul_of_nonneg_left hl hc
      _ = _ := by ring
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have := le_of_mul_le_mul_right h2 hl2
  exact_mod_cast this
theorem card_primeFactors_ge_mul_log_lt (D : ℤ) (hD : D ≠ 0) (L P : ℕ) (hDL : D.natAbs < 2 ^ L) :
    (D.natAbs.primeFactors.filter (P ≤ ·)).card * Nat.log 2 P < L := by
  set S := D.natAbs.primeFactors.filter (P ≤ ·)
  have hdvd : ∏ p ∈ S, p ∣ D.natAbs :=
    (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)).trans
      (Nat.prod_primeFactors_dvd _)
  have hpos : 0 < D.natAbs := Int.natAbs_pos.2 hD
  have hle : ∏ p ∈ S, p ≤ D.natAbs := Nat.le_of_dvd hpos hdvd
  have hge : 2 ^ (S.card * Nat.log 2 P) ≤ ∏ p ∈ S, p := by
    rw [mul_comm, pow_mul, ← Finset.prod_const]
    apply Finset.prod_le_prod'
    intro p hp
    simp only [S, Finset.mem_filter, Nat.mem_primeFactors] at hp
    rcases Nat.eq_zero_or_pos P with h0 | h0
    · subst h0; simp; exact hp.1.1.one_lt.le
    · exact (Nat.pow_log_le_self 2 (by omega)).trans hp.2
  have := lt_of_le_of_lt hge (hle.trans_lt hDL)
  exact (Nat.pow_lt_pow_iff_right (by norm_num)).1 this
theorem card_primeFactors_ge_lt (D : ℤ) (hD : D ≠ 0) (L P : ℕ) (hP : 2 ≤ P)
    (hDL : D.natAbs < 2 ^ L) : (D.natAbs.primeFactors.filter (P ≤ ·)).card < L := by
  have h := card_primeFactors_ge_mul_log_lt D hD L P hDL
  have : 1 ≤ Nat.log 2 P := Nat.le_log_of_pow_le (by norm_num) (by simpa using hP)
  nlinarith
theorem mem_primeFactors_of_dvd (D : ℤ) (hD : D ≠ 0) (p : ℕ) (hp : p.Prime) (hdvd : (p : ℤ) ∣ D) :
    p ∈ D.natAbs.primeFactors :=
  Nat.mem_primeFactors.2 ⟨hp, Int.natCast_dvd.1 hdvd, Int.natAbs_ne_zero.2 hD⟩
end HypRecov.PR

end
section
open PunctSketch
namespace HypRecov.PR
theorem card_fin_filter (N : ℕ) (g : ℕ → Prop) [DecidablePred g] :
    (Finset.univ.filter (fun i : Fin N => g i.val)).card = ((Finset.range N).filter g).card := by
  rw [← Finset.card_map Fin.valEmbedding]
  congr 1
  ext n
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
    Finset.mem_range]
  constructor
  · rintro ⟨a, ha, rfl⟩; exact ⟨a.2, ha⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨n, h1⟩, h2, rfl⟩
theorem coinProb_bits (B : ℕ) (g : ℕ → Prop) [DecidablePred g] :
    coinProb (fun ω : Fin B → Fin 2 => g (natOfBits (bitsOf ω)))
      = (((Finset.range (2 ^ B)).filter g).card : ℝ) / (2 ^ B : ℝ) := by
  have h := coinProb_comp_equiv (finFunctionFinEquiv (m := 2) (n := B)) (fun i => g i.val)
  have h1 : coinProb (fun ω : Fin B → Fin 2 => g (natOfBits (bitsOf ω)))
      = coinProb (fun ω : Fin B → Fin 2 => g (finFunctionFinEquiv ω).val) := by
    apply coinProb_congr; intro ω; rw [natOfBits_bitsOf_eq_equiv]
  rw [h1, h, coinProb_eq, card_fin_filter, Fintype.card_fin]
  push_cast; rfl
theorem coinProb_cand_eq_le (P B x : ℕ) (hP : 1 ≤ P) (hB : 3 * P ≤ 2 ^ B) :
    coinProb (fun ω : Fin B → Fin 2 => cand P (bitsOf ω) = x) ≤ 2 / (3 * P) := by
  classical
  rw [show (fun ω : Fin B → Fin 2 => cand P (bitsOf ω) = x)
      = (fun ω => (fun v => P + v % (3 * P) = x) (natOfBits (bitsOf ω))) from rfl, coinProb_bits B (fun v => P + v % (3 * P) = x)]
  set N := 2 ^ B
  set m := 3 * P
  have hm : 0 < m := by omega
  have hc : ((Finset.range N).filter (fun v => P + v % m = x)).card ≤ N / m + 1 := by
    calc _ ≤ ((Finset.range N).filter (fun v => v % m = x - P)).card := by
          apply Finset.card_le_card
          intro v hv
          simp only [Finset.mem_filter, Finset.mem_range] at hv ⊢
          exact ⟨hv.1, by omega⟩
      _ ≤ _ := card_range_mod_eq_le N m (x - P) hm
  have hNc : ((N : ℕ) : ℝ) = (2 : ℝ) ^ B := by simp [N]
  rw [← hNc]
  have hN : (0 : ℝ) < N := by positivity
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hdiv : ((N / m : ℕ) : ℝ) ≤ (N : ℝ) / m := Nat.cast_div_le
  have h1 : (1 : ℝ) ≤ (N : ℝ) / m := by
    rw [le_div_iff₀ hmr]; simp only [one_mul]; exact_mod_cast hB
  rw [div_le_div_iff₀ hN (by positivity)]
  have hc' : (((Finset.range N).filter (fun v => P + v % m = x)).card : ℝ) ≤ 2 * ((N : ℝ) / m) := by
    calc _ ≤ ((N / m + 1 : ℕ) : ℝ) := by exact_mod_cast hc
      _ ≤ _ := by push_cast; linarith
  have : (m : ℝ) = 3 * P := by simp [m]
  rw [← this]
  calc _ ≤ 2 * ((N : ℝ) / m) * m := mul_le_mul_of_nonneg_right hc' hmr.le
    _ = 2 * N := by field_simp
theorem coinProb_cand_mem_le (P B : ℕ) (X : Finset ℕ) (hP : 1 ≤ P) (hB : 3 * P ≤ 2 ^ B) :
    coinProb (fun ω : Fin B → Fin 2 => cand P (bitsOf ω) ∈ X) ≤ X.card * (2 / (3 * P)) := by
  calc _ = coinProb (fun ω : Fin B → Fin 2 => ∃ x ∈ X, cand P (bitsOf ω) = x) := by
        apply coinProb_congr; intro ω; simp
    _ ≤ _ := coinProb_exists_finset_le_card_mul _ _ _ (fun x _ => coinProb_cand_eq_le P B x hP hB)
theorem coinProb_cand_prime_ge (P B : ℕ) (hP : 1 ≤ P) (hB : 3 * P ≤ 2 ^ B) :
    ((primesIco P).card : ℝ) / (6 * P) ≤
      coinProb (fun ω : Fin B → Fin 2 => (cand P (bitsOf ω)).Prime) := by
  classical
  rw [show (fun ω : Fin B → Fin 2 => (cand P (bitsOf ω)).Prime)
      = (fun ω => (fun v => (P + v % (3 * P)).Prime) (natOfBits (bitsOf ω))) from rfl, coinProb_bits B (fun v => (P + v % (3 * P)).Prime)]
  set N := 2 ^ B
  set m := 3 * P
  have hm : 0 < m := by omega
  set s := (Finset.range N).filter (fun v => (P + v % m).Prime)
  have hfib : s.card = ∑ p ∈ primesIco P, (s.filter (fun v => P + v % m = p)).card := by
    apply Finset.card_eq_sum_card_fiberwise
    intro v hv
    rw [Finset.mem_coe] at hv
    simp only [s, Finset.mem_filter] at hv
    show P + v % m ∈ (primesIco P : Set ℕ)
    rw [Finset.mem_coe, primesIco, Finset.mem_filter, Finset.mem_Ico]
    have := Nat.mod_lt v hm
    exact ⟨⟨by omega, by omega⟩, hv.2⟩
  have hlow : (primesIco P).card * (N / m) ≤ s.card := by
    rw [hfib, show (primesIco P).card * (N / m) = ∑ _p ∈ primesIco P, N / m by simp]
    apply Finset.sum_le_sum
    intro p hp
    rw [primesIco, Finset.mem_filter, Finset.mem_Ico] at hp
    calc N / m ≤ ((Finset.range N).filter (fun v => v % m = p - P)).card :=
          card_range_mod_eq_ge N m (p - P) (by omega)
      _ ≤ _ := by
          apply Finset.card_le_card
          intro v hv
          simp only [s, Finset.mem_filter] at hv ⊢
          have hpv : P + v % m = p := by omega
          exact ⟨⟨hv.1, by rw [hpv]; exact hp.2⟩, hpv⟩
  have h2 : N ≤ 2 * m * (N / m) := le_two_mul_div N m hm hB
  have hNc : ((N : ℕ) : ℝ) = (2 : ℝ) ^ B := by simp [N]
  rw [← hNc]
  have hN : (0 : ℝ) < N := by positivity
  have hPr : (0 : ℝ) < P := by exact_mod_cast (show 0 < P by omega)
  rw [div_le_div_iff₀ (by positivity) hN]
  have hlowr : ((primesIco P).card : ℝ) * ((N / m : ℕ) : ℝ) ≤ s.card := by exact_mod_cast hlow
  have h2r : (N : ℝ) ≤ 2 * (3 * P) * ((N / m : ℕ) : ℝ) := by
    have : ((2 * m * (N / m) : ℕ) : ℝ) = 2 * (3 * P) * ((N / m : ℕ) : ℝ) := by
      simp [m]
    rw [← this]; exact_mod_cast h2
  have hc0 : (0 : ℝ) ≤ (primesIco P).card := by positivity
  calc ((primesIco P).card : ℝ) * (N : ℝ)
        ≤ (primesIco P).card * (2 * (3 * P) * ((N / m : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left h2r hc0
    _ = ((primesIco P).card * ((N / m : ℕ) : ℝ)) * (6 * P) := by ring
    _ ≤ s.card * (6 * P) := mul_le_mul_of_nonneg_right hlowr (by positivity)
theorem coinProb_cand_prime_ge_lenP (P B : ℕ) (hP : 2 ^ 20 ≤ P) (hB : 3 * P ≤ 2 ^ B) :
    1 / (6 * (lenP P : ℝ)) ≤ coinProb (fun ω : Fin B → Fin 2 => (cand P (bitsOf ω)).Prime) := by
  refine le_trans ?_ (coinProb_cand_prime_ge P B (by omega) hB)
  have hd := primesIco_card_mul_lenP P hP
  have hl : 0 < lenP P := Nat.succ_pos _
  have hPr : (0 : ℝ) < P := by exact_mod_cast (show 0 < P by omega)
  have hlr : (0 : ℝ) < lenP P := by exact_mod_cast hl
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : (P : ℝ) ≤ (primesIco P).card * lenP P := by exact_mod_cast hd
  nlinarith
theorem coinProb_noPrime_eq (P B t : ℕ) :
    coinProb (fun ω : Fin t → Fin B → Fin 2 => ∀ i, ¬ (cand P (bitsOf (ω i))).Prime)
      = (1 - coinProb (fun ω : Fin B → Fin 2 => (cand P (bitsOf ω)).Prime)) ^ t := by
  rw [coinProb_pi_forall (Ω := fun _ => Fin B → Fin 2) (fun _ ω => ¬ (cand P (bitsOf ω)).Prime)]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [coinProb_not]
theorem one_sub_pow_mul_le (m s : ℕ) (hm : 1 ≤ m) (q : ℝ) (hq : 1 / (m : ℝ) ≤ q) (hq1 : q ≤ 1) :
    (1 - q) ^ (m * s) ≤ (1 / 2) ^ s := by
  rw [pow_mul]
  apply pow_le_pow_left₀ (pow_nonneg (by linarith) _)
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  calc (1 - q) ^ m ≤ (Real.exp (-(1 / (m : ℝ)))) ^ m := by
        apply pow_le_pow_left₀ (by linarith)
        linarith [Real.one_sub_le_exp_neg (1 / (m : ℝ))]
    _ = Real.exp (-1) := by
        rw [← Real.exp_nat_mul]; congr 1; field_simp
    _ ≤ 1 / 2 := by
        rw [Real.exp_neg, ← one_div]
        have := Real.add_one_le_exp 1
        rw [div_le_div_iff₀ (Real.exp_pos 1) (by norm_num)]
        linarith
theorem coinProb_noPrime_le (P s : ℕ) (hP : 2 ^ 20 ≤ P) :
    coinProb (fun ω : Fin (primeTrials P s) → Fin (primeBits P) → Fin 2 =>
      ∀ i, ¬ (cand P (bitsOf (ω i))).Prime) ≤ (1 / 2) ^ s := by
  rw [coinProb_noPrime_eq]
  unfold primeTrials
  apply one_sub_pow_mul_le (6 * lenP P) s (by unfold lenP; omega)
  · have := coinProb_cand_prime_ge_lenP P (primeBits P) hP (primeBits_spec P).le
    push_cast; exact this
  · exact coinProb_le_one _
theorem half_pow_lenP_le (P : ℕ) (hP : 1 ≤ P) : (1 / 2 : ℝ) ^ lenP P ≤ 1 / P := by
  have h := lenP_spec P
  have hPr : (0 : ℝ) < P := by exact_mod_cast (show 0 < P by omega)
  rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) hPr, one_mul]
  have : (P : ℝ) ≤ (2 : ℝ) ^ lenP P := by exact_mod_cast (by omega : P ≤ 2 ^ lenP P)
  linarith
theorem coinProb_pickPrime_bad_le (P B t : ℕ) (hP : 1 ≤ P) (hB : 3 * P ≤ 2 ^ B)
    (Bad : ℕ → Prop) (X : Finset ℕ) (hX : ∀ x, Bad x → x.Prime → P ≤ x → x < 4 * P → x ∈ X) :
    coinProb (fun ω : Fin t → Fin B → Fin 2 => Bad (pickPrime P B t ω))
      ≤ t * (X.card * (2 / (3 * P)))
        + coinProb (fun ω : Fin t → Fin B → Fin 2 => ∀ i, ¬ (cand P (bitsOf (ω i))).Prime) := by
  calc _ ≤ coinProb (fun ω : Fin t → Fin B → Fin 2 =>
          (∃ i, cand P (bitsOf (ω i)) ∈ X) ∨ ∀ i, ¬ (cand P (bitsOf (ω i))).Prime) := by
        apply coinProb_mono
        intro ω hbad
        rcases pickPrime_cases P B t ω with ⟨i, hi⟩ | h
        · left; refine ⟨i, ?_⟩
          rw [← hi]
          have hm := pickPrime_mem P B t hP ω
          exact hX _ hbad (pickPrime_prime P B t ω) hm.1 hm.2
        · right; exact h
    _ ≤ coinProb (fun ω : Fin t → Fin B → Fin 2 => ∃ i, cand P (bitsOf (ω i)) ∈ X)
        + coinProb (fun ω : Fin t → Fin B → Fin 2 => ∀ i, ¬ (cand P (bitsOf (ω i))).Prime) :=
        coinProb_or_le _ _
    _ ≤ _ := by
        gcongr
        calc _ ≤ ∑ i : Fin t, coinProb (fun ω : Fin t → Fin B → Fin 2 => cand P (bitsOf (ω i)) ∈ X) :=
              coinProb_exists_le _
          _ = ∑ _i : Fin t, coinProb (fun ω : Fin B → Fin 2 => cand P (bitsOf ω) ∈ X) := by
              apply Finset.sum_congr rfl; intro i _
              exact coinProb_pi_coord i (fun ω : Fin B → Fin 2 => cand P (bitsOf ω) ∈ X)
          _ ≤ ∑ _i : Fin t, (X.card * (2 / (3 * P)) : ℝ) :=
              Finset.sum_le_sum (fun _ _ => coinProb_cand_mem_le P B X hP hB)
          _ = _ := by simp
theorem coinProb_pickPrime_eq_le (P B t x : ℕ) (hP : 1 ≤ P) (hB : 3 * P ≤ 2 ^ B) :
    coinProb (fun ω : Fin t → Fin B → Fin 2 => pickPrime P B t ω = x)
      ≤ t * (2 / (3 * P))
        + coinProb (fun ω : Fin t → Fin B → Fin 2 => ∀ i, ¬ (cand P (bitsOf (ω i))).Prime) := by
  have h := coinProb_pickPrime_bad_le P B t hP hB (· = x) {x} (by intro y hy _ _ _; simp [hy])
  simpa using h
theorem coinProb_pickPrime_bad_le' (P s : ℕ) (hP : 2 ^ 20 ≤ P)
    (Bad : ℕ → Prop) (X : Finset ℕ) (hX : ∀ x, Bad x → x.Prime → P ≤ x → x < 4 * P → x ∈ X) :
    coinProb (fun ω : Fin (primeTrials P s) → Fin (primeBits P) → Fin 2 =>
        Bad (pickPrime P (primeBits P) (primeTrials P s) ω))
      ≤ primeTrials P s * (X.card * (2 / (3 * P))) + (1 / 2) ^ s := by
  have h := coinProb_pickPrime_bad_le P (primeBits P) (primeTrials P s) (by omega)
    (primeBits_spec P).le Bad X hX
  have h2 := coinProb_noPrime_le P s hP
  linarith
theorem coinProb_pickPrime_bad_le_lenP (P : ℕ) (hP : 2 ^ 20 ≤ P)
    (Bad : ℕ → Prop) (X : Finset ℕ) (hX : ∀ x, Bad x → x.Prime → P ≤ x → x < 4 * P → x ∈ X) :
    coinProb (fun ω : Fin (primeTrials P (lenP P)) → Fin (primeBits P) → Fin 2 =>
        Bad (pickPrime P (primeBits P) (primeTrials P (lenP P)) ω))
      ≤ primeTrials P (lenP P) * (X.card * (2 / (3 * P))) + 1 / P := by
  have h := coinProb_pickPrime_bad_le' P (lenP P) hP Bad X hX
  have h2 := half_pow_lenP_le P (by omega)
  linarith
end HypRecov.PR

end
section
open PunctSketch
namespace HypRecov.AGM
open HypRecov.PR
theorem coinProb_eq_sum' {Ω : Type*} [Fintype Ω] (A : Ω → Prop) [DecidablePred A] :
    coinProb A = (∑ ω, (if A ω then (1 : ℝ) else 0)) / (Fintype.card Ω : ℝ) := by
  rw [coinProb_eq, Finset.sum_boole]
theorem coinProb_prod_fiber_snd {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂] (E : Ω₁ → Ω₂ → Prop)
    (δ : ℝ) (hδ : 0 ≤ δ) (h : ∀ b, coinProb (fun a => E a b) ≤ δ) :
    coinProb (fun c : Ω₁ × Ω₂ => E c.1 c.2) ≤ δ := by
  classical
  rcases isEmpty_or_nonempty Ω₁ with h1 | h1
  · rw [coinProb_eq_zero_of_forall (fun c => (h1.false c.1).elim)]; exact hδ
  rcases isEmpty_or_nonempty Ω₂ with h2 | h2
  · rw [coinProb_eq_zero_of_forall (fun c => (h2.false c.2).elim)]; exact hδ
  have c1 : (0 : ℝ) < Fintype.card Ω₁ := by exact_mod_cast Fintype.card_pos
  have c2 : (0 : ℝ) < Fintype.card Ω₂ := by exact_mod_cast Fintype.card_pos
  rw [coinProb_eq_sum', Fintype.card_prod, Fintype.sum_prod_type_right, div_le_iff₀ (by positivity)]
  have hb : ∀ b, ∑ a, (if E a b then (1 : ℝ) else 0) ≤ δ * Fintype.card Ω₁ := by
    intro b
    have := h b
    rwa [coinProb_eq_sum', div_le_iff₀ c1] at this
  calc ∑ b, ∑ a, (if E a b then (1 : ℝ) else 0) ≤ ∑ _b : Ω₂, δ * Fintype.card Ω₁ :=
        Finset.sum_le_sum (fun b _ => hb b)
    _ = δ * ((Fintype.card Ω₁ * Fintype.card Ω₂ : ℕ) : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; push_cast; ring
theorem coinProb_prod_fiber_fst {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂] (E : Ω₁ → Ω₂ → Prop)
    (δ : ℝ) (hδ : 0 ≤ δ) (h : ∀ a, coinProb (fun b => E a b) ≤ δ) :
    coinProb (fun c : Ω₁ × Ω₂ => E c.1 c.2) ≤ δ := by
  have := coinProb_comp_equiv (Equiv.prodComm Ω₁ Ω₂) (fun c : Ω₂ × Ω₁ => E c.2 c.1)
  rw [← coinProb_congr (fun _ => Iff.rfl)] at this
  simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap] at this
  rw [this]
  exact coinProb_prod_fiber_snd (fun b a => E a b) δ hδ h
theorem coinProb_pi_fiber {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω₀ : Type*} [Fintype Ω₀]
    [Nonempty Ω₀] (t : ι) {X : Type*} (g : (ι → Ω₀) → X)
    (hg : ∀ ω c, g (Function.update ω t c) = g ω) (E : X → Ω₀ → Prop) (δ : ℝ) (hδ : 0 ≤ δ)
    (h : ∀ x, coinProb (E x) ≤ δ) :
    coinProb (fun ω : ι → Ω₀ => E (g ω) (ω t)) ≤ δ := by
  classical
  set e := Equiv.piSplitAt t (fun _ : ι => Ω₀)
  have hsymm : ∀ c c' r, e.symm (c, r) = Function.update (e.symm (c', r)) t c := by
    intro c c' r; funext j
    by_cases hj : j = t
    · subst hj; simp [e, Equiv.piSplitAt]
    · simp [e, Equiv.piSplitAt, hj]
  obtain ⟨c0⟩ := (inferInstance : Nonempty Ω₀)
  have h1 : coinProb (fun ω : ι → Ω₀ => E (g ω) (ω t))
      = coinProb (fun pr : Ω₀ × ({j // j ≠ t} → Ω₀) => E (g (e.symm (c0, pr.2))) pr.1) := by
    rw [← coinProb_comp_equiv e]
    apply coinProb_congr; intro ω
    have : ω = Function.update (e.symm (c0, (e ω).2)) t (e ω).1 := by
      rw [← hsymm]; simp
    conv_lhs => rw [this, hg]
    simp [e, Equiv.piSplitAt]
  rw [h1]
  exact coinProb_prod_fiber_snd (fun c r => E (g (e.symm (c0, r))) c) δ hδ (fun r => h _)
end HypRecov.AGM

end
section
open PunctSketch
namespace HypRecov.VER
theorem coinProb_prod_le {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂] [Nonempty Ω₂]
    (A : Ω₁ × Ω₂ → Prop) (B : Ω₁ → Prop) (δ : ℝ) (hδ : 0 ≤ δ)
    (h : ∀ a, ¬ B a → coinProb (fun b => A (a, b)) ≤ δ) : coinProb A ≤ coinProb B + δ := by
  classical
  have hN2 : (0 : ℝ) < Fintype.card Ω₂ := by exact_mod_cast Fintype.card_pos
  have hfib : ∀ a, (((Finset.univ.filter (fun b => A (a, b))).card : ℝ)) ≤
      Fintype.card Ω₂ * ((if B a then 1 else 0) + δ) := by
    intro a
    by_cases hB : B a
    · simp only [hB, if_true]
      have h1 := Finset.card_filter_le (Finset.univ : Finset Ω₂) (fun b => A (a, b))
      rw [Finset.card_univ] at h1
      have h2 : (((Finset.univ.filter (fun b => A (a, b))).card : ℝ)) ≤ Fintype.card Ω₂ := by
        exact_mod_cast h1
      nlinarith
    · have h1 := h a hB
      rw [PR.coinProb_eq, div_le_iff₀ hN2] at h1
      simp only [hB, if_false, zero_add]; linarith
  have hcard : ((Finset.univ.filter A).card : ℝ) =
      ∑ a, ((Finset.univ.filter (fun b => A (a, b))).card : ℝ) := by
    simp only [Finset.card_filter]; push_cast
    rw [Fintype.sum_prod_type]
  rcases isEmpty_or_nonempty Ω₁ with h1 | h1
  · have : coinProb A = 0 := by
      rw [PR.coinProb_eq]; simp
    rw [this]; linarith [PR.coinProb_nonneg B]
  · have hN1 : (0 : ℝ) < Fintype.card Ω₁ := by exact_mod_cast Fintype.card_pos
    rw [PR.coinProb_eq A, PR.coinProb_eq B, Fintype.card_prod, hcard]
    push_cast
    rw [div_le_iff₀ (by positivity)]
    calc ∑ a, ((Finset.univ.filter (fun b => A (a, b))).card : ℝ)
        ≤ ∑ a, (Fintype.card Ω₂ : ℝ) * ((if B a then 1 else 0) + δ) :=
          Finset.sum_le_sum (fun a _ => hfib a)
      _ = (Fintype.card Ω₂ : ℝ) * ((Finset.univ.filter B).card + Fintype.card Ω₁ * δ) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_boole]
          simp
      _ = _ := by field_simp
theorem coinProb_pi_le_of_update {ι Y : Type*} [Fintype ι] [DecidableEq ι] [Fintype Y] [Nonempty Y]
    (k : ι) (A : (ι → Y) → Prop) (δ : ℝ) (hδ : 0 ≤ δ)
    (h : ∀ ω, coinProb (fun y => A (Function.update ω k y)) ≤ δ) : coinProb A ≤ δ := by
  classical
  let e : (ι → Y) ≃ ({j // j ≠ k} → Y) × Y :=
    (Equiv.piSplitAt k (fun _ => Y)).trans (Equiv.prodComm _ _)
  have h1 := PR.coinProb_comp_equiv e.symm A
  rw [← h1]
  have h2 := coinProb_prod_le (fun x => A (e.symm x)) (fun _ => False) δ hδ ?_
  · rw [PR.coinProb_false] at h2; linarith
  · intro ρ _
    obtain ⟨y0⟩ := (inferInstance : Nonempty Y)
    have heq : ∀ y, e.symm (ρ, y) = Function.update (e.symm (ρ, y0)) k y := by
      intro y
      funext j
      by_cases hj : j = k
      · subst hj; simp [e, Equiv.piSplitAt_symm_apply]
      · simp [e, Equiv.piSplitAt_symm_apply, hj, Function.update_of_ne hj]
    refine le_trans (le_of_eq (PR.coinProb_congr (fun y => ?_))) (h (e.symm (ρ, y0)))
    rw [heq y]
def AffIn {F : Type*} [CommRing F] {m d : ℕ} (t : Fin m) (Φ : (Fin m → Fin d → F) → F) : Prop :=
  ∃ α : (Fin m → Fin d → F) → F, ∃ β : (Fin m → Fin d → F) → Fin d → F,
    ∀ θ x, Φ (Function.update θ t x) = α θ + ∑ j, β θ j * x j
theorem coinProb_affine_zero {F : Type*} [Field F] {d : ℕ} {Ωc : Type*} [Fintype Ωc] [Nonempty Ωc]
    (dec : Ωc → F) (μ : ℝ) (hμ0 : 0 ≤ μ) (hμ : ∀ x, coinProb (fun y => dec y = x) ≤ μ)
    (α : F) (β : Fin d → F) (hne : α ≠ 0 ∨ ∃ j, β j ≠ 0) :
    coinProb (fun y : Fin d → Ωc => α + ∑ j, β j * dec (y j) = 0) ≤ μ := by
  classical
  by_cases hb : ∃ j, β j ≠ 0
  · obtain ⟨j, hj⟩ := hb
    apply coinProb_pi_le_of_update j _ μ hμ0
    intro y
    set c := α + ∑ j' ∈ Finset.univ \ {j}, β j' * dec (y j')
    refine le_trans (PR.coinProb_mono ?_) (hμ (-c / β j))
    intro y' hy'
    have hs : ∑ j', β j' * dec (Function.update y j y' j')
        = ∑ j', Function.update (fun j' => β j' * dec (y j')) j (β j * dec y') j' := by
      apply Finset.sum_congr rfl; intro j' _
      by_cases h : j' = j
      · subst h; simp
      · simp [Function.update_of_ne h]
    rw [hs, Finset.sum_update_of_mem (Finset.mem_univ j)] at hy'
    field_simp
    linear_combination hy'
  · push Not at hb
    have hα : α ≠ 0 := by
      rcases hne with h | ⟨j, hj⟩
      · exact h
      · exact absurd (hb j) hj
    refine le_trans (le_of_eq (PR.coinProb_eq_zero_of_forall ?_)) hμ0
    intro y hy
    simp [hb] at hy
    exact hα hy
theorem exists_step (P : ℕ → Prop) (h0 : ¬ P 0) : ∀ m, P m → ∃ k < m, ¬ P k ∧ P (k + 1)
  | 0, hm => absurd hm h0
  | m + 1, hm => by
    by_cases hP : P m
    · obtain ⟨k, hk, h⟩ := exists_step P h0 m hP
      exact ⟨k, by omega, h⟩
    · exact ⟨m, by omega, hP, hm⟩
theorem coinProb_blocks_zero {F : Type*} [Field F] {m d : ℕ} {Ωc : Type*} [Fintype Ωc] [Nonempty Ωc]
    (dec : Ωc → F) (μ : ℝ) (hμ0 : 0 ≤ μ) (hμ : ∀ x, coinProb (fun y => dec y = x) ≤ μ)
    (Φ : (Fin m → Fin d → F) → F) (hΦ : ∀ t, AffIn t Φ) (θs : Fin m → Fin d → F) (hθs : Φ θs ≠ 0) :
    coinProb (fun ω : Fin m → Fin d → Ωc => Φ (fun t j => dec (ω t j)) = 0) ≤ m * μ := by
  classical
  let hyb : ℕ → (Fin m → Fin d → Ωc) → Fin m → Fin d → F :=
    fun k ω t => if t.val < k then (fun j => dec (ω t j)) else θs t
  let Z : ℕ → (Fin m → Fin d → Ωc) → Prop := fun k ω => Φ (hyb k ω) = 0
  have hZ0 : ∀ ω, ¬ Z 0 ω := by
    intro ω; simp only [Z, hyb, Nat.not_lt_zero, if_false]; exact hθs
  have hZm : ∀ ω, hyb m ω = fun t j => dec (ω t j) := by
    intro ω; funext t; simp [hyb, t.2]
  calc _ ≤ coinProb (fun ω => ∃ t : Fin m, ¬ Z t.val ω ∧ Z (t.val + 1) ω) := by
        apply PR.coinProb_mono
        intro ω hω
        have hm : Z m ω := by simp only [Z]; rw [hZm]; exact hω
        obtain ⟨k, hk, h1, h2⟩ := exists_step (fun k => Z k ω) (hZ0 ω) m hm
        exact ⟨⟨k, hk⟩, h1, h2⟩
    _ ≤ ∑ t : Fin m, coinProb (fun ω => ¬ Z t.val ω ∧ Z (t.val + 1) ω) := PR.coinProb_exists_le _
    _ ≤ ∑ _t : Fin m, μ := by
        apply Finset.sum_le_sum
        intro t _
        apply coinProb_pi_le_of_update t _ μ hμ0
        intro ω
        obtain ⟨α, β, hαβ⟩ := hΦ t
        have hk : ∀ y, hyb t.val (Function.update ω t y) = hyb t.val ω := by
          intro y; funext t'
          by_cases h : t' = t
          · subst h; simp [hyb]
          · simp [hyb, Function.update_of_ne h]
        have hk1 : ∀ y, hyb (t.val + 1) (Function.update ω t y)
            = Function.update (hyb t.val ω) t (fun j => dec (y j)) := by
          intro y; funext t'
          by_cases h : t' = t
          · subst h; simp [hyb]
          · have : t'.val ≠ t.val := fun h' => h (Fin.ext h')
            have h2 : (t'.val < t.val + 1) ↔ t'.val < t.val := by omega
            simp [hyb, Function.update_of_ne h, h2]
        by_cases hz : Z t.val ω
        · refine le_trans (le_of_eq (PR.coinProb_eq_zero_of_forall ?_)) hμ0
          intro y hy; rw [show Z t.val (Function.update ω t y) ↔ Z t.val ω by simp only [Z, hk]] at hy
          exact hy.1 hz
        · have hself : Function.update (hyb t.val ω) t (θs t) = hyb t.val ω := by
            funext t'
            by_cases h : t' = t
            · subst h; simp [hyb]
            · simp [Function.update_of_ne h]
          have hne : α (hyb t.val ω) ≠ 0 ∨ ∃ j, β (hyb t.val ω) j ≠ 0 := by
            by_contra hc
            push Not at hc
            apply hz
            simp only [Z]
            rw [← hself, hαβ, hc.1]
            simp [hc.2]
          refine le_trans (PR.coinProb_mono ?_)
            (coinProb_affine_zero dec μ hμ0 hμ (α (hyb t.val ω)) (β (hyb t.val ω)) hne)
          intro y hy
          have := hy.2
          simp only [Z] at this
          rw [hk1, hαβ] at this
          exact this
    _ = m * μ := by simp
end HypRecov.VER

end


