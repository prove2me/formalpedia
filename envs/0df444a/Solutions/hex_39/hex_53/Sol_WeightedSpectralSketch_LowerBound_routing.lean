-- Prove2me | solution 1 for WeightedSpectralSketch.LowerBound.routing
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:49:32.655184+00:00
-- url     : https://prove2.me/submissions/37f01de7-ff9a-4b00-a44d-5623d8e3f8ce

import Mathlib
import Theorems.hex_5a.hex_3b.Thm_WeightedSpectralSketch_LowerBound_routing_core
import Theorems.hex_3e.hex_52.Thm_WeightedSpectralSketch_LowerBound_transition_prob

open Matrix

namespace WeightedSpectralSketch.LowerBound.RTERAux

open Classical

variable {ℓ : ℕ}

noncomputable def outM (H : Fin ℓ → Fin ℓ → Prop) (i : Fin ℓ) : ℕ :=
  (Finset.univ.filter fun j => j ≠ i ∧ ¬ H i j).card

noncomputable def inM (H : Fin ℓ → Fin ℓ → Prop) (i : Fin ℓ) : ℕ :=
  (Finset.univ.filter fun j => j ≠ i ∧ ¬ H j i).card

def Us (H : Fin ℓ → Fin ℓ → Prop) (i : Fin ℓ) : Prop :=
  100 * outM H i ≤ ℓ - 1 ∧ 100 * inM H i ≤ ℓ - 1

def Ev [NeZero ℓ] (H : Fin ℓ → Fin ℓ → Prop) : Prop :=
  100 * (Finset.univ.filter fun i => ¬ Us H i).card < ℓ ∧ Us H 0 ∧ Us H (halfBlock ℓ)

lemma outM_real (H : Fin ℓ → Fin ℓ → Prop) (i : Fin ℓ) :
    (outM H i : ℝ) = ∑ j, if j ≠ i ∧ ¬ H i j then (1 : ℝ) else 0 := by
  rw [Finset.sum_boole]; rfl

lemma inM_real (H : Fin ℓ → Fin ℓ → Prop) (i : Fin ℓ) :
    (inM H i : ℝ) = ∑ j, if j ≠ i ∧ ¬ H j i then (1 : ℝ) else 0 := by
  rw [Finset.sum_boole]; rfl

lemma markov {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) (hf : ∀ σ, 0 ≤ f σ) (a : ℝ) :
    ((Finset.univ.filter fun σ => a ≤ f σ).card : ℝ) * a ≤ ∑ σ, f σ := by
  calc ((Finset.univ.filter fun σ => a ≤ f σ).card : ℝ) * a
      = ∑ σ ∈ Finset.univ.filter (fun σ => a ≤ f σ), a := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ σ ∈ Finset.univ.filter (fun σ => a ≤ f σ), f σ :=
        Finset.sum_le_sum fun σ hσ => (Finset.mem_filter.1 hσ).2
    _ ≤ ∑ σ, f σ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun σ _ _ => hf σ

lemma sum_in_eq (H : Fin ℓ → Fin ℓ → Prop) : ∑ i, (inM H i : ℝ) = ∑ i, (outM H i : ℝ) := by
  simp only [outM_real, inM_real]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rcases eq_or_ne i j with h | h
  · subst h; simp
  · simp [h, h.symm]

lemma bad_det [NeZero ℓ] (hℓ : 1 ≤ ℓ) (H : Fin ℓ → Fin ℓ → Prop) (hn : ¬ Ev H) :
    (ℓ : ℝ) * ℓ ≤ 20000 * ∑ i, (outM H i : ℝ) ∨ (ℓ : ℝ) ≤ 100 * (outM H 0 : ℝ) ∨
      (ℓ : ℝ) ≤ 100 * (inM H 0 : ℝ) ∨ (ℓ : ℝ) ≤ 100 * (outM H (halfBlock ℓ) : ℝ) ∨
      (ℓ : ℝ) ≤ 100 * (inM H (halfBlock ℓ) : ℝ) := by
  have hU : ∀ i, ¬ Us H i → (ℓ : ℝ) ≤ 100 * (outM H i : ℝ) ∨ (ℓ : ℝ) ≤ 100 * (inM H i : ℝ) := by
    intro i hi
    simp only [Us, not_and_or, not_le] at hi
    rcases hi with h | h
    · left; exact_mod_cast (by omega : ℓ ≤ 100 * outM H i)
    · right; exact_mod_cast (by omega : ℓ ≤ 100 * inM H i)
  simp only [Ev, not_and_or] at hn
  rcases hn with h | h | h
  · left
    have h' : ℓ ≤ 100 * (Finset.univ.filter fun i => ¬ Us H i).card := by omega
    set X := Finset.univ.filter fun i => ¬ Us H i with hX
    set A := Finset.univ.filter fun i => (ℓ : ℝ) ≤ 100 * (outM H i : ℝ) with hA
    set Bs := Finset.univ.filter fun i => (ℓ : ℝ) ≤ 100 * (inM H i : ℝ) with hBs
    have hsub : X ⊆ A ∪ Bs := by
      intro i hi
      simp only [hX, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rcases hU i hi with h1 | h1
      · exact Finset.mem_union_left _ (by simp [hA, h1])
      · exact Finset.mem_union_right _ (by simp [hBs, h1])
    have hc : (X.card : ℝ) ≤ A.card + Bs.card := by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hA' : (A.card : ℝ) * ℓ ≤ ∑ i, 100 * (outM H i : ℝ) :=
      markov _ (fun i => by positivity) _
    have hB' : (Bs.card : ℝ) * ℓ ≤ ∑ i, 100 * (inM H i : ℝ) :=
      markov _ (fun i => by positivity) _
    rw [← Finset.mul_sum] at hA' hB'
    rw [sum_in_eq] at hB'
    have h'' : (ℓ : ℝ) ≤ 100 * X.card := by exact_mod_cast h'
    have hl : (0 : ℝ) ≤ ℓ := by positivity
    nlinarith [mul_le_mul_of_nonneg_right h'' hl, mul_le_mul_of_nonneg_right hc hl]
  · rcases hU _ h with h1 | h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl h1))
  · rcases hU _ h with h1 | h1
    · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h1)))

lemma sum_out {Ω : Type*} [Fintype Ω] (G : Ω → Fin ℓ → Fin ℓ → Prop) (p : ℝ) (hp : 0 ≤ p)
    (h : ∀ i j : Fin ℓ, i ≠ j →
      ((Finset.univ.filter fun σ => ¬ G σ i j).card : ℝ) ≤ p * Fintype.card Ω)
    (i : Fin ℓ) : ∑ σ, (outM (G σ) i : ℝ) ≤ ℓ * (p * Fintype.card Ω) := by
  simp only [outM_real]
  rw [Finset.sum_comm]
  calc ∑ j, ∑ σ, (if j ≠ i ∧ ¬ G σ i j then (1 : ℝ) else 0)
      ≤ ∑ _j : Fin ℓ, p * Fintype.card Ω := by
        refine Finset.sum_le_sum fun j _ => ?_
        rcases eq_or_ne j i with hj | hj
        · subst hj; simp; positivity
        · simp only [hj, ne_eq, not_false_eq_true, true_and]
          rw [Finset.sum_boole]; exact h i j hj.symm
    _ = ℓ * (p * Fintype.card Ω) := by simp

lemma sum_in {Ω : Type*} [Fintype Ω] (G : Ω → Fin ℓ → Fin ℓ → Prop) (p : ℝ) (hp : 0 ≤ p)
    (h : ∀ i j : Fin ℓ, i ≠ j →
      ((Finset.univ.filter fun σ => ¬ G σ i j).card : ℝ) ≤ p * Fintype.card Ω)
    (i : Fin ℓ) : ∑ σ, (inM (G σ) i : ℝ) ≤ ℓ * (p * Fintype.card Ω) := by
  simp only [inM_real]
  rw [Finset.sum_comm]
  calc ∑ j, ∑ σ, (if j ≠ i ∧ ¬ G σ j i then (1 : ℝ) else 0)
      ≤ ∑ _j : Fin ℓ, p * Fintype.card Ω := by
        refine Finset.sum_le_sum fun j _ => ?_
        rcases eq_or_ne j i with hj | hj
        · subst hj; simp; positivity
        · simp only [hj, ne_eq, not_false_eq_true, true_and]
          rw [Finset.sum_boole]; exact h j i hj
    _ = ℓ * (p * Fintype.card Ω) := by simp

lemma small_bound {Ω : Type*} [Fintype Ω] (hℓ : 1 ≤ ℓ) (g : Ω → ℕ) (q : ℝ)
    (hg : ∑ σ, (g σ : ℝ) ≤ ℓ * q) :
    ((Finset.univ.filter fun σ => (ℓ : ℝ) ≤ 100 * (g σ : ℝ)).card : ℝ) ≤ 100 * q := by
  have hm : ((Finset.univ.filter fun σ => (ℓ : ℝ) ≤ 100 * (g σ : ℝ)).card : ℝ) * ℓ ≤
      ∑ σ, 100 * (g σ : ℝ) := markov _ (fun σ => by positivity) _
  rw [← Finset.mul_sum] at hm
  have hl : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  by_contra hc
  push_neg at hc
  nlinarith [mul_lt_mul_of_pos_right hc hl]

lemma bad_bound [NeZero ℓ] (hℓ : 1 ≤ ℓ) {Ω : Type*} [Fintype Ω] (G : Ω → Fin ℓ → Fin ℓ → Prop)
    (p : ℝ) (hp : 0 ≤ p)
    (h : ∀ i j : Fin ℓ, i ≠ j →
      ((Finset.univ.filter fun σ => ¬ G σ i j).card : ℝ) ≤ p * Fintype.card Ω) :
    ((Finset.univ.filter fun σ => ¬ Ev (G σ)).card : ℝ) ≤ 20400 * p * Fintype.card Ω := by
  have hl : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  set A1 := Finset.univ.filter fun σ => (ℓ : ℝ) * ℓ ≤ 20000 * ∑ i, (outM (G σ) i : ℝ) with hA1
  set A2 := Finset.univ.filter fun σ => (ℓ : ℝ) ≤ 100 * (outM (G σ) 0 : ℝ) with hA2
  set A3 := Finset.univ.filter fun σ => (ℓ : ℝ) ≤ 100 * (inM (G σ) 0 : ℝ) with hA3
  set A4 := Finset.univ.filter fun σ => (ℓ : ℝ) ≤ 100 * (outM (G σ) (halfBlock ℓ) : ℝ) with hA4
  set A5 := Finset.univ.filter fun σ => (ℓ : ℝ) ≤ 100 * (inM (G σ) (halfBlock ℓ) : ℝ) with hA5
  have hsub : (Finset.univ.filter fun σ => ¬ Ev (G σ)) ⊆ A1 ∪ A2 ∪ A3 ∪ A4 ∪ A5 := by
    intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    rcases bad_det hℓ _ hσ with h1 | h1 | h1 | h1 | h1 <;>
      simp [hA1, hA2, hA3, hA4, hA5, h1]
  have hcard : ((Finset.univ.filter fun σ => ¬ Ev (G σ)).card : ℝ) ≤
      A1.card + A2.card + A3.card + A4.card + A5.card := by
    have h0 := Finset.card_le_card hsub
    have h1 := Finset.card_union_le (A1 ∪ A2 ∪ A3 ∪ A4) A5
    have h2 := Finset.card_union_le (A1 ∪ A2 ∪ A3) A4
    have h3 := Finset.card_union_le (A1 ∪ A2) A3
    have h4 := Finset.card_union_le A1 A2
    have : (Finset.univ.filter fun σ => ¬ Ev (G σ)).card ≤
        A1.card + A2.card + A3.card + A4.card + A5.card := by omega
    exact_mod_cast this
  have hb1 : (A1.card : ℝ) ≤ 20000 * (p * Fintype.card Ω) := by
    have hm : (A1.card : ℝ) * (ℓ * ℓ) ≤ ∑ σ, 20000 * ∑ i, (outM (G σ) i : ℝ) :=
      markov _ (fun σ => by positivity) _
    rw [← Finset.mul_sum, Finset.sum_comm] at hm
    have hs : ∑ i, ∑ σ, (outM (G σ) i : ℝ) ≤ ∑ _i : Fin ℓ, ℓ * (p * Fintype.card Ω) :=
      Finset.sum_le_sum fun i _ => sum_out G p hp h i
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    have hll : 0 < (ℓ : ℝ) * ℓ := by positivity
    by_contra hc
    push_neg at hc
    nlinarith [mul_lt_mul_of_pos_right hc hll]
  have hb2 := small_bound hℓ (fun σ => outM (G σ) 0) _ (sum_out G p hp h 0)
  have hb3 := small_bound hℓ (fun σ => inM (G σ) 0) _ (sum_in G p hp h 0)
  have hb4 := small_bound hℓ (fun σ => outM (G σ) (halfBlock ℓ)) _ (sum_out G p hp h _)
  have hb5 := small_bound hℓ (fun σ => inM (G σ) (halfBlock ℓ)) _ (sum_in G p hp h _)
  have e2 : A2 = Finset.univ.filter fun σ => (ℓ : ℝ) ≤ 100 * (outM (G σ) 0 : ℝ) := hA2
  linarith

/-! Block permutations: permute the reserve+auxiliary slot groups of the blocks, fix spare slots. -/

def blk {t s : ℕ} (ρ : Equiv.Perm (Fin ℓ)) : Equiv.Perm (Fin ℓ × Fin (t + s + 1)) where
  toFun x := if (x.2 : ℕ) < t + s then (ρ x.1, x.2) else x
  invFun x := if (x.2 : ℕ) < t + s then (ρ.symm x.1, x.2) else x
  left_inv x := by
    by_cases h : (x.2 : ℕ) < t + s <;> simp [h]
  right_inv x := by
    by_cases h : (x.2 : ℕ) < t + s <;> simp [h]

lemma blk_apply {t s : ℕ} (ρ : Equiv.Perm (Fin ℓ)) (x : Fin ℓ × Fin (t + s + 1)) :
    blk ρ x = if (x.2 : ℕ) < t + s then (ρ x.1, x.2) else x := rfl

lemma blk_symm {t s : ℕ} (ρ : Equiv.Perm (Fin ℓ)) (x : Fin ℓ × Fin (t + s + 1)) :
    (blk ρ).symm x = if (x.2 : ℕ) < t + s then (ρ.symm x.1, x.2) else x := rfl

variable {R : Type*} [Fintype R]

def blkE {t s : ℕ} (ρ : Equiv.Perm (Fin ℓ)) :
    (Fin ℓ × Fin (t + s + 1) ≃ R) ≃ (Fin ℓ × Fin (t + s + 1) ≃ R) where
  toFun σ := (blk (t := t) (s := s) ρ).trans σ
  invFun σ := (blk (t := t) (s := s) ρ).symm.trans σ
  left_inv σ := by
    show (blk (t := t) (s := s) ρ).symm.trans ((blk (t := t) (s := s) ρ).trans σ) = σ
    rw [← Equiv.trans_assoc, Equiv.symm_trans_self, Equiv.refl_trans]
  right_inv σ := by
    show (blk (t := t) (s := s) ρ).trans ((blk (t := t) (s := s) ρ).symm.trans σ) = σ
    rw [← Equiv.trans_assoc, Equiv.self_trans_symm, Equiv.refl_trans]

lemma blkE_apply {t s : ℕ} (ρ : Equiv.Perm (Fin ℓ)) (σ : Fin ℓ × Fin (t + s + 1) ≃ R) :
    blkE ρ σ = (blk (t := t) (s := s) ρ).trans σ := rfl

lemma res_blk {t s : ℕ} (σ : Fin ℓ × Fin (t + s + 1) ≃ R) (ρ : Equiv.Perm (Fin ℓ)) (i : Fin ℓ) :
    reserveSet (blkE ρ σ) i = reserveSet σ (ρ i) := by
  unfold reserveSet
  apply Finset.filter_congr
  intro v _
  simp only [blkE_apply, Equiv.symm_trans_apply, blk_symm]
  by_cases h : ((σ.symm v).2 : ℕ) < t + s
  · rw [if_pos h]; simp only [Equiv.symm_apply_eq]
  · rw [if_neg h]
    constructor
    · rintro ⟨-, h2⟩; exact absurd h2 (by omega)
    · rintro ⟨-, h2⟩; exact absurd h2 (by omega)

lemma aux_blk {t s : ℕ} (σ : Fin ℓ × Fin (t + s + 1) ≃ R) (ρ : Equiv.Perm (Fin ℓ)) (i : Fin ℓ) :
    auxSet (blkE ρ σ) i = auxSet σ (ρ i) := by
  unfold auxSet
  apply Finset.filter_congr
  intro v _
  simp only [blkE_apply, Equiv.symm_trans_apply, blk_symm]
  by_cases h : ((σ.symm v).2 : ℕ) < t + s
  · rw [if_pos h]; simp only [Equiv.symm_apply_eq]
  · rw [if_neg h]
    constructor
    · rintro ⟨-, -, h3⟩; exact absurd h3 h
    · rintro ⟨-, -, h3⟩; exact absurd h3 h

lemma sx_blk [NeZero ℓ] {t s : ℕ} (σ : Fin ℓ × Fin (t + s + 1) ≃ R) (ρ : Equiv.Perm (Fin ℓ)) :
    spareX (blkE ρ σ) = spareX σ := by
  simp [spareX, blkE_apply, blk_apply]

lemma sy_blk [NeZero ℓ] {t s : ℕ} (σ : Fin ℓ × Fin (t + s + 1) ≃ R) (ρ : Equiv.Perm (Fin ℓ)) :
    spareY (blkE ρ σ) = spareY σ := by
  simp [spareY, blkE_apply, blk_apply]

lemma rg_blk [NeZero ℓ] {t s N : ℕ} (B : Matrix (Fin N) (EdgeSlot R) ℝ)
    (σ : Fin ℓ × Fin (t + s + 1) ≃ R) (ρ : Equiv.Perm (Fin ℓ)) (i : Fin ℓ) (v : R) :
    ReserveGood B (blkE ρ σ) i v = ReserveGood B σ (ρ i) v := by
  unfold ReserveGood; rw [res_blk, sy_blk]

lemma rs_blk [NeZero ℓ] {t s N : ℕ} (B : Matrix (Fin N) (EdgeSlot R) ℝ)
    (σ : Fin ℓ × Fin (t + s + 1) ≃ R) (ρ : Equiv.Perm (Fin ℓ)) (i : Fin ℓ) (v : R) :
    rootStar B (blkE ρ σ) i v = rootStar B σ (ρ i) v := by
  unfold rootStar; rw [rg_blk, res_blk, sy_blk]

lemma bv_blk [NeZero ℓ] {t s N : ℕ} (B : Matrix (Fin N) (EdgeSlot R) ℝ)
    (σ : Fin ℓ × Fin (t + s + 1) ≃ R) (ρ : Equiv.Perm (Fin ℓ)) (i j : Fin ℓ) :
    betaVec B (blkE ρ σ) i j = betaVec B σ (ρ i) (ρ j) := by
  funext v
  unfold betaVec; rw [rg_blk, rg_blk, rs_blk, rs_blk]

lemma tr_blk [NeZero ℓ] {t s N : ℕ} (B : Matrix (Fin N) (EdgeSlot R) ℝ)
    (σ : Fin ℓ × Fin (t + s + 1) ≃ R) (ρ : Equiv.Perm (Fin ℓ)) :
    IsTransition B (blkE ρ σ) = fun a c => IsTransition B σ (ρ a) (ρ c) := by
  funext a c
  unfold IsTransition
  rw [bv_blk, sx_blk, aux_blk, rg_blk, rg_blk, Function.Injective.ne_iff ρ.injective]

end RTERAux

end WeightedSpectralSketch.LowerBound

open WeightedSpectralSketch.LowerBound

open Classical in
theorem solution {ℓ t : ℕ} [NeZero ℓ] (hℓ : 10 ≤ ℓ) (hℓe : Even ℓ) (ht : 0 < t)
    {R : Type*} [Fintype R] [DecidableEq R] (hR : Fintype.card R = ℓ * (t + 10 ^ 8 * t + 1))
    {N : ℕ} (B : Matrix (Fin N) (EdgeSlot R) ℝ) (hB : IsIncidence B)
    (hN : (N : ℝ) ≤ (ℓ : ℝ) * (t + 10 ^ 8 * t + 1 : ℕ) * t / 10 ^ 9) :
    ∃ (E : (Fin ℓ × Fin (t + 10 ^ 8 * t + 1) ≃ R) → Prop)
      (path : (Fin ℓ × Fin (t + 10 ^ 8 * t + 1) ≃ R) → List (Fin ℓ)),
      999 / 1000 ≤ prob E ∧
      (∀ σ, E σ → IsTransitionPath B σ (path σ)) ∧
      condAvg E (fun σ => (pathCost ℓ (path σ) : ℝ)) ≤ 25 * ℓ := by
  obtain ⟨P, hP⟩ := routing_core hℓ hℓe
  have hcore : ∀ G : Fin ℓ → Fin ℓ → Prop,
      (RTERAux.Ev G → (P G).head? = some 0 ∧ (P G).getLast? = some (halfBlock ℓ) ∧
          (P G).IsChain (fun a c => a < c ∧ G a c)) ∧
      (∑ ρ : Equiv.Perm (Fin ℓ),
          if RTERAux.Ev (fun a c => G (ρ a) (ρ c)) then
            (pathCost ℓ (P fun a c => G (ρ a) (ρ c)) : ℝ) else 0) ≤
        25 * (ℓ : ℝ) *
          ((Finset.univ.filter fun ρ : Equiv.Perm (Fin ℓ) =>
            RTERAux.Ev (fun a c => G (ρ a) (ρ c))).card : ℝ) := by
    intro G
    obtain ⟨h1, h2⟩ := hP G
    beta_reduce at h1 h2
    simp only [RTERAux.Ev, RTERAux.Us, RTERAux.outM, RTERAux.inM]
    exact ⟨fun hE => h1 (by convert hE <;> (ext; simp)), by convert h2 <;> (ext; simp)⟩
  have hℓ0 : (0 : ℝ) < ℓ := by exact_mod_cast (by omega : 0 < ℓ)
  have hΩ : Nonempty (Fin ℓ × Fin (t + 10 ^ 8 * t + 1) ≃ R) :=
    ⟨Fintype.equivOfCardEq (by simp [hR])⟩
  have hn : (0 : ℝ) < Fintype.card (Fin ℓ × Fin (t + 10 ^ 8 * t + 1) ≃ R) := by
    exact_mod_cast Fintype.card_pos
  refine ⟨fun σ => RTERAux.Ev (IsTransition B σ), fun σ => P (IsTransition B σ), ?_, ?_, ?_⟩
  · -- probability of the event
    have hRc : (Fintype.card R : ℝ) = ℓ * ((t + 10 ^ 8 * t + 1 : ℕ) : ℝ) := by
      rw [hR]; push_cast; ring
    have hRpos : (0 : ℝ) < Fintype.card R := by rw [hRc]; positivity
    have hpair : ∀ i j : Fin ℓ, i ≠ j →
        ((Finset.univ.filter fun σ : Fin ℓ × Fin (t + 10 ^ 8 * t + 1) ≃ R =>
            ¬ IsTransition B σ i j).card : ℝ) ≤
          (8 * (N : ℝ) / ((Fintype.card R : ℝ) * (t + 1)) +
            4 * (t : ℝ) / (((10 ^ 8 * t : ℕ) : ℝ) + 1)) *
            Fintype.card (Fin ℓ × Fin (t + 10 ^ 8 * t + 1) ≃ R) := by
      intro i j hij
      have hT := transition_prob (s := 10 ^ 8 * t) (by omega) hℓe ht hR B hB i j hij
      unfold prob at hT
      rw [le_div_iff₀ hn] at hT
      have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (fun σ : Fin ℓ × Fin (t + 10 ^ 8 * t + 1) ≃ R => IsTransition B σ i j)
      rw [Finset.card_univ] at hsplit
      have hs' : ((Finset.univ.filter fun σ : Fin ℓ × Fin (t + 10 ^ 8 * t + 1) ≃ R =>
            IsTransition B σ i j).card : ℝ) +
          ((Finset.univ.filter fun σ : Fin ℓ × Fin (t + 10 ^ 8 * t + 1) ≃ R =>
            ¬ IsTransition B σ i j).card : ℝ) =
          Fintype.card (Fin ℓ × Fin (t + 10 ^ 8 * t + 1) ≃ R) := by exact_mod_cast hsplit
      nlinarith
    have hp0 : 0 ≤ 8 * (N : ℝ) / ((Fintype.card R : ℝ) * (t + 1)) +
        4 * (t : ℝ) / (((10 ^ 8 * t : ℕ) : ℝ) + 1) := by positivity
    have hbad := RTERAux.bad_bound (by omega) (IsTransition (t := t) (s := 10 ^ 8 * t) B) _ hp0 hpair
    have hpnum : 8 * (N : ℝ) / ((Fintype.card R : ℝ) * (t + 1)) +
        4 * (t : ℝ) / (((10 ^ 8 * t : ℕ) : ℝ) + 1) ≤ 48 / 10 ^ 9 := by
      have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
      have h1 : 8 * (N : ℝ) / ((Fintype.card R : ℝ) * (t + 1)) ≤ 8 / 10 ^ 9 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have hN' : (N : ℝ) * 10 ^ 9 ≤ ℓ * ((t + 10 ^ 8 * t + 1 : ℕ) : ℝ) * t := by
          rw [le_div_iff₀ (by norm_num)] at hN; linarith
        rw [hRc]
        have hb0 : (0 : ℝ) ≤ ℓ * ((t + 10 ^ 8 * t + 1 : ℕ) : ℝ) := by positivity
        nlinarith
      have h2 : 4 * (t : ℝ) / (((10 ^ 8 * t : ℕ) : ℝ) + 1) ≤ 4 / 10 ^ 8 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        push_cast
        nlinarith
      linarith
    unfold prob
    rw [le_div_iff₀ hn]
    have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun σ : Fin ℓ × Fin (t + 10 ^ 8 * t + 1) ≃ R => RTERAux.Ev (IsTransition B σ))
    rw [Finset.card_univ] at hsplit
    have hs' : ((Finset.univ.filter fun σ : Fin ℓ × Fin (t + 10 ^ 8 * t + 1) ≃ R =>
          RTERAux.Ev (IsTransition B σ)).card : ℝ) +
        ((Finset.univ.filter fun σ : Fin ℓ × Fin (t + 10 ^ 8 * t + 1) ≃ R =>
          ¬ RTERAux.Ev (IsTransition B σ)).card : ℝ) =
        Fintype.card (Fin ℓ × Fin (t + 10 ^ 8 * t + 1) ≃ R) := by exact_mod_cast hsplit
    nlinarith [mul_le_mul_of_nonneg_right hpnum hn.le]
  · intro σ hσ
    exact (hcore (IsTransition B σ)).1 hσ
  · -- conditional expectation of the cost
    have hK : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin ℓ)) := by exact_mod_cast Fintype.card_pos
    set F : (Fin ℓ × Fin (t + 10 ^ 8 * t + 1) ≃ R) → ℝ := fun σ =>
      if RTERAux.Ev (IsTransition B σ) then (pathCost ℓ (P (IsTransition B σ)) : ℝ) else 0 with hF
    set I : (Fin ℓ × Fin (t + 10 ^ 8 * t + 1) ≃ R) → ℝ := fun σ =>
      if RTERAux.Ev (IsTransition B σ) then (1 : ℝ) else 0 with hI
    have hper : ∀ σ, ∑ ρ : Equiv.Perm (Fin ℓ), F (RTERAux.blkE ρ σ) ≤
        25 * ℓ * ∑ ρ : Equiv.Perm (Fin ℓ), I (RTERAux.blkE ρ σ) := by
      intro σ
      have h := (hcore (IsTransition B σ)).2
      simp only [hF, hI, RTERAux.tr_blk]
      rw [Finset.sum_boole]
      exact h
    have hmain : (Fintype.card (Equiv.Perm (Fin ℓ)) : ℝ) * ∑ σ, F σ ≤
        (Fintype.card (Equiv.Perm (Fin ℓ)) : ℝ) * (25 * ℓ * ∑ σ, I σ) := by
      calc (Fintype.card (Equiv.Perm (Fin ℓ)) : ℝ) * ∑ σ, F σ
          = ∑ ρ : Equiv.Perm (Fin ℓ), ∑ σ, F (RTERAux.blkE ρ σ) := by
            rw [Finset.sum_congr rfl fun ρ _ => Equiv.sum_comp (RTERAux.blkE ρ) F,
              Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = ∑ σ, ∑ ρ : Equiv.Perm (Fin ℓ), F (RTERAux.blkE ρ σ) := Finset.sum_comm
        _ ≤ ∑ σ, 25 * ℓ * ∑ ρ : Equiv.Perm (Fin ℓ), I (RTERAux.blkE ρ σ) :=
            Finset.sum_le_sum fun σ _ => hper σ
        _ = 25 * ℓ * ∑ ρ : Equiv.Perm (Fin ℓ), ∑ σ, I (RTERAux.blkE ρ σ) := by
            rw [← Finset.mul_sum, Finset.sum_comm]
        _ = (Fintype.card (Equiv.Perm (Fin ℓ)) : ℝ) * (25 * ℓ * ∑ σ, I σ) := by
            rw [Finset.sum_congr rfl fun ρ _ => Equiv.sum_comp (RTERAux.blkE ρ) I,
              Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            ring
    have hle : ∑ σ, F σ ≤ 25 * ℓ * ∑ σ, I σ := le_of_mul_le_mul_left hmain hK
    unfold condAvg
    rw [Finset.sum_filter]
    have hIc : ((Finset.univ.filter fun σ : Fin ℓ × Fin (t + 10 ^ 8 * t + 1) ≃ R =>
        RTERAux.Ev (IsTransition B σ)).card : ℝ) = ∑ σ, I σ := by
      rw [hI, Finset.sum_boole]
    rw [hIc]
    apply div_le_of_le_mul₀ (Finset.sum_nonneg fun σ _ => by rw [hI]; dsimp only; split_ifs <;> norm_num)
      (by positivity)
    exact hle
