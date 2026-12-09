-- Prove2me | solution 1 for SchedSurvey.OPmtn.exists_decrementing_set
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-12-09T15:37:14.812818+00:00
-- url     : https://prove2.me/submissions/8e4de51b-8472-4287-9dec-8f75a47b80a0

import Mathlib
import Definitions.hex_db.hex_34.Def_SchedSurvey_OPmtn_Model

namespace SchedSurveyAux

open Finset

/-- A consequence of Birkhoff's theorem: a nonnegative square matrix with all line sums equal to
`s > 0` has a permutation in its support. -/
lemma exists_perm_pos {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) (s : ℝ)
    (hs : 0 < s) (hM0 : ∀ i j, 0 ≤ M i j) (hr : ∀ i, ∑ j, M i j = s) (hc : ∀ j, ∑ i, M i j = s) :
    ∃ σ : Equiv.Perm ι, ∀ i, 0 < M i (σ i) := by
  obtain ⟨M', hM', hMeq⟩ := (exists_mem_doublyStochastic_eq_smul_iff hs.le).mpr ⟨hM0, hr, hc⟩
  obtain ⟨w, hw0, hw1, hwM⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hM'
  obtain ⟨σ, hσ⟩ : ∃ σ, 0 < w σ := by
    by_contra h
    push_neg at h
    have : ∑ σ, w σ = 0 := Finset.sum_eq_zero (fun σ _ => le_antisymm (h σ) (hw0 σ))
    rw [hw1] at this; exact one_ne_zero this
  refine ⟨σ, fun i => ?_⟩
  have hentry : M' i (σ i) = ∑ τ, w τ * (τ.permMatrix ℝ) i (σ i) := by
    rw [← hwM]; simp [Matrix.sum_apply]
  have hterm : ∀ τ, 0 ≤ w τ * (τ.permMatrix ℝ) i (σ i) := by
    intro τ
    apply mul_nonneg (hw0 τ)
    simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
    split_ifs <;> norm_num
  have hge : w σ * (σ.permMatrix ℝ) i (σ i) ≤ M' i (σ i) := by
    rw [hentry]
    exact Finset.single_le_sum (fun τ _ => hterm τ) (Finset.mem_univ σ)
  have h1 : (σ.permMatrix ℝ) i (σ i) = 1 := by
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
  rw [h1, mul_one] at hge
  rw [hMeq]
  simp only [Matrix.smul_apply, smul_eq_mul]
  exact mul_pos hs (lt_of_lt_of_le hσ hge)

end SchedSurveyAux

open SchedSurvey.OPmtn

theorem solution {m n : ℕ} (P : Fin m → Fin n → ℝ) (hP : ∀ i j, 0 ≤ P i j)
    (hP0 : P ≠ 0) (C : ℝ) (hC : IsMaxLoad P C) :
    ∃ S : Finset (Fin m × Fin n), IsDecrementingSet P C S := by
  classical
  obtain ⟨hrow, hcol, -⟩ := hC
  -- `C > 0`
  have hCpos : 0 < C := by
    by_contra hneg
    push_neg at hneg
    apply hP0
    funext i j
    have h1 : P i j ≤ rowSum P i := by
      unfold rowSum
      exact Finset.single_le_sum (fun j _ => hP i j) (Finset.mem_univ j)
    have := hrow i
    show P i j = 0
    exact le_antisymm (by linarith) (hP i j)
  -- the augmented matrix
  let Q : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ := fun r c =>
    match r, c with
    | Sum.inl i, Sum.inr j => P i j
    | Sum.inl i, Sum.inl i' => if i = i' then C - rowSum P i else 0
    | Sum.inr j', Sum.inr j => if j = j' then C - colSum P j else 0
    | Sum.inr j', Sum.inl i' => P i' j'
  have hQ0 : ∀ r c, 0 ≤ Q r c := by
    intro r c
    rcases r with i | j' <;> rcases c with i' | j
    · show 0 ≤ (if i = i' then C - rowSum P i else 0)
      split_ifs
      · linarith [hrow i]
      · exact le_refl 0
    · exact hP i j
    · exact hP i' j'
    · show 0 ≤ (if j = j' then C - colSum P j else 0)
      split_ifs
      · linarith [hcol j]
      · exact le_refl 0
  have hQr : ∀ r, ∑ c, Q r c = C := by
    intro r
    rw [Fintype.sum_sum_type]
    rcases r with i | j'
    · show (∑ i', (if i = i' then C - rowSum P i else 0)) + ∑ j, P i j = C
      rw [Finset.sum_ite_eq]
      simp only [Finset.mem_univ, if_true]
      unfold rowSum; ring
    · show (∑ i', P i' j') + ∑ j, (if j = j' then C - colSum P j else 0) = C
      rw [Finset.sum_ite_eq']
      simp only [Finset.mem_univ, if_true]
      unfold colSum; ring
  have hQc : ∀ c, ∑ r, Q r c = C := by
    intro c
    rw [Fintype.sum_sum_type]
    rcases c with i' | j
    · show (∑ i, (if i = i' then C - rowSum P i else 0)) + ∑ j', P i' j' = C
      rw [Finset.sum_ite_eq']
      simp only [Finset.mem_univ, if_true]
      unfold rowSum; ring
    · show (∑ i, P i j) + ∑ j', (if j = j' then C - colSum P j else 0) = C
      rw [Finset.sum_ite_eq]
      simp only [Finset.mem_univ, if_true]
      unfold colSum; ring
  obtain ⟨σ, hσ⟩ := SchedSurveyAux.exists_perm_pos Q C hCpos hQ0 hQr hQc
  refine ⟨Finset.univ.filter (fun x : Fin m × Fin n => σ (Sum.inl x.1) = Sum.inr x.2), ?_, ?_, ?_⟩
  · intro x hx
    rw [Finset.mem_filter] at hx
    have := hσ (Sum.inl x.1)
    rw [hx.2] at this
    exact this
  · intro i
    constructor
    · rw [Finset.card_le_one]
      intro a ha b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      have h2 : Sum.inr (α := Fin m) a.2 = Sum.inr b.2 := by
        rw [← ha.1, ← hb.1, ha.2, hb.2]
      exact Prod.ext (ha.2.trans hb.2.symm) (Sum.inr_injective h2)
    · intro ht
      rw [Finset.card_eq_one]
      have hpos := hσ (Sum.inl i)
      rcases hs : σ (Sum.inl i) with i' | j
      · exfalso
        rw [hs] at hpos
        change 0 < (if i = i' then C - rowSum P i else 0) at hpos
        split_ifs at hpos
        · linarith
        · exact lt_irrefl 0 hpos
      · refine ⟨(i, j), ?_⟩
        rw [Finset.eq_singleton_iff_unique_mem]
        refine ⟨by simp [hs], ?_⟩
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        have h1 : x.1 = i := hx.2
        have h2 : σ (Sum.inl i) = Sum.inr x.2 := by rw [← h1]; exact hx.1
        rw [hs] at h2
        exact Prod.ext h1 (Sum.inr_injective h2).symm
  · intro j
    constructor
    · rw [Finset.card_le_one]
      intro a ha b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      have h2 : σ (Sum.inl a.1) = σ (Sum.inl b.1) := by
        rw [ha.1, hb.1, ha.2, hb.2]
      exact Prod.ext (Sum.inl_injective (σ.injective h2)) (ha.2.trans hb.2.symm)
    · intro ht
      rw [Finset.card_eq_one]
      have hpos := hσ (σ.symm (Sum.inr j))
      rw [Equiv.apply_symm_apply] at hpos
      rcases hs : σ.symm (Sum.inr j) with i | j'
      · refine ⟨(i, j), ?_⟩
        have hσi : σ (Sum.inl i) = Sum.inr j := by rw [← hs, Equiv.apply_symm_apply]
        rw [Finset.eq_singleton_iff_unique_mem]
        refine ⟨by simp [hσi], ?_⟩
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        have h2 : x.2 = j := hx.2
        have h3 : σ (Sum.inl x.1) = σ (Sum.inl i) := by rw [hσi, hx.1, h2]
        exact Prod.ext (Sum.inl_injective (σ.injective h3)) h2
      · exfalso
        rw [hs] at hpos
        change 0 < (if j = j' then C - colSum P j else 0) at hpos
        split_ifs at hpos
        · linarith
        · exact lt_irrefl 0 hpos

