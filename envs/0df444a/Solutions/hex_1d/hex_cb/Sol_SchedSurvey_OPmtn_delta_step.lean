-- Prove2me | solution 1 for SchedSurvey.OPmtn.delta_step
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-12-09T15:37:12.28571+00:00
-- url     : https://prove2.me/submissions/16bc1797-98d1-422b-a5e3-d4cbb428ef8b

import Mathlib
import Definitions.hex_db.hex_34.Def_SchedSurvey_OPmtn_Model
namespace SchedSurvey.OPmtn

lemma reduce_eq {m n : ℕ} (P : Fin m → Fin n → ℝ) (S : Finset (Fin m × Fin n)) (δ : ℝ)
    (i : Fin m) (j : Fin n) :
    reduce P S δ i j = P i j - (if (i, j) ∈ S then min (P i j) δ else 0) := by
  classical
  unfold reduce
  split_ifs with h
  · rcases le_total (P i j) δ with hh | hh
    · rw [min_eq_left hh, max_eq_left (by linarith)]; ring
    · rw [min_eq_right hh, max_eq_right (by linarith)]
  · ring

lemma row_reduce {m n : ℕ} (P : Fin m → Fin n → ℝ) (S : Finset (Fin m × Fin n)) (δ : ℝ)
    (i : Fin m) :
    rowSum (reduce P S δ) i = rowSum P i - ∑ j, (if (i, j) ∈ S then min (P i j) δ else 0) := by
  unfold rowSum; simp only [reduce_eq, Finset.sum_sub_distrib]

lemma col_reduce {m n : ℕ} (P : Fin m → Fin n → ℝ) (S : Finset (Fin m × Fin n)) (δ : ℝ)
    (j : Fin n) :
    colSum (reduce P S δ) j = colSum P j - ∑ i, (if (i, j) ∈ S then min (P i j) δ else 0) := by
  unfold colSum; simp only [reduce_eq, Finset.sum_sub_distrib]

lemma row_ind_one {m n : ℕ} (P : Fin m → Fin n → ℝ) (S : Finset (Fin m × Fin n)) (δ : ℝ)
    (i : Fin m) (h : (S.filter (fun x => x.1 = i)).card = 1) :
    ∃ x ∈ S, x.1 = i ∧ ∑ j, (if (i, j) ∈ S then min (P i j) δ else 0) = min (P i x.2) δ := by
  classical
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h
  have hxm : x ∈ S.filter (fun x => x.1 = i) := by rw [hx]; simp
  rw [Finset.mem_filter] at hxm
  refine ⟨x, hxm.1, hxm.2, ?_⟩
  rw [Finset.sum_eq_single x.2]
  · rw [if_pos (by rw [← hxm.2]; exact hxm.1)]
  · intro j _ hj
    rw [if_neg]
    intro hm
    have : (i, j) ∈ S.filter (fun x => x.1 = i) := by simp [hm]
    rw [hx, Finset.mem_singleton] at this
    exact hj (by rw [← this])
  · simp

lemma row_ind_zero {m n : ℕ} (P : Fin m → Fin n → ℝ) (S : Finset (Fin m × Fin n)) (δ : ℝ)
    (i : Fin m) (h : (S.filter (fun x => x.1 = i)).card = 0) :
    ∑ j, (if (i, j) ∈ S then min (P i j) δ else 0) = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro j _
  rw [if_neg]
  intro hm
  have : (i, j) ∈ S.filter (fun x => x.1 = i) := by simp [hm]
  rw [Finset.card_eq_zero.mp h] at this
  simp at this

lemma col_ind_one {m n : ℕ} (P : Fin m → Fin n → ℝ) (S : Finset (Fin m × Fin n)) (δ : ℝ)
    (j : Fin n) (h : (S.filter (fun x => x.2 = j)).card = 1) :
    ∃ x ∈ S, x.2 = j ∧ ∑ i, (if (i, j) ∈ S then min (P i j) δ else 0) = min (P x.1 j) δ := by
  classical
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h
  have hxm : x ∈ S.filter (fun x => x.2 = j) := by rw [hx]; simp
  rw [Finset.mem_filter] at hxm
  refine ⟨x, hxm.1, hxm.2, ?_⟩
  rw [Finset.sum_eq_single x.1]
  · rw [if_pos (by rw [← hxm.2]; exact hxm.1)]
  · intro i _ hi
    rw [if_neg]
    intro hm
    have : (i, j) ∈ S.filter (fun x => x.2 = j) := by simp [hm]
    rw [hx, Finset.mem_singleton] at this
    exact hi (by rw [← this])
  · simp

lemma col_ind_zero {m n : ℕ} (P : Fin m → Fin n → ℝ) (S : Finset (Fin m × Fin n)) (δ : ℝ)
    (j : Fin n) (h : (S.filter (fun x => x.2 = j)).card = 0) :
    ∑ i, (if (i, j) ∈ S then min (P i j) δ else 0) = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro i _
  rw [if_neg]
  intro hm
  have : (i, j) ∈ S.filter (fun x => x.2 = j) := by simp [hm]
  rw [Finset.card_eq_zero.mp h] at this
  simp at this

/-- each row sum of `P'` is `≤ C - δ`, with equality on tight rows -/
lemma row_step {m n : ℕ} (P : Fin m → Fin n → ℝ) (C : ℝ) (hC : IsMaxLoad P C)
    (S : Finset (Fin m × Fin n)) (hS : IsDecrementingSet P C S) (δ : ℝ)
    (hadm : Admissible P C S δ) (i : Fin m) :
    rowSum (reduce P S δ) i ≤ C - δ ∧ (rowSum P i = C → rowSum (reduce P S δ) i = C - δ) := by
  classical
  obtain ⟨h1, h2, h3, h4⟩ := hadm
  rw [row_reduce]
  have hle := (hS.2.1 i).1
  have hrow := hC.1 i
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1'
  · rw [row_ind_zero P S δ i h0]
    have hno : ∀ x ∈ S, x.1 ≠ i := by
      intro x hx hxi
      have : x ∈ S.filter (fun x => x.1 = i) := by simp [hx, hxi]
      rw [Finset.card_eq_zero.mp h0] at this; simp at this
    have := h3 i hno
    refine ⟨by linarith, fun ht => ?_⟩
    have := (hS.2.1 i).2 ht; omega
  · obtain ⟨x, hxS, hxi, hsum⟩ := row_ind_one P S δ i h1'
    rw [hsum]
    subst hxi
    by_cases ht : rowSum P x.1 = C
    · have := h1 x hxS (Or.inl ht)
      rw [min_eq_right this]
      exact ⟨by linarith, fun _ => by linarith⟩
    · have := (h2 x hxS).1 ht
      refine ⟨?_, fun h => absurd h ht⟩
      rcases le_total (P x.1 x.2) δ with hh | hh
      · rw [min_eq_left hh]; linarith
      · rw [min_eq_right hh]; linarith

lemma col_step {m n : ℕ} (P : Fin m → Fin n → ℝ) (C : ℝ) (hC : IsMaxLoad P C)
    (S : Finset (Fin m × Fin n)) (hS : IsDecrementingSet P C S) (δ : ℝ)
    (hadm : Admissible P C S δ) (j : Fin n) :
    colSum (reduce P S δ) j ≤ C - δ ∧ (colSum P j = C → colSum (reduce P S δ) j = C - δ) := by
  classical
  obtain ⟨h1, h2, h3, h4⟩ := hadm
  rw [col_reduce]
  have hle := (hS.2.2 j).1
  have hcol := hC.2.1 j
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1'
  · rw [col_ind_zero P S δ j h0]
    have hno : ∀ x ∈ S, x.2 ≠ j := by
      intro x hx hxj
      have : x ∈ S.filter (fun x => x.2 = j) := by simp [hx, hxj]
      rw [Finset.card_eq_zero.mp h0] at this; simp at this
    have := h4 j hno
    refine ⟨by linarith, fun ht => ?_⟩
    have := (hS.2.2 j).2 ht; omega
  · obtain ⟨x, hxS, hxj, hsum⟩ := col_ind_one P S δ j h1'
    rw [hsum]
    subst hxj
    by_cases ht : colSum P x.2 = C
    · have := h1 x hxS (Or.inr ht)
      rw [min_eq_right this]
      exact ⟨by linarith, fun _ => by linarith⟩
    · have := (h2 x hxS).2 ht
      refine ⟨?_, fun h => absurd h ht⟩
      rcases le_total (P x.1 x.2) δ with hh | hh
      · rw [min_eq_left hh]; linarith
      · rw [min_eq_right hh]; linarith

end SchedSurvey.OPmtn

open SchedSurvey.OPmtn

theorem solution {m n : ℕ} (P : Fin m → Fin n → ℝ) (hP : ∀ i j, 0 ≤ P i j)
    (C : ℝ) (hC : IsMaxLoad P C) (S : Finset (Fin m × Fin n))
    (hS : IsDecrementingSet P C S) (δ : ℝ) (hδ : 0 < δ) (hadm : Admissible P C S δ) :
    IsMaxLoad (reduce P S δ) (C - δ) ∧ ∀ i j, 0 ≤ reduce P S δ i j := by
  classical
  refine ⟨⟨fun i => (row_step P C hC S hS δ hadm i).1, fun j => (col_step P C hC S hS δ hadm j).1, ?_⟩, ?_⟩
  · rcases hC.2.2 with ⟨i, hi⟩ | ⟨j, hj⟩
    · exact Or.inl ⟨i, (row_step P C hC S hS δ hadm i).2 hi⟩
    · exact Or.inr ⟨j, (col_step P C hC S hS δ hadm j).2 hj⟩
  · intro i j
    unfold reduce
    split_ifs
    · exact le_max_left _ _
    · exact hP i j

