-- Prove2me | solution 1 for ProjSchedTW.ActiveSchedules.quasiactive_duration_le_dbar
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T23:36:35.354473+00:00
-- url     : https://prove2.me/submissions/7f906b98-5d84-4f9e-80a2-182b6d04f3a2

import Mathlib
import Definitions.hex_3d.hex_a9.Def_ProjSchedTW_ActiveSchedules_Project
import Definitions.hex_11.hex_98.Def_ProjSchedTW_ActiveSchedules_Shifts
set_option autoImplicit false
namespace ProjSchedTW.ActiveSchedules

variable {n : ℕ} {K : Type}

lemma exists_eps {ι : Type} (f : ι → ℝ) (s : Finset ι) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a ∈ s, 0 < f a → ε ≤ f a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a s ha ih =>
    obtain ⟨ε, hε, h⟩ := ih
    by_cases hf : 0 < f a
    · refine ⟨min ε (f a), lt_min hε hf, ?_⟩
      intro b hb hb0
      rcases Finset.mem_insert.1 hb with rfl | hb
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (h b hb hb0)
    · refine ⟨ε, hε, ?_⟩
      intro b hb hb0
      rcases Finset.mem_insert.1 hb with rfl | hb
      · exact absurd hb0 hf
      · exact h b hb hb0

lemma resource_of_order (P : Project n K) (S S' : Fin (n + 2) → ℝ)
    (hS : S ∈ resourceFeasibleSet P) (h0 : ∀ i, 0 ≤ S' i)
    (hO : ∀ i j, i ≠ j → S i + (P.p i : ℝ) ≤ S j → S' i + (P.p i : ℝ) ≤ S' j)
    (hS0 : S' 0 = 0) : S' ∈ resourceFeasibleSet P := by
  classical
  refine ⟨hS0, h0, ?_⟩
  intro k t ht
  unfold usage
  by_cases hA : (activeSet P S' t).Nonempty
  · obtain ⟨j, hj, hjmax⟩ := Finset.exists_max_image (activeSet P S' t) S hA
    have hsub : activeSet P S' t ⊆ activeSet P S (S j) := by
      intro i hi
      have hi' := hi
      simp only [activeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi' hj ⊢
      refine ⟨hjmax i hi, ?_⟩
      by_cases hij : i = j
      · subst hij
        have : (0:ℝ) < P.p i := by linarith [hi'.1, hi'.2]
        linarith
      · by_contra hcon
        have := hO i j hij (not_lt.1 hcon)
        linarith [hi'.2, hj.1]
    have h1 := (hS.2.2 k (S j) (by
      have := hS.2.1 j
      exact this))
    calc ∑ i ∈ activeSet P S' t, P.r i k ≤ ∑ i ∈ activeSet P S (S j), P.r i k :=
          Finset.sum_le_sum_of_subset hsub
      _ ≤ P.R k := h1
  · rw [Finset.not_nonempty_iff_eq_empty.1 hA]
    simp

def Mx (P : Project n K) (i : Fin (n + 2)) : ℤ := by
  classical
  exact (insert (P.p i : ℤ) ((P.E.filter (fun e => e.1 = i)).image
    (fun e => P.δ e.1 e.2))).max' (Finset.insert_nonempty _ _)

lemma dbar_eq (P : Project n K) : dbar P = ∑ i, Mx P i := rfl

lemma Mx_p (P : Project n K) (i : Fin (n + 2)) : (P.p i : ℤ) ≤ Mx P i := by
  unfold Mx
  exact Finset.le_max' _ _ (Finset.mem_insert_self _ _)

lemma Mx_δ (P : Project n K) (i j : Fin (n + 2)) (h : (i, j) ∈ P.E) : P.δ i j ≤ Mx P i := by
  classical
  unfold Mx
  apply Finset.le_max'
  simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter]
  exact Or.inr ⟨(i, j), ⟨h, rfl⟩, rfl⟩

lemma closed_univ (P : Project n K) (S : Fin (n + 2) → ℝ) (hS : IsQuasiactive P S)
    (T : Finset (Fin (n + 2))) (h0 : (0 : Fin (n + 2)) ∈ T)
    (hc : ∀ i ∈ T, ∀ j, j ∉ T →
      ¬ (((i, j) ∈ P.E ∧ S j - S i = (P.δ i j : ℝ)) ∨ (i ≠ j ∧ S j = S i + (P.p i : ℝ)))) :
    T = Finset.univ := by
  classical
  by_contra hne
  obtain ⟨j0, hj0⟩ : ∃ j0, j0 ∉ T := by
    by_contra h
    push_neg at h
    exact hne (Finset.eq_univ_iff_forall.2 h)
  obtain ⟨hfeas, hno⟩ := hS
  obtain ⟨⟨hS0, hSnn, hSt⟩, hSr⟩ := hfeas
  obtain ⟨ε1, hε1, h1⟩ := exists_eps (fun e : Fin (n + 2) × Fin (n + 2) =>
    S e.2 - S e.1 - (P.δ e.1 e.2 : ℝ)) Finset.univ
  obtain ⟨ε2, hε2, h2⟩ := exists_eps (fun e : Fin (n + 2) × Fin (n + 2) =>
    S e.2 - S e.1 - (P.p e.1 : ℝ)) Finset.univ
  obtain ⟨ε3, hε3, h3⟩ := exists_eps (fun j : Fin (n + 2) => S j) Finset.univ
  set ε := min ε1 (min ε2 ε3) with hε
  have hεpos : 0 < ε := lt_min hε1 (lt_min hε2 hε3)
  have hε1' : ε ≤ ε1 := min_le_left _ _
  have hε2' : ε ≤ ε2 := (min_le_right _ _).trans (min_le_left _ _)
  have hε3' : ε ≤ ε3 := (min_le_right _ _).trans (min_le_right _ _)
  let S' : Fin (n + 2) → ℝ := fun i => if i ∈ T then S i else S i - ε
  -- slack facts
  have hpos3 : ∀ j, j ∉ T → ε ≤ S j := by
    intro j hj
    have hj0' : j ≠ 0 := fun h => hj (h ▸ h0)
    have : 0 < S j := by
      rcases (hSnn j).lt_or_eq with h | h
      · exact h
      · exfalso
        apply hc 0 h0 j hj
        right
        refine ⟨fun h => hj0' h.symm, ?_⟩
        rw [← h, hS0, P.p_zero]; simp
    exact hε3'.trans (h3 j (Finset.mem_univ _) this)
  have hsl1 : ∀ i j, i ∈ T → j ∉ T → (i, j) ∈ P.E → (P.δ i j : ℝ) + ε ≤ S j - S i := by
    intro i j hi hj he
    have hge := hSt (i, j) he
    have hne : S j - S i ≠ (P.δ i j : ℝ) := fun h => hc i hi j hj (Or.inl ⟨he, h⟩)
    have : 0 < S j - S i - (P.δ i j : ℝ) := by
      have := lt_of_le_of_ne hge (Ne.symm hne); linarith
    have := h1 (i, j) (Finset.mem_univ _) this
    simp only at this
    linarith
  have hsl2 : ∀ i j, i ∈ T → j ∉ T → i ≠ j → S i + (P.p i : ℝ) ≤ S j →
      S i + (P.p i : ℝ) + ε ≤ S j := by
    intro i j hi hj hij hle
    have hne : S j ≠ S i + (P.p i : ℝ) := fun h => hc i hi j hj (Or.inr ⟨hij, h⟩)
    have : 0 < S j - S i - (P.p i : ℝ) := by
      have := lt_of_le_of_ne hle (Ne.symm hne); linarith
    have := h2 (i, j) (Finset.mem_univ _) this
    simp only at this
    linarith
  have hS'0 : S' 0 = 0 := by simp [S', h0, hS0]
  have hS'nn : ∀ i, 0 ≤ S' i := by
    intro i
    by_cases hi : i ∈ T
    · simp only [S', hi, if_true]; exact hSnn i
    · simp only [S', hi, if_false]; linarith [hpos3 i hi]
  have hSle : ∀ i, S' i ≤ S i := by
    intro i
    by_cases hi : i ∈ T
    · simp [S', hi]
    · simp only [S', hi, if_false]; linarith
  have hS'ne : S' ≠ S := by
    intro h
    have := congrFun h j0
    simp only [S', hj0, if_false] at this
    linarith
  have hS't : ∀ e ∈ P.E, (P.δ e.1 e.2 : ℝ) ≤ S' e.2 - S' e.1 := by
    rintro ⟨i, j⟩ he
    have hge := hSt (i, j) he
    simp only at hge ⊢
    by_cases hi : i ∈ T <;> by_cases hj : j ∈ T
    · simp [S', hi, hj]; exact hge
    · have := hsl1 i j hi hj he
      simp only [S', hi, hj, if_true, if_false]; linarith
    · simp only [S', hi, hj, if_true, if_false]; linarith
    · simp only [S', hi, hj, if_false]; linarith
  have hO : ∀ i j, i ≠ j → S i + (P.p i : ℝ) ≤ S j → S' i + (P.p i : ℝ) ≤ S' j := by
    intro i j hij hle
    by_cases hi : i ∈ T <;> by_cases hj : j ∈ T
    · simp only [S', hi, hj, if_true]; exact hle
    · have := hsl2 i j hi hj hij hle
      simp only [S', hi, hj, if_true, if_false]; linarith
    · simp only [S', hi, hj, if_true, if_false]; linarith
    · simp only [S', hi, hj, if_false]; linarith
  have hS'r : S' ∈ resourceFeasibleSet P :=
    resource_of_order P S S' hSr hS'nn hO hS'0
  have hfS : S ∈ feasibleSet P := ⟨⟨hS0, hSnn, hSt⟩, hSr⟩
  have hfS' : S' ∈ feasibleSet P := ⟨⟨hS'0, hS'nn, hS't⟩, hS'r⟩
  exact hno ⟨S', ⟨⟨hfS, hfS', hS'ne⟩, by
    rintro ⟨i, j⟩ ⟨hij, hle⟩
    exact ⟨hij, hO i j hij hle⟩⟩, ⟨fun i => hSle i, hS'ne⟩⟩

lemma main {n : ℕ} {K : Type} (P : Project n K)
    (S : Fin (n + 2) → ℝ) (hS : IsQuasiactive P S) :
    S (Fin.last (n + 1)) ≤ (dbar P : ℝ) := by
  classical
  have hM0 : ∀ i, (0 : ℝ) ≤ (Mx P i : ℝ) := by
    intro i
    have := Mx_p P i
    exact_mod_cast (le_trans (by positivity) this)
  have key : ∀ k : ℕ, ∀ T : Finset (Fin (n + 2)), (0 : Fin (n + 2)) ∈ T →
      (∀ x ∈ T, ∃ F : Finset (Fin (n + 2)), F ⊆ T.erase x ∧
        S x ≤ ∑ i ∈ F, (Mx P i : ℝ)) →
      (Finset.univ \ T).card = k →
      ∀ x, ∃ F : Finset (Fin (n + 2)), F ⊆ Finset.univ.erase x ∧
        S x ≤ ∑ i ∈ F, (Mx P i : ℝ) := by
    intro k
    induction k with
    | zero =>
      intro T h0 hG hk x
      have : T = Finset.univ := by
        rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at hk
        exact Finset.eq_univ_of_forall (fun y => hk (Finset.mem_univ y))
      subst this
      exact hG x (Finset.mem_univ x)
    | succ k ih =>
      intro T h0 hG hk
      have hne : T ≠ Finset.univ := by
        rintro rfl; simp at hk
      obtain ⟨i, hi, j, hj, htight⟩ : ∃ i ∈ T, ∃ j, j ∉ T ∧
          (((i, j) ∈ P.E ∧ S j - S i = (P.δ i j : ℝ)) ∨ (i ≠ j ∧ S j = S i + (P.p i : ℝ))) := by
        by_contra hcon
        push_neg at hcon
        exact hne (closed_univ P S hS T h0 (fun i hi j hj h => by
          have := hcon i hi j hj
          rcases h with h | h
          · exact this.1 h.1 h.2
          · exact this.2 h.1 h.2))
      have hij : i ≠ j := fun h => hj (h ▸ hi)
      obtain ⟨Fi, hFi, hSi⟩ := hG i hi
      have hiF : i ∉ Fi := fun h => by simpa using hFi h
      have hw : S j ≤ S i + (Mx P i : ℝ) := by
        rcases htight with ⟨he, h⟩ | ⟨_, h⟩
        · have := Mx_δ P i j he
          have : (P.δ i j : ℝ) ≤ (Mx P i : ℝ) := by exact_mod_cast this
          linarith
        · have := Mx_p P i
          have : (P.p i : ℝ) ≤ (Mx P i : ℝ) := by exact_mod_cast this
          linarith
      have hT' := ih (insert j T) (Finset.mem_insert_of_mem h0) ?_ ?_
      · exact hT'
      · intro x hx
        rcases Finset.mem_insert.1 hx with rfl | hx
        · refine ⟨insert i Fi, ?_, ?_⟩
          · intro y hy
            rcases Finset.mem_insert.1 hy with rfl | hy
            · simp only [Finset.mem_erase, Finset.mem_insert]
              exact ⟨hij, Or.inr hi⟩
            · have := hFi hy
              simp only [Finset.mem_erase, Finset.mem_insert] at this ⊢
              exact ⟨fun h => hj (h ▸ this.2), Or.inr this.2⟩
          · rw [Finset.sum_insert hiF]; linarith
        · obtain ⟨F, hF, hSF⟩ := hG x hx
          refine ⟨F, ?_, hSF⟩
          intro y hy
          have := hF hy
          simp only [Finset.mem_erase, Finset.mem_insert] at this ⊢
          exact ⟨this.1, Or.inr this.2⟩
      · have : Finset.univ \ insert j T = (Finset.univ \ T).erase j := by
          ext y; simp [not_or]
        rw [this, Finset.card_erase_of_mem (by simpa using hj), hk]; rfl
  have hG0 : ∀ x ∈ ({0} : Finset (Fin (n + 2))), ∃ F : Finset (Fin (n + 2)),
      F ⊆ ({0} : Finset (Fin (n + 2))).erase x ∧ S x ≤ ∑ i ∈ F, (Mx P i : ℝ) := by
    intro x hx
    have : x = 0 := by simpa using hx
    subst this
    exact ⟨∅, by simp, by simp [hS.1.1.1]⟩
  obtain ⟨F, hF, hSF⟩ := key _ {0} (by simp) hG0 rfl (Fin.last (n + 1))
  calc S (Fin.last (n + 1)) ≤ ∑ i ∈ F, (Mx P i : ℝ) := hSF
    _ ≤ ∑ i, (Mx P i : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hM0 i)
    _ = (dbar P : ℝ) := by rw [dbar_eq]; push_cast; rfl

end ProjSchedTW.ActiveSchedules

open ProjSchedTW.ActiveSchedules in
theorem solution {n : ℕ} {K : Type} (P : Project n K)
    (S : Fin (n + 2) → ℝ) (hS : IsQuasiactive P S) :
    S (Fin.last (n + 1)) ≤ (dbar P : ℝ) := main P S hS
