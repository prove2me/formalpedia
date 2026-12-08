-- Prove2me | solution 1 for MindUpload.OpenRI.exactStepUpCountFromIntervals
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-08T21:58:22.606743+00:00
-- url     : https://prove2.me/submissions/069757ff-f5ff-46ce-86c3-fe01c1603378

import Mathlib.Data.Finset.Card
import Mathlib.Data.Real.Basic

open Classical in
noncomputable def stepPass {I : Type*} (S : Finset I) (tau : ℕ → ℝ)
    (x : I → ℝ) (j : ℕ) : Prop :=
  0 < j ∧ j ≤ (S.filter (fun i => x i ≤ tau j)).card

open Classical in
noncomputable def upperWitness {I : Type*}
    (T : Finset I) (u : I → ℝ) (t : ℝ) : I → ℝ :=
  fun i => if i ∈ T then min (u i) t else u i

open Classical in
theorem solution {I : Type*}
    (S : Finset I) (tau : ℕ → ℝ) (l u : I → ℝ) (k : ℕ)
    (hlu : ∀ i ∈ S, l i ≤ u i) :
    (∃ x : I → ℝ, (∀ i ∈ S, l i ≤ x i ∧ x i ≤ u i) ∧
      (k = 0 ∨ stepPass S tau x k) ∧ (∀ j, k < j → ¬ stepPass S tau x j)) ↔
    (∃ T : Finset I, T ⊆ S ∧ T.card = k ∧ (∀ i ∈ T, l i ≤ tau k) ∧
      (∀ j, k < j → ¬ stepPass S tau (upperWitness T u (tau k)) j)) := by
  -- Monotonicity of the filtered cardinality in the vector.
  have card_mono : ∀ {x y : I → ℝ} {t : ℝ}, (∀ i ∈ S, x i ≤ y i) →
      (S.filter (fun i => y i ≤ t)).card ≤ (S.filter (fun i => x i ≤ t)).card := by
    intro x y t hxy
    apply Finset.card_le_card
    intro i hi
    simp only [Finset.mem_filter] at hi ⊢
    exact ⟨hi.1, le_trans (hxy i hi.1) hi.2⟩
  constructor
  · rintro ⟨x, hx_interval, hx_k, hx_no⟩
    by_cases hk : k = 0
    · subst hk
      refine ⟨∅, Finset.empty_subset S, Finset.card_empty, by simp, ?_⟩
      intro j hj hpass
      have hxy : ∀ i ∈ S, x i ≤ upperWitness ∅ u (tau 0) i := by
        intro i hi
        have h_eq : upperWitness ∅ u (tau 0) i = u i := by
          simp [upperWitness]
        rw [h_eq]
        exact (hx_interval i hi).2
      apply hx_no j hj
      refine ⟨hpass.1, le_trans hpass.2 ?_⟩
      exact card_mono hxy
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
      have hkcard : k ≤ (S.filter (fun i => x i ≤ tau k)).card :=
        (hx_k.resolve_left hk).2
      obtain ⟨T, hTF, hTcard⟩ := Finset.exists_subset_card_eq hkcard
      have hTS : T ⊆ S := fun i hi => (Finset.mem_filter.mp (hTF hi)).1
      refine ⟨T, hTS, hTcard, ?_, ?_⟩
      · intro i hiT
        have hiF := Finset.mem_filter.mp (hTF hiT)
        exact le_trans (hx_interval i hiF.1).1 hiF.2
      · intro j hj hpass
        have hxy : ∀ i ∈ S, x i ≤ upperWitness T u (tau k) i := by
          intro i hi
          by_cases hiT : i ∈ T
          · have h_eq : upperWitness T u (tau k) i = min (u i) (tau k) := by
              simp [upperWitness, hiT]
            rw [h_eq]
            have hiF := Finset.mem_filter.mp (hTF hiT)
            exact le_min (hx_interval i hi).2 hiF.2
          · have h_eq : upperWitness T u (tau k) i = u i := by
              simp [upperWitness, hiT]
            rw [h_eq]
            exact (hx_interval i hi).2
        apply hx_no j hj
        refine ⟨hpass.1, le_trans hpass.2 ?_⟩
        exact card_mono hxy
  · rintro ⟨T, hTS, hTcard, hTtau, hy_no⟩
    refine ⟨upperWitness T u (tau k), ?_, ?_, ?_⟩
    · intro i hiS
      by_cases hiT : i ∈ T
      · have h_eq : upperWitness T u (tau k) i = min (u i) (tau k) := by
          simp [upperWitness, hiT]
        rw [h_eq]
        exact ⟨le_min (hlu i hiS) (hTtau i hiT), min_le_left _ _⟩
      · have h_eq : upperWitness T u (tau k) i = u i := by
          simp [upperWitness, hiT]
        rw [h_eq]
        exact ⟨hlu i hiS, le_refl _⟩
    · by_cases hk : k = 0
      · exact Or.inl hk
      · refine Or.inr ⟨Nat.pos_of_ne_zero hk, ?_⟩
        have hsub : T ⊆ S.filter (fun i => upperWitness T u (tau k) i ≤ tau k) := by
          intro i hiT
          rw [Finset.mem_filter]
          refine ⟨hTS hiT, ?_⟩
          have h_eq : upperWitness T u (tau k) i = min (u i) (tau k) := by
            simp [upperWitness, hiT]
          rw [h_eq]
          exact min_le_right _ _
        calc k = T.card := hTcard.symm
          _ ≤ (S.filter (fun i => upperWitness T u (tau k) i ≤ tau k)).card :=
            Finset.card_le_card hsub
    · exact hy_no
