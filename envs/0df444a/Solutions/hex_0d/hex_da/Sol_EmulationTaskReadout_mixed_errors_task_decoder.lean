-- Prove2me | solution 1 for EmulationTaskReadout.mixed_errors_task_decoder
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T14:39:27.817158+00:00
-- url     : https://prove2.me/submissions/aec2dbbb-275d-46bd-850d-ea043c99e17c

import Mathlib.InformationTheory.Hamming

/-- If one masked word `y` is within `e` unmasked errors of both `u` and `v`
(with at most `s` erasures), then `u` and `v` are within Hamming distance `2e + s`. -/
theorem taskReadout_dist_le_of_overlap {n e s : Nat} {u v y : Fin n → Bool}
    {mask : Finset (Fin n)} (hmask : mask.card ≤ s)
    (hu : ((Finset.univ \ mask).filter (fun i => u i ≠ y i)).card ≤ e)
    (hv : ((Finset.univ \ mask).filter (fun i => v i ≠ y i)).card ≤ e) :
    hammingDist u v ≤ 2 * e + s := by
  have hsub : Finset.univ.filter (fun i => u i ≠ v i) ⊆
      mask ∪ (Finset.univ \ mask).filter (fun i => u i ≠ y i) ∪
        (Finset.univ \ mask).filter (fun i => v i ≠ y i) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ,
      true_and]
    by_cases hm : i ∈ mask
    · exact Or.inl (Or.inl hm)
    · by_cases h1 : u i = y i
      · exact Or.inr ⟨hm, fun h2 => hi (h1.trans h2.symm)⟩
      · exact Or.inl (Or.inr ⟨hm, h1⟩)
  have hcard := (Finset.card_le_card hsub).trans
    ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  unfold hammingDist
  omega

/-- Conversely, if `u` and `v` are within Hamming distance `2e + s`, one mask of
at most `s` erasures and one word `y` are consistent with both of them. -/
theorem taskReadout_overlap_of_dist_le {n e s : Nat} {u v : Fin n → Bool}
    (h : hammingDist u v ≤ 2 * e + s) :
    ∃ (mask : Finset (Fin n)) (y : Fin n → Bool), mask.card ≤ s ∧
      ((Finset.univ \ mask).filter (fun i => u i ≠ y i)).card ≤ e ∧
      ((Finset.univ \ mask).filter (fun i => v i ≠ y i)).card ≤ e := by
  classical
  set D := Finset.univ.filter (fun i => u i ≠ v i) with hD
  have hDcard : D.card ≤ 2 * e + s := h
  obtain ⟨A, hAD, hAcard⟩ :=
    Finset.exists_subset_card_eq (show min e D.card ≤ D.card from min_le_right _ _)
  obtain ⟨B, hBD, hBcard⟩ :=
    Finset.exists_subset_card_eq
      (show min e (D \ A).card ≤ (D \ A).card from min_le_right _ _)
  have hDA : (D \ A).card = D.card - A.card := Finset.card_sdiff_of_subset hAD
  refine ⟨(D \ A) \ B, fun i => if i ∈ A then v i else u i, ?_, ?_, ?_⟩
  · rw [Finset.card_sdiff_of_subset hBD]
    omega
  · calc _ ≤ A.card := by
          apply Finset.card_le_card
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and] at hi
          by_contra hA
          simp [hA] at hi
      _ ≤ e := by rw [hAcard]; exact min_le_left _ _
  · calc _ ≤ B.card := by
          apply Finset.card_le_card
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and] at hi
          obtain ⟨hmask, hne⟩ := hi
          by_cases hA : i ∈ A
          · simp [hA] at hne
          · simp only [hA, if_false] at hne
            by_contra hB
            apply hmask
            refine ⟨⟨?_, hA⟩, hB⟩
            simp only [hD, Finset.mem_filter, Finset.mem_univ, true_and]
            exact fun h' => hne h'.symm
      _ ≤ e := by rw [hBcard]; exact min_le_left _ _

theorem solution {X L : Type*} (n e s : Nat)
    (record : X → Fin n → Bool) (label : X → L) :
    (∃ decode : Finset (Fin n) → (Fin n → Bool) → Option L,
      ∀ (x : X) (mask : Finset (Fin n)) (y : Fin n → Bool), mask.card ≤ s →
        ((Finset.univ \ mask).filter (fun i => record x i ≠ y i)).card ≤ e →
        decode mask y = some (label x)) ↔
    (∀ x z : X, label x ≠ label z → 2 * e + s < hammingDist (record x) (record z)) := by
  constructor
  · -- Two records with different labels that were too close could be turned into
    -- the same corrupted observation, which the decoder would have to label twice.
    rintro ⟨decode, hdec⟩ x z hxz
    by_contra hle
    obtain ⟨mask, y, hmask, hx, hz⟩ := taskReadout_overlap_of_dist_le (not_lt.mp hle)
    have h1 := hdec x mask y hmask hx
    have h2 := hdec z mask y hmask hz
    rw [h1] at h2
    exact hxz (Option.some_injective _ h2)
  · -- Decode by choosing any record consistent with the observation; separation
    -- forces every consistent record to carry the same label.
    intro hsep
    classical
    refine ⟨fun mask y => if h : ∃ x, mask.card ≤ s ∧
        ((Finset.univ \ mask).filter (fun i => record x i ≠ y i)).card ≤ e
      then some (label (Classical.choose h)) else none, ?_⟩
    intro x mask y hmask hx
    have h : ∃ x, mask.card ≤ s ∧
        ((Finset.univ \ mask).filter (fun i => record x i ≠ y i)).card ≤ e :=
      ⟨x, hmask, hx⟩
    simp only [dif_pos h]
    obtain ⟨-, hx'⟩ := Classical.choose_spec h
    congr 1
    by_contra hne
    have hd := taskReadout_dist_le_of_overlap hmask hx' hx
    exact absurd (hsep _ _ hne) (not_lt.mpr hd)
