-- Prove2me | solution 1 for GlobalTheory.LKTorus.cover_of_label
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-14T08:38:16.705353+00:00
-- url     : https://prove2.me/submissions/f3681a7a-c059-4bf7-97d7-a0540d816fb0

import Mathlib
set_option maxHeartbeats 400000

noncomputable section
open NumberField IsDedekindDomain

theorem solution {G : Type} [Group G] {ι : Type} (S : Finset ι) (T B : Subgroup G) (X : Set G)
    (lab : G → ι → Prop) (hlab : ∀ x ∈ X, x ∈ T → ∃ i ∈ S, lab x i)
    (hB : ∀ x y i, x ∈ X → y ∈ X → x ∈ T → y ∈ T → lab x i → lab y i → y⁻¹ * x ∈ B) :
    ∃ S' : Finset G, (∀ s ∈ S', s ∈ T) ∧ ∀ x ∈ X, x ∈ T → ∃ s ∈ S', s⁻¹ * x ∈ B ∧ s⁻¹ * x ∈ T := by
  classical
  let rep : ι → G := fun i => if h : ∃ y, y ∈ X ∧ y ∈ T ∧ lab y i then Classical.choose h else 1
  refine ⟨S.image rep, ?_, ?_⟩
  · intro s hs
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs
    by_cases h : ∃ y, y ∈ X ∧ y ∈ T ∧ lab y i
    · simp only [rep, dif_pos h]; exact (Classical.choose_spec h).2.1
    · simp only [rep, dif_neg h]; exact T.one_mem
  · intro x hx hxT
    obtain ⟨i, hi, hxi⟩ := hlab x hx hxT
    have h : ∃ y, y ∈ X ∧ y ∈ T ∧ lab y i := ⟨x, hx, hxT, hxi⟩
    have hs := Classical.choose_spec h
    refine ⟨rep i, Finset.mem_image_of_mem _ hi, ?_, ?_⟩
    · simp only [rep, dif_pos h]; exact hB x _ i hx hs.1 hxT hs.2.1 hxi hs.2.2
    · simp only [rep, dif_pos h]; exact T.mul_mem (T.inv_mem hs.2.1) hxT
