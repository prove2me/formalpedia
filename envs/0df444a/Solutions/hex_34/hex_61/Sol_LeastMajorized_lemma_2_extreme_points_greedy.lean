-- Prove2me | solution 1 for LeastMajorized.lemma_2_extreme_points_greedy
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T05:10:08.922333+00:00
-- url     : https://prove2.me/submissions/6e5b05c4-a39d-4e9f-b8fe-06b370a47140

import Mathlib
import Definitions.hex_99.hex_70.Def_LeastMajorized_IsSubmodular
import Definitions.hex_63.hex_eb.Def_LeastMajorized_basePolyhedron

open LeastMajorized

open Classical in
theorem solution {n : ℕ} (f : Finset (Fin n) → ℝ)
    (hf : IsSubmodular f) (z : Fin n → ℝ) (hz : z ∈ Set.extremePoints ℝ (basePolyhedron f)) :
    ∃ π : Equiv.Perm (Fin n), ∀ k : Fin n,
      z (π k) = f ((Finset.univ.filter (fun j : Fin n => j ≤ k)).image π) -
        f ((Finset.univ.filter (fun j : Fin n => j < k)).image π) := by
  obtain ⟨⟨hzP, hzN⟩, hzext⟩ := hz
  have hzP' : ∀ A : Finset (Fin n), ∑ i ∈ A, z i ≤ f A := hzP
  -- tight sets
  let tight : Finset (Fin n) → Prop := fun A => ∑ i ∈ A, z i = f A
  have tight_univ : tight Finset.univ := hzN
  have tight_empty : tight ∅ := by simp [tight, hf.1]
  have tight_ui : ∀ A B, tight A → tight B → tight (A ∪ B) ∧ tight (A ∩ B) := by
    intro A B hA hB
    have h1 := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := z)
    have h2 := hf.2 A B
    have h3 := hzP' (A ∪ B)
    have h4 := hzP' (A ∩ B)
    simp only [tight] at hA hB ⊢
    constructor <;> linarith
  have tight_biUnion : ∀ (g : Fin n → Finset (Fin n)), (∀ j, tight (g j)) →
      ∀ s : Finset (Fin n), tight (s.biUnion g) := by
    intro g hg s
    induction s using Finset.induction_on with
    | empty => simpa using tight_empty
    | insert a s _ ih =>
      rw [Finset.biUnion_insert]
      exact (tight_ui _ _ (hg a) ih).1
  -- minimal tight set containing i
  have hex : ∀ i : Fin n, ∃ D : Finset (Fin n), tight D ∧ i ∈ D ∧
      ∀ A, tight A → i ∈ A → D ⊆ A := by
    intro i
    obtain ⟨D, hD, hmin⟩ := Finset.exists_min_image
      (Finset.univ.filter (fun A : Finset (Fin n) => tight A ∧ i ∈ A)) Finset.card
      ⟨Finset.univ, by simp [tight_univ]⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hD hmin
    refine ⟨D, hD.1, hD.2, ?_⟩
    intro A hA hiA
    have hDA := (tight_ui D A hD.1 hA).2
    have hc := hmin (D ∩ A) ⟨hDA, Finset.mem_inter.mpr ⟨hD.2, hiA⟩⟩
    have heq : D ∩ A = D := Finset.eq_of_subset_of_card_le Finset.inter_subset_left hc
    rw [← heq]; exact Finset.inter_subset_right
  choose D hDt hDi hDmin using hex
  -- slack
  have hslack : ∃ ε : ℝ, 0 < ε ∧ ∀ A, ¬ tight A → ∑ i ∈ A, z i + ε ≤ f A := by
    by_cases hT : (Finset.univ.filter (fun A : Finset (Fin n) => ¬ tight A)).Nonempty
    · obtain ⟨A0, hA0, hmin⟩ := Finset.exists_min_image _ (fun A => f A - ∑ i ∈ A, z i) hT
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA0 hmin
      refine ⟨f A0 - ∑ i ∈ A0, z i, ?_, ?_⟩
      · have := hzP' A0
        have hne : ∑ i ∈ A0, z i ≠ f A0 := hA0
        have := lt_of_le_of_ne this hne
        linarith
      · intro A hA; have := hmin A hA; linarith
    · refine ⟨1, one_pos, ?_⟩
      intro A hA
      exact absurd ⟨A, by simp [hA]⟩ hT
  obtain ⟨ε, hε, hsl⟩ := hslack
  -- perturbation
  have hpert : ∀ i j, i ≠ j → j ∈ D i →
      (z + (Pi.single i ε - Pi.single j ε)) ∈ basePolyhedron f := by
    intro i j hij hjD
    have hsum : ∀ A : Finset (Fin n),
        ∑ m ∈ A, (z + ((Pi.single i ε : Fin n → ℝ) - Pi.single j ε) : Fin n → ℝ) m =
        ∑ m ∈ A, z m + ((if i ∈ A then ε else 0) - (if j ∈ A then ε else 0)) := by
      intro A
      simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_pi_single']
    refine ⟨?_, ?_⟩
    · intro A
      rw [hsum A]
      by_cases hA : tight A
      · by_cases hiA : i ∈ A
        · have : j ∈ A := hDmin i A hA hiA hjD
          simp [hiA, this]; exact hzP' A
        · simp only [hiA, if_false]
          have := hzP' A
          split_ifs <;> linarith
      · have := hsl A hA
        split_ifs <;> linarith
    · rw [hsum, hzN]; simp
  have hanti : ∀ i j, i ≠ j → j ∈ D i → i ∉ D j := by
    intro i j hij hjD hiD
    have h1 := hpert i j hij hjD
    have h2 := hpert j i (Ne.symm hij) hiD
    have hseg : z ∈ openSegment ℝ (z + (Pi.single i ε - Pi.single j ε))
        (z + (Pi.single j ε - Pi.single i ε)) := by
      refine ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, ?_⟩
      funext m
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      ring
    have := hzext h1 h2 hseg
    have h3 := congrFun this i
    simp [Pi.single_apply, Ne.symm hij] at h3
    linarith
  have hcard : ∀ i j, j ∈ D i → j ≠ i → (D j).card < (D i).card := by
    intro i j hjD hji
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hDmin j (D i) (hDt i) hjD, ?_⟩
    intro heq
    exact hanti i j (Ne.symm hji) hjD (heq ▸ hDi i)
  -- sort
  let c : Fin n → ℕ := fun i => (D i).card
  let π := Tuple.sort c
  have hmono : Monotone (c ∘ π) := Tuple.monotone_sort c
  refine ⟨π, ?_⟩
  have hdown : ∀ S : Finset (Fin n), (∀ j j', j ∈ S → j' ≤ j → j' ∈ S) →
      S.image π = S.biUnion (fun j => D (π j)) := by
    intro S hS
    ext m
    simp only [Finset.mem_image, Finset.mem_biUnion]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, hDi _⟩
    · rintro ⟨j, hj, hm⟩
      refine ⟨π.symm m, ?_, by simp⟩
      by_cases hmj : m = π j
      · rw [hmj]; simpa using hj
      · have hlt := hcard (π j) m hm hmj
        apply hS j _ hj
        by_contra hcon
        push Not at hcon
        have := hmono hcon.le
        simp only [Function.comp, c, Equiv.apply_symm_apply] at this
        omega
  have htP : ∀ S : Finset (Fin n), (∀ j j', j ∈ S → j' ≤ j → j' ∈ S) → tight (S.image π) := by
    intro S hS
    rw [hdown S hS]
    exact tight_biUnion _ (fun j => hDt (π j)) S
  intro k
  have hle := htP (Finset.univ.filter (fun j : Fin n => j ≤ k))
    (by intro j j' hj hj'; simp at hj ⊢; exact le_trans hj' hj)
  have hlt := htP (Finset.univ.filter (fun j : Fin n => j < k))
    (by intro j j' hj hj'; simp at hj ⊢; exact lt_of_le_of_lt hj' hj)
  simp only [tight] at hle hlt
  rw [← hle, ← hlt]
  have hins : Finset.univ.filter (fun j : Fin n => j ≤ k) =
      insert k (Finset.univ.filter (fun j : Fin n => j < k)) := by
    ext j; simp [le_iff_lt_or_eq, or_comm]
  rw [hins, Finset.image_insert, Finset.sum_insert]
  · ring
  · simp
