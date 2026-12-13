-- Prove2me | solution 1 for MindUploadOpen.MinimalSimplicial.intersection_complete_iff_simplicial_minor
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-13T19:04:45.163457+00:00
-- url     : https://prove2.me/submissions/9dfc2f13-92ee-4a4a-96ce-86a9b716dbbd

import Definitions.hex_1c.hex_de.Def_MOP_MinimalSimplicial

noncomputable section
open MindUploadOpen.ConvexCodes MindUploadOpen.SparseDimensions
open MindUploadOpen.SimplicialLift MindUploadOpen.MinimalSimplicial

lemma P05_preimage_univ {α β : Type*} (f : α → β) (hf : Function.Surjective f)
    (T : Set β) (h : f ⁻¹' T = Set.univ) : T = Set.univ := by
  ext y
  simp only [Set.mem_univ, iff_true]
  obtain ⟨x, rfl⟩ := hf y
  have : x ∈ f ⁻¹' T := by rw [h]; exact Set.mem_univ x
  exact this

lemma P05_inf_mem {n m : ℕ} (C : Code n) (hC : IntersectionComplete C)
    (F : Fin m → Finset (Fin n)) (hF : ∀ j, F j ∈ C) (s : Finset (Fin m))
    (hs : s.Nonempty) : s.inf F ∈ C := by
  classical
  revert hs
  refine Finset.induction_on s ?_ ?_
  · intro h
    exact absurd h Finset.not_nonempty_empty
  · intro a s ha ih _
    rw [Finset.inf_insert]
    rcases s.eq_empty_or_nonempty with h | h
    · subst h
      simpa using hF a
    · exact hC _ (hF a) _ (ih h)

theorem solution
    (n : ℕ) (C : Code n) (hzero : ∅ ∈ C) :
    IntersectionComplete C ↔
      ∃ (m : ℕ) (K : Code m),
        ∅ ∈ K ∧ IsSimplicial K ∧ IsMinor C K := by
  classical
  constructor
  · intro hC
    let m := Fintype.card C
    let e : C ≃ Fin m := Fintype.equivFin C
    let F : Fin m → Finset (Fin n) := fun j => (e.symm j).1
    have hF : ∀ j, F j ∈ C := fun j => (e.symm j).2
    let K : Code m := {σ | σ ≠ Finset.univ}
    have hmem : ∀ σ : K, (Finset.univ \ σ.1).inf F ∈ C := by
      intro σ
      apply P05_inf_mem C hC F hF
      rw [Finset.sdiff_nonempty]
      intro h
      exact σ.2 (Finset.univ_subset_iff.mp h)
    let f : K → C := fun σ => ⟨(Finset.univ \ σ.1).inf F, hmem σ⟩
    have hsurj : Function.Surjective f := by
      intro c
      refine ⟨⟨Finset.univ \ {e c}, ?_⟩, ?_⟩
      · show Finset.univ \ {e c} ≠ Finset.univ
        intro h
        have := Finset.mem_univ (e c)
        rw [← h] at this
        simp at this
      · apply Subtype.ext
        show (Finset.univ \ (Finset.univ \ {e c})).inf F = c.1
        simp [F]
    refine ⟨m, K, ?_, ?_, f, ?_, hsurj⟩
    · show (∅ : Finset (Fin m)) ≠ Finset.univ
      intro h
      have := Finset.mem_univ (e ⟨∅, hzero⟩)
      rw [← h] at this
      simp at this
    · intro s hs t hts
      have hs' : s ≠ Finset.univ := hs
      show t ≠ Finset.univ
      intro ht
      apply hs'
      rw [ht] at hts
      exact Finset.univ_subset_iff.mp hts
    · intro T hT
      obtain ⟨hT1, hT2⟩ := hT
      refine ⟨?_, fun h => hT2 (P05_preimage_univ f hsurj T h)⟩
      rcases hT1 with rfl | ⟨s, rfl⟩
      · left
        simp
      · right
        refine ⟨Finset.univ.filter (fun j => ¬ s ⊆ F j), ?_⟩
        ext σ
        show s ≤ (Finset.univ \ σ.1).inf F ↔ Finset.univ.filter (fun j => ¬ s ⊆ F j) ⊆ σ.1
        rw [Finset.le_inf_iff]
        constructor
        · intro h j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          by_contra hjσ
          exact hj (h j (by simp [hjσ]))
        · intro h j hj
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hj
          by_contra hs
          exact hj (h (by simp [hs]))
  · rintro ⟨m, K, hK0, hKs, f, hmor, hsurj⟩
    intro a ha b hb
    obtain ⟨α, hα⟩ := hsurj ⟨a, ha⟩
    obtain ⟨β, hβ⟩ := hsurj ⟨b, hb⟩
    have hαa : (f α).1 = a := congrArg Subtype.val hα
    have hβb : (f β).1 = b := congrArg Subtype.val hβ
    have hγ : α.1 ∩ β.1 ∈ K := hKs α.1 α.2 _ Finset.inter_subset_left
    have key : (f ⟨α.1 ∩ β.1, hγ⟩).1 = a ∩ b := by
      ext i
      have memiff : ∀ κ : K, κ ∈ f ⁻¹' Trunk C {i} ↔ i ∈ (f κ).1 := by
        intro κ
        simp [Trunk]
      by_cases hT : Trunk C {i} = Set.univ
      · have h1 : ∀ c : C, i ∈ c.1 := fun c => by
          have : c ∈ Trunk C {i} := hT ▸ Set.mem_univ c
          simpa [Trunk] using this
        constructor
        · intro _
          exact Finset.mem_inter.mpr ⟨h1 ⟨a, ha⟩, h1 ⟨b, hb⟩⟩
        · intro _
          exact h1 _
      · have hP : ProperTrunk C (Trunk C {i}) := ⟨Or.inr ⟨{i}, rfl⟩, hT⟩
        rcases (hmor _ hP).1 with h0 | ⟨σ, hσ⟩
        · have hno : ∀ κ : K, i ∉ (f κ).1 := fun κ hi => by
            have := (memiff κ).2 hi
            rw [h0] at this
            exact this
          constructor
          · intro hi
            exact absurd hi (hno _)
          · intro hi
            have := hno α
            rw [hαa] at this
            exact absurd (Finset.mem_inter.mp hi).1 this
        · have hk : ∀ κ : K, i ∈ (f κ).1 ↔ σ ⊆ κ.1 := by
            intro κ
            rw [← memiff, hσ]
            rfl
          rw [hk, Finset.mem_inter, ← hαa, ← hβb, hk α, hk β]
          exact Finset.subset_inter_iff
    rw [← key]
    exact (f _).2
