-- Prove2me | solution 1 for Abuhlail2026.ex_3_15
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-11T01:02:16.852498+00:00
-- url     : https://prove2.me/submissions/0d155050-f291-4276-93b9-98956e375257

import Definitions.hex_93.hex_54.Def_Abuhlail2026_Defs
import Mathlib

set_option autoImplicit false

namespace Lane165Abu

open Abuhlail2026

theorem ex_3_15 :
    B32.IsCommutative ∧ B32.IsUnital ∧
      (∀ I, B32.IsIdeal I ↔ I = {0} ∨ I = {0, 2} ∨ I = Set.univ) ∧
      (∀ I, B32.IsKIdeal I ↔ I = {0} ∨ I = Set.univ) ∧
      B32.IsKMaximal {0} ∧ ¬ B32.IsMaximal {0} ∧ (∀ m, B32.IsMaximal m ↔ m = {0, 2}) := by
  have hsub8 : ∀ I : Set (Fin 3),
      I = ∅ ∨ I = {0} ∨ I = {0, 1} ∨ I = {0, 2} ∨ I = ({0, 1, 2} : Set (Fin 3)) ∨ I = {1} ∨
        I = {1, 2} ∨ I = {2} := by
    intro I
    by_cases h0 : (0 : Fin 3) ∈ I <;> by_cases h1 : (1 : Fin 3) ∈ I <;>
      by_cases h2 : (2 : Fin 3) ∈ I
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by ext x; fin_cases x <;> simp [h0, h1, h2])))))
    · exact Or.inr (Or.inr (Or.inl (by ext x; fin_cases x <;> simp [h0, h1, h2])))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by ext x; fin_cases x <;> simp [h0, h1, h2]))))
    · exact Or.inr (Or.inl (by ext x; fin_cases x <;> simp [h0, h1, h2]))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by ext x; fin_cases x <;> simp [h0, h1, h2])))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by ext x; fin_cases x <;> simp [h0, h1, h2]))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by ext x; fin_cases x <;> simp [h0, h1, h2])))))))
    · exact Or.inl (by ext x; fin_cases x <;> simp [h0, h1, h2])
  have hne0 : ({0} : Set (Fin 3)) ≠ Set.univ := by
    intro h
    have h1 : (1 : Fin 3) ∈ ({0} : Set (Fin 3)) := h.symm ▸ Set.mem_univ 1
    simp at h1
  have hne02 : ({0, 2} : Set (Fin 3)) ≠ Set.univ := by
    intro h
    have h1 : (1 : Fin 3) ∈ ({0, 2} : Set (Fin 3)) := h.symm ▸ Set.mem_univ 1
    simp at h1
  have hid0 : B32.IsIdeal ({0} : Set (Fin 3)) := by
    refine ⟨⟨0, by simp⟩, ?_, ?_⟩
    · intro a ha b hb
      simp only [Set.mem_singleton_iff] at ha hb ⊢
      rw [ha, hb]; decide
    · intro s a ha
      simp only [Set.mem_singleton_iff] at ha
      rw [ha]
      fin_cases s <;> decide
  have hid02 : B32.IsIdeal ({0, 2} : Set (Fin 3)) := by
    refine ⟨⟨0, by simp⟩, ?_, ?_⟩
    · intro a ha b hb
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb ⊢
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide
    · intro s a ha
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
      rcases ha with rfl | rfl <;> fin_cases s <;> decide
  have hidU : B32.IsIdeal (Set.univ : Set (Fin 3)) := by
    refine ⟨⟨0, by simp⟩, ?_, ?_⟩
    · intro a _ b _
      fin_cases a <;> fin_cases b <;> simp <;> decide
    · intro s a _
      constructor <;> fin_cases s <;> fin_cases a <;> simp <;> decide
  have hsub0 : B32.IsSubtractive ({0} : Set (Fin 3)) := by
    refine ⟨⟨0, by simp⟩, ?_⟩
    intro s hs
    obtain ⟨a, ha, a', ha', h⟩ := hs
    simp only [Set.mem_singleton_iff] at ha ha'
    rw [ha, ha'] at h
    fin_cases s
    · simp
    · have hne : B32.add (1 : Fin 3) 0 ≠ 0 := by decide
      exact absurd h hne
    · have hne : B32.add (2 : Fin 3) 0 ≠ 0 := by decide
      exact absurd h hne
  have hsubU : B32.IsSubtractive (Set.univ : Set (Fin 3)) := by
    exact ⟨⟨0, by simp⟩, fun _ _ => Set.mem_univ _⟩
  have hnsub02 : ¬ B32.IsSubtractive ({0, 2} : Set (Fin 3)) := by
    intro h
    have h1 : (1 : Fin 3) ∈ B32.subClosure ({0, 2} : Set (Fin 3)) :=
      ⟨2, by simp, 2, by simp, by decide⟩
    have h2 := h.2 h1
    simp at h2
  have hideal : ∀ I, B32.IsIdeal I ↔ I = {0} ∨ I = {0, 2} ∨ I = Set.univ := by
    intro I
    rcases hsub8 I with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · constructor
      · intro h; exact absurd h.1 Set.not_nonempty_empty
      · rintro (h | h | h)
        · exact absurd (h ▸ (show (0:Fin 3) ∈ ({0}:Set (Fin 3)) by simp)) (by simp)
        · exact absurd (h ▸ (show (0:Fin 3) ∈ ({0,2}:Set (Fin 3)) by simp)) (by simp)
        · exact absurd (h ▸ (show (0:Fin 3) ∈ (Set.univ:Set (Fin 3)) from Set.mem_univ 0)) (by simp)
    · exact ⟨fun _ => Or.inl rfl, fun _ => hid0⟩
    · refine ⟨fun h => ?_, fun h => ?_⟩
      · exfalso
        have h2 := h.2.1 1 (by simp) 1 (by simp)
        have h3 : B32.add (1 : Fin 3) 1 = 2 := by decide
        rw [h3] at h2
        simp at h2
      · rcases h with h | h | h
        · exact absurd (h ▸ (show (1:Fin 3) ∈ ({0, 1}:Set (Fin 3)) by simp)) (by simp : (1:Fin 3) ∉ ({0}:Set (Fin 3)))
        · exact absurd (h ▸ (show (1:Fin 3) ∈ ({0, 1}:Set (Fin 3)) by simp)) (by simp : (1:Fin 3) ∉ ({0, 2}:Set (Fin 3)))
        · exact absurd (h.symm ▸ (show (2:Fin 3) ∈ (Set.univ:Set (Fin 3)) from Set.mem_univ 2)) (by simp : (2:Fin 3) ∉ ({0, 1}:Set (Fin 3)))
    · exact ⟨fun _ => Or.inr (Or.inl rfl), fun _ => hid02⟩
    · have hUeq : ({0, 1, 2} : Set (Fin 3)) = Set.univ := by
        ext x
        fin_cases x <;> simp
      exact ⟨fun _ => Or.inr (Or.inr hUeq), fun _ => hUeq ▸ hidU⟩
    · refine ⟨fun h => ?_, fun h => ?_⟩
      · exfalso
        have h2 := (h.2.2 0 1 (by simp)).2
        have h3 : B32.mul (1 : Fin 3) 0 = 0 := by decide
        rw [h3] at h2; simp at h2
      · rcases h with h | h | h
        · exact absurd (h ▸ (show (1:Fin 3) ∈ ({1}:Set (Fin 3)) by simp)) (by simp : (1:Fin 3) ∉ ({0}:Set (Fin 3)))
        · exact absurd (h ▸ (show (1:Fin 3) ∈ ({1}:Set (Fin 3)) by simp)) (by simp : (1:Fin 3) ∉ ({0, 2}:Set (Fin 3)))
        · exact absurd (h.symm ▸ (show (0:Fin 3) ∈ (Set.univ:Set (Fin 3)) from Set.mem_univ 0)) (by simp : (0:Fin 3) ∉ ({1}:Set (Fin 3)))
    · refine ⟨fun h => ?_, fun h => ?_⟩
      · exfalso
        have h2 := (h.2.2 0 1 (by simp)).2
        have h3 : B32.mul (1 : Fin 3) 0 = 0 := by decide
        rw [h3] at h2; simp at h2
      · rcases h with h | h | h
        · exact absurd (h ▸ (show (1:Fin 3) ∈ ({1, 2}:Set (Fin 3)) by simp)) (by simp : (1:Fin 3) ∉ ({0}:Set (Fin 3)))
        · exact absurd (h ▸ (show (1:Fin 3) ∈ ({1, 2}:Set (Fin 3)) by simp)) (by simp : (1:Fin 3) ∉ ({0, 2}:Set (Fin 3)))
        · exact absurd (h.symm ▸ (show (0:Fin 3) ∈ (Set.univ:Set (Fin 3)) from Set.mem_univ 0)) (by simp : (0:Fin 3) ∉ ({1, 2}:Set (Fin 3)))
    · refine ⟨fun h => ?_, fun h => ?_⟩
      · exfalso
        have h2 := (h.2.2 0 2 (by simp)).2
        have h3 : B32.mul (2 : Fin 3) 0 = 0 := by decide
        rw [h3] at h2; simp at h2
      · rcases h with h | h | h
        · exact absurd (h ▸ (show (2:Fin 3) ∈ ({2}:Set (Fin 3)) by simp)) (by simp : (2:Fin 3) ∉ ({0}:Set (Fin 3)))
        · exfalso
          have hm : (0:Fin 3) ∈ ({2}:Set (Fin 3)) := h ▸ (show (0:Fin 3) ∈ ({0, 2}:Set (Fin 3)) by simp)
          simp at hm
        · exact absurd (h.symm ▸ (show (0:Fin 3) ∈ (Set.univ:Set (Fin 3)) from Set.mem_univ 0)) (by simp : (0:Fin 3) ∉ ({2}:Set (Fin 3)))
  have hkideal : ∀ I, B32.IsKIdeal I ↔ I = {0} ∨ I = Set.univ := by
    intro I
    constructor
    · intro h
      rcases (hideal I).mp h.1 with rfl | rfl | hU
      · exact Or.inl rfl
      · exact absurd h.2 hnsub02
      · exact Or.inr hU
    · rintro (rfl | rfl)
      · exact ⟨hid0, hsub0⟩
      · exact ⟨hidU, hsubU⟩
  have hnotmax0 : ¬ B32.IsMaximal ({0} : Set (Fin 3)) := by
    intro hmax
    obtain ⟨_, _, hmax'⟩ := hmax
    have hsub : ({0} : Set (Fin 3)) ⊆ {0, 2} := by
      intro x hx
      simp only [Set.mem_singleton_iff] at hx
      rw [hx]
      simp
    rcases hmax' {0, 2} hid02 hsub with h | h
    · have h2 : (2 : Fin 3) ∈ ({0, 2} : Set (Fin 3)) := by simp
      rw [h] at h2
      simp at h2
    · have h1 : (1 : Fin 3) ∈ ({0, 2} : Set (Fin 3)) := h.symm ▸ Set.mem_univ 1
      simp at h1
  refine ⟨?_, ⟨1, by decide⟩, hideal, hkideal, ?_, hnotmax0, ?_⟩
  · intro a b
    fin_cases a <;> fin_cases b <;> decide
  · refine ⟨(hkideal {0}).mpr (Or.inl rfl), hne0, ?_⟩
    intro K hK _
    exact (hkideal K).mp hK
  · intro m
    constructor
    · intro hm
      have hmne := hm.2.1
      obtain ⟨hmid, -, hmmax⟩ := hm
      rcases (hideal m).mp hmid with rfl | rfl | hU
      · exact absurd ⟨hmid, hmne, hmmax⟩ hnotmax0
      · rfl
      · exact absurd hU hmne
    · rintro rfl
      refine ⟨hid02, hne02, ?_⟩
      intro K hK hsubK
      rcases (hideal K).mp hK with rfl | rfl | rfl
      · exfalso
        have h2 : (2 : Fin 3) ∈ ({0} : Set (Fin 3)) := hsubK (Set.mem_insert_of_mem _ (Set.mem_singleton 2))
        simp at h2
      · exact Or.inl rfl
      · exact Or.inr rfl

end Lane165Abu

theorem solution :
    Abuhlail2026.B32.IsCommutative ∧ Abuhlail2026.B32.IsUnital ∧
      (∀ I, Abuhlail2026.B32.IsIdeal I ↔ I = {0} ∨ I = {0, 2} ∨ I = Set.univ) ∧
      (∀ I, Abuhlail2026.B32.IsKIdeal I ↔ I = {0} ∨ I = Set.univ) ∧
      Abuhlail2026.B32.IsKMaximal {0} ∧ ¬ Abuhlail2026.B32.IsMaximal {0} ∧
      (∀ m, Abuhlail2026.B32.IsMaximal m ↔ m = {0, 2}) :=
  Lane165Abu.ex_3_15
