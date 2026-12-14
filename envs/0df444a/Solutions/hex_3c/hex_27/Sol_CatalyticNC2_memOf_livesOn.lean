-- Prove2me | solution 1 for CatalyticNC2.memOf_livesOn
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T09:40:13.453805+00:00
-- url     : https://prove2.me/submissions/a034e109-d601-4f2b-85d5-f009d69fcabd

import Mathlib
import Definitions.hex_13.hex_1d.Def_CatalyticNC2_Circuit
import Definitions.hex_f4.hex_44.Def_CatalyticNC2_Rounds
import Definitions.hex_81.hex_5f.Def_CatalyticNC2_Slab
import Definitions.hex_8b.hex_ee.Def_CatalyticNC2_Intervals
import Definitions.hex_a8.hex_85.Def_CatalyticNC2_Tables
import Definitions.hex_f8.hex_6c.Def_CatalyticNC2_Schedule
import Definitions.hex_ac.hex_72.Def_CatalyticNC2_Translator
import Definitions.hex_11.hex_83.Def_CatalyticNC2_SlabRecursion
import Definitions.hex_ca.hex_02.Def_CatalyticNC2_Algorithm
import Definitions.hex_55.hex_a5.Def_CatalyticNC2_Layout

open CatalyticNC2

namespace CatalyticNC2.Sol_memOf_livesOn

lemma endCuts_mem {w : ℕ} (X : Finset (Fin w)) (c : ℕ) (hc : c ∈ endCuts X) :
    (∃ x ∈ X, (∀ y ∈ X, y.val + 1 ≠ x.val) ∧ c = x.val) ∨
    (∃ x ∈ X, (∀ y ∈ X, x.val + 1 ≠ y.val) ∧ c = x.val + 1) := by
  unfold endCuts at hc
  rw [List.mem_flatMap] at hc
  obtain ⟨⟨p1, p2⟩, hp, hcp⟩ := hc
  obtain ⟨h1, h2⟩ := List.of_mem_zip hp
  rw [Finset.mem_sort, Finset.mem_image] at h1 h2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcp
  rcases hcp with rfl | rfl
  · obtain ⟨x, hx, rfl⟩ := h1
    rw [Finset.mem_filter] at hx
    exact Or.inl ⟨x, hx.1, hx.2, rfl⟩
  · obtain ⟨x, hx, rfl⟩ := h2
    rw [Finset.mem_filter] at hx
    exact Or.inr ⟨x, hx.1, hx.2, rfl⟩

lemma cut_mem {w : ℕ} (B : Finset (Fin w)) (c : ℕ) (hc : c ∈ endCuts B) :
    (⟨min c w, by omega⟩ : Fin (w + 1)) ∈ boundaryCuts B := by
  rcases endCuts_mem B c hc with ⟨x, hx, hno, rfl⟩ | ⟨x, hx, hno, rfl⟩
  · have e : (⟨min x.val w, by omega⟩ : Fin (w + 1)) = Fin.castSucc x :=
      Fin.ext (by simp only [Fin.val_castSucc]; omega)
    rw [e]
    unfold boundaryCuts leftCuts rightCuts
    rw [Finset.mem_union, Finset.mem_sdiff]
    refine Or.inl ⟨Finset.mem_image_of_mem _ hx, ?_⟩
    intro hmem
    rw [Finset.mem_image] at hmem
    obtain ⟨y, hy, hyx⟩ := hmem
    have := congrArg Fin.val hyx
    simp only [Fin.val_succ, Fin.val_castSucc] at this
    exact hno y hy this
  · have e : (⟨min (x.val + 1) w, by omega⟩ : Fin (w + 1)) = Fin.succ x :=
      Fin.ext (by simp only [Fin.val_succ]; omega)
    rw [e]
    unfold boundaryCuts leftCuts rightCuts
    rw [Finset.mem_union, Finset.mem_sdiff, Finset.mem_sdiff]
    refine Or.inr ⟨Finset.mem_image_of_mem _ hx, ?_⟩
    intro hmem
    rw [Finset.mem_image] at hmem
    obtain ⟨y, hy, hyx⟩ := hmem
    have := congrArg Fin.val hyx
    simp only [Fin.val_succ, Fin.val_castSucc] at this
    exact hno y hy this.symm

end CatalyticNC2.Sol_memOf_livesOn

open CatalyticNC2.Sol_memOf_livesOn in
theorem solution (ly : Layout) (cat : List Bool) (s j : ℕ) (g : Fin ly.G)
    (B : Finset (Fin (2 ^ (ly.b + 1) - 1))) :
    LivesOn (((memOf ly cat).bank s j).2 g B) B := by
  intro σ σ' h
  have hmap : ((endCuts B).map fun c =>
        stateNum ly.b (σ ⟨min c (2 ^ (ly.b + 1) - 1), by omega⟩)) =
      ((endCuts B).map fun c =>
        stateNum ly.b (σ' ⟨min c (2 ^ (ly.b + 1) - 1), by omega⟩)) := by
    apply List.map_congr_left
    intro c hc
    rw [h _ (cut_mem B c hc)]
  have haddr : ly.bankAddr s j g.val B σ = ly.bankAddr s j g.val B σ' := by
    unfold Layout.bankAddr
    rw [hmap]
  simp only [memOf]
  rw [haddr]
