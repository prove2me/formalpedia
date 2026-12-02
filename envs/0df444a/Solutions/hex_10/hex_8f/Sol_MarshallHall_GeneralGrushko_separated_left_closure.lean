-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.separated_left_closure
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T07:56:59.012593+00:00
-- url     : https://prove2.me/submissions/5e455d07-edff-44f1-9bd1-1af43e26fdfe

import Definitions.hex_6c.hex_71.Def_MarshallHall_Grushko
import Mathlib.GroupTheory.Coprod.Basic
import Mathlib.GroupTheory.CoprodI
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.Rank
import Mathlib.Tactic
import Definitions.hex_f5.hex_76.Def_MarshallHall_GrushkoGeneral
import Theorems.hex_1c.hex_68.Thm_MarshallHall_abelianizedValue_inv
import Theorems.hex_90.hex_3f.Thm_MarshallHall_abelianizedValue_mul
import Theorems.hex_43.hex_aa.Thm_MarshallHall_abelianizedValue_of
import Theorems.hex_81.hex_ff.Thm_MarshallHall_abelianizedValue_one
import Theorems.hex_16.hex_24.Thm_MarshallHall_binaryFreeProductEquiv_inl
attribute [local simp] MarshallHall.abelianizedValue_inv
attribute [local simp] MarshallHall.abelianizedValue_mul
attribute [local simp] MarshallHall.abelianizedValue_of
attribute [local simp] MarshallHall.abelianizedValue_one
attribute [local simp] MarshallHall.binaryFreeProductEquiv_inl



set_option autoImplicit true
open Function Set
open Monoid.Coprod
noncomputable section
open MarshallHall
variable {G H : Type*} [Group G] [Group H]
open MarshallHall.GeneralGrushko
namespace MarshallHall.GeneralGrushko
theorem _root_.solution {n : ℕ} (s : Fin n → Sum G H)
    (hs : Subgroup.closure (Set.range (separatedMap ∘ s)) = ⊤) :
    Subgroup.closure (leftGenerators s : Set G) = ⊤ := by
  classical
  have hmap : Subgroup.closure
      ((Monoid.Coprod.fst : G ∗ H →* G) '' Set.range (separatedMap ∘ s)) = ⊤ := by
    rw [← MonoidHom.map_closure, hs, Subgroup.map_top_of_surjective]
    exact Monoid.Coprod.fst_surjective
  apply top_unique
  intro x hx
  have hx' : x ∈ Subgroup.closure
      ((Monoid.Coprod.fst : G ∗ H →* G) '' Set.range (separatedMap ∘ s)) := by
    rw [hmap]
    trivial
  have hsubset :
      (Monoid.Coprod.fst : G ∗ H →* G) '' Set.range (separatedMap ∘ s) ⊆
        Subgroup.closure (leftGenerators s : Set G) := by
    rintro y ⟨z, ⟨i, rfl⟩, rfl⟩
    cases h : s i with
    | inl g =>
        let i' : leftIndex s := ⟨i, ⟨g, h⟩⟩
        apply Subgroup.subset_closure
        apply Finset.mem_image.mpr
        refine ⟨i', Finset.mem_univ _, ?_⟩
        simp [leftValue, separatedMap, h, i']
    | inr h' =>
        simp [separatedMap, h]
  have hmono := Subgroup.closure_mono (G := G) hsubset
  rw [Subgroup.closure_eq] at hmono
  exact hmono hx'
end MarshallHall.GeneralGrushko
