-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.rank_coprod_eq_add_of_separated_reduction
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T07:58:11.142198+00:00
-- url     : https://prove2.me/submissions/d704d0ae-4c16-487e-bfdd-d45af82da40a

import Definitions.hex_6c.hex_71.Def_MarshallHall_Grushko
import Mathlib.GroupTheory.Coprod.Basic
import Mathlib.GroupTheory.CoprodI
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.Rank
import Mathlib.Tactic
import Definitions.hex_f5.hex_76.Def_MarshallHall_GrushkoGeneral
import Theorems.hex_53.hex_bb.Thm_MarshallHall_GeneralGrushko_rank_coprod_le_add
import Theorems.hex_83.hex_fd.Thm_MarshallHall_GeneralGrushko_rank_add_le_of_separated_generators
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
theorem _root_.solution
    [Group.FG G] [Group.FG H]
    (hred : HasSeparatedReduction (G := G) (H := H)) :
    Group.rank (G ∗ H) = Group.rank G + Group.rank H := by
  apply le_antisymm (rank_coprod_le_add (G := G) (H := H))
  obtain ⟨S, hScard, hS⟩ := Group.rank_spec (G ∗ H)
  let eS : (↥S) ≃ Fin (Fintype.card (↥S)) := Fintype.equivFin (↥S)
  let x : Fin (Fintype.card (↥S)) → G ∗ H := fun i => eS.symm i
  have hxrange : Set.range x = (S : Set (G ∗ H)) := by
    ext y
    constructor
    · rintro ⟨i, rfl⟩
      exact (eS.symm i).property
    · intro hy
      let y' : S := ⟨y, hy⟩
      refine ⟨eS y', ?_⟩
      simp [x, eS, y']
  have hx : Subgroup.closure (Set.range x) = ⊤ := by
    rw [hxrange]
    exact hS
  obtain ⟨s, hs⟩ := hred (Fintype.card (↥S)) x hx
  rw [← hScard]
  simpa only [Fintype.card_coe] using
    (rank_add_le_of_separated_generators s hs)
end MarshallHall.GeneralGrushko
