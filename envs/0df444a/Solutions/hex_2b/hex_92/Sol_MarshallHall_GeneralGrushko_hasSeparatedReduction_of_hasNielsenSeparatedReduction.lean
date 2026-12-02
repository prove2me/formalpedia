-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.hasSeparatedReduction_of_hasNielsenSeparatedReduction
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T07:58:15.190154+00:00
-- url     : https://prove2.me/submissions/a31f194d-7f63-43b4-8215-a9d4ba10f7bf

import Definitions.hex_6c.hex_71.Def_MarshallHall_Grushko
import Mathlib.GroupTheory.Coprod.Basic
import Mathlib.GroupTheory.CoprodI
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.Rank
import Mathlib.Tactic
import Definitions.hex_f5.hex_76.Def_MarshallHall_GrushkoGeneral
import Theorems.hex_5c.hex_65.Thm_MarshallHall_GeneralGrushko_nielsenEquivalent_closure_eq

set_option autoImplicit true
open Function Set
open Monoid.Coprod
noncomputable section
open MarshallHall
variable {G H : Type*} [Group G] [Group H]
open MarshallHall.GeneralGrushko
namespace MarshallHall.GeneralGrushko
theorem _root_.solution
    (hred : HasNielsenSeparatedReduction (G := G) (H := H)) :
    HasSeparatedReduction (G := G) (H := H) := by
  intro n x hx
  obtain ⟨s, hs⟩ := hred n x hx
  refine ⟨s, ?_⟩
  calc
    Subgroup.closure (Set.range (separatedMap ∘ s)) =
        Subgroup.closure (Set.range x) :=
      (nielsenEquivalent_closure_eq hs).symm
    _ = ⊤ := hx
end MarshallHall.GeneralGrushko
