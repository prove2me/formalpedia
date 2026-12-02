-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.pathRead_mem_closure_allArrowLabels
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:19:21.933023+00:00
-- url     : https://prove2.me/submissions/40432959-8b53-48ef-911a-7d70e91e6e99

import Definitions.hex_98.hex_7c.Def_MarshallHall_GrushkoGraph
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic
import Definitions.hex_3d.hex_60.Def_MarshallHall_GrushkoFoldStep

set_option autoImplicit true
open Function Monoid.Coprod Quiver
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u v
variable {V : Type u} [Fintype V]
variable {G H : Type v} [Group G] [Group H]
  [qV : Quiver V] [hV : HasInvolutiveReverse V]
  [∀ a b : V, Fintype (a ⟶ b)]
namespace MarshallHall.GeneralGrushko
theorem _root_.solution
    (L : BinaryLabelling (G := G) (H := H) (V := V))
    {a b : V} (p : @Quiver.Path V qV a b) :
    L.pathRead p ∈
      Subgroup.closure (Set.range (fun e : AllArrow (V := V) =>
        separatedMap (allArrowLabel L e))) := by
  induction p with
  | nil =>
      exact Subgroup.one_mem _
  | cons p e ih =>
      rw [← Path.comp_toPath_eq_cons, L.pathRead_comp,
        L.pathRead_toPath]
      apply Subgroup.mul_mem _ ih
      apply Subgroup.subset_closure
      exact ⟨allArrowOf e, rfl⟩
end MarshallHall.GeneralGrushko
