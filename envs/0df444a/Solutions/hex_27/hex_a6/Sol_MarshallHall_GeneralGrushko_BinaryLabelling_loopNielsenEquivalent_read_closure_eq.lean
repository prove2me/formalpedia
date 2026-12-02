-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.BinaryLabelling.loopNielsenEquivalent_read_closure_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:16:32.342864+00:00
-- url     : https://prove2.me/submissions/518e1ce3-7f15-4a63-9e22-7775bc823e24

import Definitions.hex_47.hex_fa.Def_MarshallHall_GrushkoFold
import Mathlib.Combinatorics.Quiver.Cast
import Mathlib.Combinatorics.Quiver.Symmetric
import Definitions.hex_98.hex_7c.Def_MarshallHall_GrushkoGraph
import Theorems.hex_f9.hex_4f.Thm_MarshallHall_GeneralGrushko_BinaryLabelling_loopNielsenEquivalent_read
import Theorems.hex_5c.hex_65.Thm_MarshallHall_GeneralGrushko_nielsenEquivalent_closure_eq


set_option autoImplicit true
open Function Monoid.Coprod Quiver
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u v
variable {G H : Type u} {V : Type v} [Group G] [Group H] [Quiver V]
  [HasInvolutiveReverse V]
open MarshallHall.GeneralGrushko.BinaryLabelling
variable (L : BinaryLabelling (G := G) (H := H) (V := V))
namespace MarshallHall.GeneralGrushko.BinaryLabelling
theorem _root_.solution {b : V} {n : ℕ}
    {x y : Fin n → Path b b} (h : LoopNielsenEquivalent x y) :
    Subgroup.closure (Set.range (L.loopRead x)) =
      Subgroup.closure (Set.range (L.loopRead y)) := by
  exact nielsenEquivalent_closure_eq (loopNielsenEquivalent_read L h)
end MarshallHall.GeneralGrushko.BinaryLabelling
