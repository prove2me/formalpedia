-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.BinaryLabelling.loopNielsenStep_read_closure_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:30:26.280463+00:00
-- url     : https://prove2.me/submissions/a9246845-b1ce-4c08-88cc-8e319e833093

import Definitions.hex_47.hex_fa.Def_MarshallHall_GrushkoFold
import Mathlib.Combinatorics.Quiver.Cast
import Mathlib.Combinatorics.Quiver.Symmetric
import Definitions.hex_98.hex_7c.Def_MarshallHall_GrushkoGraph
import Theorems.hex_bc.hex_b5.Thm_MarshallHall_GeneralGrushko_BinaryLabelling_loopNielsenStep_read
import Theorems.hex_75.hex_e9.Thm_MarshallHall_GeneralGrushko_nielsenStep_closure_eq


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
    {x y : Fin n → Path b b} (h : LoopNielsenStep x y) :
    Subgroup.closure (Set.range (L.loopRead x)) =
      Subgroup.closure (Set.range (L.loopRead y)) := by
  exact nielsenStep_closure_eq (loopNielsenStep_read L h)
end MarshallHall.GeneralGrushko.BinaryLabelling
