-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.MarkedBinaryGraph.mem_loopReadSubgroup_of_marked
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:16:43.033153+00:00
-- url     : https://prove2.me/submissions/7677165e-67cb-41f3-94e9-c6215bc5add8

import Definitions.hex_47.hex_fa.Def_MarshallHall_GrushkoFold
import Mathlib.Combinatorics.Quiver.Cast
import Mathlib.Combinatorics.Quiver.Symmetric
import Definitions.hex_98.hex_7c.Def_MarshallHall_GrushkoGraph

set_option autoImplicit true
open Function Monoid.Coprod Quiver
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u v
variable {G H : Type u} {V : Type v} [Group G] [Group H] [Quiver V]
  [HasInvolutiveReverse V]
open MarshallHall.GeneralGrushko.MarkedBinaryGraph
variable (M : MarkedBinaryGraph (G := G) (H := H) (V := V) n)
namespace MarshallHall.GeneralGrushko.MarkedBinaryGraph
theorem _root_.solution (i : Fin n) :
    M.read i ∈ M.loopReadSubgroup := by
  exact ⟨M.loops i, rfl⟩
end MarshallHall.GeneralGrushko.MarkedBinaryGraph
