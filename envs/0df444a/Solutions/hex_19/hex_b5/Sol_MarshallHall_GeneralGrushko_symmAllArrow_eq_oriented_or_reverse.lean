-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.symmAllArrow_eq_oriented_or_reverse
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:19:28.029244+00:00
-- url     : https://prove2.me/submissions/2d65dd70-437d-479a-8aba-7ed5b6b58145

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
theorem _root_.solution {x y : Symmetrify V}
    (e : @Quiver.Hom (Symmetrify V) (@Quiver.symmetrifyQuiver V qV) x y) :
    symmAllArrow e = symmOrientedArrow e ∨
      symmAllArrow e = allArrowReverse (symmOrientedArrow e) := by
  cases e with
  | inl f => exact Or.inl rfl
  | inr f =>
      right
      change allArrowOf f =
        allArrowReverse (allArrowReverse (allArrowOf f))
      rw [allArrowReverse_reverse]
end MarshallHall.GeneralGrushko
