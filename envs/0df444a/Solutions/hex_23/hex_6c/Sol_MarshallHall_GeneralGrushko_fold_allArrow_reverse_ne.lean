-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.fold_allArrow_reverse_ne
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:19:21.453327+00:00
-- url     : https://prove2.me/submissions/032b3228-1c01-44ab-bec4-fa42c521e0af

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
theorem _root_.solution {a b : V} (e₀ : AllArrow (V := V))
    (hfree : ∀ e : AllArrow (V := V), allArrowReverse e ≠ e) :
    letI : Fintype (foldVertex a b) := foldVertexFintype a b
    letI : Quiver (foldVertex a b) := foldQuiver e₀
    letI : HasInvolutiveReverse (foldVertex a b) := foldHasReverse e₀
    letI (x y : foldVertex a b) : Fintype (x ⟶ y) :=
      foldQuiverHomFintype e₀ x y
    ∀ e : AllArrow (V := foldVertex a b), allArrowReverse e ≠ e := by
  letI : Fintype (foldVertex a b) := foldVertexFintype a b
  letI : Quiver (foldVertex a b) := foldQuiver e₀
  letI : HasInvolutiveReverse (foldVertex a b) := foldHasReverse e₀
  letI (x y : foldVertex a b) : Fintype (x ⟶ y) :=
    foldQuiverHomFintype e₀ x y
  intro e he
  apply hfree (foldAllArrowToAllArrow (a := a) (b := b) e₀ e)
  have he' := congrArg (foldAllArrowToAllArrow (a := a) (b := b) e₀) he
  change allArrowReverse (foldAllArrowToAllArrow (a := a) (b := b) e₀ e) =
      foldAllArrowToAllArrow (a := a) (b := b) e₀ e at he'
  exact he'
end MarshallHall.GeneralGrushko
