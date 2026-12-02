-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.unfoldEdge_card
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:27:08.026779+00:00
-- url     : https://prove2.me/submissions/92ad508b-6db8-48cc-9cd7-9dd0d3ef2950

import Definitions.hex_ec.hex_15.Def_MarshallHall_GrushkoEdge
import Definitions.hex_40.hex_54.Def_MarshallHall_GrushkoUnfold

set_option autoImplicit true
open Function Monoid.Coprod Quiver
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u v
variable {G H : Type v} [Group G] [Group H]
  {V : Type u} [Fintype V] [Quiver V] [HasInvolutiveReverse V]
  [∀ a b : V, Fintype (a ⟶ b)]
namespace MarshallHall.GeneralGrushko
theorem _root_.solution
    (e₀ : AllArrow (V := V)) :
    Fintype.card (UnfoldEdge (V := V) e₀) =
      Fintype.card (AllArrow (V := V)) + 2 := by
  change Fintype.card (AllArrow (V := V) ⊕ Bool) =
    Fintype.card (AllArrow (V := V)) + 2
  rw [Fintype.card_sum, Fintype.card_bool]
end MarshallHall.GeneralGrushko
