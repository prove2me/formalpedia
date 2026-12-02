-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.allArrowLabel_reverse
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:21:10.878496+00:00
-- url     : https://prove2.me/submissions/1996d08b-80bc-45b5-88a6-39c79d71fb2c

import Definitions.hex_3d.hex_60.Def_MarshallHall_GrushkoFoldStep
import Definitions.hex_ec.hex_15.Def_MarshallHall_GrushkoEdge

set_option autoImplicit true
open Function Monoid.Coprod Quiver
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u v
variable {G H : Type u} [Group G] [Group H]
  {V : Type v} [Fintype V] [Quiver V] [HasInvolutiveReverse V]
  [∀ a b : V, Fintype (a ⟶ b)]
namespace MarshallHall.GeneralGrushko
theorem _root_.solution
    (L : BinaryLabelling (G := G) (H := H) (V := V))
    (e : AllArrow (V := V)) :
    allArrowLabel L (allArrowReverse e) =
      factorWordInv (allArrowLabel L e) := by
  change L.label (Quiver.reverse (allArrowHom e)) =
    factorWordInv (L.label (allArrowHom e))
  exact L.reverse_label (allArrowHom e)
end MarshallHall.GeneralGrushko
