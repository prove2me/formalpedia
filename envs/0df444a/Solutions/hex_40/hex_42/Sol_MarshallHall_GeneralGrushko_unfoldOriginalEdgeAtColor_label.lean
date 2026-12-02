-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.unfoldOriginalEdgeAtColor_label
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:27:02.529547+00:00
-- url     : https://prove2.me/submissions/7c9f123a-feb1-43cc-9f46-f6adc02def06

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
    (L : BinaryLabelling (G := G) (H := H) (V := V))
    (e₀ : AllArrow (V := V)) {x y : V} (e : x ⟶ y)
    (color : Bool) (hc : unfoldEdgeColor L (allArrowOf e) = color) :
    unfoldEdgeLabel L e₀
        (unfoldOriginalEdgeAtColor L e₀ e color hc).1 = L.label e := by
  rfl
end MarshallHall.GeneralGrushko
