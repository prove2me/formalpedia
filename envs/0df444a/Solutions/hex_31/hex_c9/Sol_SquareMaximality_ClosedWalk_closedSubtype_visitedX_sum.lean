-- Prove2me | solution 1 for SquareMaximality.ClosedWalk.closedSubtype_visitedX_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:39:06.818828+00:00
-- url     : https://prove2.me/submissions/821fa350-0dbf-4cdf-819e-733d43b033fb

import Definitions.hex_de.hex_90.Def_SquareMaximality_ClosedWalk_VerticalCount
import Definitions.hex_2b.hex_2c.Def_SquareMaximality_ClosedWalk_PlaneMarked
import Theorems.hex_03.hex_12.Thm_SquareMaximality_ClosedWalk_card_markedClosedX
section
set_option autoImplicit false
namespace SquareMaximality
namespace ClosedWalk
private theorem card_markedClosedX_eq_sum (a : ℕ) :
    Fintype.card (MarkedClosedX a) =
      ∑ ω : { ω : Word (2 * a) // IsClosed ω }, (visitedX ω.1).card := by
  rw [Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro ω _
  exact Fintype.subtype_card (visitedX ω.1) (fun _ => Iff.rfl)
end ClosedWalk
end SquareMaximality
end

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk
namespace SquareMaximality.ClosedWalk
theorem _root_.solution (a : ℕ) :
    (∑ ω : { ω : Word (2 * a) // IsClosed ω }, (visitedX ω.1).card) =
      Nat.choose (2 * (2 * a)) (2 * a) := by
  rw [← card_markedClosedX_eq_sum, card_markedClosedX]
end SquareMaximality.ClosedWalk
