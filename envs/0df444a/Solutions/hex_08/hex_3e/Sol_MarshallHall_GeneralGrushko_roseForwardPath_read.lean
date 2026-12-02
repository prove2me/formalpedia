-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.roseForwardPath_read
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:22:04.060801+00:00
-- url     : https://prove2.me/submissions/4df8decb-1599-4eb6-ba87-5d683180edc2

import Definitions.hex_3d.hex_60.Def_MarshallHall_GrushkoFoldStep
import Definitions.hex_da.hex_80.Def_MarshallHall_GrushkoRose
import Theorems.hex_a5.hex_95.Thm_MarshallHall_GeneralGrushko_roseForwardPath_labels

set_option autoImplicit true
open Function Monoid.Coprod Quiver
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u
variable {G H : Type u} [Group G] [Group H]
namespace MarshallHall.GeneralGrushko
theorem _root_.solution {n : ℕ} (w : Fin n → List (Sum G H))
    (i : Fin n) :
    (roseLabelling w).pathRead (roseForwardPath w i) = factorWordProd (w i) := by
  unfold BinaryLabelling.pathRead
  rw [roseForwardPath_labels]
end MarshallHall.GeneralGrushko
