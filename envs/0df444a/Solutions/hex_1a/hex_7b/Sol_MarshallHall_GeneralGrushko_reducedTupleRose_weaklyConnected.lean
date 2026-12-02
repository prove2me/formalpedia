-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.reducedTupleRose_weaklyConnected
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:26:21.046159+00:00
-- url     : https://prove2.me/submissions/8324f7b5-3f9e-46a6-b6fe-c89b7d0e0c2c

import Definitions.hex_3d.hex_60.Def_MarshallHall_GrushkoFoldStep
import Definitions.hex_da.hex_80.Def_MarshallHall_GrushkoRose
import Theorems.hex_96.hex_ec.Thm_MarshallHall_GeneralGrushko_roseMarkedGraph_weaklyConnected

set_option autoImplicit true
open Function Monoid.Coprod Quiver
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u
variable {G H : Type u} [Group G] [Group H]
namespace MarshallHall.GeneralGrushko
theorem _root_.solution {n : ℕ}
    (x : Fin n → G ∗ H) :
    (reducedTupleRose x).WeaklyConnected := by
  exact roseMarkedGraph_weaklyConnected
    (fun i => binaryReducedLetters (x i))
end MarshallHall.GeneralGrushko
