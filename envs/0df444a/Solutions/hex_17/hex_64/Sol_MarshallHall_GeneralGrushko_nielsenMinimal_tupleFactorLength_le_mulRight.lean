-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.nielsenMinimal_tupleFactorLength_le_mulRight
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:12:33.118772+00:00
-- url     : https://prove2.me/submissions/4f1868ae-d741-4d3a-b298-333a37e1fa35

import Definitions.hex_f5.hex_76.Def_MarshallHall_GrushkoGeneral
import Definitions.hex_04.hex_c8.Def_MarshallHall_GrushkoReduction

set_option autoImplicit true
open Function Monoid.Coprod
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u
variable {G H : Type u} [Group G] [Group H]
namespace MarshallHall.GeneralGrushko
theorem _root_.solution {n : ℕ}
    {x : Fin n → G ∗ H} (hmin : NielsenMinimal x)
    (i j : Fin n) (hij : i ≠ j) :
    tupleFactorLength x ≤
      tupleFactorLength (Function.update x i (x i * x j)) := by
  apply hmin
  exact Relation.ReflTransGen.single
    (NielsenStep.mulRight i j hij rfl)
end MarshallHall.GeneralGrushko
