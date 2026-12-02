-- Prove2me | solution 1 for MarshallHall.GeneralGrushko.exists_separated_generators_of_euler_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:23:02.506447+00:00
-- url     : https://prove2.me/submissions/45d78e3f-f7af-4659-bc0d-f9d26acd04b4

import Definitions.hex_3d.hex_60.Def_MarshallHall_GrushkoFoldStep
import Definitions.hex_ec.hex_15.Def_MarshallHall_GrushkoEdge
import Theorems.hex_71.hex_9c.Thm_MarshallHall_GeneralGrushko_exists_separated_generators_of_edge_bound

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
theorem _root_.solution {n : ℕ}
    (M : MarkedBinaryGraph (G := G) (H := H) (V := V) n)
    (hfree : ReverseFree (V := V)) (hgen : M.IsGenerating)
    (hVcard : Fintype.card V = 1)
    (hEuler : Fintype.card (AllArrow (V := V)) ≤
      2 * (n + Fintype.card V - 1)) :
    ∃ s : Fin n → Sum G H,
      Subgroup.closure (Set.range (separatedMap ∘ s)) = ⊤ := by
  apply exists_separated_generators_of_edge_bound M hfree hgen
  omega
end MarshallHall.GeneralGrushko
