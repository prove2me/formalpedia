-- Prove2me | solution 1 for SquareMaximality.Dual.squareScanIndices_subset_range
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:29:46.623393+00:00
-- url     : https://prove2.me/submissions/cb70ce83-cb56-4847-8fac-6d01e48413f3

import Definitions.hex_4f.hex_45.Def_SquareMaximality_Dual_TappSeries
import Definitions.hex_a4.hex_c9.Def_SquareMaximality_Dual_TappBulkGeometry

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
namespace SquareMaximality.Dual
theorem _root_.solution
    (z : Boundary.LatticePoint) {n X Y : ℕ}
    (hx : z.1 + 1 < X) (hy : z.2 + 1 < Y)
    (hX : X ≤ n) (hY : Y ≤ n) :
    squareScanIndices z hx hy hX hY ⊆
      Finset.range (Fintype.card (Fin n × Fin n)) := by
  classical
  intro k hk
  rcases Finset.mem_image.mp hk with ⟨d, _hd, rfl⟩
  exact Finset.mem_range.mpr (squareGridIndex_lt _)
end SquareMaximality.Dual
