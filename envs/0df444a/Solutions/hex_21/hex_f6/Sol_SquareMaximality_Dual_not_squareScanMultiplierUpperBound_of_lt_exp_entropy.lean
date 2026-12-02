-- Prove2me | solution 1 for SquareMaximality.Dual.not_squareScanMultiplierUpperBound_of_lt_exp_entropy
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T15:20:27.326452+00:00
-- url     : https://prove2.me/submissions/e49f16a2-451b-4569-bae4-83f149ca8834

import Definitions.hex_a4.hex_c9.Def_SquareMaximality_Dual_TappBulkGeometry
import Definitions.hex_52.hex_b1.Def_SquareMaximality_Rectangle_Bulk
import Definitions.hex_9f.hex_60.Def_SquareMaximality_Dual_TappBulk
import Theorems.hex_e6.hex_27.Thm_SquareMaximality_Dual_exp_squareLatticeEntropy_le_of_scan_bounds

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open Filter
open scoped Topology BigOperators
noncomputable section
namespace SquareMaximality.Dual
theorem _root_.solution
    (hMatrixTree : RectangleCofactorInput)
    (z : Boundary.LatticePoint) {X Y : ℕ}
    (hx : z.1 + 1 < X) (hy : z.2 + 1 < Y) {M : ℝ}
    (hfour : SquarePrefixMultiplierUpperBound 4)
    (hM : M < Real.exp squareLatticeEntropy) :
    ¬SquareScanMultiplierUpperBound z X Y hx hy M := by
  intro hscan
  exact (not_le_of_gt hM)
    (exp_squareLatticeEntropy_le_of_scan_bounds
      hMatrixTree z hx hy hfour hscan)
end SquareMaximality.Dual
