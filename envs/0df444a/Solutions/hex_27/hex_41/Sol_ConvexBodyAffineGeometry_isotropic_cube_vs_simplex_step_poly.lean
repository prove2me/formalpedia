-- Prove2me | solution 1 for ConvexBodyAffineGeometry.isotropic_cube_vs_simplex_step_poly
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:53:24.781624+00:00
-- url     : https://prove2.me/submissions/97fac577-6c80-4ec7-95b7-12e4715cc7ee

import Definitions.hex_82.hex_5d.Def_ConvexBodyAffineGeometry_9X3A1C
import Theorems.hex_62.hex_c4.Thm_ConvexBodyAffineGeometry_sq_nonneg

open ConvexBodyAffineGeometry

theorem solution (d : Int) (hd : 4 ≤ d) :
    2 * (d + 2) ^ 2 < 3 * (d + 1) ^ 2 ∧
    simplexStepNum 1 < simplexStepDen 1 ∧
    simplexStepNum 2 < simplexStepDen 2 ∧
    simplexStepNum 3 < simplexStepDen 3 := by
  have hid : 3 * (d + 1) ^ 2 - 2 * (d + 2) ^ 2 = (d - 4) ^ 2 + 6 * (d - 4) + 3 := by grind
  have hsq := sq_nonneg (d - 4)
  exact ⟨by omega, by decide, by decide, by decide⟩
