-- Prove2me | solution 1 for BN.D2_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:04:25.589653+00:00
-- url     : https://prove2.me/submissions/546c5a18-bf25-4898-b6de-71b7d1922e3d

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Theorems.hex_f8.hex_12.Thm_P2M_BN___posDef_f3830e1e55b4
import Theorems.hex_2d.hex_41.Thm_BN_D2_eq_det_leading

set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
noncomputable section
variable {k : ℕ} (t : Fin k → ℝ) (q : Fin k → ℝ)
namespace BN
theorem _root_.solution (hq : ∀ i, 0 < q i) : 0 < D2 t q := by
  rw [D2_eq_det_leading]
  exact PosDef.det_pos ((𝒜_posDef t q hq).submatrix (Fin.castSucc_injective 2))
end BN
