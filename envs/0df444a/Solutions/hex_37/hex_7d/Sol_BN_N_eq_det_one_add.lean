-- Prove2me | solution 1 for BN.N_eq_det_one_add
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:28:36.957131+00:00
-- url     : https://prove2.me/submissions/a720b489-185a-4066-9a6a-07be702661ff

import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_d9.hex_3a.Def_BN_TN_Basic
import Definitions.hex_dc.hex_be.Def_BN_TN_Convex
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.Slope
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Definitions.hex_0f.hex_c1.Def_BN_Kernel_N
import Theorems.hex_3e.hex_e8.Thm_BN_det_D
import Theorems.hex_2b.hex_07.Thm_BN_D_isUnit
import Theorems.hex_c0.hex_5c.Thm_BN_N_eq_det_fromThreeCols
import Theorems.hex_98.hex_d9.Thm_BN_fromThreeCols_eq_D_add_sum
import Theorems.hex_a8.hex_63.Thm_BN_vCols_mul_qcRows
import Theorems.hex_81.hex_8c.Thm_BN_qcRows_mul_invD_vCols

set_option autoImplicit true
open BN
open Function Matrix Set
open scoped Matrix
noncomputable section
variable {k : ℕ} (t : Fin k → ℝ) (q : Fin k → ℝ)
namespace BN
theorem _root_.solution (hq : ∀ i, 0 < q i) (x : ℝ) :
    N t q x = (1 + diagonal q * W t x).det := by
  have hD : IsUnit (D x).det := D_isUnit x
  rw [N_eq_det_fromThreeCols t q hq x, fromThreeCols_eq_D_add_sum,
    ← vCols_mul_qcRows]
  rw [det_add_mul (vCols t) (qcRows t q x) hD, det_D, one_mul]
  rw [qcRows_mul_invD_vCols]
end BN
