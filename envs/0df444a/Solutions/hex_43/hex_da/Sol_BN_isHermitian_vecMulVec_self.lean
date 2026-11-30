-- Prove2me | solution 1 for BN.isHermitian_vecMulVec_self
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:38:33.573443+00:00
-- url     : https://prove2.me/submissions/78f603c8-03cb-4bf7-8bc9-68d286127f4e

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data

set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
noncomputable section
namespace BN
theorem _root_.solution (w : Fin 3 → ℝ) :
    (vecMulVec w w).IsHermitian := by
  ext i j
  simp [conjTranspose_apply, vecMulVec_apply, mul_comm]
end BN
