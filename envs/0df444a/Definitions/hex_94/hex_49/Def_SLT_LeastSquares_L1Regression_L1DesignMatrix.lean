-- Prove2me | Definitions.hex_94.hex_49.Def_SLT_LeastSquares_L1Regression_L1DesignMatrix
-- name    : SLT_LeastSquares_L1Regression_L1DesignMatrix
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T12:49:36.093815+00:00
-- url     : https://prove2.me/theorems/94496560-45de-52d2-8129-22b899d5dd21
-- title:
--   L1 Design Matrix
-- statement:
--   Definitions and structural lemmas for L1 Design Matrix, from Yuanhe Zhang, Jason D. Lee, Fanghui Liu and contributors (YuanheZ/lean-stat-learning-theory; see pinned Apache-2.0 LICENSE and source headers)'s pinned Statistical learning theory in Lean 4 development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1DesignMatrix.lean

import Definitions.hex_81.hex_90.Def_SLT_LeastSquares_L1Regression_L1ShiftedClass
import Definitions.hex_9b.hex_d8.Def_SLT_LeastSquares_LinearRegression_DesignMatrix
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
namespace LeastSquares
variable {n d : ℕ}
noncomputable def designMatrixColumn (x : Fin n → EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    EuclideanSpace ℝ (Fin n) :=
  (WithLp.equiv 2 (Fin n → ℝ)).symm (fun i => (x i) j)
def columnNormBound (x : Fin n → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ j : Fin d, ‖designMatrixColumn x j‖ ≤ Real.sqrt n
end LeastSquares


