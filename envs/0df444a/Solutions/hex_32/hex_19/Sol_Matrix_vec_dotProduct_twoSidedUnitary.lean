-- Prove2me | solution 1 for Matrix.vec_dotProduct_twoSidedUnitary
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:49:53.093288+00:00
-- url     : https://prove2.me/submissions/1492ec6f-060d-45fb-bd4f-083067ee2af8

import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Order
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Vec
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Definitions.hex_36.hex_b1.Def_SLT_MatrixInfra_MatCalc
import Theorems.hex_94.hex_cb.Thm_Matrix_traceRightMulLinearMap_apply
import Theorems.hex_f4.hex_c3.Thm_Matrix_matrixEntryContinuousLinearMap_apply
import Theorems.hex_44.hex_66.Thm_Matrix_singularValues_toEuclideanLin
attribute [local simp] Matrix.singularValues_toEuclideanLin


attribute [local simp] Matrix.traceRightMulLinearMap_apply
attribute [local simp] Matrix.matrixEntryContinuousLinearMap_apply

set_option autoImplicit false
open scoped BigOperators ComplexOrder Kronecker MatrixOrder Matrix.Norms.L2Operator Topology
open MeasureTheory
open NormedSpace
open Module
open Filter
noncomputable section
open Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {n : Type*} [Fintype n] [DecidableEq n]
namespace Matrix
theorem _root_.solution
    (U V : unitaryGroup n ℝ) (X W : Matrix n n ℝ) :
    vec X ⬝ᵥ vec ((U : Matrix n n ℝ) * W * star (V : Matrix n n ℝ)) =
      vec (star (U : Matrix n n ℝ) * X * (V : Matrix n n ℝ)) ⬝ᵥ vec W := by
  rw [Matrix.vec_dotProduct_vec, Matrix.vec_dotProduct_vec]
  simp only [star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
    transpose_transpose, transpose_mul]
  rw [show (Xᵀ * ((U : Matrix n n ℝ) * W * (V : Matrix n n ℝ)ᵀ)).trace =
      ((V : Matrix n n ℝ)ᵀ * (Xᵀ * ((U : Matrix n n ℝ) * W))).trace by
    rw [show Xᵀ * ((U : Matrix n n ℝ) * W * (V : Matrix n n ℝ)ᵀ) =
        (Xᵀ * ((U : Matrix n n ℝ) * W)) * (V : Matrix n n ℝ)ᵀ by
      simp [Matrix.mul_assoc]]
    rw [trace_mul_comm]]
  simp [Matrix.mul_assoc]
end Matrix
