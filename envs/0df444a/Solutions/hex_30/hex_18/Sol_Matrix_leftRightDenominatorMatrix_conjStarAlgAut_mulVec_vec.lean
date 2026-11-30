-- Prove2me | solution 1 for Matrix.leftRightDenominatorMatrix_conjStarAlgAut_mulVec_vec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:49:20.467702+00:00
-- url     : https://prove2.me/submissions/06561db8-dc87-4772-9584-7e8fc81ba03e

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
import Theorems.hex_09.hex_ec.Thm_Matrix_leftRightDenominatorMatrix_mulVec_vec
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
    (U : unitaryGroup n ℝ) (A B X : Matrix n n ℝ) (t : ℝ) :
    leftRightDenominatorMatrix
        (Unitary.conjStarAlgAut ℝ _ U A) (Unitary.conjStarAlgAut ℝ _ U B) t *ᵥ
      vec (Unitary.conjStarAlgAut ℝ _ U X) =
        vec (Unitary.conjStarAlgAut ℝ _ U (A * X + t • (X * B))) := by
  rw [leftRightDenominatorMatrix_mulVec_vec]
  apply congr_arg Matrix.vec
  calc
    Unitary.conjStarAlgAut ℝ _ U A * Unitary.conjStarAlgAut ℝ _ U X +
          t • (Unitary.conjStarAlgAut ℝ _ U X * Unitary.conjStarAlgAut ℝ _ U B)
        = Unitary.conjStarAlgAut ℝ _ U (A * X) +
          t • Unitary.conjStarAlgAut ℝ _ U (X * B) := by
      have hcancel : ∀ Y : Matrix n n ℝ,
          star (U : Matrix n n ℝ) * ((U : Matrix n n ℝ) * Y) = Y := by
        intro Y
        rw [← Matrix.mul_assoc, Unitary.coe_star_mul_self, Matrix.one_mul]
      simp [Unitary.conjStarAlgAut_apply, Matrix.mul_assoc, hcancel]
    _ = Unitary.conjStarAlgAut ℝ _ U (A * X + t • (X * B)) := by
      rw [map_add, map_smul]
end Matrix
