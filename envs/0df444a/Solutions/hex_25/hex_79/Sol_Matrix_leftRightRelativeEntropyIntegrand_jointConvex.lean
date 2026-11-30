-- Prove2me | solution 1 for Matrix.leftRightRelativeEntropyIntegrand_jointConvex
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:50:28.229353+00:00
-- url     : https://prove2.me/submissions/a2136e2b-39a3-4c5a-8c19-8c77966e3d25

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
import Theorems.hex_8a.hex_7f.Thm_Matrix_trace_inversePerspective_jointConvex
import Theorems.hex_c0.hex_57.Thm_Matrix_leftRightDenominatorMatrix_posDef
import Theorems.hex_e9.hex_29.Thm_Matrix_leftRightDenominatorMatrix_affine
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
    {A₁ A₂ B₁ B₂ : Matrix n n ℝ}
    (hA₁ : A₁.PosDef) (hA₂ : A₂.PosDef)
    (hB₁ : B₁.PosDef) (hB₂ : B₂.PosDef)
    {t : ℝ} (ht : 0 ≤ t)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    leftRightRelativeEntropyIntegrand t
        (a • A₁ + b • A₂) (a • B₁ + b • B₂) ≤
      a * leftRightRelativeEntropyIntegrand t A₁ B₁ +
        b * leftRightRelativeEntropyIntegrand t A₂ B₂ := by
  let N₁ : Matrix Unit (n × n) ℝ := rowMatrixOfVec (vec (A₁ - B₁))
  let N₂ : Matrix Unit (n × n) ℝ := rowMatrixOfVec (vec (A₂ - B₂))
  let D₁ : Matrix (n × n) (n × n) ℝ := leftRightDenominatorMatrix A₁ B₁ t
  let D₂ : Matrix (n × n) (n × n) ℝ := leftRightDenominatorMatrix A₂ B₂ t
  have hD₁ : D₁.PosDef := by
    simpa [D₁] using leftRightDenominatorMatrix_posDef hA₁ hB₁ ht
  have hD₂ : D₂.PosDef := by
    simpa [D₂] using leftRightDenominatorMatrix_posDef hA₂ hB₂ ht
  have hpersp :=
    trace_inversePerspective_jointConvex (m := Unit) (k := n × n)
      (X := (1 : Matrix Unit Unit ℝ)) Matrix.PosDef.one.posSemidef
      (B₁ := N₁) (B₂ := N₂) (D₁ := D₁) (D₂ := D₂)
      hD₁ hD₂ ha hb hab
  change
      trace ((1 : Matrix Unit Unit ℝ) *
        ((a • N₁ + b • N₂) * (a • D₁ + b • D₂)⁻¹ * (a • N₁ + b • N₂)ᴴ)) ≤
      a * trace ((1 : Matrix Unit Unit ℝ) * (N₁ * D₁⁻¹ * N₁ᴴ)) +
        b * trace ((1 : Matrix Unit Unit ℝ) * (N₂ * D₂⁻¹ * N₂ᴴ)) at hpersp
  have hnum :
      a • N₁ + b • N₂ =
        rowMatrixOfVec
          (vec ((a • A₁ + b • A₂) - (a • B₁ + b • B₂))) := by
    ext u ij
    cases u
    change
      a * ((A₁ - B₁) ij.2 ij.1) + b * ((A₂ - B₂) ij.2 ij.1) =
        ((a • A₁ + b • A₂) - (a • B₁ + b • B₂)) ij.2 ij.1
    simp [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply]
    ring
  have hden :
      a • D₁ + b • D₂ =
        leftRightDenominatorMatrix
          (a • A₁ + b • A₂) (a • B₁ + b • B₂) t := by
    simpa [D₁, D₂] using
      (leftRightDenominatorMatrix_affine A₁ A₂ B₁ B₂ t a b).symm
  rw [hnum, hden] at hpersp
  simpa [leftRightRelativeEntropyIntegrand, N₁, N₂, D₁, D₂,
    Matrix.mul_assoc] using hpersp
end Matrix
