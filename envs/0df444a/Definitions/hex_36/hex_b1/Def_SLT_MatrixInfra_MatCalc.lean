-- Prove2me | Definitions.hex_36.hex_b1.Def_SLT_MatrixInfra_MatCalc
-- name    : SLT_MatrixInfra_MatCalc
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T13:20:30.808136+00:00
-- url     : https://prove2.me/theorems/36b1f3da-d80a-5291-94ce-1f728c0e05ea
-- title:
--   Mat Calc
-- statement:
--   Definitions and structural lemmas for Mat Calc, from Yuanhe Zhang, Jason D. Lee, Fanghui Liu and contributors (YuanheZ/lean-stat-learning-theory; see pinned Apache-2.0 LICENSE and source headers)'s pinned Statistical learning theory in Lean 4 development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/MatCalc.lean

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
import Theorems.hex_44.hex_66.Thm_Matrix_singularValues_toEuclideanLin
attribute [local simp] Matrix.singularValues_toEuclideanLin


set_option autoImplicit false
open scoped BigOperators ComplexOrder Kronecker MatrixOrder Matrix.Norms.L2Operator Topology
open MeasureTheory
open NormedSpace
open Module
open Filter
noncomputable section
namespace LinearMap
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
end LinearMap
namespace Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]
noncomputable def realMatrixToComplexMatrixStarAlgHom :
    Matrix n n ℝ →⋆ₐ[ℝ] Matrix n n ℂ :=
  { (RCLike.ofRealStarAlgHom ℂ).toAlgHom.mapMatrix with
    map_star' := by
      intro A
      ext i j
      simp }
noncomputable def realMatrixToCStarMatrixStarAlgHom :
    Matrix n n ℝ →⋆ₐ[ℝ] CStarMatrix n n ℂ :=
  (((CStarMatrix.ofMatrixStarAlgEquiv (n := n) (A := ℂ) :
      Matrix n n ℂ →⋆ₐ[ℂ] CStarMatrix n n ℂ).restrictScalars ℝ).comp
    (realMatrixToComplexMatrixStarAlgHom (n := n)))
def spectralTrace {X : Matrix n n ℝ} (hX : X.IsHermitian) (f : ℝ → ℝ) : ℝ :=
  ∑ i : Fin (Fintype.card n), f (hX.eigenvaluesToEuclideanLin i)
def positiveDefiniteSymmetricMatrices (n : Type*) : Set (Matrix n n ℝ) :=
  {X | X.PosDef}
section InversePerspective
variable {m k : Type*} [Fintype m] [Fintype k] [DecidableEq k]
end InversePerspective
def liebTraceFunction (H : Matrix n n ℝ) (X : Matrix n n ℝ) : ℝ :=
  trace (exp (H + CFC.log X))
def traceRightMulLinearMap (Y : Matrix n n ℝ) : Matrix n n ℝ →ₗ[ℝ] ℝ where
  toFun X := trace (X * Y)
  map_add' X Z := by simp [add_mul, trace_add]
  map_smul' a X := by simp [trace_smul]
section IntegralPosSemidef
variable {Ω : Type*} [MeasurableSpace Ω]
def matrixEntryContinuousLinearMap {m n : Type*} (i : m) (j : n) :
    Matrix m n ℝ →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n => ℝ) j).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : m => n → ℝ) i)
def traceRightMulContinuousLinearMap (Y : Matrix n n ℝ) :
    Matrix n n ℝ →L[ℝ] ℝ :=
  ∑ i, ∑ j, (Y j i) • matrixEntryContinuousLinearMap i j
def matrixQuadraticFormContinuousLinearMap (x : n → ℝ) :
    Matrix n n ℝ →L[ℝ] ℝ :=
  ∑ i, ∑ j, (x i * x j) • matrixEntryContinuousLinearMap i j
end IntegralPosSemidef
section TraceInversePerspective
variable {m k : Type*} [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
end TraceInversePerspective
section LeftRightDenominator
variable {n : Type*} [Fintype n] [DecidableEq n]
def leftRightDenominatorMatrix
    (A B : Matrix n n ℝ) (t : ℝ) : Matrix (n × n) (n × n) ℝ :=
  (1 : Matrix n n ℝ) ⊗ₖ A + t • (Bᵀ ⊗ₖ (1 : Matrix n n ℝ))
def rowMatrixOfVec {ι : Type*} (v : ι → ℝ) : Matrix Unit ι ℝ :=
  fun _ j => v j
def leftRightRelativeEntropyIntegrand
    (t : ℝ) (A B : Matrix n n ℝ) : ℝ :=
  trace (rowMatrixOfVec (vec (A - B)) *
    (leftRightDenominatorMatrix A B t)⁻¹ *
      (rowMatrixOfVec (vec (A - B)))ᴴ)
end LeftRightDenominator
section ScalarRelativeEntropyRepresentation
end ScalarRelativeEntropyRepresentation
section DiagonalLeftRightIntegralRepresentation
variable {n : Type*} [Fintype n] [DecidableEq n]
end DiagonalLeftRightIntegralRepresentation
section RelativeEntropyIntegrand
variable {n : Type*} [Fintype n] [DecidableEq n]
def traceMatrixRelativeEntropy (A B : Matrix n n ℝ) : ℝ :=
  trace (A * (CFC.log A - CFC.log B))
end RelativeEntropyIntegrand
def lieb_inequality_hdp (H : Matrix n n ℝ) : Prop :=
  H.IsHermitian →
    ConcaveOn ℝ (positiveDefiniteSymmetricMatrices n) (liebTraceFunction H)
end Matrix


