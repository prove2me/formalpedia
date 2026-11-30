-- Prove2me | Definitions.hex_6a.hex_4e.Def_SLT_LeastSquares_LinearRegression_EuclideanReduction
-- name    : SLT_LeastSquares_LinearRegression_EuclideanReduction
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T12:54:45.224929+00:00
-- url     : https://prove2.me/theorems/6a4e6260-bae5-5374-8527-06d45129f905
-- title:
--   Euclidean Reduction
-- statement:
--   Definitions and structural lemmas for Euclidean Reduction, from Yuanhe Zhang, Jason D. Lee, Fanghui Liu and contributors (YuanheZ/lean-stat-learning-theory; see pinned Apache-2.0 LICENSE and source headers)'s pinned Statistical learning theory in Lean 4 development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/EuclideanReduction.lean

import Definitions.hex_22.hex_be.Def_SLT_LeastSquares_LinearRegression_LocalizedBall
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
namespace LeastSquares
variable {n d : ℕ}
def empiricalToEuclidean (n : ℕ) (v : EmpiricalSpace n) : EuclideanSpace ℝ (Fin n) :=
  (WithLp.equiv 2 (Fin n → ℝ)).symm v
def euclideanToEmpirical (n : ℕ) (v : EuclideanSpace ℝ (Fin n)) : EmpiricalSpace n :=
  WithLp.equiv 2 (Fin n → ℝ) v
def designMatrixRange (n d : ℕ) (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  Set.range (designMatrixMul x)
def euclideanBallOrigin (n : ℕ) (r : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  Metric.closedBall 0 r
def euclideanLocalizedBall (n d : ℕ) (δ : ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  euclideanBallOrigin n (δ * Real.sqrt n) ∩ designMatrixRange n d x
noncomputable def designMatrixRangeSubmodule (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  LinearMap.range (designMatrixLinearMap x)
noncomputable def designMatrixRank (x : Fin n → EuclideanSpace ℝ (Fin d)) : ℕ :=
  Module.finrank ℝ (designMatrixRangeSubmodule x)
noncomputable def designMatrixEquiv (x : Fin n → EuclideanSpace ℝ (Fin d))
    (hinj : Function.Injective (designMatrixMul x)) :
    EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] designMatrixRangeSubmodule x :=
  LinearEquiv.ofInjective (designMatrixLinearMap x) hinj
end LeastSquares


