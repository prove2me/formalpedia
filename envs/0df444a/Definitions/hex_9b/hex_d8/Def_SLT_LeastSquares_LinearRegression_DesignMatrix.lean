-- Prove2me | Definitions.hex_9b.hex_d8.Def_SLT_LeastSquares_LinearRegression_DesignMatrix
-- name    : SLT_LeastSquares_LinearRegression_DesignMatrix
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T12:44:06.858263+00:00
-- url     : https://prove2.me/theorems/9bd86cfb-624d-542d-9970-3ca7863a8b50
-- title:
--   Design Matrix
-- statement:
--   Definitions and structural lemmas for Design Matrix, from Yuanhe Zhang, Jason D. Lee, Fanghui Liu and contributors (YuanheZ/lean-stat-learning-theory; see pinned Apache-2.0 LICENSE and source headers)'s pinned Statistical learning theory in Lean 4 development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/DesignMatrix.lean

import Definitions.hex_0d.hex_75.Def_SLT_LeastSquares_LinearRegression_LinearPredictorClass
import Theorems.hex_cd.hex_77.Thm_LeastSquares_EmpiricalSpace_ofFun_toFun
import Theorems.hex_33.hex_5c.Thm_LeastSquares_EmpiricalSpace_toFun_ofFun
import Theorems.hex_f3.hex_ad.Thm_LeastSquares_RegressionModel_response_apply
attribute [local simp] LeastSquares.EmpiricalSpace.ofFun_toFun
attribute [local simp] LeastSquares.EmpiricalSpace.toFun_ofFun
attribute [local simp] LeastSquares.RegressionModel.response_apply


set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
namespace LeastSquares
variable {n d : ℕ}
noncomputable def designMatrixMul (x : Fin n → EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin n) :=
  (WithLp.equiv 2 (Fin n → ℝ)).symm (fun i => @inner ℝ _ _ θ (x i))
lemma designMatrixMul_add (x : Fin n → EuclideanSpace ℝ (Fin d))
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin d)) :
    designMatrixMul x (θ₁ + θ₂) = designMatrixMul x θ₁ + designMatrixMul x θ₂ := by
  ext i
  simp only [designMatrixMul, inner_add_left]
  rfl
lemma designMatrixMul_smul (x : Fin n → EuclideanSpace ℝ (Fin d))
    (c : ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    designMatrixMul x (c • θ) = c • designMatrixMul x θ := by
  ext i
  simp only [designMatrixMul, inner_smul_left, RCLike.conj_to_real]
  rfl
noncomputable def designMatrixLinearMap (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun := designMatrixMul x
  map_add' := designMatrixMul_add x
  map_smul' := designMatrixMul_smul x
end LeastSquares


