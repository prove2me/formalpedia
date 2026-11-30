-- Prove2me | Definitions.hex_6a.hex_79.Def_SLT_LeastSquares_DudleyApplication
-- name    : SLT_LeastSquares_DudleyApplication
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T12:43:09.947806+00:00
-- url     : https://prove2.me/theorems/6a7917e1-870d-5959-b134-658fc8759187
-- title:
--   Dudley Application
-- statement:
--   Definitions and structural lemmas for Dudley Application, from Yuanhe Zhang, Jason D. Lee, Fanghui Liu and contributors (YuanheZ/lean-stat-learning-theory; see pinned Apache-2.0 LICENSE and source headers)'s pinned Statistical learning theory in Lean 4 development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/DudleyApplication.lean

import Mathlib
import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_b1.hex_36.Def_SLT_LeastSquares_SubGaussianity
import Definitions.hex_cb.hex_11.Def_SLT_Dudley
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Theorems.hex_cd.hex_77.Thm_LeastSquares_EmpiricalSpace_ofFun_toFun
import Theorems.hex_33.hex_5c.Thm_LeastSquares_EmpiricalSpace_toFun_ofFun
import Theorems.hex_f3.hex_ad.Thm_LeastSquares_RegressionModel_response_apply
attribute [local simp] LeastSquares.EmpiricalSpace.ofFun_toFun
attribute [local simp] LeastSquares.EmpiricalSpace.toFun_ofFun
attribute [local simp] LeastSquares.RegressionModel.response_apply


set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric GaussianMeasure
namespace LeastSquares
variable {X : Type*}
lemma gaussianReal_zero_map_neg (v : NNReal) :
    (gaussianReal (0 : ℝ) v).map (fun x => -x) = gaussianReal 0 v := by
  have h := @gaussianReal_map_const_mul (0 : ℝ) v (-1)
  simp only [neg_mul, one_mul, neg_zero] at h
  have h2 : (⟨(-1 : ℝ) ^ 2, sq_nonneg _⟩ : NNReal) = (1 : NNReal) := by
    ext
    simp
  simpa [h2] using h
instance gaussianReal_zero_IsNegInvariant (v : NNReal) : (gaussianReal (0 : ℝ) v).IsNegInvariant where
  neg_eq_self := by
    rw [Measure.neg_def, gaussianReal_zero_map_neg]
def evalAtSample (n : ℕ) (x : Fin n → X) (g : X → ℝ) : Fin n → ℝ :=
  fun i => g (x i)
noncomputable def empiricalDist (n : ℕ) (x : Fin n → X) (g₁ g₂ : X → ℝ) : ℝ :=
  empiricalNorm n (fun i => g₁ (x i) - g₂ (x i))
noncomputable def innerProductProcess (n : ℕ) (v : EmpiricalSpace n) (w : Fin n → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i, w i * v i
noncomputable def euclideanNorm (n : ℕ) (v : Fin n → ℝ) : ℝ :=
  Real.sqrt (∑ i, v i ^ 2)
end LeastSquares


