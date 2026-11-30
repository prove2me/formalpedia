-- Prove2me | solution 1 for LeastSquares.maureyPMF_mean_coord
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:19:17.743213+00:00
-- url     : https://prove2.me/submissions/6b1a1d80-6a63-48c2-949b-e3172f173a2d

import Definitions.hex_6a.hex_5a.Def_SLT_LeastSquares_L1Regression_L1LocalizedBall
import Definitions.hex_e6.hex_31.Def_SLT_LeastSquares_Localization
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_11.hex_f1.Def_SLT_LeastSquares_L1Regression_L1CoveringBound
import Theorems.hex_39.hex_75.Thm_LeastSquares_empColumn_apply
import Theorems.hex_ee.hex_5c.Thm_LeastSquares_maureyVec_some
import Theorems.hex_93.hex_dc.Thm_LeastSquares_abs_mul_maureySign
import Theorems.hex_cd.hex_77.Thm_LeastSquares_EmpiricalSpace_ofFun_toFun
import Theorems.hex_33.hex_5c.Thm_LeastSquares_EmpiricalSpace_toFun_ofFun
import Theorems.hex_f3.hex_ad.Thm_LeastSquares_RegressionModel_response_apply
attribute [local simp] LeastSquares.EmpiricalSpace.ofFun_toFun
attribute [local simp] LeastSquares.EmpiricalSpace.toFun_ofFun
attribute [local simp] LeastSquares.RegressionModel.response_apply



set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}
namespace LeastSquares
theorem _root_.solution (x : Fin n → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) (hθ : l1norm θ ≤ R) (i : Fin n) :
    ∫ o, maureyVec x R o i ∂(maureyPMF θ R hθ).toMeasure = (1 / Real.sqrt n) * @inner ℝ _ _ θ (x i) := by
  classical
  rw [PMF.integral_eq_sum, Fintype.sum_option]
  -- The none term contributes 0
  simp only [maureyVec_none]
  -- Sum over (j, b) pairs
  rw [Fintype.sum_prod_type]
  -- Convert smul to mul for the coordinate
  simp only [smul_eq_mul, maureyVec_some, scaledSignedColumn, empColumn_apply]
  -- Simplify P(none) * (0 i) = 0
  have hzero_apply : (0 : EmpiricalSpace n) i = 0 := rfl
  simp only [hzero_apply, mul_zero, zero_add]
  -- For each j, only one of (j, true) and (j, false) contributes
  -- The expression after simp is: (R * (if b then 1 else -1)) / √n * (x i).ofLp j
  have hsum_eq : ∑ j : Fin d, ∑ b : Bool,
      (maureyPMF θ R hθ (some (j, b))).toReal * ((R * (if b then 1 else -1)) / Real.sqrt n * (x i) j) =
      ∑ j : Fin d, (‖θ j‖ / R) * (R / Real.sqrt n * maureySign (θ j) * (x i) j) := by
    congr 1
    ext j
    simp only [Fintype.sum_bool, maureyPMF, PMF.ofFintype_apply]
    by_cases hj : 0 ≤ θ j
    · -- θ j ≥ 0: only (j, true) contributes
      simp only [hj, decide_true, ↓reduceIte, ENNReal.toReal_ofReal
          (div_nonneg (norm_nonneg _) (le_of_lt hR)),
          Bool.false_eq_true, ENNReal.toReal_zero]
      -- Simplify: ‖θ j‖/R * (R * 1 / √n * (x i) j) + 0 * ... = ‖θ j‖/R * (R / √n * 1 * (x i) j)
      have hsign : maureySign (θ j) = 1 := by simp [maureySign, hj]
      rw [hsign, zero_mul, add_zero]
      ring
    · -- θ j < 0: only (j, false) contributes
      simp only [hj, decide_false, Bool.false_eq_true, ↓reduceIte,
          Bool.true_eq_false, ENNReal.toReal_zero,
          ENNReal.toReal_ofReal (div_nonneg (norm_nonneg _) (le_of_lt hR))]
      -- Simplify: 0 * ... + ‖θ j‖/R * (R * (-1) / √n * (x i) j) = ‖θ j‖/R * (R / √n * (-1) * (x i) j)
      have hsign : maureySign (θ j) = -1 := by simp [maureySign, hj]
      rw [hsign, zero_mul, zero_add]
      ring
  rw [hsum_eq]
  -- Simplify: (|θ j| / R) * (R / √n * sign(θ j) * x_ij) = (θ j / √n) * x_ij
  have hterm_eq : ∀ j : Fin d, (‖θ j‖ / R) * (R / Real.sqrt n * maureySign (θ j) * (x i) j) =
      (1 / Real.sqrt n) * θ j * (x i) j := fun j => by
    have hRne : R ≠ 0 := ne_of_gt hR
    field_simp
    rw [Real.norm_eq_abs, abs_mul_maureySign]
    ring
  simp_rw [hterm_eq, mul_assoc]
  -- Sum equals (1/√n) * ⟨θ, x_i⟩
  -- Now LHS = ∑ j, 1 / √n * (θ j * (x i) j)
  rw [PiLp.inner_apply]
  have h_inner : ∀ a b : ℝ, inner ℝ a b = a * b := by
    intro a b
    change b * star a = a * b
    simp [mul_comm]
  simp only [h_inner]
  rw [← Finset.mul_sum]
end LeastSquares
