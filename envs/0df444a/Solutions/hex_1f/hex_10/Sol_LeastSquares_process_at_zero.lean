-- Prove2me | solution 1 for LeastSquares.process_at_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:19:07.299277+00:00
-- url     : https://prove2.me/submissions/3a33069a-741f-4f61-848f-67d7a47b9762

import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_e6.hex_31.Def_SLT_LeastSquares_Localization
import Theorems.hex_cd.hex_77.Thm_LeastSquares_EmpiricalSpace_ofFun_toFun
import Theorems.hex_33.hex_5c.Thm_LeastSquares_EmpiricalSpace_toFun_ofFun
import Theorems.hex_f3.hex_ad.Thm_LeastSquares_RegressionModel_response_apply
attribute [local simp] LeastSquares.EmpiricalSpace.ofFun_toFun
attribute [local simp] LeastSquares.EmpiricalSpace.toFun_ofFun
attribute [local simp] LeastSquares.RegressionModel.response_apply



set_option autoImplicit false
open MeasureTheory Finset BigOperators Real GaussianMeasure
open LeastSquares
variable {n : ℕ} {X : Type*}
namespace LeastSquares
theorem _root_.solution {w : Fin n → ℝ} {x : Fin n → X} :
    (n : ℝ)⁻¹ * ∑ i, w i * (0 : X → ℝ) (x i) = 0 := by
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, mul_zero]
end LeastSquares
