-- Prove2me | solution 1 for LeastSquares.zero_mem_localizedBall
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:08:36.490276+00:00
-- url     : https://prove2.me/submissions/2005172c-e2d0-4035-9944-c25b43c913c5

import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_e6.hex_31.Def_SLT_LeastSquares_Localization
import Theorems.hex_61.hex_50.Thm_LeastSquares_IsStarShaped_zero_mem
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
theorem _root_.solution {H : Set (X → ℝ)} (hH : IsStarShaped H)
    {δ : ℝ} (hδ : 0 < δ) {x : Fin n → X} :
    (0 : X → ℝ) ∈ localizedBall H δ x := by
  constructor
  · exact hH.zero_mem
  · unfold empiricalNorm
    simp only [Pi.zero_apply, sq, mul_zero, Finset.sum_const_zero, mul_zero, Real.sqrt_zero]
    exact le_of_lt hδ
end LeastSquares
