-- Prove2me | solution 1 for LeastSquares.localizedBall_isStarShaped
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:15:45.451346+00:00
-- url     : https://prove2.me/submissions/cb6992d7-436d-4005-bf46-2027e5dbfba9

import Mathlib
import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_b1.hex_36.Def_SLT_LeastSquares_SubGaussianity
import Definitions.hex_cb.hex_11.Def_SLT_Dudley
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Definitions.hex_6a.hex_79.Def_SLT_LeastSquares_DudleyApplication
import Theorems.hex_77.hex_df.Thm_LeastSquares_empiricalNorm_smul
import Theorems.hex_cd.hex_77.Thm_LeastSquares_EmpiricalSpace_ofFun_toFun
import Theorems.hex_33.hex_5c.Thm_LeastSquares_EmpiricalSpace_toFun_ofFun
import Theorems.hex_f3.hex_ad.Thm_LeastSquares_RegressionModel_response_apply
import Theorems.hex_b2.hex_be.Thm_LeastSquares_empiricalNorm_nonneg
attribute [local simp] LeastSquares.EmpiricalSpace.ofFun_toFun
attribute [local simp] LeastSquares.EmpiricalSpace.toFun_ofFun
attribute [local simp] LeastSquares.RegressionModel.response_apply



set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric GaussianMeasure
open LeastSquares
variable {X : Type*}
namespace LeastSquares
theorem _root_.solution (n : ℕ) (H : Set (X → ℝ)) (δ : ℝ) (hδ : 0 ≤ δ) (x : Fin n → X)
    (hH : IsStarShaped H) : IsStarShaped (localizedBall H δ x) := by
  constructor
  · constructor
    · exact hH.1
    · have h : (fun i : Fin n => (0 : X → ℝ) (x i)) = 0 := by ext; simp
      rw [h, empiricalNorm_zero]
      exact hδ
  · intro h ⟨hh_mem, hh_norm⟩ α hα_nonneg hα_le
    constructor
    · exact hH.2 h hh_mem α hα_nonneg hα_le
    · have h_scale : empiricalNorm n (fun i => (α • h) (x i)) =
          |α| * empiricalNorm n (fun i => h (x i)) := by
        simp only [Pi.smul_apply, smul_eq_mul]
        exact empiricalNorm_smul n α _
      rw [h_scale]
      calc |α| * empiricalNorm n (fun i => h (x i))
          ≤ 1 * empiricalNorm n (fun i => h (x i)) := by
            apply mul_le_mul_of_nonneg_right (abs_le.mpr ⟨_, hα_le⟩) (empiricalNorm_nonneg _ _)
            linarith
        _ = empiricalNorm n (fun i => h (x i)) := one_mul _
        _ ≤ δ := hh_norm
end LeastSquares
