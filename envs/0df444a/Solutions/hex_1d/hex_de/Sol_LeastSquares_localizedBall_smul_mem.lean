-- Prove2me | solution 1 for LeastSquares.localizedBall_smul_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:13:35.722076+00:00
-- url     : https://prove2.me/submissions/0492919a-371e-4516-84ee-7b3491358d57

import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_e6.hex_31.Def_SLT_LeastSquares_Localization
import Theorems.hex_47.hex_c1.Thm_LeastSquares_IsStarShaped_smul_ratio_mem
import Theorems.hex_5a.hex_f4.Thm_LeastSquares_smul_ratio_empiricalNorm_le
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
    {x : Fin n → X} {h : X → ℝ} {δ t : ℝ}
    (hδ : 0 < δ) (ht : 0 < t) (hδt : δ ≤ t)
    (hh : h ∈ localizedBall H t x) :
    (δ / t) • h ∈ localizedBall H δ x := by
  constructor
  · exact hH.smul_ratio_mem hh.1 hδ ht hδt
  · have h_eval : ∀ i, ((δ / t) • h) (x i) = (δ / t) * h (x i) := fun i => rfl
    simp only [h_eval]
    have h_smul : (fun i => (δ / t) * h (x i)) = (δ / t) • (fun i => h (x i)) := rfl
    rw [h_smul]
    exact smul_ratio_empiricalNorm_le hδ ht hh.2
end LeastSquares
