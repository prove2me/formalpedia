-- Prove2me | solution 1 for ProbabilityTheory.hasLaw_eval_sub_eval_gaussianProjectiveFamily
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T20:57:01.959905+00:00
-- url     : https://prove2.me/submissions/98e92bb5-68f1-4afe-b95a-dc2c2e9fdb58

import Definitions.hex_b9.hex_4d.Def_BrownianMotion_Gaussian_ProjectiveLimit_F001
import Theorems.hex_ff.hex_14.Thm_NNReal_add_sub_two_mul_min_eq_max
import Theorems.hex_7a.hex_dd.Thm_ProbabilityTheory_covariance_eval_gaussianProjectiveFamily
import Theorems.hex_80.hex_27.Thm_ProbabilityTheory_integral_id_gaussianProjectiveFamily
import Theorems.hex_91.hex_c2.Thm_ProbabilityTheory_variance_eval_gaussianProjectiveFamily
open MeasureTheory NormedSpace Set
open scoped ENNReal NNReal
open ProbabilityTheory
variable {ι : Type*} {d : ℕ}
variable [DecidableEq ι]
open ContinuousLinearMap in
theorem solution (I : Finset ℝ≥0) (s t : I) :
    HasLaw ((fun x ↦ x s - x t)) (gaussianReal 0 (max (s - t) (t - s)))
      (gaussianProjectiveFamily I) := {
  map_eq := by
    rw [HasGaussianLaw.map_eq_gaussianReal, variance_fun_sub,
      variance_eval_gaussianProjectiveFamily, variance_eval_gaussianProjectiveFamily,
      covariance_eval_gaussianProjectiveFamily]
    · conv =>
        enter [1, 1, 2];
        change fun x ↦ (proj (R := ℝ) (φ := fun i : I ↦ ℝ) s -
          proj (R := ℝ) (φ := fun i : I ↦ ℝ) t) x
      rw [integral_comp_id_comm, integral_id_gaussianProjectiveFamily, map_zero]
      · norm_cast
        rw [sub_add_eq_add_sub, ← NNReal.coe_add, ← NNReal.coe_sub, Real.toNNReal_coe,
          NNReal.add_sub_two_mul_min_eq_max]
        nth_grw 1 [two_mul, min_le_left, min_le_right]
      · exact IsGaussian.integrable_id
    · exact (IsGaussian.hasGaussianLaw_id.eval s).memLp_two
    · exact (IsGaussian.hasGaussianLaw_id.eval t).memLp_two
    · exact (IsGaussian.hasGaussianLaw_id.prodMk s t).sub
}
