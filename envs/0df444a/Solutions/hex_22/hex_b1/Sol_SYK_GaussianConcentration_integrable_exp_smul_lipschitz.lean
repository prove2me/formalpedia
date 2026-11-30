-- Prove2me | solution 1 for SYK.GaussianConcentration.integrable_exp_smul_lipschitz
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:00:12.105267+00:00
-- url     : https://prove2.me/submissions/8cc2cda2-a645-47c0-bd7a-e4d404a6f169

module
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Probability.Distributions.Gaussian.Basic
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Definitions.hex_27.hex_d5.Def_SYK_Probability_GaussianConcentration_StandardGaussian
public import Theorems.hex_a7.hex_d5.Thm_SYK_GaussianConcentration_integrable_exp_mul_norm

set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators ENNReal NNReal
open MeasureTheory
open ProbabilityTheory
open SYK SYK.GaussianConcentration
namespace SYK.GaussianConcentration
theorem _root_.solution {ι : Type*} [Fintype ι]
    (F : EuclideanSpace ℝ ι → ℝ) (L : ℝ)
    (hLip : LipschitzWith L.toNNReal F) (s : ℝ) :
    Integrable (fun x => Real.exp (s * F x)) (standardGaussianMeasureOnEuclidean ι) := by
  let K : ℝ := L.toNNReal
  have hdom := (integrable_exp_mul_norm (ι := ι) (|s| * K)).const_mul
    (Real.exp (|s| * |F 0|))
  refine hdom.mono'
    (Real.continuous_exp.comp (continuous_const.mul hLip.continuous)).aestronglyMeasurable ?_
  filter_upwards [] with x
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hdist : |F x - F 0| ≤ K * ‖x‖ := by
    simpa only [Real.dist_eq, dist_zero_right, K] using hLip.dist_le_mul x 0
  have hgrowth : |F x| ≤ |F 0| + K * ‖x‖ := by
    calc
      |F x| = |F x - F 0 + F 0| := congrArg abs (sub_add_cancel (F x) (F 0)).symm
      _ ≤ |F x - F 0| + |F 0| := abs_add_le _ _
      _ ≤ |F 0| + K * ‖x‖ := by
        simpa only [add_comm] using add_le_add_right hdist |F 0|
  calc
    s * F x ≤ |s * F x| := le_abs_self _
    _ = |s| * |F x| := abs_mul _ _
    _ ≤ |s| * (|F 0| + K * ‖x‖) :=
      mul_le_mul_of_nonneg_left hgrowth (abs_nonneg s)
    _ = |s| * |F 0| + |s| * K * ‖x‖ := by ring
end SYK.GaussianConcentration
