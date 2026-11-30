-- Prove2me | solution 1 for SYK.GaussianConcentration.rotation_measurePreserving
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:06:32.593135+00:00
-- url     : https://prove2.me/submissions/374828c2-67ad-4fbf-bb9c-7fd8abff62e1

module
public import Definitions.hex_27.hex_d5.Def_SYK_Probability_GaussianConcentration_StandardGaussian
public import Mathlib.Probability.Distributions.Fernique
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Definitions.hex_c2.hex_a6.Def_SYK_Probability_GaussianConcentration_Smooth
public import Theorems.hex_86.hex_ca.Thm_SYK_GaussianConcentration_standardGaussianMeasureOnEuclidean_integral_id


set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal InnerProductSpace
open intervalIntegral
open SYK SYK.GaussianConcentration
variable {ι : Type*} [Fintype ι]
namespace SYK.GaussianConcentration
theorem _root_.solution (θ : ℝ) :
    MeasurePreserving (ContinuousLinearMap.rotation θ)
      ((standardGaussianMeasureOnEuclidean ι).prod (standardGaussianMeasureOnEuclidean ι))
      ((standardGaussianMeasureOnEuclidean ι).prod (standardGaussianMeasureOnEuclidean ι)) := by
  refine ⟨?_, ?_⟩
  · fun_prop
  · convert IsGaussian.map_rotation_eq_self _ _
    · infer_instance
    · infer_instance
    · infer_instance
    · infer_instance
    · convert standardGaussianMeasureOnEuclidean_integral_id using 1
end SYK.GaussianConcentration
