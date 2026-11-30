-- Prove2me | solution 1 for SYK.CLT.centeredGaussianSquare_memLp_four
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:11:16.722359+00:00
-- url     : https://prove2.me/submissions/f680af44-afa3-45de-980e-947521e10c49

module
public import Definitions.hex_12.hex_3d.Def_SYK_CLT_Quadratic_GaussianQuadraticObservable
public import Mathlib.Algebra.Order.Star.Real
public import Definitions.hex_02.hex_55.Def_SYK_Probability_GaussianChaos_CoefficientIBP
public import Definitions.hex_02.hex_05.Def_SYK_Probability_GaussianChaos_Orthogonality
public import Definitions.hex_fc.hex_c4.Def_SYK_CLT_Quadratic_GaussianFourthMoment
public import Theorems.hex_3b.hex_89.Thm_SYK_CLT_centeredGaussianSquare_fourth_moment
public import Theorems.hex_4a.hex_a2.Thm_SYK_CLT_centeredGaussianSquare_measurable
public import Theorems.hex_11.hex_52.Thm_SYK_CLT_normalizedQuadraticSum_measurable
public import Theorems.hex_cf.hex_27.Thm_SYK_length_orderedIndices
public import Theorems.hex_c4.hex_2e.Thm_SYK_normalizedHamiltonian_zero
public import Theorems.hex_5d.hex_7b.Thm_SYK_standardGaussianMeasure_eq_onEuclidean
attribute [local fun_prop] SYK.CLT.centeredGaussianSquare_measurable
attribute [local fun_prop] SYK.CLT.normalizedQuadraticSum_measurable
attribute [local simp] SYK.length_orderedIndices
attribute [local simp] SYK.normalizedHamiltonian_zero
attribute [local simp] SYK.standardGaussianMeasure_eq_onEuclidean



set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory
open SYK.GaussianChaos
open SYK SYK.CLT
namespace SYK.CLT
theorem _root_.solution :
    MemLp centeredGaussianSquare 4 (gaussianReal 0 1) := by
  have h_int : Integrable (fun x => centeredGaussianSquare x ^ 4)
      (gaussianReal 0 1) :=
    Integrable.of_integral_ne_zero (by rw [centeredGaussianSquare_fourth_moment]; norm_num)
  have h_norm : Integrable (fun x => ‖centeredGaussianSquare x‖ ^ 4)
      (gaussianReal 0 1) := by
    convert h_int using 1
    funext x
    rw [Real.norm_eq_abs, ← abs_pow, abs_of_nonneg (by positivity)]
  apply (integrable_norm_rpow_iff (by fun_prop) (by norm_num) (by norm_num)).mp
  simpa using h_norm
end SYK.CLT
