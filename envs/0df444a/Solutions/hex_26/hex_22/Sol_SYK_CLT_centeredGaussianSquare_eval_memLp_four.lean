-- Prove2me | solution 1 for SYK.CLT.centeredGaussianSquare_eval_memLp_four
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:11:51.153309+00:00
-- url     : https://prove2.me/submissions/4c84aec7-39ab-420c-949d-fd4a457b1fd3

module
public import Definitions.hex_12.hex_3d.Def_SYK_CLT_Quadratic_GaussianQuadraticObservable
public import Mathlib.Algebra.Order.Star.Real
public import Definitions.hex_02.hex_55.Def_SYK_Probability_GaussianChaos_CoefficientIBP
public import Definitions.hex_02.hex_05.Def_SYK_Probability_GaussianChaos_Orthogonality
public import Definitions.hex_fc.hex_c4.Def_SYK_CLT_Quadratic_GaussianFourthMoment
public import Theorems.hex_0d.hex_d0.Thm_SYK_CLT_centeredGaussianSquare_memLp_four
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
theorem _root_.solution {ι : Type*} [Fintype ι] (i : ι) :
    MemLp (fun g : ι → ℝ => centeredGaussianSquare (g i)) 4
      (gaussianCouplings ι) := by
  have hmap : Measure.map (fun g : ι → ℝ => g i) (gaussianCouplings ι) =
      gaussianReal 0 1 :=
    (measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i).map_eq
  have h := centeredGaussianSquare_memLp_four
  rw [← hmap] at h
  simpa only [Function.comp_def] using h.comp_of_map
    ((by fun_prop : Measurable (fun g : ι → ℝ => g i)).aemeasurable)
end SYK.CLT
