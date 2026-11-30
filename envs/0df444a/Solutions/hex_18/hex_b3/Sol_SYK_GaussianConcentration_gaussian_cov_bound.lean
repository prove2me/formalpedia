-- Prove2me | solution 1 for SYK.GaussianConcentration.gaussian_cov_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:12:07.354761+00:00
-- url     : https://prove2.me/submissions/03cd1108-21cd-4335-aa5a-201e41c3be73

module
public import Mathlib.Probability.Moments.SubGaussian
public import Definitions.hex_27.hex_d5.Def_SYK_Probability_GaussianConcentration_StandardGaussian
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Definitions.hex_c2.hex_a6.Def_SYK_Probability_GaussianConcentration_Smooth
public import Definitions.hex_6f.hex_d6.Def_SYK_Probability_GaussianConcentration_Lipschitz
public import Theorems.hex_85.hex_df.Thm_SYK_GaussianConcentration_exists_smooth_lipschitz_approx
public import Theorems.hex_69.hex_8f.Thm_SYK_GaussianConcentration_gaussian_cov_bound_smooth
public import Theorems.hex_a7.hex_d5.Thm_SYK_GaussianConcentration_integrable_exp_mul_norm

section
public section
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
namespace SYK.GaussianConcentration
private lemma tendsto_integrals_of_approx {ι : Type*} [Fintype ι]
    (F : EuclideanSpace ℝ ι → ℝ) (Fn : ℕ → EuclideanSpace ℝ ι → ℝ) (C L : ℝ)
    (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hcont : ∀ n, Continuous (Fn n))
    (hbound : ∀ n x, |Fn n x| ≤ C + L * ‖x‖)
    (htend : ∀ x, Filter.Tendsto (fun n => Fn n x) Filter.atTop (nhds (F x))) (s : ℝ) :
    Filter.Tendsto (fun n => ∫ x, Fn n x ∂(standardGaussianMeasureOnEuclidean ι))
        Filter.atTop (nhds (∫ x, F x ∂(standardGaussianMeasureOnEuclidean ι)))
      ∧ Filter.Tendsto (fun n => ∫ x, Real.exp (s * Fn n x) ∂(standardGaussianMeasureOnEuclidean ι))
        Filter.atTop (nhds (∫ x, Real.exp (s * F x) ∂(standardGaussianMeasureOnEuclidean ι)))
      ∧ Filter.Tendsto (fun n => ∫ x, Fn n x * Real.exp (s * Fn n x)
        ∂(standardGaussianMeasureOnEuclidean ι))
        Filter.atTop (nhds (∫ x, F x * Real.exp (s * F x) ∂(standardGaussianMeasureOnEuclidean ι)))
          := by
  refine ⟨?_, ?_, ?_⟩
  · refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun x => C + L * ‖x‖) ?_ ?_ ?_ ?_
    · exact fun n => (hcont n |> Continuous.aestronglyMeasurable)
    · refine MeasureTheory.Integrable.add ?_ ?_
      · exact MeasureTheory.integrable_const _
      · have h_integrable : MeasureTheory.Integrable (fun x : EuclideanSpace ℝ ι => ‖x‖)
          (standardGaussianMeasureOnEuclidean ι) := by
          convert integrable_exp_mul_norm 1 |> fun h => h.mono' _ _ using 1
          · exact Continuous.aestronglyMeasurable (continuous_norm)
          · filter_upwards [] with x using by simpa using le_trans (by norm_num)
                                                (Real.add_one_le_exp _)
        exact h_integrable.const_mul L
    · exact fun n => Filter.Eventually.of_forall (hbound n)
    · exact Filter.Eventually.of_forall htend
  · refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun x => Real.exp (|s| * (C + L * ‖x‖))) ?_ ?_ ?_ ?_
    · exact fun n => Continuous.aestronglyMeasurable (Real.continuous_exp.comp
        (continuous_const.mul (hcont n)))
    · convert (integrable_exp_mul_norm (|s| * L)).const_mul (Real.exp (|s| * C)) using 1
      ext x
      rw [← Real.exp_add]
      congr 1
      ring
    · intro n
      filter_upwards [] with x
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
      apply Real.exp_le_exp.mpr
      calc
        s * Fn n x ≤ |s * Fn n x| := le_abs_self _
        _ = |s| * |Fn n x| := abs_mul _ _
        _ ≤ |s| * (C + L * ‖x‖) :=
          mul_le_mul_of_nonneg_left (hbound n x) (abs_nonneg s)
    · exact Filter.Eventually.of_forall fun x => Real.continuous_exp.continuousAt.tendsto.comp
        (Filter.Tendsto.mul tendsto_const_nhds (htend x))
  · refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun x => (C + L * ‖x‖) * Real.exp (|s| * (C + L * ‖x‖))) ?_ ?_ ?_ ?_
    · exact fun n => Continuous.aestronglyMeasurable
        (by exact Continuous.mul (hcont n) (Real.continuous_exp.comp (continuous_const.mul
              (hcont n))))
    · have h_integrable : Integrable (fun x => (C + L * ‖x‖) * Real.exp (|s| * L * ‖x‖))
        (standardGaussianMeasureOnEuclidean ι) := by
        have h_integrable : Integrable (fun x => ‖x‖ * Real.exp (|s| * L * ‖x‖))
          (standardGaussianMeasureOnEuclidean ι) := by
          convert integrable_exp_mul_norm (|s| * L + 1) |> fun h => h.mono' _ _ using 1
          · exact Continuous.aestronglyMeasurable (by fun_prop)
          · filter_upwards [] with x using by
              rw [Real.norm_of_nonneg (by positivity)]
              rw [add_mul, one_mul, Real.exp_add]
              nlinarith [Real.add_one_le_exp (|s| * L * ‖x‖), Real.add_one_le_exp ‖x‖,
                norm_nonneg x, show 0 ≤ |s| * L * ‖x‖ by positivity]
        simp_all only [mul_assoc, add_mul]
        refine MeasureTheory.Integrable.add ?_ ?_
        · have h_integrable : Integrable (fun x => Real.exp (|s| * L * ‖x‖))
            (standardGaussianMeasureOnEuclidean ι) := by
            convert integrable_exp_mul_norm (|s| * L) using 1
          simpa only [mul_assoc] using h_integrable.const_mul C
        · exact h_integrable.const_mul L
      convert h_integrable.const_mul (Real.exp (|s| * C)) using 2
      rw [mul_add, Real.exp_add, ← mul_assoc |s| L]
      ring
    · intro n
      simp only [norm_mul, Real.norm_eq_abs, Real.abs_exp]
      filter_upwards [] with x
      have hexp : s * Fn n x ≤ |s| * (C + L * ‖x‖) := by
        calc
          s * Fn n x ≤ |s * Fn n x| := le_abs_self _
          _ = |s| * |Fn n x| := abs_mul _ _
          _ ≤ |s| * (C + L * ‖x‖) :=
            mul_le_mul_of_nonneg_left (hbound n x) (abs_nonneg s)
      exact mul_le_mul (hbound n x) (Real.exp_le_exp.mpr hexp)
        (Real.exp_nonneg _) (by positivity)
    · exact Filter.Eventually.of_forall fun x => Filter.Tendsto.mul (htend x)
        (Real.continuous_exp.continuousAt.tendsto.comp (tendsto_const_nhds.mul (htend x)))
end SYK.GaussianConcentration
end
end

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
open SYK SYK.GaussianConcentration
namespace SYK.GaussianConcentration
theorem _root_.solution {ι : Type*} [Fintype ι]
    (F : EuclideanSpace ℝ ι → ℝ) (L : ℝ) (hL : 0 < L)
    (hLip : LipschitzWith L.toNNReal F) (s : ℝ) :
    |(∫ x, F x * Real.exp (s * F x) ∂standardGaussianMeasureOnEuclidean ι)
        - (∫ x, F x ∂standardGaussianMeasureOnEuclidean ι)
          * (∫ x, Real.exp (s * F x) ∂standardGaussianMeasureOnEuclidean ι)|
      ≤ L ^ 2 * |s| * (∫ x, Real.exp (s * F x) ∂standardGaussianMeasureOnEuclidean ι) := by
  obtain ⟨Fn, hCD, hgrad, hbound, htend⟩ :=
    exists_smooth_lipschitz_approx F L hL.le hLip
  obtain ⟨hmean, hexp, hweighted⟩ := tendsto_integrals_of_approx
    F Fn (|F 0| + L) L (by positivity) hL.le
    (fun n => (hCD n).continuous) hbound htend s
  convert le_of_tendsto_of_tendsto'
    (Filter.Tendsto.abs (hweighted.sub (hmean.mul hexp)))
    (hexp.const_mul (L ^ 2 * |s|)) _ using 1
  exact fun n => gaussian_cov_bound_smooth _ _ hL.le (hCD n) (hgrad n) s
end SYK.GaussianConcentration
