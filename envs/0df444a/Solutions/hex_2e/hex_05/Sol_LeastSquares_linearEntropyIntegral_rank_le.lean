-- Prove2me | solution 1 for LeastSquares.linearEntropyIntegral_rank_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:44:49.377163+00:00
-- url     : https://prove2.me/submissions/1a184b9c-524d-48c1-8eed-6131c32bdbe1

import Definitions.hex_6a.hex_4e.Def_SLT_LeastSquares_LinearRegression_EuclideanReduction
import Definitions.hex_5b.hex_56.Def_SLT_LeastSquares_LinearRegression_IntegralBounds
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_98.hex_4a.Def_SLT_LeastSquares_LinearRegression_EntropyIntegral
import Theorems.hex_00.hex_b1.Thm_LeastSquares_linearEntropyIntegral_integrableOn
import Theorems.hex_65.hex_8e.Thm_LeastSquares_dudleyIntegrand_linearLocalizedBall_rank_le
import Theorems.hex_cd.hex_77.Thm_LeastSquares_EmpiricalSpace_ofFun_toFun
import Theorems.hex_33.hex_5c.Thm_LeastSquares_EmpiricalSpace_toFun_ofFun
import Theorems.hex_f3.hex_ad.Thm_LeastSquares_RegressionModel_response_apply
import Theorems.hex_c0.hex_9d.Thm_LeastSquares_empiricalToEuclidean_euclideanToEmpirical
import Theorems.hex_13.hex_b9.Thm_LeastSquares_euclideanToEmpirical_empiricalToEuclidean
import Theorems.hex_9e.hex_e4.Thm_integrableOn_sqrt_d_times_bound
import Theorems.hex_98.hex_67.Thm_integral_constant_lt_two
import Theorems.hex_de.hex_aa.Thm_measurable_sqrt_d_log_one_plus_c_div
import Theorems.hex_20.hex_c4.Thm_sqrt_log_one_plus_two_div_bound
attribute [local simp] LeastSquares.EmpiricalSpace.ofFun_toFun
attribute [local simp] LeastSquares.EmpiricalSpace.toFun_ofFun
attribute [local simp] LeastSquares.RegressionModel.response_apply
attribute [local simp] LeastSquares.empiricalToEuclidean_euclideanToEmpirical
attribute [local simp] LeastSquares.euclideanToEmpirical_empiricalToEuclidean



set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}
namespace LeastSquares
theorem _root_.solution (hn : 0 < n)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) {δ : ℝ} (hδ : 0 < δ)
    (hr : 0 < designMatrixRank x) :
    linearEntropyIntegral n d δ (2*δ) x < 4 * δ * Real.sqrt (designMatrixRank x) := by
  have hD : 0 < 2 * δ := by linarith
  have hDδ : 2 * δ ≤ 2 * δ := le_refl _
  -- Step 1: Apply linearEntropyIntegral_le_explicit analog
  have h1 : linearEntropyIntegral n d δ (2*δ) x ≤
      ∫ ε in Set.Ioc 0 (2*δ), Real.sqrt ((designMatrixRank x) * Real.log (1 + 2 * δ / ε)) := by
    unfold linearEntropyIntegral entropyIntegral entropyIntegralENNReal
    have hbound : ∀ ε ∈ Set.Ioc (0 : ℝ) (2*δ),
        dudleyIntegrand ε (linearLocalizedBallImage n d δ x) ≤
        ENNReal.ofReal (Real.sqrt ((designMatrixRank x) * Real.log (1 + 2 * δ / ε))) := fun ε hε =>
      dudleyIntegrand_linearLocalizedBall_rank_le hn x hε.1 hδ hr
    have hnn : ∀ ε ∈ Set.Ioc (0 : ℝ) (2*δ), 0 ≤ Real.sqrt ((designMatrixRank x) * Real.log (1 + 2 * δ / ε)) :=
      fun _ _ => Real.sqrt_nonneg _
    have hmeas : Measurable (fun ε : ℝ => ENNReal.ofReal (Real.sqrt ((designMatrixRank x) * Real.log (1 + 2 * δ / ε)))) := by
      apply ENNReal.measurable_ofReal.comp
      apply Measurable.sqrt
      apply Measurable.mul measurable_const
      apply Real.measurable_log.comp
      apply Measurable.add measurable_const
      apply Measurable.div measurable_const measurable_id
    have hmono : ∫⁻ ε in Set.Ioc (0 : ℝ) (2*δ), dudleyIntegrand ε (linearLocalizedBallImage n d δ x) ≤
        ∫⁻ ε in Set.Ioc (0 : ℝ) (2*δ), ENNReal.ofReal (Real.sqrt ((designMatrixRank x) * Real.log (1 + 2 * δ / ε))) := by
      apply MeasureTheory.setLIntegral_mono hmeas
      intro ε hε
      exact hbound ε hε
    have hint : MeasureTheory.IntegrableOn
        (fun ε => Real.sqrt ((designMatrixRank x) * Real.log (1 + 2 * δ / ε))) (Set.Ioc 0 (2*δ)) :=
      linearEntropyIntegral_integrableOn (d := designMatrixRank x) hδ hDδ
    apply ENNReal.toReal_le_of_le_ofReal
    · apply MeasureTheory.setIntegral_nonneg measurableSet_Ioc
      intro ε hε
      exact hnn ε hε
    calc (∫⁻ ε in Set.Ioc (0 : ℝ) (2*δ), dudleyIntegrand ε (linearLocalizedBallImage n d δ x))
        ≤ ∫⁻ ε in Set.Ioc (0 : ℝ) (2*δ), ENNReal.ofReal (Real.sqrt ((designMatrixRank x) * Real.log (1 + 2 * δ / ε))) := hmono
      _ = ENNReal.ofReal (∫ ε in Set.Ioc (0 : ℝ) (2*δ), Real.sqrt ((designMatrixRank x) * Real.log (1 + 2 * δ / ε))) := by
          rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal]
          · exact hint
          · apply MeasureTheory.ae_of_all
            intro ε
            exact Real.sqrt_nonneg _
  -- Step 2: Convert set integral to interval integral and simplify
  have h2 : ∫ ε in Set.Ioc 0 (2*δ), Real.sqrt ((designMatrixRank x) * Real.log (1 + 2 * δ / ε)) =
      ∫ ε in (0 : ℝ)..(2*δ), Real.sqrt ((designMatrixRank x) * Real.log (1 + 2 * δ / ε)) := by
    rw [intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ 2 * δ)]
  -- Step 3: Change of variables ε = 2δu
  have h3 : ∫ ε in (0 : ℝ)..(2*δ), Real.sqrt ((designMatrixRank x) * Real.log (1 + 2 * δ / ε)) =
      (2*δ) * ∫ u in (0 : ℝ)..1, Real.sqrt ((designMatrixRank x) * Real.log (1 + 2 * δ / ((2*δ) * u))) := by
    have := @intervalIntegral.mul_integral_comp_mul_left 0 1
        (fun ε => Real.sqrt ((designMatrixRank x) * Real.log (1 + 2 * δ / ε))) (2*δ)
    simp only [mul_zero, mul_one] at this
    exact this.symm
  -- Step 4: Helper lemma for simplification 2δ/(2δu) = 1/u for u > 0
  have h4 : ∀ u ∈ Set.Ioo (0 : ℝ) 1, (fun u => Real.sqrt ((designMatrixRank x) * Real.log (1 + 2 * δ / ((2*δ) * u)))) u =
      (fun u => Real.sqrt ((designMatrixRank x) * Real.log (1 + 1 / u))) u := by
    intro u ⟨hu_pos, _⟩
    have h2δ_ne : (2 : ℝ) * δ ≠ 0 := by linarith
    simp only
    congr 2
    rw [div_mul_eq_div_div, div_self h2δ_ne, one_div]
  have h4' : ∫ u in (0 : ℝ)..1, Real.sqrt ((designMatrixRank x) * Real.log (1 + 2 * δ / ((2*δ) * u))) =
      ∫ u in (0 : ℝ)..1, Real.sqrt ((designMatrixRank x) * Real.log (1 + 1 / u)) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
    intro u hu
    cases' (lt_or_eq_of_le hu.2) with h h
    · -- Case u < 1: use h4
      exact h4 u ⟨hu.1, h⟩
    · -- Case u = 1: prove directly that both sides equal √(r * log 2)
      subst h
      simp only [mul_one, div_one]
      have h2δ_ne : (2 : ℝ) * δ ≠ 0 := by linarith
      rw [div_self h2δ_ne]
  -- Step 5: Bound log(1+1/u) ≤ log(1+2/u)
  have h5 : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      Real.sqrt ((designMatrixRank x) * Real.log (1 + 1 / u)) ≤
      Real.sqrt ((designMatrixRank x) * Real.log (1 + 2 / u)) := by
    intro u ⟨hu_pos, hu_lt⟩
    apply Real.sqrt_le_sqrt
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg (designMatrixRank x))
    apply Real.log_le_log
    · have : 0 < 1 / u := by positivity
      linarith
    · have h1 : 1 / u ≤ 2 / u := by
        apply div_le_div_of_nonneg_right _ (le_of_lt hu_pos)
        norm_num
      linarith
  -- Step 6: Bound the integral using integral_constant_lt_two
  have h6 : ∫ u in (0 : ℝ)..1, Real.sqrt ((designMatrixRank x) * Real.log (1 + 2 / u)) =
      Real.sqrt (designMatrixRank x) * ∫ u in (0 : ℝ)..1, Real.sqrt (Real.log (1 + 2 / u)) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u _
    show Real.sqrt ((designMatrixRank x) * Real.log (1 + 2 / u)) =
        Real.sqrt (designMatrixRank x) * Real.sqrt (Real.log (1 + 2 / u))
    rw [Real.sqrt_mul (Nat.cast_nonneg (designMatrixRank x))]
  have h7 : ∫ u in (0 : ℝ)..1, Real.sqrt (Real.log (1 + 2 / u)) < 2 := integral_constant_lt_two
  -- Step 7: Bound ∫ √(r·log(1+1/u)) ≤ ∫ √(r·log(1+2/u)) = √r · ∫ √(log(1+2/u))
  have h5_bound : ∫ u in (0 : ℝ)..1, Real.sqrt ((designMatrixRank x) * Real.log (1 + 1 / u)) ≤
      ∫ u in (0 : ℝ)..1, Real.sqrt ((designMatrixRank x) * Real.log (1 + 2 / u)) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    apply MeasureTheory.setIntegral_mono_on
    · -- Integrability of √(r·log(1+1/u)) on (0,1]
      rw [integrableOn_Ioc_iff_integrableOn_Ioo]
      apply MeasureTheory.Integrable.mono' (integrableOn_sqrt_d_times_bound (designMatrixRank x))
      · exact (measurable_sqrt_d_log_one_plus_c_div (designMatrixRank x) 1).aestronglyMeasurable
      · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with u hu
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
        calc Real.sqrt ((designMatrixRank x) * Real.log (1 + 1 / u))
            ≤ Real.sqrt ((designMatrixRank x) * Real.log (1 + 2 / u)) := h5 u hu
          _ ≤ Real.sqrt (designMatrixRank x) * (Real.sqrt (Real.log 3) + Real.sqrt (-Real.log u)) := by
              rw [Real.sqrt_mul (Nat.cast_nonneg (designMatrixRank x))]
              exact mul_le_mul_of_nonneg_left (sqrt_log_one_plus_two_div_bound hu)
                (Real.sqrt_nonneg (designMatrixRank x))
    · -- Integrability of √(r·log(1+2/u)) on (0,1]
      rw [integrableOn_Ioc_iff_integrableOn_Ioo]
      apply MeasureTheory.Integrable.mono' (integrableOn_sqrt_d_times_bound (designMatrixRank x))
      · exact (measurable_sqrt_d_log_one_plus_c_div (designMatrixRank x) 2).aestronglyMeasurable
      · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with u hu
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
            Real.sqrt_mul (Nat.cast_nonneg (designMatrixRank x))]
        exact mul_le_mul_of_nonneg_left (sqrt_log_one_plus_two_div_bound hu)
            (Real.sqrt_nonneg (designMatrixRank x))
    · exact measurableSet_Ioc
    · intro u hu
      cases' (lt_or_eq_of_le hu.2) with h h
      · -- Case u < 1: use h5
        exact h5 u ⟨hu.1, h⟩
      · -- Case u = 1: prove directly √(r * log 2) ≤ √(r * log 3)
        subst h
        simp only [div_one]
        norm_num only
        apply Real.sqrt_le_sqrt
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg (designMatrixRank x))
        apply Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≤ 3)
  -- Combine all the bounds
  calc linearEntropyIntegral n d δ (2*δ) x
      ≤ ∫ ε in Set.Ioc 0 (2*δ), Real.sqrt ((designMatrixRank x) * Real.log (1 + 2 * δ / ε)) := h1
    _ = ∫ ε in (0 : ℝ)..(2*δ), Real.sqrt ((designMatrixRank x) * Real.log (1 + 2 * δ / ε)) := h2
    _ = (2*δ) * ∫ u in (0 : ℝ)..1, Real.sqrt ((designMatrixRank x) * Real.log (1 + 2 * δ / ((2*δ) * u))) := h3
    _ = (2*δ) * ∫ u in (0 : ℝ)..1, Real.sqrt ((designMatrixRank x) * Real.log (1 + 1 / u)) := by rw [h4']
    _ ≤ (2*δ) * ∫ u in (0 : ℝ)..1, Real.sqrt ((designMatrixRank x) * Real.log (1 + 2 / u)) := by
        apply mul_le_mul_of_nonneg_left h5_bound (by linarith)
    _ = (2*δ) * (Real.sqrt (designMatrixRank x) * ∫ u in (0 : ℝ)..1, Real.sqrt (Real.log (1 + 2 / u))) := by rw [h6]
    _ < (2*δ) * (Real.sqrt (designMatrixRank x) * 2) := by
        apply mul_lt_mul_of_pos_left _ hD
        apply mul_lt_mul_of_pos_left h7 (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hr))
    _ = 4 * δ * Real.sqrt (designMatrixRank x) := by ring
end LeastSquares
