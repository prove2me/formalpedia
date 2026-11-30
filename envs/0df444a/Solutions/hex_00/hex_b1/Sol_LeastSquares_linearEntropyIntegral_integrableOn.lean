-- Prove2me | solution 1 for LeastSquares.linearEntropyIntegral_integrableOn
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:04:21.560023+00:00
-- url     : https://prove2.me/submissions/1f74c412-cbef-4429-9015-61f071a10481

import Definitions.hex_6a.hex_4e.Def_SLT_LeastSquares_LinearRegression_EuclideanReduction
import Definitions.hex_5b.hex_56.Def_SLT_LeastSquares_LinearRegression_IntegralBounds
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_98.hex_4a.Def_SLT_LeastSquares_LinearRegression_EntropyIntegral
import Theorems.hex_2c.hex_0f.Thm_integrableOn_sqrt_neg_log
import Theorems.hex_de.hex_aa.Thm_measurable_sqrt_d_log_one_plus_c_div
import Theorems.hex_e4.hex_2f.Thm_sqrt_add_le


set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}
namespace LeastSquares
theorem _root_.solution {δ D : ℝ} (hδ : 0 < δ) (hDδ : D ≤ 2 * δ) :
    MeasureTheory.IntegrableOn
      (fun ε => Real.sqrt (d * Real.log (1 + 2 * δ / ε))) (Set.Ioc 0 D) := by
  -- Handle degenerate case D ≤ 0
  by_cases hD_pos : 0 < D
  case neg =>
    push Not at hD_pos
    have hempty : Set.Ioc 0 D = ∅ := Set.Ioc_eq_empty (not_lt.mpr hD_pos)
    rw [hempty]
    exact MeasureTheory.integrableOn_empty
  case pos =>
    -- Split into cases based on whether D ≤ 1
    by_cases hD_le_one : D ≤ 1
    · -- Case D ≤ 1: bound by √d * (√(log(1+2δ)) + √(-log u)), which is integrable
      rw [integrableOn_Ioc_iff_integrableOn_Ioo]
      -- The constant part and √(-log u) part are both integrable on (0, D]
      have hlog_1_2d_nonneg : 0 ≤ Real.log (1 + 2 * δ) := Real.log_nonneg (by linarith)
      have hfin : volume (Set.Ioo 0 D) ≠ ⊤ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
      have hint_const : MeasureTheory.IntegrableOn
          (fun _ : ℝ => Real.sqrt d * Real.sqrt (Real.log (1 + 2 * δ)))
          (Set.Ioo 0 D) volume :=
        MeasureTheory.integrableOn_const hfin
      have hint_sqrt : MeasureTheory.IntegrableOn
          (fun u => Real.sqrt d * Real.sqrt (-Real.log u)) (Set.Ioo 0 D) volume := by
        apply MeasureTheory.IntegrableOn.mono_set _ (Set.Ioo_subset_Ioo_right hD_le_one)
        exact (MeasureTheory.Integrable.const_mul integrableOn_sqrt_neg_log (Real.sqrt d))
      have hint_sum : MeasureTheory.IntegrableOn
          (fun u => Real.sqrt d * (Real.sqrt (Real.log (1 + 2 * δ)) + Real.sqrt (-Real.log u)))
          (Set.Ioo 0 D) volume := by
        simp_rw [mul_add]
        exact MeasureTheory.Integrable.add hint_const hint_sqrt
      apply MeasureTheory.Integrable.mono' hint_sum
      · exact (measurable_sqrt_d_log_one_plus_c_div d (2 * δ)).aestronglyMeasurable
      · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with u hu
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
            Real.sqrt_mul (Nat.cast_nonneg d)]
        apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg d)
        have hu_pos : 0 < u := hu.1
        have hu_lt : u < D := hu.2
        have hu_lt_one : u < 1 := lt_of_lt_of_le hu_lt hD_le_one
        have h_term_pos : 0 < 1 + 2 * δ / u := by
          have : 0 < 2 * δ / u := div_pos (by linarith) hu_pos
          linarith
        have hlog_bound : Real.log (1 + 2 * δ / u) ≤ Real.log (1 + 2 * δ) + (-Real.log u) := by
          have h1 : Real.log (1 + 2 * δ / u) ≤ Real.log ((1 + 2 * δ) / u) := by
            apply Real.log_le_log h_term_pos
            rw [add_div]
            have h_one_le : 1 ≤ 1 / u := one_le_one_div hu_pos (le_of_lt hu_lt_one)
            linarith
          rw [Real.log_div (by linarith : (1 : ℝ) + 2 * δ ≠ 0) (ne_of_gt hu_pos)] at h1
          linarith
        have hneg_log_nonneg : 0 ≤ -Real.log u := by
          rw [neg_nonneg]; exact Real.log_nonpos (le_of_lt hu_pos) (le_of_lt hu_lt_one)
        calc Real.sqrt (Real.log (1 + 2 * δ / u))
            ≤ Real.sqrt (Real.log (1 + 2 * δ) + (-Real.log u)) := Real.sqrt_le_sqrt hlog_bound
          _ ≤ Real.sqrt (Real.log (1 + 2 * δ)) + Real.sqrt (-Real.log u) :=
              sqrt_add_le hlog_1_2d_nonneg hneg_log_nonneg
    · -- Case D > 1: Split into (0, 1] and (1, D]
      push Not at hD_le_one
      rw [← Set.Ioc_union_Ioc_eq_Ioc (by linarith : (0 : ℝ) ≤ 1) (le_of_lt hD_le_one)]
      apply MeasureTheory.IntegrableOn.union
      · -- (0, 1]: same bound as D ≤ 1 case
        rw [integrableOn_Ioc_iff_integrableOn_Ioo]
        have hlog_1_2d_nonneg : 0 ≤ Real.log (1 + 2 * δ) := Real.log_nonneg (by linarith)
        have hfin : volume (Set.Ioo (0:ℝ) 1) ≠ ⊤ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
        have hint_const : MeasureTheory.IntegrableOn
            (fun _ : ℝ => Real.sqrt d * Real.sqrt (Real.log (1 + 2 * δ)))
            (Set.Ioo 0 1) volume :=
          MeasureTheory.integrableOn_const hfin
        have hint_sqrt : MeasureTheory.IntegrableOn
            (fun u => Real.sqrt d * Real.sqrt (-Real.log u)) (Set.Ioo 0 1) volume :=
          (MeasureTheory.Integrable.const_mul integrableOn_sqrt_neg_log (Real.sqrt d))
        have hint_sum : MeasureTheory.IntegrableOn
            (fun u => Real.sqrt d * (Real.sqrt (Real.log (1 + 2 * δ)) + Real.sqrt (-Real.log u)))
            (Set.Ioo 0 1) volume := by
          simp_rw [mul_add]
          exact MeasureTheory.Integrable.add hint_const hint_sqrt
        apply MeasureTheory.Integrable.mono' hint_sum
        · exact (measurable_sqrt_d_log_one_plus_c_div d (2 * δ)).aestronglyMeasurable
        · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with u hu
          rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
              Real.sqrt_mul (Nat.cast_nonneg d)]
          apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg d)
          have hu_pos : 0 < u := hu.1
          have hu_lt : u < 1 := hu.2
          have h_term_pos : 0 < 1 + 2 * δ / u := by
            have : 0 < 2 * δ / u := div_pos (by linarith) hu_pos
            linarith
          have hlog_bound : Real.log (1 + 2 * δ / u) ≤ Real.log (1 + 2 * δ) + (-Real.log u) := by
            have h1 : Real.log (1 + 2 * δ / u) ≤ Real.log ((1 + 2 * δ) / u) := by
              apply Real.log_le_log h_term_pos
              rw [add_div]
              have h_one_le : 1 ≤ 1 / u := one_le_one_div hu_pos (le_of_lt hu_lt)
              linarith
            rw [Real.log_div (by linarith : (1 : ℝ) + 2 * δ ≠ 0) (ne_of_gt hu_pos)] at h1
            linarith
          have hneg_log_nonneg : 0 ≤ -Real.log u := by
            rw [neg_nonneg]; exact Real.log_nonpos (le_of_lt hu_pos) (le_of_lt hu_lt)
          calc Real.sqrt (Real.log (1 + 2 * δ / u))
              ≤ Real.sqrt (Real.log (1 + 2 * δ) + (-Real.log u)) := Real.sqrt_le_sqrt hlog_bound
            _ ≤ Real.sqrt (Real.log (1 + 2 * δ)) + Real.sqrt (-Real.log u) :=
                sqrt_add_le hlog_1_2d_nonneg hneg_log_nonneg
      · -- (1, D]: bounded by constant √(d * log(1 + 2δ))
        have hD_finite : volume (Set.Ioc 1 D) ≠ ⊤ := by
          rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
        have hint_const : MeasureTheory.IntegrableOn
            (fun _ : ℝ => Real.sqrt (d * Real.log (1 + 2 * δ)))
            (Set.Ioc 1 D) volume :=
          MeasureTheory.integrableOn_const hD_finite
        apply MeasureTheory.Integrable.mono' hint_const
        · exact (measurable_sqrt_d_log_one_plus_c_div d (2 * δ)).aestronglyMeasurable
        · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with u hu
          rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
          have hu_ge : 1 ≤ u := le_of_lt hu.1
          have h_term_pos : 0 < 1 + 2 * δ / u := by
            have : 0 < 2 * δ / u := div_pos (by linarith) (lt_of_lt_of_le (by linarith : (0:ℝ) < 1) hu_ge)
            linarith
          apply Real.sqrt_le_sqrt
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg d)
          apply Real.log_le_log h_term_pos
          have : 2 * δ / u ≤ 2 * δ := div_le_self (by linarith) hu_ge
          linarith
end LeastSquares
