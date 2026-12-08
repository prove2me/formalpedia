-- Prove2me | solution 1 for Helfgott.summable_etaStar_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-08T22:25:25.01471+00:00
-- url     : https://prove2.me/submissions/b8798741-1322-417a-b9b2-6fef4ad11cb3

import Mathlib
import Definitions.hex_c9.hex_3e.Def_Helfgott_Smoothings
set_option maxHeartbeats 2000000
open MeasureTheory Real Set Filter
open scoped BigOperators Classical Topology ArithmeticFunction.vonMangoldt

namespace Helfgott

theorem etaTwo_nonneg (t : ℝ) : 0 ≤ etaTwo t := by
  unfold etaTwo
  by_cases h : 0 < t
  · rw [if_pos h]; positivity
  · rw [if_neg h]

theorem etaTwo_le (t : ℝ) : etaTwo t ≤ 3 := by
  unfold etaTwo
  by_cases h : 0 < t
  · rw [if_pos h]
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hmax : max (Real.log 2 - |Real.log (2 * t)|) 0 ≤ Real.log 2 := by
      refine max_le ?_ hlog2.le
      have := abs_nonneg (Real.log (2 * t)); linarith
    nlinarith [Real.log_two_lt_d9]
  · rw [if_neg h]; norm_num

theorem etaTwo_eq_zero_of_one_le {t : ℝ} (h : 1 ≤ t) : etaTwo t = 0 := by
  unfold etaTwo
  rw [if_pos (by linarith)]
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have habs : Real.log 2 ≤ |Real.log (2 * t)| := by
    have h2 : Real.log 2 ≤ Real.log (2 * t) := Real.log_le_log (by norm_num) (by linarith)
    rw [abs_of_nonneg (by linarith)]
    exact h2
  rw [max_eq_right (by linarith)]
  ring

theorem etaTwo_eq_zero_of_le_quarter {t : ℝ} (h : t ≤ 1 / 4) : etaTwo t = 0 := by
  unfold etaTwo
  by_cases h0 : 0 < t
  · rw [if_pos h0]
    have habs : Real.log 2 ≤ |Real.log (2 * t)| := by
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hpos : 0 < 2 * t := by linarith
      have h2t : 2 * t ≤ 1 / 2 := by linarith
      have hle : Real.log (2 * t) ≤ Real.log (1 / 2 : ℝ) := Real.log_le_log hpos h2t
      have hhalf : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
        rw [one_div, Real.log_inv]
      rw [hhalf] at hle
      rw [abs_of_neg (by linarith)]
      linarith
    rw [max_eq_right (by linarith)]
    ring
  · rw [if_neg h0]


theorem phi_nonneg (t : ℝ) : 0 ≤ phi t := by unfold phi; positivity

theorem etaStar_abs_le {t : ℝ} (ht : 0 < t) :
    |etaStar t| ≤ 3 * (196 * t) * (147 * t) * Real.exp (-(1 / 2) * (49 * t) ^ 2) := by
  have hstar : etaStar t = ∫ w in Set.Ioi (0 : ℝ), etaTwo ((49 * t) / w) * (phi w / w) := by
    unfold etaStar mellinConv
    refine setIntegral_congr_fun measurableSet_Ioi fun w (hw : 0 < w) => ?_
    rw [mul_div_assoc]
  rw [hstar]
  set c : ℝ := 3 * (196 * t) * Real.exp (-(1 / 2) * (49 * t) ^ 2) with hcdef
  have hc0 : 0 ≤ c := by rw [hcdef]; positivity
  have hpt : ∀ w ∈ Set.Ioi (0 : ℝ), ‖etaTwo ((49 * t) / w) * (phi w / w)‖ ≤
      (Set.Ioo (49 * t) (196 * t)).indicator (fun _ => c) w := by
    intro w (hw : 0 < w)
    by_cases h : w ∈ Set.Ioo (49 * t) (196 * t)
    · rw [Set.indicator_of_mem h]
      have hφ : phi w / w = w * Real.exp (-(1 / 2) * w ^ 2) := by
        unfold phi
        rw [show -(w ^ 2) / 2 = -(1 / 2) * w ^ 2 by ring]
        field_simp
      rw [hφ, Real.norm_eq_abs, abs_mul, abs_of_nonneg (etaTwo_nonneg _), abs_of_nonneg (by positivity)]
      have hwt : w ≤ 196 * t := le_of_lt h.2
      have hexp : Real.exp (-(1 / 2) * w ^ 2) ≤ Real.exp (-(1 / 2) * (49 * t) ^ 2) := by
        refine Real.exp_le_exp.2 ?_
        nlinarith [h.1]
      have h0 : etaTwo ((49 * t) / w) * (w * Real.exp (-(1 / 2) * w ^ 2))
          ≤ 3 * (w * Real.exp (-(1 / 2) * w ^ 2)) := by
        refine mul_le_mul_of_nonneg_right (etaTwo_le _) ?_
        positivity
      have h1 : 3 * (w * Real.exp (-(1 / 2) * w ^ 2))
          ≤ 3 * (196 * t) * Real.exp (-(1 / 2) * w ^ 2) := by
        have : w * Real.exp (-(1 / 2) * w ^ 2) ≤ (196 * t) * Real.exp (-(1 / 2) * w ^ 2) := by
          nlinarith [Real.exp_pos (-(1 / 2) * w ^ 2), hwt]
        linarith
      have h2 : 3 * (196 * t) * Real.exp (-(1 / 2) * w ^ 2)
          ≤ 3 * (196 * t) * Real.exp (-(1 / 2) * (49 * t) ^ 2) := by
        nlinarith [hexp, Real.exp_pos (-(1 / 2) * (49 * t) ^ 2), ht]
      rw [hcdef]
      exact h0.trans (h1.trans h2)
    · rw [Set.indicator_of_notMem h]
      have hz : etaTwo ((49 * t) / w) = 0 := by
        simp only [Set.mem_Ioo, not_and_or, not_lt] at h
        rcases h with hle | hge
        · refine etaTwo_eq_zero_of_one_le ?_
          rw [le_div_iff₀ hw]; nlinarith
        · refine etaTwo_eq_zero_of_le_quarter ?_
          rw [div_le_iff₀ hw]; nlinarith
      rw [hz, zero_mul, norm_zero]
  have hInt1 : ∫ w in Set.Ioi (0 : ℝ), ‖etaTwo ((49 * t) / w) * (phi w / w)‖
      ≤ ∫ w in Set.Ioi (0 : ℝ), (Set.Ioo (49 * t) (196 * t)).indicator (fun _ => c) w := by
    refine integral_mono_of_nonneg ?_ ?_ ?_
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun w (hw : 0 < w) =>
        norm_nonneg _)
    · refine (integrable_indicator_iff measurableSet_Ioo).2 ?_
      rw [IntegrableOn, Measure.restrict_restrict measurableSet_Ioo]
      rw [show Set.Ioo (49 * t) (196 * t) ∩ Set.Ioi (0:ℝ) = Set.Ioo (49 * t) (196 * t) from
        Set.inter_eq_left.2 (Set.Ioo_subset_Ioi_self.trans (Set.Ioi_subset_Ioi (by nlinarith)))]
      exact integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
    · exact (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall hpt)
  have hInt2 : ∫ w in Set.Ioi (0 : ℝ), (Set.Ioo (49 * t) (196 * t)).indicator (fun _ => c) w
      = c * (147 * t) := by
    rw [setIntegral_indicator measurableSet_Ioo]
    rw [show Set.Ioi (0:ℝ) ∩ Set.Ioo (49 * t) (196 * t) = Set.Ioo (49 * t) (196 * t) from
      Set.inter_eq_right.2 (Set.Ioo_subset_Ioi_self.trans (Set.Ioi_subset_Ioi (by nlinarith)))]
    rw [setIntegral_const]
    · rw [volume_real_Ioo_of_le (by nlinarith [ht]), smul_eq_mul]
      ring

  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine hInt1.trans ?_
  rw [hInt2]
  rw [hcdef]
  have : (0:ℝ) < 196 * t := by linarith
  nlinarith [Real.exp_pos (-(1 / 2) * (49 * t) ^ 2), ht]


theorem summable_etaStar_book (x : ℝ) (hx : 0 < x) :
    Summable fun n : ℕ => ‖((ArithmeticFunction.vonMangoldt n * etaStar (n / x) : ℝ) : ℂ)‖ := by
  set a : ℝ := (49 / x) ^ 2 with ha
  have ha0 : 0 < a := by rw [ha]; positivity
  set C : ℝ := 3 * 196 * 147 / x ^ 2 with hC
  have hC0 : 0 ≤ C := by rw [hC]; positivity
  have hg : Summable fun n : ℕ => C * (n : ℝ) ^ 3 * Real.exp (-(1 / 2) * a * n) := by
    have hbase : Summable fun n : ℕ => (n : ℝ) ^ 3 * Real.exp (-((1 / 2) * a) * n) :=
      summable_pow_mul_exp_neg_nat_mul 3 (by positivity)
    simpa [mul_assoc] using hbase.mul_left C
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) ?_ hg
  intro n
  rcases Nat.eq_zero_or_pos n with hn0 | hn
  · subst hn0
    simp
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hypos : (0 : ℝ) < (n : ℝ) / x := div_pos hnpos hx
    have hb := etaStar_abs_le hypos
    have h3 : Real.log (n : ℝ) ≤ (n : ℝ) := by
      have := Real.log_le_sub_one_of_pos hnpos
      linarith
    have hB0 : 0 ≤ 3 * (196 * ((n : ℝ) / x)) * (147 * ((n : ℝ) / x))
        * Real.exp (-(1 / 2) * (49 * ((n : ℝ) / x)) ^ 2) := by positivity
    have h1 : ‖((ArithmeticFunction.vonMangoldt n * etaStar ((n : ℝ) / x) : ℝ) : ℂ)‖
        ≤ (n : ℝ) * (3 * (196 * ((n : ℝ) / x)) * (147 * ((n : ℝ) / x))
          * Real.exp (-(1 / 2) * (49 * ((n : ℝ) / x)) ^ 2)) := by
      have hf : ‖((ArithmeticFunction.vonMangoldt n * etaStar ((n : ℝ) / x) : ℝ) : ℂ)‖
          ≤ ArithmeticFunction.vonMangoldt n * (3 * (196 * ((n : ℝ) / x)) * (147 * ((n : ℝ) / x))
            * Real.exp (-(1 / 2) * (49 * ((n : ℝ) / x)) ^ 2)) := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        exact mul_le_mul_of_nonneg_left hb ArithmeticFunction.vonMangoldt_nonneg
      refine hf.trans ?_
      exact mul_le_mul_of_nonneg_right
        (le_trans ArithmeticFunction.vonMangoldt_le_log h3) hB0
    have h4 : Real.exp (-(1 / 2) * (49 * ((n : ℝ) / x)) ^ 2)
        ≤ Real.exp (-(1 / 2) * a * n) := by
      refine Real.exp_le_exp.2 ?_
      have hsq : (49 * ((n : ℝ) / x)) ^ 2 = (49 / x) ^ 2 * (n : ℝ) ^ 2 := by
        field_simp
      rw [hsq, ha]
      nlinarith [hn1]
    have hA : 3 * (196 * ((n : ℝ) / x)) * (147 * ((n : ℝ) / x)) = C * (n : ℝ) ^ 2 := by
      rw [hC]
      field_simp
    have h5 : (n : ℝ) * (3 * (196 * ((n : ℝ) / x)) * (147 * ((n : ℝ) / x))
        * Real.exp (-(1 / 2) * (49 * ((n : ℝ) / x)) ^ 2))
        ≤ C * (n : ℝ) ^ 3 * Real.exp (-(1 / 2) * a * n) := by
      have hnn : 0 ≤ (n : ℝ) * C * (n : ℝ) ^ 2 := by positivity
      have step1 : (n : ℝ) * (3 * (196 * ((n : ℝ) / x)) * (147 * ((n : ℝ) / x))
          * Real.exp (-(1 / 2) * (49 * ((n : ℝ) / x)) ^ 2))
          = ((n : ℝ) * C * (n : ℝ) ^ 2) * Real.exp (-(1 / 2) * (49 * ((n : ℝ) / x)) ^ 2) := by
        rw [hA]
        ring
      rw [step1]
      refine (mul_le_mul_of_nonneg_left h4 hnn).trans (le_of_eq ?_)
      ring
    exact h1.trans h5
end Helfgott

open Helfgott

theorem solution (x : ℝ) (hx : 0 < x) :
    Summable fun n : ℕ => ‖((ArithmeticFunction.vonMangoldt n * etaStar (n / x) : ℝ) : ℂ)‖ :=
  Helfgott.summable_etaStar_book x hx
