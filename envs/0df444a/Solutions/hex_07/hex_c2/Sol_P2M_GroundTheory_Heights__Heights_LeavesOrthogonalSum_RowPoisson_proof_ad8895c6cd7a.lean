-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LeavesOrthogonalSum_RowPoisson_proof_ad8895c6cd7a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:03:24.989014+00:00
-- url     : https://prove2.me/submissions/67bf9510-87b0-4a03-beee-cbd19843559e

import Mathlib
import Definitions.hex_53.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_EisensteinTails_Statements
import Definitions.hex_d6.hex_ea.Def_GroundTheory_HeightsAndTheta_Heights_EisensteinTails_PRowPoisson
import Theorems.hex_eb.hex_f2.Thm_P2M_GroundTheory_Heights__Heights_LeavesOrthogonalSum_RowPoisson_base_pos_6b4ce51a1ddc
import Theorems.hex_80.hex_79.Thm_P2M_GroundTheory_Heights__Heights_LeavesOrthogonalSum_RowPoisson_norm_pw_f9073a77ae60
import Theorems.hex_d1.hex_4d.Thm_P2M_GroundTheory_Heights__Heights_LeavesOrthogonalSum_RowPoisson_integrable_rpow_debda0db3229
import Theorems.hex_20.hex_4d.Thm_P2M_GroundTheory_Heights__Heights_LeavesOrthogonalSum_RowPoisson_mul_rpow_le_51ff2551a1a0
import Theorems.hex_60.hex_ec.Thm_P2M_GroundTheory_Heights__Heights_LeavesOrthogonalSum_RowPoisson_hasDerivAt_pw_63244d473c9a
import Theorems.hex_5f.hex_3e.Thm_P2M_GroundTheory_Heights__Heights_LeavesOrthogonalSum_RowPoisson_continuous_pw_b2f28963a69a
import Theorems.hex_2c.hex_1c.Thm_P2M_GroundTheory_Heights__Heights_LeavesOrthogonalSum_RowPoisson_norm_fourier_le_03e0a600857c
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local fun_prop] GroundTheory.Heights₂.Heights.LeavesOrthogonalSum.RowPoisson.continuous_pw

set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LeavesOrthogonalSum
open Complex MeasureTheory Filter Asymptotics
open scoped Real FourierTransform
noncomputable section
open RowPoisson
namespace GroundTheory.Heights₂.Heights.LeavesOrthogonalSum
namespace RowPoisson
theorem _root_.solution : RowPoisson.Statement := by
  intro τ m hm s hs
  set σ := s.re with hσ
  set x : ℝ := (m : ℝ) * τ.re with hx
  set Y : ℝ := |(m : ℝ)| * τ.im with hYdef
  have hY : 0 < Y := mul_pos (abs_pos.2 (Int.cast_ne_zero.2 hm)) τ.im_pos

  set f0 : ℝ → ℂ := pw Y s with hf0
  set f1 : ℝ → ℂ := fun t ↦ -s * pw Y (s + 1) t * ((2 * t : ℝ) : ℂ) with hf1
  set f2 : ℝ → ℂ := fun t ↦ -s * (-(s + 1) * pw Y (s + 1 + 1) t * ((2 * t : ℝ) : ℂ)) *
    ((2 * t : ℝ) : ℂ) + -s * pw Y (s + 1) t * ((2 : ℝ) : ℂ) with hf2
  have d0 : ∀ t, HasDerivAt f0 (f1 t) t := fun t ↦ hasDerivAt_pw hY s t
  have d1 : ∀ t, HasDerivAt f1 (f2 t) t := by
    intro t
    have hl : HasDerivAt (fun u : ℝ ↦ ((2 * u : ℝ) : ℂ)) ((2 : ℝ) : ℂ) t := by
      simpa using ((hasDerivAt_id t).const_mul (2 : ℝ)).ofReal_comp
    exact ((hasDerivAt_pw hY (s + 1) t).const_mul (-s)).mul hl
  have deriv0 : deriv f0 = f1 := funext fun t ↦ (d0 t).deriv
  have deriv1 : deriv f1 = f2 := funext fun t ↦ (d1 t).deriv
  have diff0 : Differentiable ℝ f0 := fun t ↦ (d0 t).differentiableAt
  have diff1 : Differentiable ℝ f1 := fun t ↦ (d1 t).differentiableAt
  have c2 : Continuous f2 := by
    simp only [hf2]
    fun_prop (disch := exact hY)

  have int0 : Integrable f0 := by
    refine (integrable_rpow hY (r := σ) hs).mono' diff0.continuous.aestronglyMeasurable
      (ae_of_all _ fun t ↦ ?_)
    rw [hf0, norm_pw hY]
  have int1 : Integrable f1 := by
    refine ((integrable_rpow hY (r := σ + 1 / 2) (by linarith)).const_mul (2 * ‖s‖)).mono'
      diff1.continuous.aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
    have hB := base_pos hY t
    have ht : |t| ≤ (t ^ 2 + Y ^ 2) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]; exact Real.abs_le_sqrt (by nlinarith)
    have key := mul_rpow_le (r := σ + 1 / 2) hB ht
    have hre : (s + 1).re = σ + 1 / 2 + 1 / 2 := by simp [hσ]; ring
    simp only [hf1, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, norm_pw hY, hre, abs_two]
    calc ‖s‖ * (t ^ 2 + Y ^ 2) ^ (-(σ + 1 / 2 + 1 / 2)) * (2 * |t|)
        = 2 * ‖s‖ * (|t| * (t ^ 2 + Y ^ 2) ^ (-(σ + 1 / 2 + 1 / 2))) := by ring
      _ ≤ 2 * ‖s‖ * (t ^ 2 + Y ^ 2) ^ (-(σ + 1 / 2)) := by gcongr
  have int2 : Integrable f2 := by
    refine ((integrable_rpow hY (r := σ + 1) (by linarith)).const_mul
      (‖s‖ * (4 * ‖s + 1‖ + 2))).mono' c2.aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
    have hB := base_pos hY t
    have ht : t ^ 2 ≤ (t ^ 2 + Y ^ 2) ^ (1 : ℝ) := by rw [Real.rpow_one]; nlinarith
    have key := mul_rpow_le (r := σ + 1) hB ht
    have hre1 : (s + 1).re = σ + 1 := by simp [hσ]
    have hre2 : (s + 1 + 1).re = σ + 1 + 1 := by simp [hσ]
    have hpos : 0 ≤ (t ^ 2 + Y ^ 2) ^ (-(σ + 1)) := by positivity
    calc ‖f2 t‖ ≤ ‖-s * (-(s + 1) * pw Y (s + 1 + 1) t * ((2 * t : ℝ) : ℂ)) *
          ((2 * t : ℝ) : ℂ)‖ + ‖-s * pw Y (s + 1) t * ((2 : ℝ) : ℂ)‖ := norm_add_le _ _
      _ = ‖s‖ * ‖s + 1‖ * 4 * (t ^ 2 * (t ^ 2 + Y ^ 2) ^ (-(σ + 1 + 1))) +
          2 * ‖s‖ * (t ^ 2 + Y ^ 2) ^ (-(σ + 1)) := by
        simp only [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, norm_pw hY, hre1,
          hre2, abs_two]
        rw [← sq_abs t]
        ring
      _ ≤ ‖s‖ * ‖s + 1‖ * 4 * (t ^ 2 + Y ^ 2) ^ (-(σ + 1)) +
          2 * ‖s‖ * (t ^ 2 + Y ^ 2) ^ (-(σ + 1)) := by
        rw [show σ + 1 + 1 = (σ + 1) + 1 by ring]; gcongr
      _ = ‖s‖ * (4 * ‖s + 1‖ + 2) * (t ^ 2 + Y ^ 2) ^ (-(σ + 1)) := by ring

  have F1 := Real.fourier_deriv int0 diff0 (deriv0 ▸ int1)
  have F2 := Real.fourier_deriv int1 diff1 (deriv1 ▸ int2)
  rw [deriv0] at F1
  rw [deriv1] at F2
  set M : ℝ := ∫ v, ‖f2 v‖
  have bound : ∀ w : ℝ, w ≠ 0 → ‖𝓕 f0 w‖ ≤ M / (2 * π) ^ 2 * |w| ^ (-2 : ℝ) := by
    intro w hw
    have e : 𝓕 f2 w = (2 * π * I * w) • (2 * π * I * w) • 𝓕 f0 w := by
      rw [F2, F1]
    have hn : ‖𝓕 f2 w‖ = (2 * π * |w|) ^ 2 * ‖𝓕 f0 w‖ := by
      rw [e, norm_smul, norm_smul]
      have : ‖(2 * π * I * w : ℂ)‖ = 2 * π * |w| := by
        simp [Complex.norm_real, abs_of_pos Real.pi_pos]
      rw [this]; ring
    have hle := norm_fourier_le (f := f2) w
    have hw' : 0 < |w| := abs_pos.2 hw
    rw [Real.rpow_neg (abs_nonneg w), Real.rpow_two, ← div_eq_mul_inv, div_div,
      le_div_iff₀ (by positivity)]
    nlinarith [hn, hle]
  have sumF : Summable fun n : ℤ ↦ 𝓕 f0 n := by
    refine Summable.of_norm_bounded_eventually
      ((Real.summable_abs_int_rpow one_lt_two).mul_left (M / (2 * π) ^ 2)) ?_
    filter_upwards [eventually_cofinite_ne 0] with n hn
    exact bound n (Int.cast_ne_zero.2 hn)

  have decay : f0 =O[cocompact ℝ] fun t : ℝ ↦ |t| ^ (-(2 * σ)) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [(isCompact_singleton (x := (0 : ℝ))).compl_mem_cocompact] with t ht
    have ht0 : t ≠ 0 := ht
    have hpos : 0 < t ^ 2 := by positivity
    rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg t) _), hf0, norm_pw hY,
      Real.rpow_neg (by positivity), Real.rpow_neg (abs_nonneg t), Real.rpow_mul (abs_nonneg t),
      Real.rpow_two, sq_abs]
    exact inv_anti₀ (Real.rpow_pos_of_pos hpos σ)
      (Real.rpow_le_rpow hpos.le (by nlinarith [sq_nonneg Y]) (by linarith))
  have P := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable diff0.continuous
    (b := 2 * σ) (by linarith) decay sumF x

  have lhs : rowSum m τ s = ∑' n : ℤ, f0 (x + n) := by
    unfold rowSum
    congr 1
    funext n
    have hsq : ‖(m : ℂ) * (τ : ℂ) + n‖ ^ 2 = (x + n) ^ 2 + Y ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [hx, hYdef, mul_pow, sq_abs]
      ring
    have hr : 0 < ‖(m : ℂ) * (τ : ℂ) + n‖ := by
      have := base_pos hY (x + n)
      rw [← hsq] at this
      rcases (norm_nonneg ((m : ℂ) * (τ : ℂ) + n)).lt_or_eq with h | h
      · exact h
      · rw [← h] at this; simp at this
    rw [hf0, pw, ← hsq]
    set r := ‖(m : ℂ) * (τ : ℂ) + n‖
    have hr0 : ((r : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    have hr20 : ((r ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos hr 2).ne'
    rw [cpow_def_of_ne_zero hr0, cpow_def_of_ne_zero hr20, ← ofReal_log hr.le,
      ← ofReal_log (pow_pos hr 2).le, Real.log_pow]
    congr 1
    push_cast
    ring
  rw [lhs, P]
  congr 1
  funext n
  rw [fourier_coe_apply, mul_comm]
  congr 1
  · unfold expTwoPiI
    congr 1
    simp [hx]
    ring
  · rw [Real.fourier_real_eq]
    unfold freqIntegral
    congr 1
    funext t
    rw [Circle.smul_def, Real.fourierChar_apply, hf0, pw, smul_eq_mul]
    unfold expTwoPiI
    congr 2
    push_cast
    ring
end RowPoisson
end GroundTheory.Heights₂.Heights.LeavesOrthogonalSum
