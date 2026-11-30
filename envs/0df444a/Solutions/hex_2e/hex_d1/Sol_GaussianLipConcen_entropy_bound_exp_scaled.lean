-- Prove2me | solution 1 for GaussianLipConcen.entropy_bound_exp_scaled
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:58:55.70803+00:00
-- url     : https://prove2.me/submissions/9a7ab4ca-3472-4497-a083-92080a47e7a3

import Definitions.hex_ab.hex_83.Def_SLT_GaussianLSI_TensorizedGLSI
import Definitions.hex_f8.hex_30.Def_SLT_LipschitzProperty
import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Definitions.hex_49.hex_3f.Def_SLT_GaussianSobolevDense_LipschitzMollification
import Definitions.hex_88.hex_db.Def_SLT_GaussianLipConcen
import Theorems.hex_6a.hex_86.Thm_GaussianLipConcen_lipschitz_exp_integrable
import Theorems.hex_34.hex_1d.Thm_BernoulliLSI_jensenGap_self
import Theorems.hex_9d.hex_4f.Thm_EfronSteinApp_CompactlySupportedSmooth_continuous
import Theorems.hex_ce.hex_ae.Thm_GaussianLSI_gaussian_logSobolev_W12_pi
import Theorems.hex_f9.hex_c2.Thm_GaussianPoincare_compactlySupportedSqMulLogToBCF_apply
import Theorems.hex_93.hex_bf.Thm_LogSobolev_gMinus_zero
import Theorems.hex_07.hex_13.Thm_LogSobolev_gPlus_zero
import Theorems.hex_a7.hex_bd.Thm_LogSobolev_logExtendedReal_zero
import Theorems.hex_4c.hex_34.Thm_LogSobolev_phi_zero
import Theorems.hex_5a.hex_34.Thm_LogSobolev_rothausDefect_zero
import Theorems.hex_87.hex_df.Thm_LogSobolev_sqrtTerm_zero
attribute [local simp] BernoulliLSI.jensenGap_self
attribute [local simp] GaussianPoincare.compactlySupportedSqMulLogToBCF_apply
attribute [local simp] LogSobolev.gMinus_zero
attribute [local simp] LogSobolev.gPlus_zero
attribute [local simp] LogSobolev.logExtendedReal_zero
attribute [local simp] LogSobolev.phi_zero
attribute [local simp] LogSobolev.rothausDefect_zero
attribute [local simp] LogSobolev.sqrtTerm_zero



set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Finset BigOperators Function GaussianMeasure GaussianSobolev
open scoped ENNReal
open GaussianLipConcen
variable {n : ℕ}
set_option maxHeartbeats 400000
namespace GaussianLipConcen
theorem _root_.solution {f : (Fin n → ℝ) → ℝ} {σ L_lip : ℝ}
    (_ : 0 < σ)
    (hf_lip : LipschitzWith (Real.toNNReal L_lip) f)
    (hL_lip : 0 < L_lip)
    (hf_C1 : ContDiff ℝ 1 f)
    (h_grad_bound : ∀ x, GaussianLSI.gradNormSq n f x ≤ σ^2)
    (s : ℝ) :
    LogSobolev.entropy (stdGaussianPi n)
      (fun x => exp (s * (f x - ∫ y, f y ∂(stdGaussianPi n)))) ≤
    (s^2 * σ^2 / 2) * ∫ x, exp (s * (f x - ∫ y, f y ∂(stdGaussianPi n)))
      ∂(stdGaussianPi n) := by
  let μ := stdGaussianPi n
  let f_c := fun x => f x - ∫ y, f y ∂μ
  -- Define g(x) = exp(s * f_c(x) / 2). Then g² = exp(s * f_c).
  let g := fun x => exp (s / 2 * f_c x)
  -- g² = exp(s * f_c)
  have h_gsq_eq : ∀ x, (g x)^2 = exp (s * f_c x) := by
    intro x; unfold g; rw [sq, ← exp_add]; congr 1; ring
  -- Gradient of g: |∇g|² = (s/2)² |∇f|² g²
  have h_grad_g : ∀ x, GaussianLSI.gradNormSq n g x = (s/2)^2 * GaussianLSI.gradNormSq n f x * (g x)^2 := by
    intro x
    unfold GaussianLSI.gradNormSq GaussianLSI.partialDeriv g
    have h_deriv : ∀ i, fderiv ℝ (fun x => exp (s / 2 * f_c x)) x (Pi.single i 1) =
        (s / 2) * fderiv ℝ f x (Pi.single i 1) * exp (s / 2 * f_c x) := by
      intro i
      have hf_diff : DifferentiableAt ℝ f x := hf_C1.differentiable (by norm_num) x
      have hfc_diff : DifferentiableAt ℝ f_c x := hf_diff.sub (differentiableAt_const _)
      have h_fc_fderiv : fderiv ℝ f_c x = fderiv ℝ f x := fderiv_sub_const _
      have hg_diff : DifferentiableAt ℝ (fun y => s / 2 * f_c y) x := hfc_diff.const_mul (s / 2)
      calc (fderiv ℝ (fun x => exp (s / 2 * f_c x)) x) (Pi.single i 1)
          = (exp (s / 2 * f_c x) • fderiv ℝ (fun y => s / 2 * f_c y) x) (Pi.single i 1) := by
            rw [fderiv_exp hg_diff]
        _ = exp (s / 2 * f_c x) * (fderiv ℝ (fun y => s / 2 * f_c y) x) (Pi.single i 1) := by
            simp only [smul_apply, smul_eq_mul]
        _ = exp (s / 2 * f_c x) * ((s / 2) • fderiv ℝ f_c x) (Pi.single i 1) := by
            rw [fderiv_const_mul hfc_diff]
        _ = exp (s / 2 * f_c x) * ((s / 2) * (fderiv ℝ f x) (Pi.single i 1)) := by
            simp only [smul_apply, smul_eq_mul, h_fc_fderiv]
        _ = s / 2 * (fderiv ℝ f x) (Pi.single i 1) * exp (s / 2 * f_c x) := by ring
    conv_lhs => arg 2; ext i; rw [h_deriv i, mul_pow, mul_pow]
    simp only [mul_comm ((s/2)^2), mul_assoc]
    rw [← Finset.sum_mul]
  -- Gradient bound: |∇g|² ≤ (s/2)² σ² g²
  have h_grad_g_bound : ∀ x, GaussianLSI.gradNormSq n g x ≤ (s/2)^2 * σ^2 * (g x)^2 := by
    intro x
    rw [h_grad_g x]
    have h_bound := h_grad_bound x
    have h1 : (s/2)^2 * GaussianLSI.gradNormSq n f x ≤ (s/2)^2 * σ^2 :=
      mul_le_mul_of_nonneg_left h_bound (sq_nonneg _)
    calc (s/2)^2 * GaussianLSI.gradNormSq n f x * (g x)^2
        = ((s/2)^2 * GaussianLSI.gradNormSq n f x) * (g x)^2 := by ring
      _ ≤ ((s/2)^2 * σ^2) * (g x)^2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      _ = (s/2)^2 * σ^2 * (g x)^2 := by ring
  -- The entropy bound: Ent[exp(s*f_c)] ≤ (s²σ²/2) E[exp(s*f_c)]
  conv_lhs => arg 2; ext x; rw [← h_gsq_eq x]
  conv_rhs => arg 2; arg 2; ext x; rw [← h_gsq_eq x]
  -- Bound integral of gradient
  have h_grad_int : ∫ x, GaussianLSI.gradNormSq n g x ∂μ ≤ (s/2)^2 * σ^2 * ∫ x, (g x)^2 ∂μ := by
    calc ∫ x, GaussianLSI.gradNormSq n g x ∂μ
        ≤ ∫ x, (s/2)^2 * σ^2 * (g x)^2 ∂μ := by
          apply integral_mono
          · -- Integrability of gradNormSq
            have h_dom_int : Integrable (fun x => (s/2)^2 * σ^2 * (g x)^2) μ := by
              apply Integrable.const_mul
              have h_exp_int := lipschitz_exp_integrable (le_of_lt hL_lip) hf_lip s
              convert h_exp_int using 1; ext x; exact h_gsq_eq x
            apply Integrable.mono' h_dom_int
            · apply Measurable.aestronglyMeasurable
              unfold GaussianLSI.gradNormSq
              apply Finset.measurable_sum
              intro i _
              apply Measurable.pow _ measurable_const
              unfold GaussianLSI.partialDeriv g
              have hg_C1 : ContDiff ℝ 1 g := ContDiff.exp (ContDiff.mul contDiff_const (hf_C1.sub contDiff_const))
              have hg_cont : Continuous (fderiv ℝ g) := (hg_C1.fderiv_right (m := 0) le_rfl).continuous
              have h_eval_cont : Continuous (fun L : (Fin n → ℝ) →L[ℝ] ℝ => L (Pi.single i 1)) :=
                ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1) |>.continuous
              exact (h_eval_cont.comp hg_cont).measurable
            · filter_upwards with x
              simp only [Real.norm_eq_abs]
              rw [abs_of_nonneg (Finset.sum_nonneg (fun i _ => sq_nonneg _))]
              exact h_grad_g_bound x
          · apply Integrable.const_mul
            have h_exp_int := lipschitz_exp_integrable (le_of_lt hL_lip) hf_lip s
            convert h_exp_int using 1; ext x; exact h_gsq_eq x
          · intro x; exact h_grad_g_bound x
      _ = (s/2)^2 * σ^2 * ∫ x, (g x)^2 ∂μ := by rw [integral_const_mul]
  -- Prepare LSI hypotheses for g
  have hg_C1 : ContDiff ℝ 1 g := ContDiff.exp (ContDiff.mul contDiff_const (hf_C1.sub contDiff_const))
  have hg_diff : Differentiable ℝ g := hg_C1.differentiable (by norm_num)
  have hg_grad_cont : ∀ i, Continuous (fun x => GaussianLSI.partialDeriv i g x) := by
    intro i
    unfold GaussianLSI.partialDeriv
    have hg_cont : Continuous (fderiv ℝ g) := (hg_C1.fderiv_right (m := 0) le_rfl).continuous
    exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1) |>.continuous).comp hg_cont
  have h_gsq_int : Integrable (fun x => (g x)^2) μ := by
    have h_exp_int := lipschitz_exp_integrable (le_of_lt hL_lip) hf_lip s
    convert h_exp_int using 1; ext x; exact h_gsq_eq x
  have hg_memLp : MemLp g 2 μ := (MeasureTheory.memLp_two_iff_integrable_sq hg_diff.continuous.aestronglyMeasurable).mpr h_gsq_int
  have hg_partial_memLp : ∀ i, MemLp (fun x => GaussianLSI.partialDeriv i g x) 2 μ := by
    intro i
    have h_bound : ∀ x, (GaussianLSI.partialDeriv i g x)^2 ≤ (s/2)^2 * σ^2 * (g x)^2 := fun x => by
      have h1 : (GaussianLSI.partialDeriv i g x)^2 ≤ GaussianLSI.gradNormSq n g x := by
        unfold GaussianLSI.gradNormSq
        exact Finset.single_le_sum (f := fun j => (GaussianLSI.partialDeriv j g x)^2)
          (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      calc (GaussianLSI.partialDeriv i g x)^2
          ≤ GaussianLSI.gradNormSq n g x := h1
        _ ≤ (s/2)^2 * σ^2 * (g x)^2 := h_grad_g_bound x
    have h_partial_int : Integrable (fun x => (GaussianLSI.partialDeriv i g x)^2) μ := by
      apply Integrable.mono' (h_gsq_int.const_mul _)
      · exact (hg_grad_cont i).measurable.pow_const 2 |>.aestronglyMeasurable
      · filter_upwards with x
        simp only [Real.norm_eq_abs]
        rw [abs_of_nonneg (sq_nonneg _)]
        exact h_bound x
    exact (MeasureTheory.memLp_two_iff_integrable_sq (hg_grad_cont i).aestronglyMeasurable).mpr h_partial_int
  have hg_W12 : GaussianLSI.MemW12GaussianPi n g μ := ⟨hg_memLp, hg_partial_memLp⟩
  -- Log-integrability: g² * log(g²) = exp(s * f_c) * (s * f_c)
  have hg_log_int : Integrable (fun x => (g x)^2 * log ((g x)^2)) μ := by
    have h_eq : ∀ x, (g x)^2 * log ((g x)^2) = exp (s * f_c x) * (s * f_c x) := by
      intro x; rw [h_gsq_eq x]; congr 1; rw [log_exp]
    simp_rw [h_eq]
    have h_eq' : (fun x => exp (s * f_c x) * (s * f_c x)) = fun x => s * (f_c x * exp (s * f_c x)) := by
      ext x; ring
    rw [h_eq']
    apply Integrable.const_mul
    have hfc_cont : Continuous f_c := hf_C1.continuous.sub continuous_const
    have h_abs_le_exp : ∀ y : ℝ, |y| ≤ exp |y| := fun y => by linarith [Real.add_one_le_exp |y|]
    have h_fc_bound : ∀ x, |f_c x * exp (s * f_c x)| ≤
        exp ((1 + s) * f_c x) + exp ((s - 1) * f_c x) := by
      intro x
      rw [abs_mul, abs_of_pos (exp_pos _)]
      have h := h_abs_le_exp (f_c x)
      by_cases hfc : f_c x ≥ 0
      · rw [abs_of_nonneg hfc]
        have h' : f_c x ≤ exp (f_c x) := by rw [abs_of_nonneg hfc] at h; exact h
        calc f_c x * exp (s * f_c x) ≤ exp (f_c x) * exp (s * f_c x) := by
              apply mul_le_mul_of_nonneg_right h' (exp_pos _).le
          _ = exp ((1 + s) * f_c x) := by rw [← exp_add]; ring_nf
          _ ≤ exp ((1 + s) * f_c x) + exp ((s - 1) * f_c x) := by linarith [exp_pos ((s - 1) * f_c x)]
      · push Not at hfc; rw [abs_of_neg hfc]
        have h' : -f_c x ≤ exp (-f_c x) := by rw [abs_of_neg hfc] at h; exact h
        calc (-f_c x) * exp (s * f_c x) ≤ exp (-f_c x) * exp (s * f_c x) := by
              apply mul_le_mul_of_nonneg_right h' (exp_pos _).le
          _ = exp ((s - 1) * f_c x) := by rw [← exp_add]; ring_nf
          _ ≤ exp ((1 + s) * f_c x) + exp ((s - 1) * f_c x) := by linarith [exp_pos ((1 + s) * f_c x)]
    have h_dom_int : Integrable (fun x => exp ((1 + s) * f_c x) + exp ((s - 1) * f_c x)) μ :=
      (lipschitz_exp_integrable (le_of_lt hL_lip) hf_lip (1 + s)).add
        (lipschitz_exp_integrable (le_of_lt hL_lip) hf_lip (s - 1))
    apply Integrable.mono' h_dom_int
    · exact hfc_cont.aestronglyMeasurable.mul (continuous_exp.comp (continuous_const.mul hfc_cont)).aestronglyMeasurable
    · filter_upwards with x; rw [Real.norm_eq_abs]; exact h_fc_bound x
  -- Apply LSI and chain inequalities
  have h_lsi := GaussianLSI.gaussian_logSobolev_W12_pi hg_W12 hg_diff hg_grad_cont hg_log_int
  calc LogSobolev.entropy μ (fun x => (g x)^2)
      ≤ 2 * ∫ x, GaussianLSI.gradNormSq n g x ∂μ := h_lsi
    _ ≤ 2 * ((s/2)^2 * σ^2 * ∫ x, (g x)^2 ∂μ) := by
        apply mul_le_mul_of_nonneg_left h_grad_int (by norm_num : (0 : ℝ) ≤ 2)
    _ = s^2 * σ^2 / 2 * ∫ x, (g x)^2 ∂μ := by ring
end GaussianLipConcen
