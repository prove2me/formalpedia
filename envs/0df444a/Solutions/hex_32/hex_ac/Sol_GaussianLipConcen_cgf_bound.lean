-- Prove2me | solution 1 for GaussianLipConcen.cgf_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:00:09.178046+00:00
-- url     : https://prove2.me/submissions/a97cd54b-5048-4038-8a05-e8ba07937efa

import Definitions.hex_ab.hex_83.Def_SLT_GaussianLSI_TensorizedGLSI
import Definitions.hex_f8.hex_30.Def_SLT_LipschitzProperty
import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Definitions.hex_49.hex_3f.Def_SLT_GaussianSobolevDense_LipschitzMollification
import Definitions.hex_88.hex_db.Def_SLT_GaussianLipConcen
import Theorems.hex_6a.hex_86.Thm_GaussianLipConcen_lipschitz_exp_integrable
import Theorems.hex_28.hex_83.Thm_GaussianLipConcen_ratio_bound_gronwall
import Theorems.hex_2e.hex_d1.Thm_GaussianLipConcen_entropy_bound_exp_scaled
import Theorems.hex_34.hex_1d.Thm_BernoulliLSI_jensenGap_self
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
set_option maxHeartbeats 600000
namespace GaussianLipConcen
theorem _root_.solution {f : (Fin n → ℝ) → ℝ} {σ L_lip : ℝ}
    (hσ : 0 < σ)
    (hf_lip : LipschitzWith (Real.toNNReal L_lip) f)
    (hL_lip : 0 < L_lip)
    (hf_C1 : ContDiff ℝ 1 f)
    (h_grad_bound : ∀ x, GaussianLSI.gradNormSq n f x ≤ σ^2)
    (hf_int : Integrable f (stdGaussianPi n))
    (t : ℝ) :
    cgf (fun x => f x - ∫ y, f y ∂(stdGaussianPi n))
        (stdGaussianPi n) t ≤ t^2 * σ^2 / 2 := by
  let μ := stdGaussianPi n
  let f_c := fun x => f x - ∫ y, f y ∂μ
  let g := fun x => exp (t / 2 * f_c x)
  have h_grad_g : ∀ x, GaussianLSI.gradNormSq n g x = (t/2)^2 * GaussianLSI.gradNormSq n f x * (g x)^2 := by
    intro x
    unfold GaussianLSI.gradNormSq GaussianLSI.partialDeriv g
    have h_deriv : ∀ i, fderiv ℝ (fun x => exp (t / 2 * f_c x)) x (Pi.single i 1) =
        (t / 2) * fderiv ℝ f x (Pi.single i 1) * exp (t / 2 * f_c x) := by
      intro i
      have hf_diff : DifferentiableAt ℝ f x := hf_C1.differentiable (by norm_num) x
      have hfc_diff : DifferentiableAt ℝ f_c x := by
        apply DifferentiableAt.sub hf_diff
        exact differentiableAt_const _
      have h_fc_fderiv : fderiv ℝ f_c x = fderiv ℝ f x := fderiv_sub_const _
      have hg_diff : DifferentiableAt ℝ (fun y => t / 2 * f_c y) x := hfc_diff.const_mul (t / 2)
      calc (fderiv ℝ (fun x => exp (t / 2 * f_c x)) x) (Pi.single i 1)
          = (exp (t / 2 * f_c x) • fderiv ℝ (fun y => t / 2 * f_c y) x) (Pi.single i 1) := by
            rw [fderiv_exp hg_diff]
        _ = exp (t / 2 * f_c x) * (fderiv ℝ (fun y => t / 2 * f_c y) x) (Pi.single i 1) := by
            simp only [smul_apply, smul_eq_mul]
        _ = exp (t / 2 * f_c x) * ((t / 2) • fderiv ℝ f_c x) (Pi.single i 1) := by
            rw [fderiv_const_mul hfc_diff]
        _ = exp (t / 2 * f_c x) * ((t / 2) * (fderiv ℝ f_c x) (Pi.single i 1)) := by
            simp only [smul_apply, smul_eq_mul]
        _ = exp (t / 2 * f_c x) * ((t / 2) * (fderiv ℝ f x) (Pi.single i 1)) := by
            rw [h_fc_fderiv]
        _ = t / 2 * (fderiv ℝ f x) (Pi.single i 1) * exp (t / 2 * f_c x) := by ring
    conv_lhs =>
      arg 2
      ext i
      rw [h_deriv i, mul_pow, mul_pow]
    simp only [mul_comm ((t/2)^2), mul_assoc]
    rw [← Finset.sum_mul]
  have h_grad_g_bound : ∀ x, GaussianLSI.gradNormSq n g x ≤ (t/2)^2 * σ^2 * (g x)^2 := by
    intro x
    rw [h_grad_g x]
    have h_bound := h_grad_bound x
    have h_gsq_pos : 0 ≤ (g x)^2 := sq_nonneg _
    have h_t2_pos : 0 ≤ (t/2)^2 := sq_nonneg _
    have h1 : (t/2)^2 * GaussianLSI.gradNormSq n f x ≤ (t/2)^2 * σ^2 :=
      mul_le_mul_of_nonneg_left h_bound h_t2_pos
    calc (t/2)^2 * GaussianLSI.gradNormSq n f x * (g x)^2
        = ((t/2)^2 * GaussianLSI.gradNormSq n f x) * (g x)^2 := by ring
      _ ≤ ((t/2)^2 * σ^2) * (g x)^2 := mul_le_mul_of_nonneg_right h1 h_gsq_pos
      _ = (t/2)^2 * σ^2 * (g x)^2 := by ring
  have h_entropy_bound : LogSobolev.entropy μ (fun x => exp (t * f_c x)) ≤
      (t^2 * σ^2 / 2) * ∫ x, exp (t * f_c x) ∂μ :=
    entropy_bound_exp_scaled hσ hf_lip hL_lip hf_C1 h_grad_bound t
  haveI : IsProbabilityMeasure μ := stdGaussianPi_isProbabilityMeasure
  have h_exp_int : Integrable (fun x => exp (t * f_c x)) μ :=
    lipschitz_exp_integrable (le_of_lt hL_lip) hf_lip t
  have h_mgf_def : mgf f_c μ t = ∫ x, exp (t * f_c x) ∂μ := by simp only [mgf, mul_comm t]
  have hf_c_centered : ∫ x, f_c x ∂μ = 0 := by
    have hμ : μ = stdGaussianPi n := rfl
    simp only [f_c, hμ]
    rw [integral_sub hf_int (integrable_const _)]
    simp only [integral_const, MeasureTheory.probReal_univ, smul_eq_mul, one_mul, sub_self]
  have h_mgf_pos : 0 < mgf f_c μ t := by rw [h_mgf_def]; apply integral_exp_pos h_exp_int
  have h_entropy_def : LogSobolev.entropy μ (fun x => exp (t * f_c x)) =
      ∫ x, exp (t * f_c x) * (t * f_c x) ∂μ - (mgf f_c μ t) * log (mgf f_c μ t) := by
    simp only [LogSobolev.entropy, h_mgf_def, log_exp, mul_comm t]
  have h_bound := h_entropy_bound
  rw [h_entropy_def] at h_bound
  by_cases ht : t = 0
  · subst ht; simp [cgf_zero]
  unfold cgf
  rw [h_mgf_def]
  have h_intExpSet : integrableExpSet f_c μ = Set.univ := by
    ext s
    simp only [integrableExpSet, Set.mem_setOf_eq, Set.mem_univ, iff_true]
    exact lipschitz_exp_integrable (le_of_lt hL_lip) hf_lip s

  have h_in_interior : ∀ s, s ∈ interior (integrableExpSet f_c μ) := by
    intro s; rw [h_intExpSet, interior_univ]; exact Set.mem_univ s
  have h_deriv_cgf : ∀ s, deriv (cgf f_c μ) s =
      (∫ x, f_c x * exp (s * f_c x) ∂μ) / (mgf f_c μ s) := by
    intro s; convert deriv_cgf (h_in_interior s) using 2
  have h_herbst_identity : ∀ s, LogSobolev.entropy μ (fun x => exp (s * f_c x)) =
      (mgf f_c μ s) * (s * deriv (cgf f_c μ) s - cgf f_c μ s) := by
    intro s
    simp only [LogSobolev.entropy]
    have h_mgf_s : mgf f_c μ s = ∫ x, exp (s * f_c x) ∂μ := by simp [mgf, mul_comm s]
    have h_cgf_s : cgf f_c μ s = log (mgf f_c μ s) := by simp [cgf]
    rw [h_deriv_cgf s, h_mgf_s, h_cgf_s]
    have h_mgf_pos_s : 0 < ∫ x, exp (s * f_c x) ∂μ := by
      apply integral_exp_pos
      exact lipschitz_exp_integrable (le_of_lt hL_lip) hf_lip s
    field_simp
    have h_log_eq : ∀ x, exp (s * f_c x) * log (exp (s * f_c x)) = exp (s * f_c x) * (s * f_c x) := by
      intro x; rw [log_exp]
    simp_rw [h_log_eq]
    rw [← h_mgf_s]
    congr 1
    have h_eq : ∫ x, exp (s * f_c x) * (s * f_c x) ∂μ = s * ∫ x, f_c x * exp (s * f_c x) ∂μ := by
      conv_lhs => arg 2; ext x; rw [show exp (s * f_c x) * (s * f_c x) = s * (f_c x * exp (s * f_c x)) by ring]
      exact MeasureTheory.integral_const_mul s _
    exact h_eq
  have h_diff_ineq : ∀ s, s * deriv (cgf f_c μ) s - cgf f_c μ s ≤ s^2 * σ^2 / 2 := by
    intro s
    have h_ent_s : LogSobolev.entropy μ (fun x => exp (s * f_c x)) ≤
        s^2 * σ^2 / 2 * ∫ x, exp (s * f_c x) ∂μ :=
      entropy_bound_exp_scaled hσ hf_lip hL_lip hf_C1 h_grad_bound s
    rw [h_herbst_identity s] at h_ent_s
    have h_mgf_eq_s : mgf f_c μ s = ∫ x, exp (s * f_c x) ∂μ := by simp [mgf, mul_comm s]
    rw [h_mgf_eq_s] at h_ent_s
    have h_int_pos : 0 < ∫ x, exp (s * f_c x) ∂μ := by
      apply integral_exp_pos
      exact lipschitz_exp_integrable (le_of_lt hL_lip) hf_lip s
    calc s * deriv (cgf f_c μ) s - cgf f_c μ s
        = (∫ x, exp (s * f_c x) ∂μ)⁻¹ * ((∫ x, exp (s * f_c x) ∂μ) *
            (s * deriv (cgf f_c μ) s - cgf f_c μ s)) := by
          field_simp
      _ ≤ (∫ x, exp (s * f_c x) ∂μ)⁻¹ * (s^2 * σ^2 / 2 * ∫ x, exp (s * f_c x) ∂μ) := by
          apply mul_le_mul_of_nonneg_left h_ent_s
          exact inv_nonneg.mpr (le_of_lt h_int_pos)
      _ = s^2 * σ^2 / 2 := by field_simp
  have h_cgf_zero : cgf f_c μ 0 = 0 := cgf_zero
  have h_deriv_cgf_zero : deriv (cgf f_c μ) 0 = 0 := by
    have h := deriv_cgf_zero (h_in_interior 0)
    rw [h, hf_c_centered]; simp only [MeasureTheory.probReal_univ, div_one]
  calc log (∫ x, exp (t * f_c x) ∂μ) = cgf f_c μ t := by simp [cgf, mgf, mul_comm t]
    _ ≤ t^2 * σ^2 / 2 := by
        by_cases ht_zero : t = 0
        · simp [ht_zero, h_cgf_zero]
        · by_cases ht_pos : 0 < t
          · have h_phi_bound : cgf f_c μ t - t^2 * σ^2 / 2 ≤ 0 := by
              let φ := fun s => cgf f_c μ s - s^2 * σ^2 / 2
              have hφ_zero : φ 0 = 0 := by simp [φ, h_cgf_zero]
              have h_phi_diff : ∀ x, DifferentiableAt ℝ φ x := by
                intro x
                apply DifferentiableAt.sub
                · exact (analyticAt_cgf (h_in_interior x)).differentiableAt
                · apply DifferentiableAt.div_const
                  apply DifferentiableAt.mul_const
                  exact differentiableAt_pow 2
              have h_deriv_phi_zero : deriv φ 0 = 0 := by
                have h1 : deriv φ 0 = deriv (cgf f_c μ) 0 - deriv (fun s => s^2 * σ^2 / 2) 0 := by
                  apply deriv_sub
                  · exact (analyticAt_cgf (h_in_interior 0)).differentiableAt
                  · apply DifferentiableAt.div_const
                    apply DifferentiableAt.mul_const
                    exact differentiableAt_pow 2
                rw [h1, h_deriv_cgf_zero]
                simp only [deriv_div_const]
                norm_num
              have h_diff_ineq_phi : ∀ s, s ≠ 0 → s * deriv φ s - φ s ≤ 0 := by
                intro s hs
                simp only [φ]
                have hcgf_diff : DifferentiableAt ℝ (cgf f_c μ) s :=
                  (analyticAt_cgf (h_in_interior s)).differentiableAt
                have hpoly_diff : DifferentiableAt ℝ (fun s => s^2 * σ^2 / 2) s := by
                  apply DifferentiableAt.div_const
                  apply DifferentiableAt.mul_const
                  exact differentiableAt_pow 2
                have h1 : deriv (fun s => cgf f_c μ s - s^2 * σ^2 / 2) s =
                    deriv (cgf f_c μ) s - s * σ^2 := by
                  have h_fn_eq : (fun s => cgf f_c μ s - s^2 * σ^2 / 2) =
                      (cgf f_c μ) - (fun s => s^2 * σ^2 / 2) := rfl
                  rw [h_fn_eq, deriv_sub hcgf_diff hpoly_diff, deriv_div_const, deriv_mul_const]
                  · have hd : deriv (fun s => s^2) s = 2 * s := by
                      have := (hasDerivAt_pow 2 s).deriv
                      simp only [Nat.cast_ofNat] at this
                      convert this using 2
                      ring
                    rw [hd]
                    ring
                  · exact differentiableAt_pow 2
                rw [h1]
                have h2 := h_diff_ineq s
                linarith
              have h_ratio_decreasing : φ t / t ≤ 0 :=
                ratio_bound_gronwall φ t ht_pos hφ_zero h_deriv_phi_zero h_phi_diff h_diff_ineq_phi
              have h_final : φ t ≤ 0 := by
                rw [div_nonpos_iff] at h_ratio_decreasing
                rcases h_ratio_decreasing with ⟨_, ht_le⟩ | ⟨h_phi_le, _⟩
                · linarith
                · exact h_phi_le
              exact h_final
            linarith
          · push Not at ht_pos
            have ht_neg : t < 0 := lt_of_le_of_ne ht_pos ht_zero
            have hmt_pos : 0 < -t := neg_pos.mpr ht_neg
            let ψ := fun s => cgf f_c μ (-s) - s^2 * σ^2 / 2
            have hψ_zero : ψ 0 = 0 := by simp [ψ, h_cgf_zero]
            have hψ_deriv_zero : deriv ψ 0 = 0 := by
              simp only [ψ]
              have hcgf_diff : DifferentiableAt ℝ (cgf f_c μ) 0 :=
                (analyticAt_cgf (h_in_interior 0)).differentiableAt
              have h_comp_diff : DifferentiableAt ℝ (fun s => cgf f_c μ (-s)) 0 := by
                apply DifferentiableAt.comp (g := cgf f_c μ) (f := fun x => -x)
                · simp only [neg_zero]; exact hcgf_diff
                · exact differentiableAt_neg_iff.mpr differentiableAt_id
              have hda1 : HasDerivAt (fun s => cgf f_c μ (-s)) 0 0 := by
                have h := h_comp_diff.hasDerivAt
                rw [deriv_comp_neg (cgf f_c μ) 0] at h
                simp only [neg_zero, h_deriv_cgf_zero, neg_zero] at h
                exact h
              have hda2 : HasDerivAt (fun s : ℝ => s^2 * σ^2 / 2) 0 0 := by
                have hp : HasDerivAt (fun s : ℝ => s^2) 0 (0 : ℝ) := by
                  simpa using (hasDerivAt_pow 2 (0 : ℝ))
                have h := (hp.mul_const (σ^2)).div_const 2
                simpa using h
              have := hda1.sub hda2
              simp only [sub_zero] at this
              exact this.deriv
            -- ψ satisfies the differential inequality s*ψ'(s) - ψ(s) ≤ 0 for s ≠ 0
            have h_diff_ineq_ψ : ∀ s, s ≠ 0 → s * deriv ψ s - ψ s ≤ 0 := by
              intro s hs
              simp only [ψ]
              have hcgf_diff : DifferentiableAt ℝ (cgf f_c μ) (-s) :=
                (analyticAt_cgf (h_in_interior (-s))).differentiableAt
              have h_comp_diff : DifferentiableAt ℝ (fun s => cgf f_c μ (-s)) s := by
                apply DifferentiableAt.comp (g := cgf f_c μ) (f := fun x => -x)
                · exact hcgf_diff
                · exact differentiableAt_neg_iff.mpr differentiableAt_id
              have h1 : deriv (fun s => cgf f_c μ (-s) - s^2 * σ^2 / 2) s =
                  -deriv (cgf f_c μ) (-s) - s * σ^2 := by
                have hda : HasDerivAt (fun s => cgf f_c μ (-s) - s^2 * σ^2 / 2)
                    (-deriv (cgf f_c μ) (-s) - s * σ^2) s := by
                  have hda1 : HasDerivAt (fun s => cgf f_c μ (-s)) (-deriv (cgf f_c μ) (-s)) s := by
                    have := h_comp_diff.hasDerivAt
                    rw [deriv_comp_neg (cgf f_c μ) s] at this
                    exact this
                  have hda2 : HasDerivAt (fun s => s^2 * σ^2 / 2) (s * σ^2) s := by
                    have hp : HasDerivAt (fun s => s^2) (2 * s) s := by
                      simpa [pow_one, Nat.cast_ofNat] using (hasDerivAt_pow 2 s)
                    have h := (hp.mul_const (σ^2)).div_const 2
                    simpa [mul_assoc] using h
                  exact hda1.sub hda2
                exact hda.deriv
              rw [h1]
              -- Using the original differential inequality at -s
              have h2 := h_diff_ineq (-s)
              -- h2: (-s) * deriv (cgf f_c μ) (-s) - cgf f_c μ (-s) ≤ (-s)² σ² / 2 = s² σ² / 2
              calc s * (-deriv (cgf f_c μ) (-s) - s * σ^2) - (cgf f_c μ (-s) - s^2 * σ^2 / 2)
                  = ((-s) * deriv (cgf f_c μ) (-s) - cgf f_c μ (-s)) - s^2 * σ^2 / 2 := by ring
                _ ≤ (s^2 * σ^2 / 2) - s^2 * σ^2 / 2 := by linarith [h2]
                _ = 0 := by ring
            -- ψ is differentiable
            have hψ_diff : ∀ x, DifferentiableAt ℝ ψ x := by
              intro x
              simp only [ψ]
              apply DifferentiableAt.sub
              · apply DifferentiableAt.comp (g := cgf f_c μ) (f := fun s => -s)
                · exact (analyticAt_cgf (h_in_interior (-x))).differentiableAt
                · exact differentiableAt_neg_iff.mpr differentiableAt_id
              · exact ((differentiableAt_pow 2).mul_const (σ^2)).div_const 2
            -- Apply the Grönwall helper lemma to ψ on (0, -t)
            have h_ratio_decreasing_ψ : ψ (-t) / (-t) ≤ 0 :=
              ratio_bound_gronwall ψ (-t) hmt_pos hψ_zero hψ_deriv_zero hψ_diff h_diff_ineq_ψ
            -- Convert ratio bound to direct bound
            -- ψ (-t) = cgf f_c μ t - t² σ²/2 and ψ (-t) / (-t) ≤ 0 with -t > 0
            have h_phi_t : cgf f_c μ t - t^2 * σ^2 / 2 ≤ 0 := by
              have h := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hmt_pos) h_ratio_decreasing_ψ
              have h' : (-t) * (ψ (-t) / (-t)) = ψ (-t) := mul_div_cancel₀ _ (ne_of_gt hmt_pos)
              have h_eq1 : cgf f_c μ t = cgf f_c μ (-(-t)) := by rw [neg_neg]
              have h_eq2 : t^2 = (-t)^2 := by rw [neg_sq]
              rw [h_eq1, h_eq2]
              show ψ (-t) ≤ 0
              rw [← h']
              exact h
            exact sub_nonpos.mp h_phi_t
end GaussianLipConcen
