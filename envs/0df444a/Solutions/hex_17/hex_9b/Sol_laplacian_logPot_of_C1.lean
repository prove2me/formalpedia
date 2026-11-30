-- Prove2me | solution 1 for laplacian_logPot_of_C1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:10:05.425993+00:00
-- url     : https://prove2.me/submissions/06e11c51-3f8b-462c-a312-67a88914d699

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_92.hex_cb.Thm_BddSupp_integrable_gradKer
public import Theorems.hex_a3.hex_d9.Thm_BddSupp_hasFDerivAt_logPot
public import Theorems.hex_3a.hex_6b.Thm_BddSupp_contDiff_logPot
public import Theorems.hex_6e.hex_d1.Thm_integral_fderiv_div_norm_sq
public import Theorems.hex_b8.hex_1d.Thm_clm_apply_eq_re_im
public import Theorems.hex_43.hex_da.Thm_bddSupp_of_continuous
public import Theorems.hex_72.hex_bd.Thm_continuous_dirDeriv
public import Theorems.hex_81.hex_d7.Thm_hasCompactSupport_dirDeriv
public import Theorems.hex_08.hex_d1.Thm_hasFDerivAt_logPot_of_C1
public import Theorems.hex_a1.hex_b2.Thm_laplacian_eq_fderiv_fderiv_real
public import Theorems.hex_7b.hex_69.Thm_gradKer_apply
public import Theorems.hex_d0.hex_51.Thm_BddSupp_gradPot_apply

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped InnerProductSpace
variable {h : ℂ → ℝ}
theorem _root_.solution (hh : ContDiff ℝ 1 h) (hc : HasCompactSupport h) :
    ContDiff ℝ 2 (logPot h) ∧ ∀ w, Laplacian.laplacian (logPot h) w = 2 * π * h w := by
  obtain ⟨M1, ρ1, hb1⟩ := bddSupp_of_continuous (continuous_dirDeriv hh 1)
    (hasCompactSupport_dirDeriv hc 1)
  obtain ⟨M2, ρ2, hb2⟩ := bddSupp_of_continuous (continuous_dirDeriv hh Complex.I)
    (hasCompactSupport_dirDeriv hc Complex.I)
  set a := logPot (dirDeriv h 1)
  set b := logPot (dirDeriv h Complex.I)
  set L : ℂ → ℂ →L[ℝ] ℝ := fun w => a w • Complex.reCLM + b w • Complex.imCLM
  have hL : ∀ w, HasFDerivAt (logPot h) (L w) w := hasFDerivAt_logPot_of_C1 hh hc
  have hfd : fderiv ℝ (logPot h) = L := funext fun w => (hL w).fderiv
  have hLd : ∀ w, HasFDerivAt L ((gradPot (dirDeriv h 1) w).smulRight Complex.reCLM +
      (gradPot (dirDeriv h Complex.I) w).smulRight Complex.imCLM) w := fun w =>
    ((hb1.hasFDerivAt_logPot w).smul_const Complex.reCLM).add
      ((hb2.hasFDerivAt_logPot w).smul_const Complex.imCLM)
  refine ⟨?_, fun w => ?_⟩
  · rw [show (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 by norm_num,
      contDiff_succ_iff_hasFDerivAt]
    exact ⟨L, (hb1.contDiff_logPot.smul contDiff_const).add
      (hb2.contDiff_logPot.smul contDiff_const), hL⟩
  · rw [laplacian_eq_fderiv_fderiv_real, hfd, (hLd w).fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.smul_apply,
      Complex.reCLM_apply, Complex.imCLM_apply, Complex.one_re, Complex.one_im, Complex.I_re,
      Complex.I_im, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
    rw [hb1.gradPot_apply, hb2.gradPot_apply, ← integral_add]
    · rw [← integral_fderiv_div_norm_sq hh hc w]
      congr 1
      funext η
      rw [gradKer_apply, gradKer_apply, clm_apply_eq_re_im (fderiv ℝ h η) (w - η)]
      simp only [dirDeriv, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
      ring
    · have := (hb1.integrable_gradKer w).apply_continuousLinearMap 1
      simpa using this
    · have := (hb2.integrable_gradKer w).apply_continuousLinearMap Complex.I
      simpa using this
