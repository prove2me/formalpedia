-- Prove2me | solution 1 for FiniteEnergyPlane.differentiableAt_of_differentiableAt_ccwLoop_comp
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-11T16:13:06.008638+00:00
-- url     : https://prove2.me/submissions/31664c62-a2a1-4660-bb66-22bb0f503aba

import Mathlib
import Definitions.hex_8d.hex_39.Def_FiniteEnergyPlane_Setting



namespace FiniteEnergyPlane

open Filter Topology
open scoped Real

theorem gblae_lift {L : ℝ → ℝ} {t : ℝ}
    (hL : ContinuousAt L t) (hd : DifferentiableAt ℝ (fun s => ccwLoop 1 (L s)) t) :
    DifferentiableAt ℝ L t := by
  have hprod : ∀ s, ccwLoop 1 (L s) * ccwLoop 1 (-L t) =
      Complex.exp (((2 * π * (L s - L t) : ℝ) : ℂ) * Complex.I) := by
    intro s
    simp only [ccwLoop, Complex.ofReal_one, one_mul]
    rw [← Complex.exp_add]
    congr 1
    push_cast; ring
  have hlog : ∀ s, |L s - L t| < 1 / 2 →
      L s = L t + (Complex.log (ccwLoop 1 (L s) * ccwLoop 1 (-L t))).im / (2 * π) := by
    intro s hs
    rw [hprod, Complex.log_exp]
    · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, mul_one, mul_zero, add_zero]
      field_simp; ring
    · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, mul_one, mul_zero, add_zero]
      have := (abs_lt.1 hs).1
      nlinarith [Real.pi_pos]
    · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, mul_one, mul_zero, add_zero]
      have := (abs_lt.1 hs).2
      nlinarith [Real.pi_pos]
  have hev : (fun s => L t + (Complex.log (ccwLoop 1 (L s) * ccwLoop 1 (-L t))).im / (2 * π))
      =ᶠ[𝓝 t] L := by
    have h1 : ∀ᶠ s in 𝓝 t, |L s - L t| < 1 / 2 := by
      have := hL.eventually (Metric.ball_mem_nhds (L t) (by norm_num : (0 : ℝ) < 1 / 2))
      filter_upwards [this] with s hs
      simpa [Metric.mem_ball, Real.dist_eq] using hs
    filter_upwards [h1] with s hs
    exact (hlog s hs).symm
  have h1 : ccwLoop 1 (L t) * ccwLoop 1 (-L t) = 1 := by
    rw [hprod]; simp
  have hslit : ccwLoop 1 (L t) * ccwLoop 1 (-L t) ∈ Complex.slitPlane := by
    rw [h1]; exact Complex.one_mem_slitPlane
  have hdiff : DifferentiableAt ℝ
      (fun s => L t + (Complex.log (ccwLoop 1 (L s) * ccwLoop 1 (-L t))).im / (2 * π)) t := by
    have hg : DifferentiableAt ℝ (fun s => ccwLoop 1 (L s) * ccwLoop 1 (-L t)) t :=
      hd.mul_const _
    have hl : DifferentiableAt ℝ (fun s => Complex.log (ccwLoop 1 (L s) * ccwLoop 1 (-L t))) t :=
      (hg.hasDerivAt.clog_real hslit).differentiableAt
    have him : DifferentiableAt ℝ
        (fun s => (Complex.log (ccwLoop 1 (L s) * ccwLoop 1 (-L t))).im) t :=
      Complex.imCLM.differentiableAt.comp t hl
    exact (him.div_const _).const_add _
  exact hdiff.congr_of_eventuallyEq hev.symm

end FiniteEnergyPlane

open FiniteEnergyPlane

theorem solution {L : ℝ → ℝ} {t : ℝ}
    (hL : ContinuousAt L t) (hd : DifferentiableAt ℝ (fun s => ccwLoop 1 (L s)) t) :
    DifferentiableAt ℝ L t :=
  gblae_lift hL hd
