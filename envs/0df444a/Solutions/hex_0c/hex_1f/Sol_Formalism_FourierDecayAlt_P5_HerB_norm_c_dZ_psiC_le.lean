-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P5.HerB.norm_c_dZ_psiC_le
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T07:56:16.18543+00:00
-- url     : https://prove2.me/submissions/8861144b-203e-4d9a-bc96-36bb28a85aee

import Definitions.hex_3e.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormCDZPsiCLe
import Definitions.hex_37.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ZeroNotMemTsupportPsiL
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open Matrix MeasureTheory Filter
open scoped ComplexConjugate ContDiff Topology
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerB

namespace Aux
theorem one_near (n : ℕ) (c : ℂ) (hc : c ≠ 0) (h : |Real.log ‖c‖| < (n : ℝ) + 1) : psiL n =ᶠ[𝓝 c] fun _ => 1 := by
  have hn : (0:ℝ) < (n:ℝ) + 1 := by positivity
  have hcont : ContinuousAt (fun x : ℂ => |Real.log ‖x‖|) c :=
    (continuous_norm.continuousAt.log (norm_ne_zero_iff.2 hc)).abs
  filter_upwards [isOpen_ne.mem_nhds hc, hcont.preimage_mem_nhds (isOpen_Iio.mem_nhds h)] with x hx hx2
  unfold HerB.psiL
  rw [if_neg hx]
  refine HerB.bumpR.one_of_mem_closedBall ?_
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_div, abs_of_pos hn]
  show _ ≤ (1:ℝ)
  rw [div_le_one hn]
  exact le_of_lt hx2

theorem loc (n : ℕ) (c : ℂ) (hc : c ≠ 0) : psiL n =ᶠ[𝓝 c] fun x => bumpR (Real.log ‖x‖ / ((n : ℝ) + 1)) := by
  filter_upwards [isOpen_ne.mem_nhds hc] with x hx
  unfold HerB.psiL
  rw [if_neg hx]

theorem zero_near (n : ℕ) : psiL n =ᶠ[𝓝 (0:ℂ)] fun _ => 0 := by
  have hn : (0:ℝ) < (n:ℝ) + 1 := by positivity
  filter_upwards [Metric.ball_mem_nhds (0:ℂ) (Real.exp_pos (-(2 * ((n:ℝ)+1))))] with x hx
  unfold HerB.psiL
  split_ifs with h
  · rfl
  refine HerB.bumpR.zero_of_le_dist ?_
  rw [Metric.mem_ball, dist_zero_right] at hx
  have h1 : Real.log ‖x‖ < -(2 * ((n:ℝ)+1)) := by
    have := Real.log_lt_log (norm_pos_iff.2 h) hx
    rwa [Real.log_exp] at this
  have h2 : Real.log ‖x‖ / ((n:ℝ)+1) ≤ -2 := by
    rw [div_le_iff₀ hn]; linarith
  rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
  show (2:ℝ) ≤ _
  linarith

theorem smooth (n : ℕ) : ContDiff ℝ ∞ (psiC n) := by
  refine contDiff_iff_contDiffAt.2 (fun c => ?_)
  have key : ContDiffAt ℝ ∞ (psiL n) c := by
    by_cases hc : c = 0
    · subst hc
      exact (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq (zero_near n)
    · have h : ContDiffAt ℝ ∞ (fun x : ℂ => bumpR (Real.log ‖x‖ / ((n : ℝ) + 1))) c := by
        have hl : ContDiffAt ℝ ∞ (fun x : ℂ => Real.log ‖x‖ / ((n : ℝ) + 1)) c :=
          ((contDiffAt_id.norm ℝ hc).log (norm_ne_zero_iff.2 hc)).div_const _
        exact HerB.bumpR.contDiff.contDiffAt.comp c hl
      exact h.congr_of_eventuallyEq (loc n c hc)
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp c key

theorem der (n : ℕ) (c : ℂ) (hc : c ≠ 0) : ∃ L : ℂ →L[ℝ] ℂ, HasFDerivAt (psiC n) L c ∧
    ∀ v, L v = ((deriv bumpR (Real.log ‖c‖ / ((n : ℝ) + 1)) * ((c.re * v.re + c.im * v.im) / ‖c‖ ^ 2) / ((n:ℝ)+1) : ℝ) : ℂ) := by
  have hnc : ‖c‖ ≠ 0 := norm_ne_zero_iff.2 hc
  have h1 : HasFDerivAt (fun w : ℂ => w.re * w.re + w.im * w.im)
      ((c.re • Complex.reCLM + c.re • Complex.reCLM) + (c.im • Complex.imCLM + c.im • Complex.imCLM)) c :=
    ((Complex.reCLM.hasFDerivAt.mul Complex.reCLM.hasFDerivAt)).add
      (Complex.imCLM.hasFDerivAt.mul Complex.imCLM.hasFDerivAt)
  have e2 : c.re * c.re + c.im * c.im = ‖c‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hne : c.re * c.re + c.im * c.im ≠ 0 := by rw [e2]; exact pow_ne_zero _ hnc
  have h2 := (h1.log hne).const_mul ((1/2 : ℝ) / ((n:ℝ)+1))
  have e : (fun w : ℂ => ((1/2 : ℝ) / ((n:ℝ)+1)) * Real.log (w.re * w.re + w.im * w.im))
      = fun w => Real.log ‖w‖ / ((n:ℝ)+1) := by
    funext w
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, Real.log_pow]
    push_cast; ring
  rw [e] at h2
  have hb : HasDerivAt bumpR (deriv bumpR (Real.log ‖c‖ / ((n : ℝ) + 1))) (Real.log ‖c‖ / ((n : ℝ) + 1)) :=
    ((HerB.bumpR.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
  have h3 := hb.comp_hasFDerivAt c h2
  have h4 := Complex.ofRealCLM.hasFDerivAt.comp c h3
  have ev : psiC n =ᶠ[𝓝 c] fun x => ((bumpR (Real.log ‖x‖ / ((n : ℝ) + 1)) : ℝ) : ℂ) := by
    filter_upwards [loc n c hc] with x hx
    unfold HerB.psiC; rw [hx]
  refine ⟨_, h4.congr_of_eventuallyEq ev, fun v => ?_⟩
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
    Complex.ofRealCLM_apply, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul]
  congr 1
  rw [e2]
  have : ((n:ℝ)+1) ≠ 0 := by positivity
  field_simp
  ring
end Aux
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerB
theorem _root_.solution {C : ℝ} (hC : ∀ t, ‖deriv bumpR t‖ ≤ C) (n : ℕ) (c : ℂ) :
    ‖c * NF.dZ (psiC n) c‖ ≤ C  := by
  have hC0 : 0 ≤ C := le_trans (norm_nonneg _) (hC 0)
  by_cases hc : c = 0
  · rw [hc, zero_mul, norm_zero]; exact hC0
  obtain ⟨L, hL, hv⟩ := Aux.der n c hc
  have hn : (0:ℝ) < (n:ℝ) + 1 := by positivity
  have hnc : ‖c‖ ≠ 0 := norm_ne_zero_iff.2 hc
  set b := deriv Formalism.FourierDecayAlt.P5.HerB.bumpR (Real.log ‖c‖ / ((n : ℝ) + 1)) with hb
  have key : c * Formalism.FourierDecayAlt.NF.dZ (Formalism.FourierDecayAlt.P5.HerB.psiC n) c = ((b / (2 * ((n:ℝ)+1)) : ℝ) : ℂ) := by
    unfold Formalism.FourierDecayAlt.NF.dZ
    rw [hL.fderiv, hv, hv]
    simp only [Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]
    have hsq : (c.re : ℂ) * c.re + (c.im : ℂ) * c.im = (‖c‖ : ℂ) ^ 2 := by
      have : c.re * c.re + c.im * c.im = ‖c‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      exact_mod_cast this
    have hz : c = (c.re : ℂ) + (c.im : ℂ) * Complex.I := (Complex.re_add_im _).symm
    have h1 : (‖c‖ : ℂ) ≠ 0 := by exact_mod_cast hnc
    have h2 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast hn.ne'
    generalize c.re = a at *
    generalize c.im = d at *
    generalize ‖c‖ = N at *
    push_cast
    rw [hz]
    field_simp
    linear_combination (b : ℂ) * hsq - (b : ℂ) * (d : ℂ) ^ 2 * Complex.I_sq
  rw [key, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 * ((n:ℝ)+1))]
  rw [div_le_iff₀ (by positivity)]
  have h1 : |b| ≤ C := by rw [← Real.norm_eq_abs]; exact hC _
  have h2 : (1:ℝ) ≤ 2 * ((n:ℝ)+1) := by
    have : (0:ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  exact h1.trans (le_mul_of_one_le_right hC0 h2)

