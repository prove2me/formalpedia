-- Prove2me | solution 1 for RollingProbeQN.Convex.lemma_D_11
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T16:24:11.132421+00:00
-- url     : https://prove2.me/submissions/f895d611-7a17-4457-a948-8c9c15457ac8

import Mathlib
import Definitions.hex_47.hex_44.Def_RollingProbeQN_Convex_hess

open RollingProbeQN.Convex

theorem solution {d : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ} {L₂ : ℝ}
    (hF : ContDiff ℝ 2 F)
    (hL : ∀ x y : EuclideanSpace ℝ (Fin d), ‖hess F x - hess F y‖ ≤ L₂ * ‖x - y‖)
    (y v : EuclideanSpace ℝ (Fin d)) (τ : ℝ) (hτ : 0 < τ) (hv : ‖v‖ = 1) :
    ‖τ⁻¹ • (gradient F (y + τ • v) - gradient F y) - hess F y v‖ ≤ L₂ * τ / 2 := by
  have hgrad : ContDiff ℝ 1 (gradient F) := by
    unfold gradient
    exact (InnerProductSpace.toDual ℝ _).symm.toContinuousLinearEquiv.contDiff.comp
      (hF.fderiv_right (m := 1) (by norm_num))
  let remainder (t : ℝ) := gradient F (y + t • v) - gradient F y - t • hess F y v
  let rate (t : ℝ) := (hess F (y + t • v) - hess F y) v
  have hderiv (t : ℝ) : HasDerivAt remainder (rate t) t := by
    have hline : HasDerivAt (fun s : ℝ => y + s • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add y
    have hgradient := (hgrad.differentiable (by norm_num) (y + t • v)).hasFDerivAt
    have hlinear : HasDerivAt (fun s : ℝ => s • hess F y v) (hess F y v) t := by
      simpa using (hasDerivAt_id t).smul_const (hess F y v)
    simpa only [remainder, rate, sub_apply, hess, Function.comp_apply, Pi.sub_def] using
      ((hgradient.comp_hasDerivAt t hline).sub_const (gradient F y)).sub hlinear
  have hbound (t : ℝ) (ht : 0 ≤ t) : ‖rate t‖ ≤ L₂ * t := calc
    ‖rate t‖ ≤ ‖hess F (y + t • v) - hess F y‖ * ‖v‖ :=
      (hess F (y + t • v) - hess F y).le_opNorm v
    _ ≤ L₂ * t := by
      rw [hv, mul_one]
      simpa [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht, hv] using hL (y + t • v) y
  have hrate : Continuous rate := by
    have hhess : Continuous (hess F) := (hgrad.fderiv_right (m := 0) (by norm_num)).continuous
    exact ((hhess.comp (continuous_const.add (continuous_id.smul continuous_const))).sub
      continuous_const).clm_apply continuous_const
  have hintegral : (∫ t in (0 : ℝ)..τ, rate t) = remainder τ := by
    simpa [remainder] using intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hderiv t) (hrate.intervalIntegrable 0 τ)
  have hrem : ‖remainder τ‖ ≤ L₂ * (τ ^ 2 / 2) := calc
    ‖remainder τ‖ ≤ ∫ t in (0 : ℝ)..τ, ‖rate t‖ := by
      rw [← hintegral]
      exact intervalIntegral.norm_integral_le_integral_norm hτ.le
    _ ≤ ∫ t in (0 : ℝ)..τ, L₂ * t :=
      intervalIntegral.integral_mono_on hτ.le (hrate.norm.intervalIntegrable 0 τ)
        ((continuous_const.mul continuous_id).intervalIntegrable 0 τ) (fun t ht => hbound t ht.1)
    _ = L₂ * (τ ^ 2 / 2) := by
      rw [intervalIntegral.integral_const_mul, integral_id]
      simp
  have hscale : τ⁻¹ • remainder τ =
      τ⁻¹ • (gradient F (y + τ • v) - gradient F y) - hess F y v := by
    change τ⁻¹ • (_ - τ • hess F y v) = _
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hτ.ne', one_smul]
  rw [← hscale, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hτ)]
  calc
    τ⁻¹ * ‖remainder τ‖ ≤ τ⁻¹ * (L₂ * (τ ^ 2 / 2)) :=
      mul_le_mul_of_nonneg_left hrem (inv_nonneg.mpr hτ.le)
    _ = L₂ * τ / 2 := by field_simp
