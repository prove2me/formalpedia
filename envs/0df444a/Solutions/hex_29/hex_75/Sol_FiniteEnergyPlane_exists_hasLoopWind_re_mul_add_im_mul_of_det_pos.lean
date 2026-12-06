-- Prove2me | solution 1 for FiniteEnergyPlane.exists_hasLoopWind_re_mul_add_im_mul_of_det_pos
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-05T17:01:43.701352+00:00
-- url     : https://prove2.me/submissions/f0673467-979d-427d-9d4d-f4cdf8aa9ea7

import Definitions.hex_10.hex_9f.Def_FiniteEnergyPlane_Winding
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Theorems.hex_a5.hex_86.Thm_FiniteEnergyPlane_hasLoopWind_comp_ccwLoop_sub_of_injOn
import Theorems.hex_eb.hex_71.Thm_FiniteEnergyPlane_hasLoopWind_re_mul_add_im_mul
import Theorems.hex_ce.hex_e8.Thm_FiniteEnergyPlane_hasLoopWind_of_re_conj_mul_pos



namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped Real

lemma crxz_ccwLoop_periodic (R : ℝ) : Function.Periodic (ccwLoop R) 1 := by
  intro t
  simp only [ccwLoop]
  congr 1
  rw [show (((2 * π * (t + 1) : ℝ)) : ℂ) * Complex.I =
      ((2 * π * t : ℝ) : ℂ) * Complex.I + 2 * π * Complex.I by push_cast; ring,
    Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

lemma crxz_ccwLoop_continuous (R : ℝ) : Continuous (ccwLoop R) := by
  unfold ccwLoop
  fun_prop

lemma crxz_norm_ccwLoop (R t : ℝ) (hR : 0 ≤ R) : ‖ccwLoop R t‖ = R := by
  simp only [ccwLoop, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hR]
  rw [Complex.norm_exp_ofReal_mul_I, mul_one]

lemma crxz_hasLoopWind_const {a : ℂ} (ha : a ≠ 0) : HasLoopWind (fun _ => a) 0 :=
  ⟨continuous_const, fun _ => rfl, fun _ => ha, fun _ => Complex.arg a, continuous_const,
    fun _ => (Complex.norm_mul_exp_arg_mul_I a).symm, by simp⟩

/-- Let `V : ℂ → ℂ` be `C¹` with `V z₀ = 0` and `det DV(z₀) > 0`, and let `p, q` be continuous near
`z₀` with `Im(conj (p z₀) · q z₀) > 0`. Then on all small circles about `z₀` the loop
`Re V · p + Im V · q` has winding number `1`. -/
theorem exists_hasLoopWind_re_mul_add_im_mul_of_det_pos_aux (V p q : ℂ → ℂ) (z₀ : ℂ) (R : ℝ)
    (hR : 0 < R) (hV : ContDiff ℝ 1 V) (hV0 : V z₀ = 0)
    (hdet : 0 < LinearMap.det (fderiv ℝ V z₀ : ℂ →ₗ[ℝ] ℂ))
    (hp : ContinuousOn p (ball z₀ R)) (hq : ContinuousOn q (ball z₀ R))
    (hpq : 0 < (starRingEnd ℂ (p z₀) * q z₀).im) :
    ∃ r > (0 : ℝ), ∀ ρ ∈ Set.Ioo 0 r, HasLoopWind (fun t =>
      ((V (z₀ + ccwLoop ρ t)).re : ℂ) * p (z₀ + ccwLoop ρ t) +
        ((V (z₀ + ccwLoop ρ t)).im : ℂ) * q (z₀ + ccwLoop ρ t)) 1 := by
  -- local injectivity of `φ = V (z₀ + ·)` at `0`
  set φ : ℂ → ℂ := fun w => V (z₀ + w) with hφdef
  have hφ : ContDiff ℝ 1 φ := hV.comp (contDiff_const.add contDiff_id)
  have hφd : fderiv ℝ φ 0 = fderiv ℝ V z₀ := by
    simp only [hφdef]; rw [fderiv_comp_add_left, add_zero]
  have hdet' : 0 < LinearMap.det (fderiv ℝ φ 0 : ℂ →ₗ[ℝ] ℂ) := by rw [hφd]; exact hdet
  have hbij : Function.Bijective (fderiv ℝ φ 0 : ℂ →ₗ[ℝ] ℂ) := by
    have := (LinearMap.equivOfDetNeZero (fderiv ℝ φ 0 : ℂ →ₗ[ℝ] ℂ) hdet'.ne').bijective
    exact this
  set L₀ : ℂ ≃L[ℝ] ℂ :=
    (LinearEquiv.ofBijective (fderiv ℝ φ 0 : ℂ →ₗ[ℝ] ℂ) hbij).toContinuousLinearEquiv with hL₀
  have hf' : HasFDerivAt φ (L₀ : ℂ →L[ℝ] ℂ) 0 := by
    have h1 : (L₀ : ℂ →L[ℝ] ℂ) = fderiv ℝ φ 0 := by ext y; rfl
    rw [h1]; exact ((hφ.differentiable (by simp)) 0).hasFDerivAt
  set P := ContDiffAt.toOpenPartialHomeomorph φ (hφ.contDiffAt (x := (0 : ℂ))) hf' (by simp) with hP
  have hPf : (P : ℂ → ℂ) = φ := rfl
  have h0P : (0 : ℂ) ∈ P.source := ContDiffAt.mem_toOpenPartialHomeomorph_source _ _ _
  obtain ⟨ε, hε, hεP⟩ := Metric.isOpen_iff.1 P.open_source 0 h0P
  have hinj : Set.InjOn φ (ball 0 ε) := by
    rw [← hPf]; exact P.injOn.mono hεP
  -- continuity estimates at `z₀`
  have hp0 : p z₀ ≠ 0 := by
    intro h; rw [h] at hpq; simp at hpq
  have hpc : ContinuousAt p z₀ := hp.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hR))
  have hqc : ContinuousAt q z₀ := hq.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hR))
  have hev1 : ∀ᶠ z in 𝓝 z₀, 0 < (starRingEnd ℂ (p z) * q z).im := by
    have hc : ContinuousAt (fun z => (starRingEnd ℂ (p z) * q z).im) z₀ :=
      Complex.continuous_im.continuousAt.comp ((Complex.continuous_conj.continuousAt.comp hpc).mul hqc)
    exact hc.eventually (lt_mem_nhds hpq)
  have hev2 : ∀ᶠ z in 𝓝 z₀, 0 < (starRingEnd ℂ (p z₀) * p z).re := by
    have hc : ContinuousAt (fun z => (starRingEnd ℂ (p z₀) * p z).re) z₀ :=
      Complex.continuous_re.continuousAt.comp (continuousAt_const.mul hpc)
    have : 0 < (starRingEnd ℂ (p z₀) * p z₀).re := by
      rw [Complex.conj_mul']; norm_cast; positivity
    exact hc.eventually (lt_mem_nhds this)
  obtain ⟨δ, hδ, hδev⟩ := Metric.eventually_nhds_iff.1 (hev1.and hev2)
  refine ⟨min ε (min δ R), lt_min hε (lt_min hδ hR), fun ρ hρ => ?_⟩
  have hρε : ρ < ε := lt_of_lt_of_le hρ.2 (min_le_left _ _)
  have hρδ : ρ < δ := lt_of_lt_of_le hρ.2 ((min_le_right _ _).trans (min_le_left _ _))
  have hρR : ρ < R := lt_of_lt_of_le hρ.2 ((min_le_right _ _).trans (min_le_right _ _))
  set γ : ℝ → ℂ := fun t => z₀ + ccwLoop ρ t with hγ
  have hγc : Continuous γ := continuous_const.add (crxz_ccwLoop_continuous ρ)
  have hγp : Function.Periodic γ 1 := fun t => by simp only [hγ, crxz_ccwLoop_periodic ρ t]
  have hγd : ∀ t, dist (γ t) z₀ = ρ := fun t => by
    simp only [hγ, dist_eq_norm, add_sub_cancel_left, crxz_norm_ccwLoop ρ t hρ.1.le]
  have hγR : ∀ t, γ t ∈ ball z₀ R := fun t => by rw [mem_ball, hγd]; exact hρR
  have hγδ : ∀ t, dist (γ t) z₀ < δ := fun t => by rw [hγd]; exact hρδ
  -- winding of `V` along the circle
  have hVw : HasLoopWind (fun t => V (γ t)) 1 := by
    have := hasLoopWind_comp_ccwLoop_sub_of_injOn φ ε hφ hinj hdet' ρ hρ.1 hρε
    convert this using 2 with t
    simp [hφdef, hγ, hV0]
  -- winding of `p` along the circle
  have hpw : HasLoopWind (fun t => p (γ t)) 0 := by
    refine hasLoopWind_of_re_conj_mul_pos (crxz_hasLoopWind_const hp0)
      (hp.comp_continuous hγc hγR) (fun t => by simp only [hγp t]) (fun t => ?_)
    exact (hδev (hγδ t)).2
  have := hasLoopWind_re_mul_add_im_mul hVw hpw (hq.comp_continuous hγc hγR)
    (fun t => by show q (γ (t + 1)) = q (γ t); rw [hγp t]) (fun t => (hδev (hγδ t)).1)
  simpa using this

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric

theorem solution (V p q : ℂ → ℂ) (z₀ : ℂ) (R : ℝ)
    (hR : 0 < R) (hV : ContDiff ℝ 1 V) (hV0 : V z₀ = 0)
    (hdet : 0 < LinearMap.det (fderiv ℝ V z₀ : ℂ →ₗ[ℝ] ℂ))
    (hp : ContinuousOn p (ball z₀ R)) (hq : ContinuousOn q (ball z₀ R))
    (hpq : 0 < (starRingEnd ℂ (p z₀) * q z₀).im) :
    ∃ r > (0 : ℝ), ∀ ρ ∈ Set.Ioo 0 r, HasLoopWind (fun t =>
      ((V (z₀ + ccwLoop ρ t)).re : ℂ) * p (z₀ + ccwLoop ρ t) +
        ((V (z₀ + ccwLoop ρ t)).im : ℂ) * q (z₀ + ccwLoop ρ t)) 1 :=
  exists_hasLoopWind_re_mul_add_im_mul_of_det_pos_aux V p q z₀ R hR hV hV0 hdet hp hq hpq
