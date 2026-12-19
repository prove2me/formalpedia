-- Prove2me | solution 1 for ChoresWMMS.multiscale_cancellation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T02:18:13.092323+00:00
-- url     : https://prove2.me/submissions/07975b57-79db-4865-a439-d9a2b91d717a

import Mathlib

open MeasureTheory Set intervalIntegral

theorem solution (J : ℝ → ℝ) (P W ρ r : ℝ) (hρ : 1 < ρ) (hρr : ρ < r)
    (hJ : IntervalIntegrable J volume ρ r)
    (h12 : ∀ s ∈ Icc ρ r, P * Real.log s + J s - ∫ q in ρ..s, J q / q ≤ s * W) :
    P * ((1 + Real.log ρ) / ρ - 1 / r) + J r / r ≤ W * (1 + Real.log (r / ρ)) := by
  have hρ0 : 0 < ρ := by linarith
  have hr0 : 0 < r := by linarith
  have hle : ρ ≤ r := le_of_lt hρr
  have hpos : ∀ x ∈ uIcc ρ r, 0 < x := by
    intro x hx; rw [uIcc_of_le hle] at hx; exact lt_of_lt_of_le hρ0 hx.1
  have hinvc : ContinuousOn (fun x : ℝ => x⁻¹) (uIcc ρ r) :=
    ContinuousOn.inv₀ continuousOn_id (fun x hx => ne_of_gt (hpos x hx))
  set G : ℝ → ℝ := fun q => J q / q with hGdef
  have hG : IntervalIntegrable G volume ρ r := by
    have := hJ.mul_continuousOn hinvc
    exact this.congr (by intro x _; simp [hGdef, div_eq_mul_inv])
  set Q : ℝ → ℝ := fun x => ∫ q in ρ..x, G q with hQdef
  have hQac : AbsolutelyContinuousOnInterval Q ρ r :=
    hG.absolutelyContinuousOnInterval_intervalIntegral (c := ρ) left_mem_uIcc
  have hgac : AbsolutelyContinuousOnInterval (fun x : ℝ => x⁻¹) ρ r := by
    apply ContDiffOn.absolutelyContinuousOnInterval
    apply ContDiffOn.inv contDiffOn_id
    intro x hx; exact ne_of_gt (hpos x hx)
  -- cancellation identity ∫ (J/s² - Q/s²) = Q r / r
  have hcanc : ∫ x in ρ..r, (G x * x⁻¹ - Q x * (x ^ 2)⁻¹) = Q r * r⁻¹ := by
    have key := AbsolutelyContinuousOnInterval.integral_deriv_mul_eq_sub hQac hgac
    have hQρ : Q ρ = 0 := by simp [hQdef]
    rw [hQρ, zero_mul, sub_zero] at key
    rw [← key]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hG.ae_hasDerivAt_integral] with x hx hxI
    have hxI' : x ∈ uIcc ρ r := uIoc_subset_uIcc hxI
    have hd := hx hxI' ρ left_mem_uIcc
    have hx0 : x ≠ 0 := ne_of_gt (hpos x hxI')
    rw [hd.deriv]
    have : deriv (fun x : ℝ => x⁻¹) x = -(x ^ 2)⁻¹ := by
      rw [deriv_inv]
    rw [this]; ring
  -- the logarithmic integral
  have hlogint : ∫ x in ρ..r, Real.log x * (x ^ 2)⁻¹ =
      (1 + Real.log ρ) / ρ - (1 + Real.log r) / r := by
    have hderiv : ∀ x ∈ uIcc ρ r, HasDerivAt (fun x => -(1 + Real.log x) / x)
        (Real.log x * (x ^ 2)⁻¹) x := by
      intro x hx
      have hx0 : x ≠ 0 := ne_of_gt (hpos x hx)
      have h1 : HasDerivAt (fun x => -(1 + Real.log x)) (-(x⁻¹)) x :=
        ((hasDerivAt_const x (1:ℝ)).add (Real.hasDerivAt_log hx0)).neg |>.congr_deriv (by ring)
      have h2 := h1.div (hasDerivAt_id' x) hx0
      exact h2.congr_deriv (by field_simp; ring)
    rw [integral_eq_sub_of_hasDerivAt hderiv]
    · ring
    · apply ContinuousOn.intervalIntegrable
      apply ContinuousOn.mul
      · exact Real.continuousOn_log.mono (fun x hx => ne_of_gt (hpos x hx))
      · exact ContinuousOn.inv₀ (continuousOn_id.pow 2)
          (fun x hx => pow_ne_zero 2 (ne_of_gt (hpos x hx)))
  have hinvint : ∫ x in ρ..r, x⁻¹ = Real.log (r / ρ) := integral_inv_of_pos hρ0 hr0
  -- integrate (12)/s² over [ρ,r]
  have hQc : ContinuousOn Q (uIcc ρ r) := hQac.continuousOn
  have hi1 : IntervalIntegrable (fun x => Real.log x * (x ^ 2)⁻¹) volume ρ r := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.mul
    · exact Real.continuousOn_log.mono (fun x hx => ne_of_gt (hpos x hx))
    · exact ContinuousOn.inv₀ (continuousOn_id.pow 2)
        (fun x hx => pow_ne_zero 2 (ne_of_gt (hpos x hx)))
  have hi2 : IntervalIntegrable (fun x => G x * x⁻¹ - Q x * (x ^ 2)⁻¹) volume ρ r := by
    apply IntervalIntegrable.sub (hG.mul_continuousOn hinvc)
    apply ContinuousOn.intervalIntegrable
    exact hQc.mul (ContinuousOn.inv₀ (continuousOn_id.pow 2)
        (fun x hx => pow_ne_zero 2 (ne_of_gt (hpos x hx))))
  have hint : ∫ x in ρ..r, (P * (Real.log x * (x ^ 2)⁻¹) + (G x * x⁻¹ - Q x * (x ^ 2)⁻¹)) ≤
      ∫ x in ρ..r, W * x⁻¹ := by
    apply integral_mono_on hle ((hi1.const_mul P).add hi2)
      ((hinvc.intervalIntegrable).const_mul W)
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le hρ0 hx.1
    have h := h12 x hx
    have hx2 : 0 < x ^ 2 := by positivity
    have e : P * (Real.log x * (x ^ 2)⁻¹) + (G x * x⁻¹ - Q x * (x ^ 2)⁻¹) =
        (P * Real.log x + J x - Q x) / x ^ 2 := by
      simp only [hGdef]; field_simp; ring
    rw [e, div_le_iff₀ hx2]
    have : W * x⁻¹ * x ^ 2 = x * W := by field_simp
    rw [this]; exact h
  rw [intervalIntegral.integral_add (hi1.const_mul P) hi2, intervalIntegral.integral_const_mul, hlogint, hcanc,
    intervalIntegral.integral_const_mul, hinvint] at hint
  -- add (12) at s = r divided by r
  have hend := h12 r ⟨hle, le_rfl⟩
  have hend' : (P * Real.log r + J r - Q r) / r ≤ W := by
    rw [div_le_iff₀ hr0]; linarith
  have e1 : (P * Real.log r + J r - Q r) / r = P * (Real.log r / r) + J r / r - Q r * r⁻¹ := by
    field_simp
  have e2 : (1 + Real.log r) / r = 1 / r + Real.log r / r := by field_simp
  rw [e1] at hend'
  rw [e2] at hint
  nlinarith
