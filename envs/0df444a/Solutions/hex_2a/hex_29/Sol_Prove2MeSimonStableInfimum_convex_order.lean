-- Prove2me | solution 1 for Prove2MeSimonStableInfimum.convex_order
-- status  : ACCEPTED   (prove)
-- author  : @soup
-- created : 2026-12-18T04:16:52.496461+00:00
-- url     : https://prove2.me/submissions/b1834127-f32b-445f-a9e6-a8c300a23868

import Definitions.hex_c4.hex_2c.Def_Prove2MeSimonStableInfimum

open Prove2MeSimonStableInfimum

open scoped BigOperators

open MeasureTheory Filter Topology Set Real ProbabilityTheory
open scoped ENNReal NNReal

noncomputable section

private lemma swap_pos {μ ν : Measure ℝ} [SFinite μ] [SFinite ν] (f : ℝ → ℝ → ℝ)
    (hm : Measurable (Function.uncurry f))
    (hp : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, 0 ≤ f x y)
    (hi : ∀ᵐ x ∂μ, 0 < ∫ y, f x y ∂ν)
    (ht : 0 < ∫ x, ∫ y, f x y ∂ν ∂μ) :
    (∫ x, ∫ y, f x y ∂ν ∂μ) = ∫ y, ∫ x, f x y ∂μ ∂ν := by
  apply integral_integral_swap
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  refine ⟨hi.mono fun _ h => .of_integral_ne_zero h.ne', ?_⟩
  apply (Integrable.of_integral_ne_zero ht.ne').congr
  filter_upwards [hp] with x hx
  apply integral_congr_ae
  filter_upwards [hx] with y hy
  exact (Real.norm_of_nonneg hy).symm

private lemma stable_power {a s : ℝ} {μ : Measure ℝ} (h : Stable a μ)
    (ha : 0 < a) (hs : 0 < s) :
    (∫ x, (x ^ (-a)) ^ s ∂μ) = Gamma s / (a * Gamma (a*s)) := by
  have := h.1
  have hμ : ∀ᵐ x ∂μ, 0 < x := (ae_iff_prob_eq_one (by fun_prop)).2 h.2.1
  have has := mul_pos ha hs
  let f := fun t x : ℝ => t ^ (a*s-1) * exp (-t*x)
  have h1 (t : ℝ) (ht : 0 < t) :
      (∫ x, f t x ∂μ) = t ^ (a*s-1) * exp (-(t^a)) := by
    rw [show (∫ x, f t x ∂μ) = _ from integral_const_mul _ _, h.2.2 t ht.le]
  have ht : (∫ t in Ioi 0, ∫ x, f t x ∂μ) = 1/a * Gamma s := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun t ht => h1 t ht),
      integral_rpow_mul_exp_neg_rpow ha (by linarith), sub_add_cancel,
      mul_div_cancel_left₀ _ ha.ne']
  have h2 : (∫ x, (∫ t in Ioi 0, f t x) ∂μ) = 1/a * Gamma s := by
    rw [← ht]
    symm
    apply swap_pos f (by unfold f Function.uncurry; fun_prop)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have : 0 < t := ht
      exact ae_of_all _ fun x => by unfold f; positivity
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have : 0 < t := ht
      rw [h1 _ this]; positivity
    · rw [ht]; exact mul_pos (by positivity) (Gamma_pos_of_pos hs)
  apply (eq_div_iff (mul_pos ha (Gamma_pos_of_pos has)).ne').2
  rw [mul_left_comm, ← integral_mul_const]
  have he : (∫ x, (x ^ (-a)) ^ s * Gamma (a*s) ∂μ) =
      ∫ x, (∫ t in Ioi 0, f t x) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hμ] with x hx
    unfold f
    simp_rw [neg_mul, mul_comm _ x]
    rw [integral_rpow_mul_exp_neg_mul_Ioi has hx, one_div, inv_rpow hx.le,
      ← rpow_mul hx.le, neg_mul, rpow_neg hx.le]
  rw [he, h2]; field_simp

private lemma euler_real {p z : ℝ} (hp : 0 < p) (hp' : p < 1) (hz : 0 < z) :
    (∫ x in Ioi (0 : ℝ), x ^ (-p) / (x + z)) =
      z ^ (-p) * (Gamma p * Gamma (1-p)) := by
  let f := fun t x : ℝ => x ^ (-p) * exp (-((x + z) * t))
  have h1 (t : ℝ) (ht : 0 < t) : (∫ x in Ioi 0, f t x) =
      t ^ (p-1) * exp (-(z*t)) * Gamma (1-p) := by
    have he (x : ℝ) : f t x =
        x ^ (1-p-1) * exp (-(t*x)) * exp (-(z*t)) := by
      unfold f
      rw [show 1-p-1 = -p by ring, mul_assoc, ← exp_add]
      congr 2; ring
    simp_rw [he]
    rw [integral_mul_const, integral_rpow_mul_exp_neg_mul_Ioi (by linarith) ht,
      one_div, inv_rpow ht.le, ← rpow_neg ht.le, neg_sub]; ring
  have ht : (∫ t in Ioi 0, ∫ x in Ioi 0, f t x) =
      z ^ (-p) * (Gamma p * Gamma (1-p)) := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun t ht => h1 t ht),
      integral_mul_const, integral_rpow_mul_exp_neg_mul_Ioi hp hz,
      one_div, inv_rpow hz.le, rpow_neg hz.le, mul_assoc]
  have h2 (x : ℝ) (hx : 0 < x) : (∫ t in Ioi 0, f t x) = x ^ (-p) / (x + z) := by
    unfold f
    simp_rw [← neg_mul]
    rw [integral_const_mul, integral_exp_mul_Ioi (by linarith), mul_zero, exp_zero]
    rw [neg_div_neg_eq]; ring
  rw [← ht, swap_pos f (by unfold f Function.uncurry; fun_prop)]
  · exact setIntegral_congr_fun measurableSet_Ioi fun x hx => (h2 x hx).symm
  · filter_upwards with t
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have : 0 < x := hx
    unfold f; positivity
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have : 0 < t := ht
    rw [h1 _ this]
    have := Gamma_pos_of_pos (show 0 < 1-p by linarith)
    positivity
  · rw [ht]
    exact mul_pos (by positivity) (mul_pos (Gamma_pos_of_pos hp)
      (Gamma_pos_of_pos (by linarith)))

private lemma lift_freq {P : ℂ → Prop} {t : ℝ}
    (h : ∀ᶠ x : ℝ in 𝓝 t, P x) : ∃ᶠ z in 𝓝[≠] (t : ℂ), P z := by
  have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] t) (𝓝[≠] (t : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨Complex.continuous_ofReal.continuousAt.continuousWithinAt,
      (eventually_mem_nhdsWithin).mono fun x hx => Complex.ofReal_injective.ne hx⟩
  exact ht.frequently (h.filter_mono nhdsWithin_le_nhds).frequently

private lemma slit_bound {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ w in 𝓝 z, ∀ x : ℝ, 0 < x →
      d ≤ ‖(x : ℂ) + w‖ ∧ d * (x+1) ≤ ‖(x : ℂ) + w‖ := by
  have hd : ∃ b : ℝ, 0 < b ∧ ∀ᶠ w in 𝓝 z, ∀ x : ℝ, 0 < x → b ≤ ‖(x : ℂ) + w‖ := by
    rcases Complex.mem_slitPlane_iff.mp hz with hr | hi
    · refine ⟨z.re/2, by positivity, ?_⟩
      filter_upwards [Complex.continuous_re.continuousAt.eventually
        (lt_mem_nhds (show z.re/2 < z.re by linarith))] with w hw x hx
      apply le_trans _ (Complex.re_le_norm _)
      simp only [Complex.add_re, Complex.ofReal_re]
      change z.re/2 < w.re at hw
      linarith
    · refine ⟨|z.im|/2, by positivity, ?_⟩
      filter_upwards [Complex.continuous_im.abs.continuousAt.eventually
        (lt_mem_nhds (show |z.im|/2 < |z.im| by have := abs_pos.mpr hi; linarith))] with w hw x hx
      apply le_trans _ (Complex.abs_im_le_norm _)
      simpa using le_of_lt (show |z.im|/2 < |w.im| from hw)
  obtain ⟨b,hb,h⟩ := hd
  refine ⟨b / (b + ‖z‖ + 2), by positivity, ?_⟩
  filter_upwards [h, continuous_norm.continuousAt.eventually
    (gt_mem_nhds (show ‖z‖ < ‖z‖+1 by linarith))] with w hw hw' x hx
  specialize hw x hx
  change ‖w‖ < ‖z‖ + 1 at hw'
  have hx' := norm_sub_le ((x : ℂ) + w) w
  rw [add_sub_cancel_right, Complex.norm_real, Real.norm_of_nonneg hx.le] at hx'
  have ht := mul_le_mul_of_nonneg_right hw (show 0 ≤ ‖z‖ + 2 by positivity)
  constructor
  · rw [div_le_iff₀ (by positivity)]
    nlinarith
  · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith

private def eulerKernel (p : ℝ) (z : ℂ) (x : ℝ) : ℂ := (↑(x ^ (-p) : ℝ)) / (x + z)

private lemma euler_complex {p : ℝ} (hp : 0 < p) (hp' : p < 1) {z : ℂ}
    (hz : z ∈ Complex.slitPlane) :
    (∫ x in Ioi 0, eulerKernel p z x) =
      z ^ (↑(-p) : ℂ) * ↑(Gamma p * Gamma (1-p)) := by
  have hi : IntegrableOn (fun x : ℝ => x ^ (-p) / (x + 1)) (Ioi 0) := by
    apply Integrable.of_integral_ne_zero
    rw [euler_real hp hp' one_pos]
    exact (mul_pos (by positivity) (mul_pos (Gamma_pos_of_pos hp)
      (Gamma_pos_of_pos (by linarith)))).ne'
  have ha : AnalyticOnNhd ℂ (fun w => ∫ x in Ioi 0, eulerKernel p w x) Complex.slitPlane := by
    apply DifferentiableOn.analyticOnNhd _ Complex.isOpen_slitPlane
    intro w hw
    obtain ⟨d,hd,hdw⟩ := slit_bound hw
    let U := {u : ℂ | ∀ x : ℝ, 0 < x →
      d ≤ ‖(x : ℂ) + u‖ ∧ d * (x+1) ≤ ‖(x : ℂ) + u‖}
    have hu : U ∈ 𝓝 w := hdw
    let D := fun (u : ℂ) (x : ℝ) => -↑(x ^ (-p) : ℝ) / ((x : ℂ) + u)^2
    have hwi : IntegrableOn (eulerKernel p w) (Ioi 0) := by
      apply (hi.div_const d).mono' (by unfold eulerKernel; apply Measurable.aestronglyMeasurable; fun_prop)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx : 0 < x := hx
      unfold eulerKernel
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_div, mul_comm _ d]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        ((show w ∈ U from mem_of_mem_nhds hu) x hx).2
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := eulerKernel p)
      (F' := D) hu (.of_forall fun _ => by unfold eulerKernel; apply Measurable.aestronglyMeasurable; fun_prop) hwi
      (by unfold D; apply Measurable.aestronglyMeasurable; fun_prop) ?_
      (hi.div_const (d^2)) ?_).2.differentiableAt.differentiableWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx u hup
      have hx : 0 < x := hx
      obtain ⟨h₁,h₂⟩ := hup x hx
      unfold D
      rw [norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        norm_pow, div_div]
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      convert mul_le_mul h₁ h₂ (by positivity) (by positivity) using 1 <;> ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx u hup
      have hn := norm_pos_iff.mp (hd.trans_le (hup x hx).1)
      simpa [eulerKernel, D] using! (hasDerivAt_const u (↑(x ^ (-p) : ℝ) : ℂ)).div
        ((hasDerivAt_id' u).const_add (x : ℂ)) hn
  have hb : AnalyticOnNhd ℂ (fun w : ℂ => w ^ (↑(-p) : ℂ) * ↑(Gamma p * Gamma (1-p)))
      Complex.slitPlane :=
    fun _ h => (analyticAt_id.cpow analyticAt_const h).mul analyticAt_const
  refine ha.eqOn_of_preconnected_of_frequently_eq hb
    (Complex.starConvex_one_slitPlane.isPathConnected Complex.one_mem_slitPlane).isConnected.isPreconnected
    (z₀ := (↑(1 : ℝ) : ℂ)) (by simp) (lift_freq ?_) hz
  filter_upwards [Ioi_mem_nhds (zero_lt_one : (0:ℝ)<1)] with x hx
  have hx : 0 < x := hx
  rw [← Complex.ofReal_cpow hx.le, ← Complex.ofReal_mul, ← euler_real hp hp' hx,
    ← integral_complex_ofReal]
  simp [eulerKernel]

private def quadK (θ r x : ℝ) := sin θ * x ^ r / (x^2 + 2*x*cos θ + 1)

private lemma quad_neg {θ p : ℝ} (hθ : 0 < θ) (hθ' : θ < π) (hp : 0 < p) (hp' : p < 1) :
    (∫ x in Ioi 0, quadK θ (-p) x) = sin (θ*p) * (π / sin (π*p)) := by
  let z := Complex.exp ((θ : ℂ) * Complex.I)
  have hz : z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (.inr (by
    rw [show z.im = sin θ from Complex.exp_ofReal_mul_I_im θ]
    exact (sin_pos_of_pos_of_lt_pi hθ hθ').ne'))
  have he := euler_complex hp hp' hz
  have hi : IntegrableOn (eulerKernel p z) (Ioi 0) := by
    apply Integrable.of_integral_ne_zero
    rw [he]
    exact mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (.inl (Complex.exp_ne_zero _)))
      (Complex.ofReal_ne_zero.mpr (mul_pos (Gamma_pos_of_pos hp)
        (Gamma_pos_of_pos (by linarith))).ne')
  have hk (x : ℝ) : quadK θ (-p) x = -RCLike.im (eulerKernel p z x) := by
    change _ = -(eulerKernel p z x).im
    simp only [quadK, eulerKernel, Complex.div_im, Complex.ofReal_im, Complex.ofReal_re,
      Complex.normSq_apply, Complex.add_im, Complex.add_re, z,
      Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_re, zero_add, zero_mul, zero_div,
      zero_sub, neg_neg]
    rw [mul_comm (sin θ)]
    congr 1
    nlinarith [sin_sq_add_cos_sq θ]
  simp_rw [hk]
  rw [integral_neg, integral_im hi, he, Gamma_mul_Gamma_one_sub,
    Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _)]
  have hl : Complex.log z = θ * Complex.I :=
    Complex.log_exp (by simpa using (show -π < θ by linarith [pi_pos])) (by simpa using hθ'.le)
  rw [hl, show (θ : ℂ) * Complex.I * ↑(-p) = ↑(-(θ*p)) * Complex.I by push_cast; ring]
  change -(Complex.exp _ * (↑(π / sin (π*p)) : ℂ)).im = _
  rw [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, Complex.exp_ofReal_mul_I_im,
    mul_zero, zero_add, sin_neg, neg_mul, neg_neg]

private lemma quad_pos {θ p : ℝ} (hθ : 0 < θ) (hθ' : θ < π) (hp : 0 < p) (hp' : p < 1) :
    (∫ x in Ioi 0, quadK θ p x) = sin (θ*p) * (π / sin (π*p)) := by
  rw [← quad_neg hθ hθ' hp hp', ← integral_comp_rpow_Ioi (quadK θ p) (by norm_num : (-1:ℝ) ≠ 0)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  have hx : 0 < x := hx
  simp only [quadK, smul_eq_mul, abs_neg, abs_one, one_mul, rpow_one,
    rpow_sub_one hx.ne', inv_rpow hx.le, rpow_neg hx.le]
  rw [show (x⁻¹)^2 + 2*x⁻¹*cos θ + 1 = (x^2 + 2*x*cos θ + 1) / x^2 by field_simp; ring]
  rw [div_div_eq_mul_div]
  ring_nf
  field_simp

private lemma sin_arg {x : ℝ} (hx : 0 < x) (hx' : x < 1) : 0 < sin (π*x) :=
  sin_pos_of_pos_of_lt_pi (mul_pos pi_pos hx) (mul_lt_of_lt_one_right pi_pos hx')

private lemma both_quad {θ p q : ℝ} (hθ : 0 < θ) (hθ' : θ < π)
    (hp : 0 < p) (hp' : p < 1) (hq : 0 < q) (hq' : q < 1) :
    (∫ x in Ioi 0, quadK θ (-p) x + quadK θ q x) =
      sin (θ*p) * (π / sin (π*p)) + sin (θ*q) * (π / sin (π*q)) := by
  have h (r : ℝ) (hr : 0 < r) (hr' : r < 1) : 0 < sin (θ*r) * (π / sin (π*r)) :=
    mul_pos (sin_pos_of_pos_of_lt_pi (by positivity)
      ((mul_lt_of_lt_one_right hθ hr').trans hθ')) (div_pos pi_pos (sin_arg hr hr'))
  have h₁ := quad_neg hθ hθ' hp hp'
  have h₂ := quad_pos hθ hθ' hq hq'
  rw [← h₁, ← h₂]
  exact integral_add (.of_integral_ne_zero (h₁.trans_ne (h _ hp hp').ne'))
    (.of_integral_ne_zero (h₂.trans_ne (h _ hq hq').ne'))

private lemma angle_range {a : ℝ} (ha : 1/2 < a) (ha' : a < 1) :
    0 < π/a - π ∧ π/a - π < π := by
  have ha0 : 0 < a := by linarith
  constructor
  · rw [sub_pos, lt_div_iff₀ ha0]; exact mul_lt_of_lt_one_right pi_pos ha'
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ ha0]; nlinarith [pi_pos]

private lemma factor_meas (a : ℝ) : Measurable (factorDensity a) := by
  unfold factorDensity
  apply Measurable.ite measurableSet_Ioi <;> fun_prop

private lemma factor_nonneg {a : ℝ} (ha : 1/2 < a) (ha' : a < 1) (x : ℝ) :
    0 ≤ factorDensity a x := by
  obtain ⟨h,h'⟩ := angle_range ha ha'
  have hs := sin_pos_of_pos_of_lt_pi h h'
  rw [sin_sub_pi] at hs
  by_cases hx : 0 < x
  · have hd : 0 < x ^ (2/a) - 2*x^(1/a)*cos (π/a) + 1 := by
      rw [show 2/a = 1/a * (↑(2:ℕ) : ℝ) by push_cast; ring, rpow_mul_natCast hx.le]
      nlinarith [sq_nonneg (x^(1/a) - cos (π/a)), sin_sq_add_cos_sq (π/a),
        sq_pos_of_neg (neg_pos.mp hs)]
    rw [factorDensity, if_pos hx]; positivity
  · simp [factorDensity, hx]

private lemma factor_change {a x : ℝ} (ha : 0 < a) (s : ℝ) (hx : 0 < x) :
    (|a| * x^(a-1)) • (factorDensity a (x^a) * (x^a)^s) =
      a / π * (quadK (π/a-π) (-(a*(1-s))) x + quadK (π/a-π) (a*s) x) := by
  have h₁ : (x^a)^(1/a) = x := by
    rw [← rpow_mul hx.le, mul_one_div_cancel ha.ne', rpow_one]
  have h₂ : (x^a)^(2/a) = x^2 := by
    rw [← rpow_mul hx.le, mul_div_cancel₀ _ ha.ne', rpow_two]
  have h₃ : x^(a-1) * (x^a)^(1/a-2) * (x^a)^s = x^(-(a*(1-s))) := by
    rw [← rpow_mul hx.le, ← rpow_mul hx.le, ← rpow_add hx, ← rpow_add hx]
    congr 1; field_simp; ring
  have h₄ : x^(-(a*(1-s))) * x^a = x^(a*s) := by rw [← rpow_add hx]; ring_nf
  rw [smul_eq_mul, abs_of_pos ha, factorDensity, if_pos (rpow_pos_of_pos hx a), h₁, h₂]
  unfold quadK
  rw [cos_sub_pi, sin_sub_pi, show x^2 + 2*x* -cos (π/a) + 1 =
      x^2 - 2*x*cos (π/a) + 1 by ring, ← h₄, ← h₃]
  ring

private lemma trig_sum (a s : ℝ) :
    sin (π*(1-a)*(1-s)) * sin (π*(a*s)) + sin (π*(1-a)*s) * sin (π*(a*(1-s))) =
      sin (π*a) * sin (π*s) := by
  rw [show π*(1-a)*(1-s) = π - (π*(a*(1-s)) + π*s) by ring, sin_pi_sub,
      show π*(1-a)*s = π*s - π*(a*s) by ring,
      show sin (π*a) = sin (π*(a*s) + π*(a*(1-s))) by congr 1; ring,
      sin_add, sin_sub, sin_add]
  ring

private lemma factor_power {a s : ℝ} (ha : 1/2 ≤ a) (ha' : a < 1) (hs : 0 < s) (hs' : s < 1) :
    (∫ x, x^s ∂factor a) =
      a * sin (π*a) * sin (π*s) / (sin (π*(a*(1-s))) * sin (π*(a*s))) := by
  have ha0 : 0 < a := by linarith
  have ht : 0 < 1-s := by linarith
  have ht' : 1-s < 1 := by linarith
  have hp := mul_pos ha0 ht
  have hp' := (mul_lt_of_lt_one_right ha0 ht').trans ha'
  have hq := mul_pos ha0 hs
  have hq' := (mul_lt_of_lt_one_right ha0 hs').trans ha'
  have htr : (∫ x, x^s ∂factor a) =
      a * (sin (π*(1-a)*(1-s)) / sin (π*(a*(1-s))) +
        sin (π*(1-a)*s) / sin (π*(a*s))) := by
    rcases ha.eq_or_lt with h | h
    · subst a
      rw [factor, if_pos rfl, integral_dirac, one_rpow]
      rw [show (1:ℝ)-1/2 = 1/2 by norm_num, mul_assoc π, mul_assoc π (1/2) s,
        div_self (sin_arg hp hp').ne', div_self (sin_arg hq hq').ne']
      norm_num
    obtain ⟨hθ,hθ'⟩ := angle_range h ha'
    rw [factor, if_neg h.ne', integral_withDensity_eq_integral_toReal_smul
      (factor_meas a).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp_rw [ENNReal.toReal_ofReal (factor_nonneg h ha' _), smul_eq_mul]
    have he : (fun x : ℝ => factorDensity a x * x^s) =
        (Ioi (0:ℝ)).indicator (fun x => factorDensity a x * x^s) := by
      ext x
      by_cases hx : 0 < x <;> simp [hx, factorDensity]
    rw [he, integral_indicator measurableSet_Ioi, ← integral_comp_rpow_Ioi _ ha0.ne',
      setIntegral_congr_fun measurableSet_Ioi (fun x hx => factor_change ha0 s hx),
      integral_const_mul, both_quad hθ hθ' hp hp' hq hq',
      show (π/a-π)*(a*(1-s)) = π*(1-a)*(1-s) by field_simp,
      show (π/a-π)*(a*s) = π*(1-a)*s by field_simp]
    field_simp
  rw [htr, div_add_div _ _ (sin_arg hp hp').ne' (sin_arg hq hq').ne',
    mul_comm (sin (π*(a*(1-s)))), trig_sum]
  ring

private lemma factor_pos (a : ℝ) : ∀ᵐ y ∂factor a, 0 < y := by
  unfold factor
  split
  · simp
  · rw [ae_withDensity_iff (factor_meas a).ennreal_ofReal]
    filter_upwards with y hy
    by_contra h
    exact hy (by simp [factorDensity, h])

private lemma factor_sf (a : ℝ) : SFinite (factor a) := by
  unfold factor
  split <;> infer_instance

private lemma norm_pos_ae {a : ℝ} {μ : Measure ℝ} (ha : 0 < a) (h : Stable a μ) :
    ∀ᵐ x ∂normalized a μ, 0 < x := by
  have := h.1
  have hμ : ∀ᵐ x ∂μ, 0 < x := (ae_iff_prob_eq_one (by fun_prop)).2 h.2.1
  unfold normalized
  rw [ae_map_iff (by fun_prop) measurableSet_Ioi]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hμ,
    Measure.quasiMeasurePreserving_snd.ae (factor_pos a)] with x hx hy
  positivity

private def momV (a s : ℝ) :=
  Gamma (1+a)^s * Gamma (1-a*s) * Gamma (1-a*(s-1)) * Gamma (1-a*(1-s)) /
    (Gamma (1+a) * Gamma (1-a) * ((1-s)*Gamma (1-s)))

private lemma momV_pos {a s : ℝ} (ha : 0 < a) (ha' : a < 1) (hs : 0 < s) (hs' : s < 1) :
    0 < momV a s := by
  have ht : 0 < 1-s := by linarith
  have h1 : 0 < 1-a*s := by nlinarith
  have h2 : 0 < 1-a*(s-1) := by nlinarith
  have h3 : 0 < 1-a*(1-s) := by nlinarith
  have h4 : 0 < 1-a := by linarith
  unfold momV
  positivity

private lemma norm_power {a s : ℝ} {μ : Measure ℝ} (h : Stable a μ)
    (ha : 1/2 ≤ a) (ha' : a < 1) (hs : 0 < s) (hs' : s < 1) :
    (∫ x, x ^ s ∂normalized a μ) = momV a s := by
  have ha0 : 0 < a := by linarith
  have := h.1
  have := factor_sf a
  have hμ : ∀ᵐ x ∂μ, 0 < x := (ae_iff_prob_eq_one (by fun_prop)).2 h.2.1
  unfold normalized
  rw [integral_map (by fun_prop) (by fun_prop)]
  have he : (fun p : ℝ × ℝ => (Gamma (1+a) * p.1 ^ (-a) * p.2)^s) =ᵐ[μ.prod (factor a)]
      fun p => (Gamma (1+a)^s * (p.1 ^ (-a))^s) * p.2^s := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hμ,
      Measure.quasiMeasurePreserving_snd.ae (factor_pos a)] with x hx hy
    rw [Real.mul_rpow (by positivity) hy.le, Real.mul_rpow (by positivity) (by positivity)]
  rw [integral_congr_ae he, integral_prod_mul (fun x => Gamma (1+a)^s * (x ^ (-a))^s)
    (fun x => x ^ s), integral_const_mul, stable_power h ha0 hs, factor_power ha ha' hs hs']
  have refl (t : ℝ) : sin (π*t) = π / (Gamma t * Gamma (1-t)) := by
    rw [Gamma_mul_Gamma_one_sub, div_div_cancel₀ pi_pos.ne']
  have ht : 0 < 1-s := by linarith
  have h1 : 0 < 1-a*s := by nlinarith
  have h3 : 0 < 1-a*(1-s) := by nlinarith
  have h4 : 0 < 1-a := by linarith
  unfold momV
  rw [refl a, refl s, refl (a*(1-s)), refl (a*s), add_comm 1 a, Gamma_add_one ha0.ne',
      show 1-a*(s-1) = a*(1-s)+1 by ring, Gamma_add_one (mul_pos ha0 ht).ne']
  field_simp

private def weight {X : Type} [MeasurableSpace X] (μ : Measure X) (f : X → ℝ) :=
  μ.withDensity (fun x => ENNReal.ofReal (f x))

private lemma weight_int {X : Type} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}
    (hm : Measurable f) (hp : ∀ x, 0 ≤ f x) (g : X → ℝ) :
    (∫ x, g x ∂weight μ f) = ∫ x, f x * g x ∂μ := by
  unfold weight
  rw [integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (hp _), smul_eq_mul]

private lemma weight_fin {X : Type} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}
    (hi : Integrable f μ) (hp : ∀ x, 0 ≤ f x) : IsFiniteMeasure (weight μ f) := by
  apply isFiniteMeasure_withDensity
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hp)]
  exact ENNReal.ofReal_ne_top

private def hasLT (D : Set ℝ) (g : ℝ → ℝ) : Prop :=
  ∃ μ : Measure ℝ, SFinite μ ∧ ∀ s ∈ D, (∫ x, exp (s*x) ∂μ) = g s

private lemma lt_mul {D : Set ℝ} {g h : ℝ → ℝ} (hg : hasLT D g) (hh : hasLT D h) :
    hasLT D (fun s => g s * h s) := by
  obtain ⟨μ, hμ, hm⟩ := hg
  obtain ⟨ν, hν, hn⟩ := hh
  refine ⟨(μ.prod ν).map (fun p => p.1+p.2), inferInstance, fun s hs => ?_⟩
  dsimp only
  rw [integral_map (by fun_prop) (by fun_prop), ← hm s hs, ← hn s hs, ← integral_prod_mul]
  simp_rw [mul_add, exp_add]

private lemma lt_exp (D : Set ℝ) (x : ℝ) : hasLT D (fun s => exp (s*x)) :=
  ⟨Measure.dirac x, inferInstance, fun _ _ => integral_dirac _ x⟩

private lemma lt_scale {D : Set ℝ} {g : ℝ → ℝ} (hg : hasLT D g) {c : ℝ} (hc : 0 ≤ c) :
    hasLT D (fun s => c * g s) := by
  obtain ⟨μ, hμ, hm⟩ := hg
  refine ⟨ENNReal.ofReal c • μ, inferInstance, fun s hs => ?_⟩
  rw [integral_smul_measure, ENNReal.toReal_ofReal hc, smul_eq_mul, hm s hs]

private lemma lt_shift {D E : Set ℝ} {g : ℝ → ℝ} (hg : hasLT D g)
    (b c : ℝ) (he : ∀ s ∈ E, b + c*s ∈ D) :
    hasLT E (fun s => g (b+c*s)) := by
  obtain ⟨μ,hμ,hm⟩ := hg
  refine ⟨(weight μ (fun x => exp (b*x))).map (fun x => c*x),
    by unfold weight; infer_instance, fun s hs => ?_⟩
  dsimp only
  rw [integral_map (by fun_prop) (by fun_prop),
    weight_int (by fun_prop) (fun _ => (exp_pos _).le), ← hm _ (he _ hs)]
  apply integral_congr_ae
  filter_upwards with x
  rw [← exp_add]; congr 1; ring

-- The Euler factors are transforms of mixtures of an atom and an exponential.
private lemma lt_linear {a b c k : ℝ} (hb : 0 < b) (hba : b < a)
    (hk : 1 ≤ k) (hc : a*c < 1) :
    hasLT (Icc (-c) c) (fun s => (k-b*s)/(k-a*s)) := by
  have ha := hb.trans hba
  have hk0 : 0 < k := by linarith
  let ν := weight (volume.restrict (Ioi (0:ℝ))) (fun x => exp (-(k/a)*x))
  have hi (s : ℝ) (hs : s ∈ Icc (-c) c) :
      (∫ x, exp (s*x) ∂ν) = 1/(k/a-s) := by
    have hs' : s < k/a := (lt_div_iff₀ ha).2 (by nlinarith [hs.2])
    unfold ν
    rw [weight_int (by fun_prop) (fun _ => (exp_pos _).le)]
    simp_rw [← exp_add, ← add_mul]
    rw [integral_exp_mul_Ioi (by linarith), mul_zero, exp_zero,
      show -(k/a)+s = -(k/a-s) by ring, neg_div_neg_eq]
  let t := (1-b/a)*(k/a)
  have ht : 0 ≤ t := mul_nonneg (sub_nonneg.mpr ((div_lt_one ha).2 hba).le) (by positivity)
  refine ⟨ENNReal.ofReal (b/a) • Measure.dirac 0 + ENNReal.ofReal t • ν,
    by unfold ν weight; infer_instance, fun s hs => ?_⟩
  have hs' : s < k/a := (lt_div_iff₀ ha).2 (by nlinarith [hs.2])
  have hin : Integrable (fun x => exp (s*x)) ν :=
    .of_integral_ne_zero ((hi s hs).trans_ne (one_div_pos.mpr (sub_pos.mpr hs')).ne')
  rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
    (hin.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    integral_dirac, hi s hs, ENNReal.toReal_ofReal ht, ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul, smul_eq_mul, mul_zero, exp_zero]
  have hka : 0 < k-a*s := by nlinarith [hs.2]
  unfold t
  rw [div_sub' ha.ne']
  field_simp
  ring

private lemma lt_prod {D : Set ℝ} (f : ℕ → ℝ → ℝ) (hf : ∀ k, hasLT D (f k)) (n : ℕ) :
    hasLT D (fun s => ∏ k ∈ Finset.range n, f k s) := by
  induction n with
  | zero => simpa using lt_exp D 0
  | succ n ih =>
    simp_rw [Finset.prod_range_succ]
    exact lt_mul ih (hf n)

private lemma lt_euler {a b c : ℝ} (hb : 0 < b) (hba : b < a)
    (hc : a*c < 1) (n : ℕ) :
    hasLT (Icc (-c) c)
      (fun s => GammaSeq (1-a*s) (n+1) / GammaSeq (1-b*s) (n+1)) := by
  have h := lt_prod (D := Icc (-c) c)
    (fun k s => (1 + k - b*s)/(1 + k - a*s))
    (fun k => lt_linear hb hba (by simp) hc) (n+1+1)
  obtain ⟨μ,hμ,hm⟩ := lt_mul (lt_exp _ (log ((n:ℝ)+1) * (b-a))) h
  refine ⟨μ,hμ,fun s hs => ?_⟩
  rw [hm _ hs]
  dsimp only
  rw [show s * (log ((n:ℝ)+1) * (b-a)) =
    log ((n:ℝ)+1) * ((1-a*s)-(1-b*s)) by ring,
    ← rpow_def_of_pos (by positivity), rpow_sub (by positivity), Finset.prod_div_distrib]
  simp only [GammaSeq, Nat.cast_add, Nat.cast_one, show ∀ x y : ℝ, 1 + x - y = 1 - y + x by intros; ring]
  have hn : (↑(n+1).factorial : ℝ) ≠ 0 := by positivity
  field_simp

-- Compactify the real line after weighting by the two endpoint exponentials.
private abbrev Seg := Icc (0:ℝ) 1

private def edge (c x : ℝ) := exp (c*x) + exp (-c*x)

private def embedSeg (c x : ℝ) : Seg :=
  ⟨exp (c*x) / edge c x, by
    unfold edge
    exact ⟨by positivity, (div_le_one (by positivity)).mpr (le_add_of_nonneg_right (by positivity))⟩⟩

private def unSeg (c : ℝ) (u : Seg) := (log u.val - log (1-u.val)) / (2*c)

private def kernelSeg (c s : ℝ) (u : Seg) :=
  u.val ^ ((c+s)/(2*c)) * (1-u.val) ^ ((c-s)/(2*c))

private lemma kernel_cont {c s : ℝ} (hc : 0 < c) (hs : s ∈ Ioo (-c) c) :
    Continuous (kernelSeg c s) := by
  have hp : 0 < c+s := by linarith [hs.1]
  have hq : 0 < c-s := sub_pos.mpr hs.2
  exact (continuous_subtype_val.rpow_const (fun _ => .inr (by positivity))).mul
    ((continuous_const.sub continuous_subtype_val).rpow_const (fun _ => .inr (by positivity)))

private lemma kernel_embed {c : ℝ} (hc : 0 < c) (s x : ℝ) :
    edge c x * kernelSeg c s (embedSeg c x) = exp (s*x) := by
  have he : 0 < edge c x := by unfold edge; positivity
  have h₁ : 1 - exp (c*x)/edge c x = exp (-c*x)/edge c x := by
    rw [one_sub_div he.ne']
    unfold edge; ring
  unfold kernelSeg embedSeg
  dsimp only
  rw [h₁, div_rpow (by positivity) he.le, div_rpow (by positivity) he.le, div_mul_div_comm,
    ← rpow_add he, show (c+s)/(2*c) + (c-s)/(2*c) = 1 by field_simp; ring,
    rpow_one, mul_div_cancel₀ _ he.ne', ← exp_mul, ← exp_mul, ← exp_add]
  congr 1; field_simp; ring

private lemma kernel_unSeg {c s : ℝ} (hc : 0 < c) (hs : s ∈ Ioo (-c) c) (u : Seg) :
    kernelSeg c 0 u * exp (s * unSeg c u) = kernelSeg c s u := by
  have hp : 0 < c+s := by linarith [hs.1]
  have hq : 0 < c-s := sub_pos.mpr hs.2
  unfold kernelSeg unSeg
  rcases u.property.1.eq_or_lt with h | h
  · rw [← h, zero_rpow (by positivity), zero_rpow (by positivity)]; ring
  rcases u.property.2.eq_or_lt with h' | h'
  · rw [h', sub_self, zero_rpow (by positivity), zero_rpow (by positivity)]; ring
  simp_rw [rpow_def_of_pos h, rpow_def_of_pos (sub_pos.mpr h'), ← exp_add]
  congr 1; ring

private lemma compact_lt {c : ℝ} (hc : 0 < c) {g : ℝ → ℝ} (hg : hasLT (Icc (-c) c) g)
    (hp : 0 < g c) (hn : 0 < g (-c)) :
    ∃ ν : FiniteMeasure Seg, (ν.mass : ℝ) = g c + g (-c) ∧
      ∀ s ∈ Icc (-c) c, (∫ u, kernelSeg c s u ∂(ν : Measure Seg)) = g s := by
  obtain ⟨μ,hμ,hm⟩ := hg
  have h₁ := hm c ⟨by linarith, le_rfl⟩
  have h₂ := hm (-c) ⟨le_rfl, by linarith⟩
  have hi := Integrable.of_integral_ne_zero (h₁.trans_ne hp.ne')
  have hj := Integrable.of_integral_ne_zero (h₂.trans_ne hn.ne')
  have he : ∀ x, 0 ≤ edge c x := by intro; unfold edge; positivity
  have hme : Measurable (edge c) := by unfold edge; fun_prop
  have hmf : Measurable (embedSeg c) := by unfold embedSeg; fun_prop
  have hfin : IsFiniteMeasure (weight μ (edge c)) := weight_fin (hi.add hj) he
  let ν : FiniteMeasure Seg := ⟨(weight μ (edge c)).map (embedSeg c), inferInstance⟩
  refine ⟨ν, ?_, fun s hs => ?_⟩
  · rw [← ENNReal.coe_toReal, FiniteMeasure.ennreal_mass]
    change (((weight μ (edge c)).map (embedSeg c)) univ).toReal = _
    rw [Measure.map_apply hmf MeasurableSet.univ, preimage_univ]
    unfold weight
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ he) hme.aestronglyMeasurable]
    exact (integral_add hi hj).trans (congrArg₂ (· + ·) h₁ h₂)
  · change (∫ u, kernelSeg c s u ∂(weight μ (edge c)).map (embedSeg c)) = _
    rw [integral_map hmf.aemeasurable (by unfold kernelSeg; fun_prop), weight_int hme he]
    simp_rw [kernel_embed hc]
    exact hm s hs

private lemma lt_limit {c : ℝ} (hc : 0 < c) (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ)
    (hf : ∀ n, hasLT (Icc (-c) c) (f n))
    (hp : ∀ n s, s ∈ Icc (-c) c → 0 < f n s)
    (ht : ∀ s ∈ Icc (-c) c, Tendsto (fun n => f n s) atTop (𝓝 (g s))) :
    hasLT (Ioo (-c) c) g := by
  have h₁ : c ∈ Icc (-c) c := ⟨by linarith, le_rfl⟩
  have h₂ : -c ∈ Icc (-c) c := ⟨le_rfl, by linarith⟩
  choose ν hm hi using fun n => compact_lt hc (hf n) (hp n _ h₁) (hp n _ h₂)
  obtain ⟨B,hB⟩ := ((ht _ h₁).add (ht _ h₂)).bddAbove_range
  have hb (n : ℕ) : (ν n).mass ≤ B.toNNReal := by
    rw [← NNReal.coe_le_coe, hm]
    exact (hB (mem_range_self n)).trans (Real.le_coe_toNNReal _)
  have hcomp := isCompact_setOfPred_finiteMeasure_le_of_compactSpace Seg B.toNNReal
  obtain ⟨ρ,_,hρ⟩ := hcomp.exists_mapClusterPt_of_frequently (l := atTop) (f := ν) (.of_forall hb)
  have h0 := kernel_cont hc (show (0:ℝ) ∈ Ioo (-c) c from ⟨neg_neg_of_pos hc, hc⟩)
  have hnn (u : Seg) : 0 ≤ kernelSeg c 0 u :=
    mul_nonneg (rpow_nonneg u.property.1 _) (rpow_nonneg (sub_nonneg.mpr u.property.2) _)
  refine ⟨(weight (ρ : Measure Seg) (kernelSeg c 0)).map (unSeg c),
    by unfold weight; infer_instance, fun s hs => ?_⟩
  rw [integral_map (by unfold unSeg; fun_prop) (by fun_prop),
    weight_int h0.measurable hnn]
  simp_rw [kernel_unSeg hc hs]
  let F := fun μ : FiniteMeasure Seg => ∫ u, kernelSeg c s u ∂(μ : Measure Seg)
  have hF : Continuous F :=
    FiniteMeasure.continuous_integral_continuousMap (⟨_,kernel_cont hc hs⟩ : C(Seg,ℝ))
  have hm' : Tendsto F (map ν atTop) (𝓝 (g s)) := by
    rw [tendsto_map'_iff]
    exact (ht _ (Ioo_subset_Icc_self hs)).congr
      (fun n => (hi n s (Ioo_subset_Icc_self hs)).symm)
  have hn : NeBot (𝓝 ρ ⊓ map ν atTop) := hρ
  exact tendsto_nhds_unique ((hF.tendsto ρ).mono_left inf_le_left) (hm'.mono_left inf_le_right)

private def gammaRatio (a b s : ℝ) := Gamma (1-a*s) / Gamma (1-b*s)

private lemma lt_ratio {a b : ℝ} (hb : 0 < b) (hba : b < a) (ha : a < 1) :
    hasLT (Icc (-1) 1) (gammaRatio a b) := by
  have ha0 := hb.trans hba
  obtain ⟨c,hc,hc'⟩ := exists_between (show 1 < 1/a by rw [one_lt_div ha0]; exact ha)
  have hac : a*c < 1 := by rw [mul_comm]; exact (lt_div_iff₀ ha0).mp hc'
  have hc0 : 0 < c := by linarith
  have hz (s : ℝ) (hs : s ∈ Icc (-c) c) : 0 < 1-a*s ∧ 0 < 1-b*s :=
    ⟨by nlinarith [hs.2], by nlinarith [hs.2]⟩
  have hp (t : ℝ) (ht : 0 < t) (n : ℕ) : 0 < GammaSeq t (n+1) := by
    unfold GammaSeq
    apply div_pos (by positivity)
    exact Finset.prod_pos fun _ _ => by positivity
  have h := lt_limit hc0
    (fun n s => GammaSeq (1-a*s) (n+1) / GammaSeq (1-b*s) (n+1))
    (gammaRatio a b) (lt_euler hb hba hac)
    (fun n s hs => div_pos (hp _ (hz s hs).1 n) (hp _ (hz s hs).2 n))
    (fun s hs => ((GammaSeq_tendsto_Gamma (1-a*s)).div
      (GammaSeq_tendsto_Gamma (1-b*s)) (Gamma_pos_of_pos (hz s hs).2).ne').comp
        (tendsto_add_atTop_nat 1))
  obtain ⟨μ,hμ,hm⟩ := h
  exact ⟨μ,hμ,fun s hs => hm s ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩

private lemma increment {a b : ℝ} (hb : 0 < b) (hba : b < a) (ha : a < 1) :
    ∃ ρ : Measure ℝ, IsProbabilityMeasure ρ ∧ (∫ y, exp y ∂ρ) = 1 ∧
      ∀ s ∈ Ioo (0:ℝ) 1, momV b s * (∫ y, exp (s*y) ∂ρ) = momV a s := by
  have ha0 := hb.trans hba
  have hb' := hba.trans ha
  have ga := Gamma_pos_of_pos (show 0 < 1-a by linarith)
  have gb := Gamma_pos_of_pos (show 0 < 1-b by linarith)
  have ga' := Gamma_pos_of_pos (show 0 < 1+a by linarith)
  have gb' := Gamma_pos_of_pos (show 0 < 1+b by linarith)
  have hr := lt_ratio hb hba ha
  have h (d e : ℝ) (hde : ∀ s ∈ Icc (0:ℝ) 1, d + e*s ∈ Icc (-1:ℝ) 1) :=
    lt_shift hr d e hde
  have h₁ := h 0 1 (by intro s hs; constructor <;> linarith [hs.1,hs.2])
  have h₂ := h (-1) 1 (by intro s hs; constructor <;> linarith [hs.1,hs.2])
  have h₃ := h 1 (-1) (by intro s hs; constructor <;> linarith [hs.1,hs.2])
  let C := Gamma (1+b) * Gamma (1-b) / (Gamma (1+a) * Gamma (1-a))
  let A := Gamma (1+a) / Gamma (1+b)
  have hA : 0 < A := by unfold A; positivity
  have hC : 0 ≤ C := by unfold C; positivity
  obtain ⟨ρ,hρ,hm⟩ := lt_scale (lt_mul (lt_mul (lt_mul (lt_exp _ (log A)) h₁) h₂) h₃) hC
  have m (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : (∫ y, exp (s*y) ∂ρ) =
      C * (A^s * gammaRatio a b s * gammaRatio a b (s-1) * gammaRatio a b (1-s)) := by
    rw [hm _ hs]
    dsimp only
    rw [zero_add, one_mul, neg_one_mul, ← sub_eq_add_neg, neg_add_eq_sub,
      rpow_def_of_pos hA, mul_comm s]
  refine ⟨ρ, isProbabilityMeasure_iff_real.mpr ?_, ?_, fun s hs => ?_⟩
  · have h0 := m 0 ⟨le_rfl, zero_le_one⟩
    simp only [zero_mul, exp_zero, integral_const, smul_eq_mul, mul_one, rpow_zero,
      one_mul, zero_sub, sub_zero, gammaRatio, mul_zero, mul_neg, sub_neg_eq_add,
      Gamma_one, div_one] at h0
    rw [h0]; unfold C; field_simp
  · have h1 := m 1 ⟨zero_le_one, le_rfl⟩
    simp only [one_mul, rpow_one, sub_self, gammaRatio, mul_one, mul_zero, sub_zero,
      Gamma_one, div_one] at h1
    rw [h1]; unfold C A; field_simp
  · rw [m _ (Ioo_subset_Icc_self hs)]
    have hs0 : 0 < s := hs.1
    have hs1 : s < 1 := hs.2
    have hg₁ := Gamma_pos_of_pos (show 0 < 1-b*s by nlinarith)
    have hg₂ := Gamma_pos_of_pos (show 0 < 1-b*(s-1) by nlinarith)
    have hg₃ := Gamma_pos_of_pos (show 0 < 1-b*(1-s) by nlinarith)
    unfold momV C A gammaRatio
    rw [div_rpow ga'.le gb'.le]
    field_simp

-- An open interval of real Mellin values suffices: tilt at its midpoint,
-- continue on the vertical strip, then undo the tilt.
private lemma local_mgf_ext {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ t ∈ Ioo (-1/2:ℝ) (1/2), mgf id μ t = mgf id ν t ∧ 0 < mgf id μ t) :
    μ = ν := by
  let D := Ioo (-1/2:ℝ) (1/2)
  have h0 : (0:ℝ) ∈ D := by constructor <;> norm_num
  have ha (ρ : Measure ℝ) (hρ : ∀ t ∈ D, 0 < mgf id ρ t) :
      AnalyticOnNhd ℂ (complexMGF id ρ) (Complex.reLm ⁻¹' D) := by
    have hi : D ⊆ integrableExpSet id ρ := fun t ht =>
      Integrable.of_integral_ne_zero (hρ t ht).ne'
    exact fun z hz => analyticAt_complexMGF (interior_maximal hi isOpen_Ioo hz)
  have hμ := ha μ (fun t ht => (h t ht).2)
  have hν := ha ν (fun t ht => (h t ht).1 ▸ (h t ht).2)
  have he : EqOn (complexMGF id μ) (complexMGF id ν) (Complex.reLm ⁻¹' D) := by
    refine hμ.eqOn_of_preconnected_of_frequently_eq hν
      ((convex_Ioo _ _).linear_preimage Complex.reLm).isPreconnected
      (z₀ := (↑(0:ℝ) : ℂ)) h0 (lift_freq ?_)
    filter_upwards [isOpen_Ioo.mem_nhds h0] with t ht
    rw [complexMGF_ofReal, complexMGF_ofReal, (h t ht).1]
  apply Measure.ext_of_charFun
  funext t
  rw [← complexMGF_id_mul_I, ← complexMGF_id_mul_I]
  apply he
  change ((t : ℂ) * Complex.I).re ∈ D
  simpa using h0

private lemma log_lt_ext {μ ν : Measure ℝ}
    (h : ∀ s ∈ Ioo (0:ℝ) 1, (∫ x, exp (s*x) ∂μ) = (∫ x, exp (s*x) ∂ν) ∧
      0 < ∫ x, exp (s*x) ∂μ) : μ = ν := by
  let w := fun x : ℝ => exp (1/2*x)
  let v := fun x : ℝ => exp (-(1/2*x))
  have hm : Measurable w := by unfold w; fun_prop
  have hw : ∀ x, 0 ≤ w x := fun _ => (exp_pos _).le
  have hm' (ρ : Measure ℝ) (t : ℝ) :
      mgf id (weight ρ w) t = ∫ x, exp ((1/2+t)*x) ∂ρ := by
    rw [mgf, weight_int hm hw]
    simp_rw [w, id_eq, ← exp_add, add_mul]
  have he (ρ : Measure ℝ) : weight (weight ρ w) v = ρ := by
    unfold weight
    rw [← withDensity_mul _ hm.ennreal_ofReal (by unfold v; fun_prop)]
    have hwv : (fun x => ENNReal.ofReal (w x)) * (fun x => ENNReal.ofReal (v x)) =
        (1 : ℝ → ℝ≥0∞) := by
      ext x
      rw [Pi.mul_apply, ← ENNReal.ofReal_mul (hw x)]
      simp [w,v,← exp_add]
    rw [hwv, withDensity_one]
  obtain ⟨hmn,hp⟩ := h (1/2) (by constructor <;> norm_num)
  have hμ : IsFiniteMeasure (weight μ w) := weight_fin (.of_integral_ne_zero hp.ne') hw
  have hν : IsFiniteMeasure (weight ν w) :=
    weight_fin (.of_integral_ne_zero (hmn.symm.trans_ne hp.ne')) hw
  have heq : weight μ w = weight ν w := by
    apply local_mgf_ext
    intro t ht
    rw [hm', hm']
    exact h _ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  exact (he μ).symm.trans ((congrArg (fun ρ => weight ρ v) heq).trans (he ν))

private lemma powers_ext {μ ν : Measure ℝ} (hμ : ∀ᵐ x ∂μ, 0 < x) (hν : ∀ᵐ x ∂ν, 0 < x)
    (h : ∀ s ∈ Ioo (0:ℝ) 1, (∫ x, x^s ∂μ) = (∫ x, x^s ∂ν) ∧ 0 < ∫ x, x^s ∂μ) :
    μ = ν := by
  have hlog (ρ : Measure ℝ) (hρ : ∀ᵐ x ∂ρ, 0 < x) (s : ℝ) :
      (∫ y, exp (s*y) ∂ρ.map log) = ∫ x, x^s ∂ρ := by
    rw [integral_map measurable_log.aemeasurable (by fun_prop)]
    apply integral_congr_ae
    filter_upwards [hρ] with x hx
    rw [rpow_def_of_pos hx, mul_comm]
  have he (ρ : Measure ℝ) (hρ : ∀ᵐ x ∂ρ, 0 < x) : (ρ.map log).map exp = ρ := by
    rw [Measure.map_map measurable_exp measurable_log]
    exact (Measure.map_congr (hρ.mono fun x hx => exp_log hx)).trans Measure.map_id
  have hm : μ.map log = ν.map log := by
    apply log_lt_ext
    intro s hs
    rw [hlog μ hμ, hlog ν hν]
    exact h s hs
  rw [← he μ hμ, hm, he ν hν]

private lemma support_line {f : ℝ → ℝ} (hf : ConvexOn ℝ (Ioi 0) f)
    {x : ℝ} (hx : 0 < x) :
    ∃ m : ℝ, ∀ y : ℝ, 0 < y → f x + m * (y-x) ≤ f y := by
  have hi : x ∈ interior (Ioi (0:ℝ)) := by rw [isOpen_Ioi.interior_eq]; exact hx
  refine ⟨derivWithin f (Ioi x) x, fun y hy => ?_⟩
  rcases lt_trichotomy x y with h | h | h
  · have hs := hf.rightDeriv_le_slope_of_mem_interior hi hy h
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr h)] at hs
    linarith
  · simp [h]
  · have hs := (hf.slope_le_leftDeriv_of_mem_interior hy hi h).trans
      (hf.leftDeriv_le_rightDeriv_of_mem_interior hi)
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr h)] at hs
    linarith

private lemma mult_order {μ ρ : Measure ℝ} [SFinite μ] [IsProbabilityMeasure ρ]
    (hp : ∀ᵐ x ∂μ, 0 < x) (he : (∫ y, exp y ∂ρ) = 1) :
    ConvexOrder μ ((μ.prod ρ).map (fun p => p.1 * exp p.2)) := by
  intro f hf hi hj
  have hm : Measurable (fun p : ℝ × ℝ => p.1 * exp p.2) := by fun_prop
  have hk : Integrable (fun p => f (p.1 * exp p.2)) (μ.prod ρ) := hj.comp_measurable hm
  rw [integral_map hm.aemeasurable hj.1, integral_prod _ hk]
  apply integral_mono_ae hi hk.integral_prod_left
  filter_upwards [hp,hk.prod_right_ae] with x hx hfx
  obtain ⟨m,hm⟩ := support_line hf hx
  have hei : Integrable exp ρ := .of_integral_ne_zero (he.trans_ne one_ne_zero)
  have hmi : Integrable (fun y => m * (x * exp y - x)) ρ :=
    ((hei.const_mul x).sub (integrable_const x)).const_mul m
  have hle : (∫ y, f x + m * (x * exp y - x) ∂ρ) ≤ ∫ y, f (x * exp y) ∂ρ :=
    integral_mono_ae ((integrable_const _).add hmi) hfx
      (ae_of_all _ fun y => hm _ (mul_pos hx (exp_pos y)))
  rw [integral_add (integrable_const _) hmi, integral_const_mul,
    integral_sub (hei.const_mul x) (integrable_const x), integral_const_mul, he] at hle
  simpa using hle

theorem solution(β α : ℝ) (_hβ : 1/2 ≤ β) (_hβα : β < α) (_hα : α < 1)
    (μ βLaw : MeasureTheory.Measure ℝ) (_hμ : Stable α μ) (_hβLaw : Stable β βLaw) :
    ConvexOrder (normalized β βLaw) (normalized α μ) := by
  have hb : 0 < β := by linarith
  have ha := hb.trans _hβα
  have hp := norm_pos_ae hb _hβLaw
  have := _hβLaw.1
  have := factor_sf β
  have hsf : SFinite (normalized β βLaw) := by unfold normalized; infer_instance
  obtain ⟨ρ,hρ,he,hm⟩ := increment hb _hβα _hα
  let F := fun p : ℝ × ℝ => p.1 * exp p.2
  have hF : Measurable F := by unfold F; fun_prop
  have hpos : ∀ᵐ x ∂((normalized β βLaw).prod ρ).map F, 0 < x := by
    rw [ae_map_iff hF.aemeasurable measurableSet_Ioi]
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hp] with p hp'
    exact mul_pos hp' (exp_pos _)
  have hlaw : normalized α μ = ((normalized β βLaw).prod ρ).map F := by
    apply powers_ext (norm_pos_ae ha _hμ) hpos
    intro s hs
    rw [norm_power _hμ (_hβ.trans _hβα.le) _hα hs.1 hs.2]
    refine ⟨?_, momV_pos ha _hα hs.1 hs.2⟩
    rw [integral_map hF.aemeasurable (by fun_prop), ← hm s hs,
      ← norm_power _hβLaw _hβ (_hβα.trans _hα) hs.1 hs.2, ← integral_prod_mul]
    apply integral_congr_ae
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hp] with p hp'
    unfold F
    rw [mul_rpow hp'.le (exp_pos _).le, mul_comm s, exp_mul]
  rw [hlaw]
  exact mult_order hp he
