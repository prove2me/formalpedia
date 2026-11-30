-- Prove2me | solution 1 for LL_DigammaBinet32_1128.digamma_binet_three_halves_le
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-29T12:09:14.488598+00:00
-- url     : https://prove2.me/submissions/6d5ae463-053d-4029-bd99-06064603bea5

import Mathlib

open Complex Filter Topology Finset
open scoped Real

namespace DigammaBinet32_Sol

noncomputable def binetDiff (s : ℂ) : ℂ :=
  Complex.digamma s - (Complex.log s - 1 / (2 * s))

noncomputable def stepG (w : ℂ) : ℂ :=
  2 * w / (1 - w ^ 2) - (Complex.log (1 + w) - Complex.log (1 - w))

noncomputable def stepW (s : ℂ) : ℂ :=
  1 / (2 * s + 1)

noncomputable def stepDelta (s : ℂ) : ℂ :=
  stepG (stepW s)

noncomputable def stepBound (r : ℝ) : ℝ :=
  (4 / 3 : ℝ) * r ^ 3 + (8 / 5 : ℝ) * r ^ 5 / (1 - r ^ 2) ^ 2

noncomputable def binetLimit (s : ℂ) : ℂ :=
  binetDiff s + ∑' k : ℕ, stepDelta (s + k)

noncomputable def realDigamma (x : ℝ) : ℝ :=
  deriv (Real.log ∘ Real.Gamma) x

/-! ### Part A: Complex Log & Difference Identity -/

lemma log_div_of_re_pos {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
    Complex.log (a / b) = Complex.log a - Complex.log b := by
  have ha0 : a ≠ 0 := fun h => by rw [h, zero_re] at ha; linarith
  have hb0 : b ≠ 0 := fun h => by rw [h, zero_re] at hb; linarith
  have harga : |a.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl ha)
  have hargb : |b.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hb)
  have him_gt : -Real.pi < (Complex.log a - Complex.log b).im := by
    rw [sub_im, log_im, log_im]
    linarith [(abs_lt.mp harga).1, (abs_lt.mp hargb).2]
  have him_le : (Complex.log a - Complex.log b).im ≤ Real.pi := by
    rw [sub_im, log_im, log_im]
    linarith [(abs_lt.mp harga).2, (abs_lt.mp hargb).1]
  have hexp : Complex.exp (Complex.log a - Complex.log b) = a / b := by
    rw [Complex.exp_sub, Complex.exp_log ha0, Complex.exp_log hb0]
  rw [← hexp, Complex.log_exp him_gt him_le]

lemma binetDiff_add_one_sub {s : ℂ} (hs : 0 < s.re) :
    binetDiff (s + 1) - binetDiff s = stepDelta s := by
  have hs0 : s ≠ 0 := fun h => by rw [h, zero_re] at hs; linarith
  have hs10 : s + 1 ≠ 0 := fun h => by
    have hre : (s + 1).re = 0 := by rw [h, zero_re]
    rw [add_re, one_re] at hre
    linarith
  have hne_neg : ∀ m : ℕ, s ≠ -(m : ℂ) := by
    intro m hm
    have hre : s.re = -(m : ℝ) := by simpa using congrArg Complex.re hm
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hdig : Complex.digamma (s + 1) = Complex.digamma s + s⁻¹ :=
    Complex.digamma_apply_add_one s hne_neg
  have h2s1_re : 1 < (2 * s + 1).re := by
    simp only [add_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero, one_re]
    linarith
  have h2s1_norm : 1 < ‖2 * s + 1‖ := lt_of_lt_of_le h2s1_re (Complex.re_le_norm _)
  have h2s1_ne : 2 * s + 1 ≠ 0 := fun h => by rw [h, norm_zero] at h2s1_norm; linarith
  set w : ℂ := stepW s with hwdef
  have hw_lt : ‖w‖ < 1 := by
    rw [hwdef, stepW, one_div, norm_inv]
    exact inv_lt_one_of_one_lt₀ h2s1_norm
  have h1pw_re : 0 < (1 + w).re := by
    have hle : -w.re ≤ ‖w‖ := le_trans (neg_le_abs w.re) (Complex.abs_re_le_norm w)
    rw [add_re, one_re]
    linarith
  have h1mw_re : 0 < (1 - w).re := by
    have hle : w.re ≤ ‖w‖ := Complex.re_le_norm w
    rw [sub_re, one_re]
    linarith
  have hs1_re : 0 < (s + 1).re := by
    rw [add_re, one_re]
    linarith
  have h1pw_eq : 1 + w = 2 * (s + 1) / (2 * s + 1) := by
    rw [hwdef, stepW]
    field_simp [h2s1_ne]
    ring
  have h1mw_eq : 1 - w = 2 * s / (2 * s + 1) := by
    rw [hwdef, stepW]
    field_simp [h2s1_ne]
    ring
  have hratio : (s + 1) / s = (1 + w) / (1 - w) := by
    rw [h1pw_eq, h1mw_eq, div_div_div_cancel_right₀ h2s1_ne,
      mul_div_mul_left _ _ (by norm_num : (2 : ℂ) ≠ 0)]
  have hlog : Complex.log (s + 1) - Complex.log s =
      Complex.log (1 + w) - Complex.log (1 - w) := by
    rw [← log_div_of_re_pos hs1_re hs, hratio, log_div_of_re_pos h1pw_re h1mw_re]
  have h1mw2_eq : 1 - w ^ 2 = (1 - w) * (1 + w) := by ring
  have halg : s⁻¹ + (1 / (2 * (s + 1)) - 1 / (2 * s)) = 2 * w / (1 - w ^ 2) := by
    rw [h1mw2_eq, h1mw_eq, h1pw_eq, hwdef, stepW]
    field_simp [hs0, hs10, h2s1_ne]
    ring
  dsimp only [binetDiff, stepDelta, stepG]
  rw [hdig]
  have h1 : Complex.digamma s + s⁻¹ - (Complex.log (s + 1) - 1 / (2 * (s + 1))) -
      (Complex.digamma s - (Complex.log s - 1 / (2 * s))) =
      (s⁻¹ + (1 / (2 * (s + 1)) - 1 / (2 * s))) - (Complex.log (s + 1) - Complex.log s) := by
    ring
  rw [h1, hlog, halg]

lemma binetDiff_add_nat_sub {s : ℂ} (hs : 0 < s.re) (N : ℕ) :
    binetDiff (s + N) - binetDiff s = ∑ k ∈ Finset.range N, stepDelta (s + k) := by
  induction N with
  | zero => simp
  | succ n ih =>
    have hsn_re : 0 < (s + n).re := by
      rw [add_re, natCast_re]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hstep := binetDiff_add_one_sub hsn_re
    have hadd : s + ((n + 1 : ℕ) : ℂ) = (s + n) + 1 := by push_cast; ring
    rw [hadd, Finset.sum_range_succ]
    calc
      binetDiff ((s + n) + 1) - binetDiff s
          = (binetDiff ((s + n) + 1) - binetDiff (s + n)) + (binetDiff (s + n) - binetDiff s) := by
              ring
      _ = stepDelta (s + n) + ∑ k ∈ Finset.range n, stepDelta (s + k) := by rw [hstep, ih]
      _ = ∑ k ∈ Finset.range n, stepDelta (s + k) + stepDelta (s + n) := add_comm _ _

/-! ### Part B: FTC Integral Formula and Sharp Norm Bound for `stepG` -/

lemma hasDerivAt_stepG {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt stepG (4 * z ^ 2 / (1 - z ^ 2) ^ 2) z := by
  have h1pz_re : 0 < (1 + z).re := by
    have : -z.re ≤ ‖z‖ := le_trans (neg_le_abs z.re) (Complex.abs_re_le_norm z)
    rw [add_re, one_re]
    linarith
  have h1mz_re : 0 < (1 - z).re := by
    have : z.re ≤ ‖z‖ := Complex.re_le_norm z
    rw [sub_re, one_re]
    linarith
  have h1pz_slit : 1 + z ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl h1pz_re)
  have h1mz_slit : 1 - z ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl h1mz_re)
  have h1pz_ne : 1 + z ≠ 0 := Complex.slitPlane_ne_zero h1pz_slit
  have h1mz_ne : 1 - z ≠ 0 := Complex.slitPlane_ne_zero h1mz_slit
  have h1mz2_ne : 1 - z ^ 2 ≠ 0 := by
    have h : 1 - z ^ 2 = (1 - z) * (1 + z) := by ring
    rw [h]
    exact mul_ne_zero h1mz_ne h1pz_ne
  have hnum : HasDerivAt (fun u : ℂ => 2 * u) 2 z := by
    simpa using (hasDerivAt_id z).const_mul (2 : ℂ)
  have hden : HasDerivAt (fun u : ℂ => 1 - u ^ 2) (-(2 * z)) z := by
    simpa using (hasDerivAt_const z (1 : ℂ)).fun_sub (hasDerivAt_pow 2 z)
  have hrat : HasDerivAt (fun u : ℂ => 2 * u / (1 - u ^ 2))
      ((2 * (1 - z ^ 2) - 2 * z * (-(2 * z))) / (1 - z ^ 2) ^ 2) z :=
    hnum.fun_div hden h1mz2_ne
  have hlogp : HasDerivAt (fun u : ℂ => Complex.log (1 + u)) (1 / (1 + z)) z := by
    simpa using ((hasDerivAt_const z (1 : ℂ)).fun_add (hasDerivAt_id z)).clog h1pz_slit
  have hlogm : HasDerivAt (fun u : ℂ => Complex.log (1 - u)) ((-1) / (1 - z)) z := by
    simpa using ((hasDerivAt_const z (1 : ℂ)).fun_sub (hasDerivAt_id z)).clog h1mz_slit
  have hcomb : HasDerivAt stepG
      (((2 * (1 - z ^ 2) - 2 * z * (-(2 * z))) / (1 - z ^ 2) ^ 2) -
        (1 / (1 + z) - (-1) / (1 - z))) z :=
    hrat.fun_sub (hlogp.fun_sub hlogm)
  convert hcomb using 1
  field_simp [h1pz_ne, h1mz_ne, h1mz2_ne]
  ring

lemma norm_stepG_le {w : ℂ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hw : ‖w‖ ≤ r) :
    ‖stepG w‖ ≤ stepBound r := by
  let f : ℝ → ℂ := fun t => stepG ((t : ℂ) * w)
  let f' : ℝ → ℂ := fun t => 4 * ((t : ℂ) * w) ^ 2 / (1 - ((t : ℂ) * w) ^ 2) ^ 2 * w
  have hu_lt : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖(t : ℂ) * w‖ < 1 := by
    intro t ht
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    calc
      t * ‖w‖ ≤ 1 * r := mul_le_mul ht.2 hw (norm_nonneg w) (by positivity)
      _ = r := one_mul r
      _ < 1 := hr1
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt f (f' t) t := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    have hdz := hasDerivAt_stepG (hu_lt t ht)
    have hline : HasDerivAt (fun x : ℝ => (x : ℂ) * w) w t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const w
    simpa [f, f', Function.comp_def, smul_eq_mul, mul_comm] using hdz.scomp t hline
  have hcont_f' : ContinuousOn f' (Set.uIcc (0 : ℝ) 1) := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    have h1mz2_ne : 1 - ((t : ℂ) * w) ^ 2 ≠ 0 := by
      intro h
      have hnorm : ‖((t : ℂ) * w) ^ 2‖ = 1 := by
        have : ((t : ℂ) * w) ^ 2 = 1 := sub_eq_zero.mp h |>.symm
        rw [this, norm_one]
      rw [norm_pow] at hnorm
      have hlt : ‖(t : ℂ) * w‖ ^ 2 < 1 := by
        have := hu_lt t ht
        nlinarith [norm_nonneg ((t : ℂ) * w)]
      linarith
    have hcont_u : Continuous fun x : ℝ => (x : ℂ) * w :=
      Complex.continuous_ofReal.mul continuous_const
    refine ContinuousAt.continuousWithinAt ?_
    change ContinuousAt (fun x : ℝ =>
      4 * ((x : ℂ) * w) ^ 2 / (1 - ((x : ℂ) * w) ^ 2) ^ 2 * w) t
    fun_prop (disch := exact pow_ne_zero 2 h1mz2_ne)
  have hint_f' : IntervalIntegrable f' MeasureTheory.volume 0 1 :=
    hcont_f'.intervalIntegrable
  have hftc : ∫ t in (0 : ℝ)..1, f' t = f 1 - f 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_f'
  have hf0 : f 0 = 0 := by
    simp [f, stepG]
  have hf1 : f 1 = stepG w := by
    simp [f]
  have hstepG_eq : stepG w = ∫ t in (0 : ℝ)..1, f' t := by
    rw [hftc, hf1, hf0, sub_zero]
  let g : ℝ → ℝ := fun t => 4 * r ^ 3 * (t ^ 2 + 2 * r ^ 2 / (1 - r ^ 2) ^ 2 * t ^ 4)
  have hr2_lt1 : r ^ 2 < 1 := by nlinarith
  have h1mr2_pos : 0 < 1 - r ^ 2 := sub_pos.mpr hr2_lt1
  have hbound : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ‖f' t‖ ≤ g t := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1.le
    have ht1 : t ≤ 1 := ht.2
    have htw : ‖(t : ℂ) * w‖ ≤ t * r := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0]
      exact mul_le_mul_of_nonneg_left hw ht0
    have htw2 : ‖((t : ℂ) * w) ^ 2‖ ≤ t ^ 2 * r ^ 2 := by
      rw [norm_pow]
      calc
        ‖(t : ℂ) * w‖ ^ 2 ≤ (t * r) ^ 2 := by
          gcongr
        _ = t ^ 2 * r ^ 2 := by ring
    have ht2r2_le : t ^ 2 * r ^ 2 ≤ r ^ 2 := by
      have : t ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg r]
    have h1mt2r2_pos : 0 < 1 - t ^ 2 * r ^ 2 := by linarith
    have hden_lb : 1 - t ^ 2 * r ^ 2 ≤ ‖1 - ((t : ℂ) * w) ^ 2‖ := by
      have htri : ‖(1 : ℂ)‖ - ‖((t : ℂ) * w) ^ 2‖ ≤ ‖1 - ((t : ℂ) * w) ^ 2‖ :=
        norm_sub_norm_le _ _
      rw [norm_one] at htri
      linarith
    have hden_sq : (1 - t ^ 2 * r ^ 2) ^ 2 ≤ ‖(1 - ((t : ℂ) * w) ^ 2) ^ 2‖ := by
      rw [norm_pow]
      gcongr
    have hinv_le : (‖(1 - ((t : ℂ) * w) ^ 2) ^ 2‖)⁻¹ ≤ (1 - t ^ 2 * r ^ 2)⁻¹ ^ 2 := by
      rw [inv_pow]
      exact inv_anti₀ (sq_pos_of_pos h1mt2r2_pos) hden_sq
    have hrecip_le : 1 / (1 - t ^ 2 * r ^ 2) ^ 2 ≤ 1 + 2 * t ^ 2 * r ^ 2 / (1 - r ^ 2) ^ 2 := by
      have h1mt2r2_ne : 1 - t ^ 2 * r ^ 2 ≠ 0 := h1mt2r2_pos.ne'
      have h1mr2_ne : 1 - r ^ 2 ≠ 0 := h1mr2_pos.ne'
      have hle_den : (1 - r ^ 2) ^ 2 ≤ (1 - t ^ 2 * r ^ 2) ^ 2 := by
        gcongr
      have hnum_le : 2 * (t ^ 2 * r ^ 2) - (t ^ 2 * r ^ 2) ^ 2 ≤ 2 * (t ^ 2 * r ^ 2) := by
        linarith [sq_nonneg (t ^ 2 * r ^ 2)]
      have hdiff : 1 / (1 - t ^ 2 * r ^ 2) ^ 2 - 1 =
          (2 * (t ^ 2 * r ^ 2) - (t ^ 2 * r ^ 2) ^ 2) / (1 - t ^ 2 * r ^ 2) ^ 2 := by
        field_simp [h1mt2r2_ne]
        ring
      have hstep1 : (2 * (t ^ 2 * r ^ 2) - (t ^ 2 * r ^ 2) ^ 2) / (1 - t ^ 2 * r ^ 2) ^ 2 ≤
          (2 * (t ^ 2 * r ^ 2)) / (1 - t ^ 2 * r ^ 2) ^ 2 := by
        gcongr
      have hstep2 : (2 * (t ^ 2 * r ^ 2)) / (1 - t ^ 2 * r ^ 2) ^ 2 ≤
          (2 * (t ^ 2 * r ^ 2)) / (1 - r ^ 2) ^ 2 := by
        gcongr
      have hring : 2 * (t ^ 2 * r ^ 2) / (1 - r ^ 2) ^ 2 = 2 * t ^ 2 * r ^ 2 / (1 - r ^ 2) ^ 2 := by
        ring
      linarith
    have hnorm_f' : ‖f' t‖ =
        4 * ‖(t : ℂ) * w‖ ^ 2 * ‖w‖ / ‖(1 - ((t : ℂ) * w) ^ 2) ^ 2‖ := by
      dsimp only [f']
      rw [norm_mul, norm_div, norm_mul, norm_pow]
      simp only [Complex.norm_ofNat]
      ring
    rw [hnorm_f', div_eq_mul_inv]
    calc
      4 * ‖(t : ℂ) * w‖ ^ 2 * ‖w‖ * (‖(1 - ((t : ℂ) * w) ^ 2) ^ 2‖)⁻¹
          ≤ 4 * (t ^ 2 * r ^ 2) * r * (1 - t ^ 2 * r ^ 2)⁻¹ ^ 2 := by
            gcongr
            · rw [← norm_pow]; exact htw2
      _ = 4 * r ^ 3 * t ^ 2 * (1 / (1 - t ^ 2 * r ^ 2) ^ 2) := by rw [inv_pow, one_div]; ring
      _ ≤ 4 * r ^ 3 * t ^ 2 * (1 + 2 * t ^ 2 * r ^ 2 / (1 - r ^ 2) ^ 2) := by
            gcongr
      _ = g t := by dsimp only [g]; ring
  have hint_g : IntervalIntegrable g MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable
    dsimp only [g]
    fun_prop
  have hnorm_int : ‖∫ t in (0 : ℝ)..1, f' t‖ ≤ ∫ t in (0 : ℝ)..1, g t :=
    intervalIntegral.norm_integral_le_of_norm_le (by norm_num)
      (MeasureTheory.ae_of_all _ hbound) hint_g
  have hg_eval : ∫ t in (0 : ℝ)..1, g t = stepBound r := by
    dsimp only [g]
    rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) 0 1)
          (Continuous.intervalIntegrable (by fun_prop) 0 1),
        intervalIntegral.integral_const_mul]
    simp only [integral_pow, one_pow, zero_pow (by norm_num : 2 + 1 ≠ 0),
      zero_pow (by norm_num : 4 + 1 ≠ 0), sub_zero]
    norm_num
    dsimp only [stepBound]
    ring
  rw [hstepG_eq]
  exact hnorm_int.trans_eq hg_eval

lemma norm_stepDelta_le {s : ℂ} (hs : 0 < s.re) :
    ‖stepDelta s‖ ≤ stepBound (1 / (2 * s.re + 1)) := by
  have h2s1_re : 1 < (2 * s + 1).re := by
    simp only [add_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero, one_re]
    linarith
  have hnorm_ge : 2 * s.re + 1 ≤ ‖2 * s + 1‖ := by
    have := Complex.re_le_norm (2 * s + 1)
    simpa [add_re, mul_re] using this
  have hpos : 0 < 2 * s.re + 1 := by linarith
  have hw : ‖stepW s‖ ≤ 1 / (2 * s.re + 1) := by
    rw [stepW, one_div, one_div, norm_inv]
    exact inv_anti₀ hpos hnorm_ge
  have hr0 : 0 ≤ 1 / (2 * s.re + 1) := by positivity
  have hr1 : 1 / (2 * s.re + 1) < 1 := by
    rw [div_lt_one hpos]
    linarith
  exact norm_stepG_le hr0 hr1 hw

lemma stepBound_le_mul_cube {r R : ℝ} (hr0 : 0 ≤ r) (hrR : r ≤ R) (hR1 : R < 1) :
    stepBound r ≤ ((4 / 3 : ℝ) + (8 / 5 : ℝ) * R ^ 2 / (1 - R ^ 2) ^ 2) * r ^ 3 := by
  have hR0 : 0 ≤ R := hr0.trans hrR
  have hR2 : R ^ 2 < 1 := by nlinarith
  have hr2 : r ^ 2 ≤ R ^ 2 := by gcongr
  have h1mR2_pos : 0 < 1 - R ^ 2 := sub_pos.mpr hR2
  have h1mr2_le : 1 - R ^ 2 ≤ 1 - r ^ 2 := by linarith
  have hfrac : r ^ 2 / (1 - r ^ 2) ^ 2 ≤ R ^ 2 / (1 - R ^ 2) ^ 2 := by
    gcongr
  have hr3 : 0 ≤ r ^ 3 := pow_nonneg hr0 3
  have hmul : (8 / 5 : ℝ) * (r ^ 2 / (1 - r ^ 2) ^ 2) * r ^ 3 ≤
      (8 / 5 : ℝ) * (R ^ 2 / (1 - R ^ 2) ^ 2) * r ^ 3 := by
    gcongr
  have hrew1 : (8 / 5 : ℝ) * r ^ 5 / (1 - r ^ 2) ^ 2 =
      (8 / 5 : ℝ) * (r ^ 2 / (1 - r ^ 2) ^ 2) * r ^ 3 := by ring
  have hrew2 : ((4 / 3 : ℝ) + (8 / 5 : ℝ) * R ^ 2 / (1 - R ^ 2) ^ 2) * r ^ 3 =
      (4 / 3 : ℝ) * r ^ 3 + (8 / 5 : ℝ) * (R ^ 2 / (1 - R ^ 2) ^ 2) * r ^ 3 := by ring
  dsimp only [stepBound]
  linarith

/-! ### Part C: Holomorphy of `binetLimit` on `{s : ℂ | 1 < s.re}` -/

lemma stepDelta_norm_le_on_U {s : ℂ} (hs : 1 < s.re) (k : ℕ) :
    ‖stepDelta (s + k)‖ ≤ 2 / ((k : ℝ) + 1) ^ 2 := by
  have hsk_re : 0 < (s + k).re := by
    rw [add_re, natCast_re]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have h1 := norm_stepDelta_le hsk_re
  set r : ℝ := 1 / (2 * (s + k).re + 1)
  have hr0 : 0 ≤ r := by positivity
  have hr_le : r ≤ 1 / (2 * (k : ℝ) + 3) :=
    one_div_le_one_div_of_le (by positivity) (by rw [add_re, natCast_re]; linarith)
  have hinv_le : 1 / (2 * (k : ℝ) + 3) ≤ 1 / 3 := by
    gcongr
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have h2 := stepBound_le_mul_cube hr0 (hr_le.trans hinv_le) (by norm_num : (1 / 3 : ℝ) < 1)
  have hc_le : (4 / 3 : ℝ) + (8 / 5 : ℝ) * (1 / 3 : ℝ) ^ 2 / (1 - (1 / 3 : ℝ) ^ 2) ^ 2 ≤ 2 := by
    norm_num
  have hr3_le : r ^ 3 ≤ 1 / ((k : ℝ) + 1) ^ 2 := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have h2k3_ge : (k : ℝ) + 1 ≤ 2 * (k : ℝ) + 3 := by
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hle1 : r ≤ 1 / ((k : ℝ) + 1) := hr_le.trans (by gcongr)
    calc
      r ^ 3 ≤ (1 / ((k : ℝ) + 1)) ^ 3 := by gcongr
      _ = (1 / ((k : ℝ) + 1)) ^ 2 * (1 / ((k : ℝ) + 1)) := by ring
      _ ≤ (1 / ((k : ℝ) + 1)) ^ 2 * 1 := by
        gcongr
        rw [div_le_one (by positivity)]
        exact hk1
      _ = 1 / ((k : ℝ) + 1) ^ 2 := by rw [one_div_pow]; ring
  calc
    ‖stepDelta (s + k)‖ ≤ stepBound r := h1
    _ ≤ ((4 / 3 : ℝ) + (8 / 5 : ℝ) * (1 / 3 : ℝ) ^ 2 / (1 - (1 / 3 : ℝ) ^ 2) ^ 2) * r ^ 3 := h2
    _ ≤ 2 * (1 / ((k : ℝ) + 1) ^ 2) := by
      gcongr
    _ = 2 / ((k : ℝ) + 1) ^ 2 := by ring

lemma summable_majorant : Summable (fun k : ℕ => 2 / ((k : ℝ) + 1) ^ 2) := by
  have hbase : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hshift : Summable (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1) ^ 2) :=
    (hbase.comp_injective Nat.succ_injective).congr fun k => by
      simp [Function.comp_apply, Nat.cast_add, Nat.cast_one]
  simpa [div_eq_mul_inv] using hshift.mul_left 2

lemma summable_stepDelta {s : ℂ} (hs : 1 < s.re) :
    Summable (fun k : ℕ => stepDelta (s + k)) :=
  Summable.of_norm_bounded summable_majorant (stepDelta_norm_le_on_U hs)

lemma tendsto_binetDiff_add_nat {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun N : ℕ => binetDiff (s + N)) atTop (𝓝 (binetLimit s)) := by
  have hs0 : 0 < s.re := by linarith
  have hEq : (fun N : ℕ => binetDiff (s + N)) =
      fun N : ℕ => binetDiff s + ∑ k ∈ Finset.range N, stepDelta (s + k) := by
    funext N
    have h := binetDiff_add_nat_sub hs0 N
    exact eq_add_of_sub_eq' h
  rw [hEq]
  exact tendsto_const_nhds.add (summable_stepDelta hs).hasSum.tendsto_sum_nat

lemma differentiableOn_stepDelta_add (k : ℕ) :
    DifferentiableOn ℂ (fun s : ℂ => stepDelta (s + k)) {s : ℂ | 1 < s.re} := by
  intro s hs
  have hsre : 1 < s.re := hs
  have hsk_re : 1 < (s + k).re := by
    rw [add_re, natCast_re]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have h2_re : 3 < (2 * (s + k) + 1).re := by
    simp only [add_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero, one_re, natCast_re]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have h2_norm : 3 < ‖2 * (s + k) + 1‖ := lt_of_lt_of_le h2_re (Complex.re_le_norm _)
  have h2_ne : 2 * (s + k) + 1 ≠ 0 := fun h => by rw [h, norm_zero] at h2_norm; linarith
  have hw_lt : ‖stepW (s + k)‖ < 1 := by
    rw [stepW, one_div, norm_inv]
    exact inv_lt_one_of_one_lt₀ (by linarith)
  have hW_diff : DifferentiableAt ℂ (fun z : ℂ => stepW (z + k)) s := by
    dsimp only [stepW]
    refine DifferentiableAt.div (differentiableAt_const 1) ?_ h2_ne
    exact ((differentiableAt_id.add (differentiableAt_const (k : ℂ))).const_mul 2).add
      (differentiableAt_const 1)
  exact ((hasDerivAt_stepG hw_lt).differentiableAt.comp s hW_diff).differentiableWithinAt

lemma differentiableOn_binetLimit :
    DifferentiableOn ℂ binetLimit {s : ℂ | 1 < s.re} := by
  have hUopen : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hGamma : DifferentiableOn ℂ Complex.Gamma {s : ℂ | 1 < s.re} := by
    intro z hz
    refine (Complex.differentiableAt_Gamma z ?_).differentiableWithinAt
    intro m hm
    have hre : z.re = -(m : ℝ) := by simpa using congrArg Complex.re hm
    have hzre : 1 < z.re := hz
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hGammaAna : AnalyticOnNhd ℂ Complex.Gamma {s : ℂ | 1 < s.re} :=
    hGamma.analyticOnNhd hUopen
  have hdiff : DifferentiableOn ℂ binetDiff {s : ℂ | 1 < s.re} := by
    intro z hz
    have hzre : 1 < z.re := hz
    have hΓne : Complex.Gamma z ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
    have hψ : DifferentiableAt ℂ Complex.digamma z := by
      have heq : Complex.digamma = fun w => deriv Complex.Gamma w / Complex.Gamma w := by
        funext w; rw [Complex.digamma_def, logDeriv_apply]
      rw [heq]
      exact (hGammaAna z hz).deriv.differentiableAt.div (hGammaAna z hz).differentiableAt hΓne
    have hzslit : z ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith))
    have hlog : DifferentiableAt ℂ Complex.log z := differentiableAt_id.clog hzslit
    have h2z : 2 * z ≠ 0 := fun h => by
      have : 2 * z.re = 0 := by simpa using congrArg Complex.re h
      linarith
    have hinv : DifferentiableAt ℂ (fun w => 1 / (2 * w)) z :=
      (differentiableAt_const 1).div (differentiableAt_id.const_mul 2) h2z
    exact (hψ.sub (hlog.sub hinv)).differentiableWithinAt
  have hts : DifferentiableOn ℂ (fun s => ∑' k : ℕ, stepDelta (s + k)) {s : ℂ | 1 < s.re} :=
    differentiableOn_tsum_of_summable_norm summable_majorant differentiableOn_stepDelta_add hUopen
      (fun k w hw => stepDelta_norm_le_on_U hw k)
  intro z hz
  exact (hdiff z hz).add (hts z hz)

/-! ### Part D: Real-Axis Squeeze & Identity Theorem -/

lemma digamma_ofReal_eq {x : ℝ} (hx : 0 < x) :
    Complex.digamma (x : ℂ) = ((realDigamma x : ℝ) : ℂ) := by
  have hne : ∀ m : ℕ, x ≠ -(m : ℝ) := fun m hm => by
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hneC : ∀ m : ℕ, (x : ℂ) ≠ -(m : ℂ) := fun m hm =>
    hne m (by exact_mod_cast hm)
  have hcGamma : HasDerivAt (fun t : ℝ => Complex.Gamma (t : ℂ))
      (deriv Complex.Gamma (x : ℂ)) x :=
    (Complex.differentiableAt_Gamma (x : ℂ) hneC).hasDerivAt.comp_ofReal
  have hrGamma : HasDerivAt (fun t : ℝ => (Real.Gamma t : ℂ))
      ((deriv Real.Gamma x : ℝ) : ℂ) x :=
    (Real.differentiableAt_Gamma hne).hasDerivAt.ofReal_comp
  have hEqFun : (fun t : ℝ => Complex.Gamma (t : ℂ)) = fun t : ℝ => (Real.Gamma t : ℂ) := by
    funext t; exact Complex.Gamma_ofReal t
  have hderivEq : deriv Complex.Gamma (x : ℂ) = ((deriv Real.Gamma x : ℝ) : ℂ) :=
    hcGamma.unique (by rwa [← hEqFun] at hrGamma)
  have hlogDerivReal : realDigamma x = deriv Real.Gamma x / Real.Gamma x :=
    ((Real.differentiableAt_Gamma hne).hasDerivAt.log (Real.Gamma_pos_of_pos hx).ne').deriv
  rw [Complex.digamma_def, logDeriv_apply, hderivEq, Complex.Gamma_ofReal, hlogDerivReal]
  push_cast
  rfl

lemma monotoneOn_realDigamma : MonotoneOn realDigamma (Set.Ioi 0) := by
  apply Real.convexOn_log_Gamma.monotoneOn_deriv
  intro x hx
  have hx0 : 0 < x := hx
  have hne : ∀ m : ℕ, x ≠ -(m : ℝ) := fun m hm => by
    linarith [Nat.cast_nonneg (α := ℝ) m]
  exact (Real.differentiableAt_Gamma hne).log (Real.Gamma_pos_of_pos hx0).ne'

lemma realDigamma_one_add_nat (N : ℕ) :
    realDigamma (1 + N) = -Real.eulerMascheroniConstant + (harmonic N : ℝ) := by
  have hC : Complex.digamma ((1 + N : ℝ) : ℂ) =
      (-(Real.eulerMascheroniConstant : ℂ) + (harmonic N : ℂ)) := by
    induction N with
    | zero =>
      simp [Complex.digamma_one]
    | succ n ih =>
      have h1pn_ne : ∀ m : ℕ, ((1 + n : ℝ) : ℂ) ≠ -(m : ℂ) := by
        intro m hm
        have hre : (1 + (n : ℝ)) = -(m : ℝ) := by simpa using congrArg Complex.re hm
        linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) m]
      have hcast : ((1 + ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) = ((1 + n : ℝ) : ℂ) + 1 := by
        push_cast; ring
      rw [hcast, Complex.digamma_apply_add_one _ h1pn_ne, ih, harmonic_succ]
      push_cast
      ring
  have hpos : (0 : ℝ) < 1 + N := by positivity
  rw [digamma_ofReal_eq hpos] at hC
  have hre := congrArg Complex.re hC
  simpa using hre

lemma tendsto_realDigamma_one_add_sub_log :
    Tendsto (fun N : ℕ => realDigamma (1 + N) - Real.log (1 + N)) atTop (𝓝 0) := by
  have hEq : (fun N : ℕ => realDigamma (1 + N) - Real.log (1 + N)) =
      fun N : ℕ => ((harmonic N : ℝ) - Real.log (N + 1)) - Real.eulerMascheroniConstant := by
    funext N
    rw [realDigamma_one_add_nat N, add_comm (1 : ℝ) N]
    ring
  rw [hEq]
  simpa using Real.tendsto_harmonic_sub_log_add_one.sub
    (tendsto_const_nhds (x := Real.eulerMascheroniConstant))

lemma tendsto_realDigamma_add_sub_log_of_mem_Icc {x : ℝ} (hx2 : 2 ≤ x) (hx3 : x ≤ 3) :
    Tendsto (fun N : ℕ => realDigamma (x + N) - Real.log (x + N)) atTop (𝓝 0) := by
  have h1 := tendsto_realDigamma_one_add_sub_log
  have h2 : Tendsto (fun N : ℕ => realDigamma (2 + N) - Real.log (2 + N)) atTop (𝓝 0) := by
    have hshift := h1.comp (tendsto_add_atTop_nat 1)
    refine hshift.congr (fun N => ?_)
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
    ring_nf
  have h3 : Tendsto (fun N : ℕ => realDigamma (3 + N) - Real.log (3 + N)) atTop (𝓝 0) := by
    have hshift := h1.comp (tendsto_add_atTop_nat 2)
    refine hshift.congr (fun N => ?_)
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_ofNat]
    ring_nf
  have hlog_gap : Tendsto (fun N : ℕ => Real.log (3 + N) - Real.log (2 + N)) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun N : ℕ => ((3 : ℝ) + N) / (2 + N)) atTop (𝓝 1) := by
      have hEq : (fun N : ℕ => ((3 : ℝ) + N) / (2 + N)) =
          fun N : ℕ => 1 + 1 / (2 + (N : ℝ)) := by
        funext N
        have hpos : (2 : ℝ) + N ≠ 0 := by positivity
        field_simp [hpos]
        ring
      rw [hEq]
      have hinv : Tendsto (fun N : ℕ => 1 / (2 + (N : ℝ))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_atTop_add_const_left atTop (2 : ℝ) tendsto_natCast_atTop_atTop)
      simpa using tendsto_const_nhds.add hinv
    have hlog := (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp hdiv
    rw [Real.log_one] at hlog
    refine hlog.congr (fun N => ?_)
    dsimp only [Function.comp_apply]
    exact Real.log_div (by positivity : ((3 : ℝ) + N) ≠ 0)
      (by positivity : ((2 : ℝ) + N) ≠ 0)
  have hlow_lim : Tendsto (fun N : ℕ => realDigamma (2 + N) - Real.log (3 + N)) atTop (𝓝 0) := by
    have hEq : (fun N : ℕ => realDigamma (2 + N) - Real.log (3 + N)) =
        fun N : ℕ => (realDigamma (2 + N) - Real.log (2 + N)) - (Real.log (3 + N) - Real.log (2 + N)) := by
      funext N; ring
    rw [hEq]
    simpa using h2.sub hlog_gap
  have hupp_lim : Tendsto (fun N : ℕ => realDigamma (3 + N) - Real.log (2 + N)) atTop (𝓝 0) := by
    have hEq : (fun N : ℕ => realDigamma (3 + N) - Real.log (2 + N)) =
        fun N : ℕ => (realDigamma (3 + N) - Real.log (3 + N)) + (Real.log (3 + N) - Real.log (2 + N)) := by
      funext N; ring
    rw [hEq]
    simpa using h3.add hlog_gap
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow_lim hupp_lim ?_ ?_
  · intro N
    have hd : realDigamma (2 + N) ≤ realDigamma (x + N) :=
      monotoneOn_realDigamma (Set.mem_Ioi.mpr (by positivity))
        (Set.mem_Ioi.mpr (by positivity)) (by linarith)
    have hl : Real.log (x + N) ≤ Real.log (3 + N) :=
      Real.log_le_log (by positivity) (by linarith)
    linarith
  · intro N
    have hd : realDigamma (x + N) ≤ realDigamma (3 + N) :=
      monotoneOn_realDigamma (Set.mem_Ioi.mpr (by positivity))
        (Set.mem_Ioi.mpr (by positivity)) (by linarith)
    have hl : Real.log (2 + N) ≤ Real.log (x + N) :=
      Real.log_le_log (by positivity) (by linarith)
    linarith

lemma binetLimit_eq_zero_ofReal {x : ℝ} (hx2 : 2 ≤ x) (hx3 : x ≤ 3) :
    binetLimit (x : ℂ) = 0 := by
  have hx_re : 1 < (x : ℂ).re := by rw [ofReal_re]; linarith
  have h1 := tendsto_binetDiff_add_nat hx_re
  have hreal_diff : Tendsto (fun N : ℕ =>
      realDigamma (x + N) - Real.log (x + N) + 1 / (2 * (x + N))) atTop (𝓝 0) := by
    have hinv : Tendsto (fun N : ℕ => 1 / (2 * (x + (N : ℝ)))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_atTop_add_const_left atTop x tendsto_natCast_atTop_atTop).const_mul_atTop
          (by norm_num : (0 : ℝ) < 2))
    simpa using (tendsto_realDigamma_add_sub_log_of_mem_Icc hx2 hx3).add hinv
  have hC : Tendsto (fun N : ℕ => binetDiff ((x : ℂ) + N)) atTop (𝓝 0) := by
    have hEq : (fun N : ℕ => binetDiff ((x : ℂ) + N)) =
        fun N : ℕ => ((realDigamma (x + N) - Real.log (x + N) + 1 / (2 * (x + N)) : ℝ) : ℂ) := by
      funext N
      have hpos : 0 < x + N := by positivity
      have haddC : ((x : ℂ) + (N : ℂ)) = ((x + N : ℝ) : ℂ) := by push_cast; rfl
      dsimp only [binetDiff]
      rw [haddC, digamma_ofReal_eq hpos, ← Complex.ofReal_log hpos.le]
      push_cast
      ring
    rw [hEq]
    have hcomp := (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.comp hreal_diff
    simpa only [Function.comp_def, Complex.ofReal_zero] using hcomp
  exact tendsto_nhds_unique h1 hC

lemma binetLimit_eq_zero {s : ℂ} (hs : 1 < s.re) : binetLimit s = 0 := by
  have hUopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hFana : AnalyticOnNhd ℂ binetLimit {z : ℂ | 1 < z.re} :=
    differentiableOn_binetLimit.analyticOnNhd hUopen
  have h0ana : AnalyticOnNhd ℂ (fun _ => (0 : ℂ)) {z : ℂ | 1 < z.re} :=
    fun _ _ => analyticAt_const
  have hpre : IsPreconnected {z : ℂ | 1 < z.re} :=
    (convex_halfSpace_re_gt 1).isPreconnected
  have hz₀ : ((5 / 2 : ℝ) : ℂ) ∈ {z : ℂ | 1 < z.re} := by
    simp only [Set.mem_ofPred_eq, ofReal_re]; norm_num
  have hfreq : ∃ᶠ z in 𝓝[≠] ((5 / 2 : ℝ) : ℂ),
      binetLimit z = (fun _ => (0 : ℂ)) z := by
    rw [Filter.frequently_iff]
    intro V hV
    rw [Metric.mem_nhdsWithin_iff] at hV
    obtain ⟨ε, hε, hsub⟩ := hV
    set δ : ℝ := min (ε / 2) (1 / 2)
    have hδpos : 0 < δ := lt_min (by linarith) (by norm_num)
    have hδle : δ ≤ 1 / 2 := min_le_right _ _
    have hδlt : δ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    refine ⟨((5 / 2 + δ : ℝ) : ℂ), hsub ⟨?_, ?_⟩, ?_⟩
    · rw [Metric.mem_ball, Complex.dist_eq]
      have hsubC : ((5 / 2 + δ : ℝ) : ℂ) - ((5 / 2 : ℝ) : ℂ) = ((δ : ℝ) : ℂ) := by
        push_cast; ring
      rw [hsubC, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδpos]
      exact hδlt
    · simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      intro h
      have hre := congrArg Complex.re h
      simp only [ofReal_re] at hre
      linarith
    · exact binetLimit_eq_zero_ofReal (by linarith) (by linarith)
  exact (hFana.eqOn_of_preconnected_of_frequently_eq h0ana hpre hz₀ hfreq) hs

/-! ### Part E: Explicit Finite-Sum + Tail Bound on `z.re = 3 / 2` -/

lemma inv_cube_le_half_sq_diff (n : ℕ) (hn : 2 ≤ n) :
    1 / (n : ℝ) ^ 3 ≤ (1 / 2 : ℝ) * (1 / ((n : ℝ) - 1) ^ 2 - 1 / (n : ℝ) ^ 2) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hnm_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hdiff : (1 / 2 : ℝ) * (1 / ((n : ℝ) - 1) ^ 2 - 1 / (n : ℝ) ^ 2) - 1 / (n : ℝ) ^ 3 =
      (3 * (n : ℝ) - 2) / (2 * ((n : ℝ) - 1) ^ 2 * (n : ℝ) ^ 3) := by
    field_simp [hn_pos.ne', hnm_pos.ne']
    ring
  have hnonneg : 0 ≤ (3 * (n : ℝ) - 2) / (2 * ((n : ℝ) - 1) ^ 2 * (n : ℝ) ^ 3) := by
    have hnum : 0 ≤ 3 * (n : ℝ) - 2 := by linarith
    positivity
  linarith

lemma sum_Ico_sq_diff (M : ℕ) (hM : 4 ≤ M) :
    ∑ k ∈ Finset.Ico 4 M, (1 / ((k : ℝ) + 1) ^ 2 - 1 / ((k : ℝ) + 2) ^ 2) ≤ 1 / 25 := by
  have hteles : ∀ m : ℕ, 4 ≤ m →
      ∑ k ∈ Finset.Ico 4 m, (1 / ((k : ℝ) + 1) ^ 2 - 1 / ((k : ℝ) + 2) ^ 2) =
        1 / 25 - 1 / ((m : ℝ) + 1) ^ 2 := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      simp
      norm_num
    | succ m hm ih =>
      rw [Finset.sum_Ico_succ_top hm, ih]
      push_cast
      ring
  rw [hteles M hM]
  have hnonneg : 0 ≤ 1 / ((M : ℝ) + 1) ^ 2 := by positivity
  linarith

lemma stepBound_nonneg {r : ℝ} (hr0 : 0 ≤ r) : 0 ≤ stepBound r := by
  dsimp only [stepBound]
  positivity

lemma sum_norm_stepDelta_le (z : ℂ) (hz : z.re = 3 / 2) (N : ℕ) :
    ∑ k ∈ Finset.range N, ‖stepDelta (z + k)‖ ≤ 1 / 27 := by
  let M : ℕ := max N 4
  have hNM : N ≤ M := le_max_left N 4
  have h4M : 4 ≤ M := le_max_right N 4
  have hstep1 : ∑ k ∈ Finset.range N, ‖stepDelta (z + k)‖ ≤
      ∑ k ∈ Finset.range N, stepBound (1 / (2 * ((k : ℝ) + 2))) := by
    apply Finset.sum_le_sum
    intro k _
    have hzk_re : 0 < (z + k).re := by
      rw [add_re, natCast_re, hz]
      positivity
    have h := norm_stepDelta_le hzk_re
    have hre_eq : 2 * (z + k).re + 1 = 2 * ((k : ℝ) + 2) := by
      rw [add_re, natCast_re, hz]
      ring
    rwa [hre_eq] at h
  have hstep2 : ∑ k ∈ Finset.range N, stepBound (1 / (2 * ((k : ℝ) + 2))) ≤
      ∑ k ∈ Finset.range M, stepBound (1 / (2 * ((k : ℝ) + 2))) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hNM)
    intro k _ _
    exact stepBound_nonneg (by positivity)
  have hsplit : ∑ k ∈ Finset.range M, stepBound (1 / (2 * ((k : ℝ) + 2))) =
      ∑ k ∈ Finset.range 4, stepBound (1 / (2 * ((k : ℝ) + 2))) +
        ∑ k ∈ Finset.Ico 4 M, stepBound (1 / (2 * ((k : ℝ) + 2))) :=
    (Finset.sum_range_add_sum_Ico (fun k => stepBound (1 / (2 * ((k : ℝ) + 2)))) h4M).symm
  let C4 : ℝ := (4 / 3 : ℝ) + (8 / 5 : ℝ) * (1 / 12 : ℝ) ^ 2 / (1 - (1 / 12 : ℝ) ^ 2) ^ 2
  have hC4_nonneg : 0 ≤ C4 := by dsimp only [C4]; norm_num
  have htail_le : ∑ k ∈ Finset.Ico 4 M, stepBound (1 / (2 * ((k : ℝ) + 2))) ≤ C4 / 400 := by
    calc
      ∑ k ∈ Finset.Ico 4 M, stepBound (1 / (2 * ((k : ℝ) + 2)))
          ≤ ∑ k ∈ Finset.Ico 4 M,
              (C4 / 16) * (1 / ((k : ℝ) + 1) ^ 2 - 1 / ((k : ℝ) + 2) ^ 2) := by
            apply Finset.sum_le_sum
            intro k hk
            have hk4 : 4 ≤ k := (Finset.mem_Ico.mp hk).1
            have hr_le : 1 / (2 * ((k : ℝ) + 2)) ≤ 1 / 12 := by
              have : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
              gcongr
              linarith
            have hcube := stepBound_le_mul_cube (by positivity) hr_le (by norm_num : (1 / 12 : ℝ) < 1)
            have hinv3 := inv_cube_le_half_sq_diff (k + 2) (by omega)
            have hcast : ((k + 2 : ℕ) : ℝ) = (k : ℝ) + 2 := by push_cast; ring
            have hcast1 : (k : ℝ) + 2 - 1 = (k : ℝ) + 1 := by ring
            rw [hcast, hcast1] at hinv3
            have hr3_eq : (1 / (2 * ((k : ℝ) + 2))) ^ 3 = (1 / 8 : ℝ) * (1 / ((k : ℝ) + 2) ^ 3) := by
              field_simp
              ring
            calc
              stepBound (1 / (2 * ((k : ℝ) + 2)))
                  ≤ C4 * (1 / (2 * ((k : ℝ) + 2))) ^ 3 := hcube
              _ = (C4 / 8) * (1 / ((k : ℝ) + 2) ^ 3) := by rw [hr3_eq]; ring
              _ ≤ (C4 / 8) * ((1 / 2 : ℝ) * (1 / ((k : ℝ) + 1) ^ 2 - 1 / ((k : ℝ) + 2) ^ 2)) := by
                gcongr
              _ = (C4 / 16) * (1 / ((k : ℝ) + 1) ^ 2 - 1 / ((k : ℝ) + 2) ^ 2) := by ring
      _ = (C4 / 16) * ∑ k ∈ Finset.Ico 4 M, (1 / ((k : ℝ) + 1) ^ 2 - 1 / ((k : ℝ) + 2) ^ 2) := by
        rw [Finset.mul_sum]
      _ ≤ (C4 / 16) * (1 / 25) := by
        gcongr
        exact sum_Ico_sq_diff M h4M
      _ = C4 / 400 := by ring
  have hhead_tail :
      ∑ k ∈ Finset.range 4, stepBound (1 / (2 * ((k : ℝ) + 2))) + C4 / 400 ≤ 1 / 27 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
    dsimp only [stepBound, C4]
    norm_num
  linarith

end DigammaBinet32_Sol

theorem solution (z : ℂ) (hz : z.re = 3 / 2) :
    ‖digamma z - (Complex.log z - 1 / (2 * z))‖ ≤ 1 / 27 := by
  have hz_gt1 : 1 < z.re := by rw [hz]; norm_num
  have hz_pos : 0 < z.re := by linarith
  have hlim : Tendsto (fun N : ℕ => DigammaBinet32_Sol.binetDiff (z + N)) atTop (𝓝 0) := by
    have h := DigammaBinet32_Sol.tendsto_binetDiff_add_nat hz_gt1
    rwa [DigammaBinet32_Sol.binetLimit_eq_zero hz_gt1] at h
  have hnorm_lim :
      Tendsto (fun N : ℕ => ‖DigammaBinet32_Sol.binetDiff (z + N)‖ + (1 / 27 : ℝ))
        atTop (𝓝 (1 / 27 : ℝ)) := by
    simpa using hlim.norm.add tendsto_const_nhds
  have hle : ∀ N : ℕ,
      ‖DigammaBinet32_Sol.binetDiff z‖ ≤
        ‖DigammaBinet32_Sol.binetDiff (z + N)‖ + (1 / 27 : ℝ) := by
    intro N
    have hid := DigammaBinet32_Sol.binetDiff_add_nat_sub hz_pos N
    have hdiff_eq : DigammaBinet32_Sol.binetDiff z =
        DigammaBinet32_Sol.binetDiff (z + N) -
          ∑ k ∈ Finset.range N, DigammaBinet32_Sol.stepDelta (z + k) := by
      rw [← hid]; ring
    rw [hdiff_eq]
    calc
      ‖DigammaBinet32_Sol.binetDiff (z + N) -
          ∑ k ∈ Finset.range N, DigammaBinet32_Sol.stepDelta (z + k)‖
          ≤ ‖DigammaBinet32_Sol.binetDiff (z + N)‖ +
              ‖∑ k ∈ Finset.range N, DigammaBinet32_Sol.stepDelta (z + k)‖ := norm_sub_le _ _
      _ ≤ ‖DigammaBinet32_Sol.binetDiff (z + N)‖ +
              ∑ k ∈ Finset.range N, ‖DigammaBinet32_Sol.stepDelta (z + k)‖ := by
            gcongr; exact norm_sum_le _ _
      _ ≤ ‖DigammaBinet32_Sol.binetDiff (z + N)‖ + (1 / 27 : ℝ) := by
            gcongr; exact DigammaBinet32_Sol.sum_norm_stepDelta_le z hz N
  exact ge_of_tendsto hnorm_lim (Eventually.of_forall hle)
