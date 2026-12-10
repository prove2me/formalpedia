-- Prove2me | solution 1 for ldatum_zeta_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-10T02:11:46.343734+00:00
-- url     : https://prove2.me/submissions/a0eb1973-b339-4677-9e22-c733f10c3513

import Mathlib
import Definitions.hex_7b.hex_bf.Def_Helfgott_Datum
import Theorems.hex_56.hex_e3.Thm_zetaFacts_rect_gtail_book

open Complex MeasureTheory Set Filter Metric Asymptotics ArithmeticFunction
open scoped Real Topology
open Helfgott

abbrev C1 := zetaFacts_rect_gtail_book

theorem norm_Gamma_le_Gamma_re {s : ℂ} (hs : 0 < s.re) : ‖Complex.Gamma s‖ ≤ Real.Gamma s.re := by
  rw [Complex.Gamma_eq_integral hs, Complex.GammaIntegral, Real.Gamma_eq_integral hs]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hx' : (0:ℝ) < x := hx
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    Complex.norm_cpow_eq_rpow_re_of_pos hx']
  simp

theorem Gamma_le_one_of_mem {x : ℝ} (h1 : 1 ≤ x) (h2 : x ≤ 2) : Real.Gamma x ≤ 1 := by
  have h := Real.convexOn_Gamma.le_max_of_mem_segment (x := 1) (y := 2) (z := x)
    (by norm_num) (by norm_num) (by rw [segment_eq_Icc (by norm_num)]; exact ⟨h1, h2⟩)
  rw [Real.Gamma_one, Real.Gamma_two, max_self] at h
  exact h

theorem Gamma_le_24 {x : ℝ} (h1 : 3 / 8 ≤ x) (h2 : x ≤ 5) : Real.Gamma x ≤ 24 := by
  have h38 : Real.Gamma (3 / 8) ≤ 8 / 3 := by
    have e := Real.Gamma_add_one (s := 3 / 8) (by norm_num)
    have h := Gamma_le_one_of_mem (x := 3 / 8 + 1) (by norm_num) (by norm_num)
    rw [e] at h
    nlinarith
  have h5 : Real.Gamma 5 = 24 := by
    rw [show (5:ℝ) = ((4:ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  have h := Real.convexOn_Gamma.le_max_of_mem_segment (x := 3 / 8) (y := 5) (z := x)
    (by norm_num) (by norm_num) (by rw [segment_eq_Icc (by norm_num)]; exact ⟨h1, h2⟩)
  rw [h5] at h
  exact h.trans (max_le (by linarith) le_rfl)

theorem norm_sin_le_exp (w : ℂ) : ‖Complex.sin w‖ ≤ Real.exp |w.im| := by
  have h : ‖Complex.sin w‖ ≤ (Real.exp w.im + Real.exp (-w.im)) / 2 := by
    rw [Complex.sin, norm_div, norm_mul]
    simp only [Complex.norm_I, mul_one, Complex.norm_ofNat]
    rw [div_le_div_iff_of_pos_right (by norm_num)]
    refine (norm_sub_le _ _).trans (le_of_eq ?_)
    rw [Complex.norm_exp, Complex.norm_exp]
    simp [Complex.mul_re]
  refine h.trans ?_
  rcases le_total 0 w.im with hw | hw
  · rw [abs_of_nonneg hw]
    have := Real.exp_le_exp.2 (show -w.im ≤ w.im by linarith); linarith
  · rw [abs_of_nonpos hw]
    have := Real.exp_le_exp.2 (show w.im ≤ -w.im by linarith); linarith

/-- `|Γ(w)| ≥ π e^{−π|ℑw|}/24` for `−4 ≤ ℜw ≤ 5/8`, `ℑw ≠ 0`. -/

theorem norm_cpow_neg {t : ℝ} (ht : 0 < t) (s : ℂ) :
    ‖(t : ℂ) ^ (-(s + 1))‖ = t ^ (-(s.re + 1)) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos ht]; simp

theorem Bz_ge (T : ℝ) : 4e5 * (|T| + 22) ^ 3 ≤ Bz T := by
  unfold Bz
  have : 1 ≤ Real.exp (π * (|T| + 10) / 2) := Real.one_le_exp (by positivity)
  have h0 : 0 ≤ 4e5 * (|T| + 22) ^ 3 := by positivity
  nlinarith

/-- `(s − 1)ζ(s)`, extended by `1` at `s = 1`. -/

theorem zetaF_one : zetaF 1 = 1 := Function.update_self _ _ _

theorem differentiableAt_zetaF_of_ne {s : ℂ} (hs : s ≠ 1) : DifferentiableAt ℂ zetaF s := by
  have : zetaF =ᶠ[𝓝 s] fun s => (s - 1) * riemannZeta s := by
    filter_upwards [isOpen_ne.mem_nhds hs] with t ht using C1.1.2.2.2.2.2 t ht
  exact ((differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta hs)).congr_of_eventuallyEq
    this

theorem differentiable_zetaF : Differentiable ℂ zetaF := by
  intro s
  rcases ne_or_eq s 1 with hs | rfl
  · exact differentiableAt_zetaF_of_ne hs
  · refine (analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_).differentiableAt
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact differentiableAt_zetaF_of_ne ht
    · simpa only [zetaF, continuousAt_update_same] using riemannZeta_residue_one

/-! ## The sawtooth integral -/

/-- `⌊t⌋ − t`. -/
noncomputable def saw (t : ℝ) : ℂ := ((⌊t⌋₊ : ℝ) : ℂ) - t

theorem norm_saw_le {t : ℝ} (ht : 0 ≤ t) : ‖saw t‖ ≤ 1 := by
  rw [saw, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm,
    abs_of_nonneg (by linarith [Nat.floor_le ht])]
  linarith [Nat.lt_floor_add_one t]

theorem measurable_saw : Measurable saw := by
  unfold saw
  exact (Complex.measurable_ofReal.comp (measurable_from_nat.comp Nat.measurable_floor)).sub
    Complex.measurable_ofReal

/-- `∫₁^∞ (⌊t⌋ − t) t^{−s−1} dt`. -/
noncomputable def Izeta (s : ℂ) : ℂ := ∫ t in Ioi (1:ℝ), saw t * (t : ℂ) ^ (-(s + 1))

theorem aesm_saw_integrand (s : ℂ) :
    AEStronglyMeasurable (fun t : ℝ => saw t * (t : ℂ) ^ (-(s + 1))) (volume.restrict (Ioi 1)) := by
  refine measurable_saw.aestronglyMeasurable.mul ?_
  refine ContinuousOn.aestronglyMeasurable (fun t ht => ?_) measurableSet_Ioi
  exact (Complex.continuousAt_ofReal_cpow_const t _
    (Or.inr (by have : (1:ℝ) < t := ht; positivity))).continuousWithinAt

theorem integrableOn_saw_integrand {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ => saw t * (t : ℂ) ^ (-(s + 1))) (Ioi 1) := by
  refine ((integrableOn_Ioi_rpow_of_lt (a := -(s.re + 1)) (by linarith) one_pos).const_mul
    (1 : ℝ)).mono' (aesm_saw_integrand s) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht => ?_)
  have ht' : (0:ℝ) < t := lt_trans one_pos ht
  rw [norm_mul, norm_cpow_neg ht']
  exact mul_le_mul_of_nonneg_right (norm_saw_le ht'.le) (Real.rpow_nonneg ht'.le _)

theorem hasDerivAt_Izeta {s₀ : ℂ} (hs : 0 < s₀.re) :
    HasDerivAt Izeta (∫ t in Ioi (1:ℝ), saw t * (t : ℂ) ^ (-(s₀ + 1)) * (-(Real.log t : ℂ))) s₀ := by
  set σ₀ := s₀.re
  have hball : ∀ s ∈ Metric.ball s₀ (σ₀ / 2), σ₀ / 2 < s.re := fun s hs' => by
    rw [Metric.mem_ball, dist_eq_norm] at hs'
    have := Complex.abs_re_le_norm (s - s₀)
    rw [Complex.sub_re] at this
    linarith [neg_abs_le (s.re - s₀.re)]
  have hbd : IntegrableOn (fun t : ℝ => (1 : ℝ) * (4 / σ₀) * t ^ (-(σ₀ / 4) - 1)) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos).const_mul _
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 1))
    (F := fun s t => saw t * (t : ℂ) ^ (-(s + 1)))
    (F' := fun s t => saw t * (t : ℂ) ^ (-(s + 1)) * (-(Real.log t : ℂ))) (x₀ := s₀)
    (bound := fun t => (1 : ℝ) * (4 / σ₀) * t ^ (-(σ₀ / 4) - 1))
    (Metric.ball_mem_nhds s₀ (half_pos hs))
    (Filter.Eventually.of_forall fun s => aesm_saw_integrand s)
    (integrableOn_saw_integrand hs)
    ((aesm_saw_integrand s₀).mul
      (Complex.measurable_ofReal.comp Real.measurable_log).neg.aestronglyMeasurable)
    ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht s hs' => by
      have ht' : (1:ℝ) < t := ht
      have ht0 : (0:ℝ) < t := by linarith
      have hσ := hball s hs'
      rw [norm_mul, norm_mul, norm_cpow_neg ht0, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.log_nonneg ht'.le)]
      have hlog : Real.log t ≤ t ^ (σ₀ / 4) / (σ₀ / 4) := Real.log_le_rpow_div ht0.le (by positivity)
      have hpow : t ^ (-(s.re + 1)) ≤ t ^ (-(σ₀ / 2) - 1) :=
        Real.rpow_le_rpow_of_exponent_le ht'.le (by linarith)
      have e : t ^ (-(σ₀ / 2) - 1) * (t ^ (σ₀ / 4) / (σ₀ / 4)) = (4 / σ₀) * t ^ (-(σ₀ / 4) - 1) := by
        rw [mul_div_assoc', ← Real.rpow_add ht0, show -(σ₀ / 2) - 1 + σ₀ / 4 = -(σ₀ / 4) - 1 by ring]
        field_simp
      calc ‖saw t‖ * t ^ (-(s.re + 1)) * Real.log t
          ≤ (1 : ℝ) * t ^ (-(σ₀ / 2) - 1) * (t ^ (σ₀ / 4) / (σ₀ / 4)) :=
            mul_le_mul (mul_le_mul (norm_saw_le ht0.le) hpow (Real.rpow_nonneg ht0.le _)
              (by positivity)) hlog (Real.log_nonneg ht'.le) (by positivity)
          _ = (1 : ℝ) * (4 / σ₀) * t ^ (-(σ₀ / 4) - 1) := by rw [mul_assoc, e]; ring))
    hbd
    ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht s _ => by
      have ht0 : (0:ℝ) < t := lt_trans one_pos ht
      have ht0' : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
      have h1 : HasDerivAt (fun s : ℂ => -(s + 1)) (-1) s := ((hasDerivAt_id s).add_const 1).neg
      refine ((h1.const_cpow (Or.inl ht0')).const_mul (saw t)).congr_deriv ?_
      rw [← Complex.ofReal_log ht0.le]; ring))
  exact h.2

/-- `ζ(s) = s/(s − 1) + s Izeta(s)` for `ℜs > 1`. -/
theorem riemannZeta_eq_Izeta {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = s / (s - 1) + s * Izeta s := by
  have hs0 : 0 < s.re := by linarith
  rw [← LSeries_one_eq_riemannZeta hs]
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (1 : ℕ → ℂ) k) =O[atTop] fun n : ℕ => (n : ℝ) ^ (1 : ℝ) := by
    refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun n => ?_)
    simp
  have hsum : LSeriesSummable 1 s := by
    rw [show (1 : ℕ → ℂ) = fun _ => 1 from rfl]
    exact (LSeriesSummable_one_iff).2 hs
  rw [LSeries_eq_mul_integral _ zero_le_one hs hsum hO]
  have e1 : ∀ t : ℝ, (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, (1 : ℕ → ℂ) k) = ((⌊t⌋₊ : ℝ) : ℂ) := by
    intro t; simp
  simp_rw [e1]
  have hI1 : IntegrableOn (fun t : ℝ => saw t * (t : ℂ) ^ (-(s + 1))) (Ioi 1) :=
    integrableOn_saw_integrand hs0
  have hI2 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-s)) (Ioi 1) :=
    integrableOn_Ioi_cpow_of_lt (by simp; linarith) one_pos
  have e2 : ∀ t ∈ Ioi (1:ℝ), ((⌊t⌋₊ : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)) =
      saw t * (t : ℂ) ^ (-(s + 1)) + (t : ℂ) ^ (-s) := by
    intro t ht
    have ht' : (0:ℝ) < t := lt_trans one_pos ht
    have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht'.ne'
    rw [saw, sub_mul, show (t : ℂ) ^ (-s) = (t : ℂ) * (t : ℂ) ^ (-(s + 1)) by
      rw [show -s = 1 + -(s + 1) by ring, Complex.cpow_add _ _ ht0, Complex.cpow_one]]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi e2, integral_add hI1 hI2,
    integral_Ioi_cpow_of_lt (by simp; linarith) one_pos, Complex.ofReal_one, Complex.one_cpow]
  have hs1 : s - 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hs1' : -s + 1 ≠ 0 := by
    intro h; apply hs1; linear_combination -h
  rw [Izeta]
  field_simp
  ring

/-- **`zetaF(s) = s + s(s − 1) Izeta(s)`** for `ℜs > 0`. -/
theorem zetaF_eq {s : ℂ} (hs : 0 < s.re) : zetaF s = s + s * (s - 1) * Izeta s := by
  set U := {s : ℂ | 0 < s.re}
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hUc : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  have hf : AnalyticOnNhd ℂ zetaF U := fun z _ => differentiable_zetaF.analyticAt z
  have hg : AnalyticOnNhd ℂ (fun s => s + s * (s - 1) * Izeta s) U := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) hUo
    exact (differentiableAt_id.add ((differentiableAt_id.mul (differentiableAt_id.sub_const 1)).mul
      (hasDerivAt_Izeta hz).differentiableAt)).differentiableWithinAt
  have h2 : (2 : ℂ) ∈ U := by show (0:ℝ) < (2:ℂ).re; norm_num
  have hev : zetaF =ᶠ[nhds (2 : ℂ)] fun s => s + s * (s - 1) * Izeta s := by
    have hopen : {s : ℂ | 1 < s.re} ∈ nhds (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by show (1:ℝ) < (2:ℂ).re; norm_num)
    filter_upwards [hopen] with s hs1
    have hne : s ≠ 1 := by intro h; rw [h] at hs1; simp at hs1
    have hs1' : s - 1 ≠ 0 := sub_ne_zero.2 hne
    rw [C1.1.2.2.2.2.2 s hne, riemannZeta_eq_Izeta hs1]
    field_simp
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg hUc h2 hev hs

/-- **`|(s − 1)ζ(s)| ≤ |s| + |s||s − 1|/ℜs`** for `ℜs > 0`. -/
theorem norm_zetaF_le {s : ℂ} (hs : 0 < s.re) : ‖zetaF s‖ ≤ ‖s‖ + ‖s‖ * ‖s - 1‖ / s.re := by
  rw [zetaF_eq hs]
  have hb : ‖Izeta s‖ ≤ 1 / s.re := by
    have hi := (integrableOn_Ioi_rpow_of_lt (a := -(s.re + 1)) (by linarith) one_pos).const_mul (1 : ℝ)
    refine (norm_integral_le_of_norm_le hi ((ae_restrict_iff' measurableSet_Ioi).2
      (Filter.Eventually.of_forall fun t ht => ?_))).trans (le_of_eq ?_)
    · have ht' : (0:ℝ) < t := lt_trans one_pos ht
      rw [norm_mul, norm_cpow_neg ht']
      exact mul_le_mul_of_nonneg_right (norm_saw_le ht'.le) (Real.rpow_nonneg ht'.le _)
    · rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) one_pos, Real.one_rpow,
        show -(s.re + 1) + 1 = -s.re by ring]
      have : s.re ≠ 0 := hs.ne'
      field_simp
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  have := mul_le_mul_of_nonneg_left hb (by positivity : (0:ℝ) ≤ ‖s‖ * ‖s - 1‖)
  rw [mul_one_div] at this
  linarith

/-! ## The left half: the functional equation -/

theorem Gamma_le_40320 {x : ℝ} (h1 : 3 / 4 ≤ x) (h2 : x ≤ 9) : Real.Gamma x ≤ 40320 := by
  have h34 : Real.Gamma (3 / 4) ≤ 24 := Gamma_le_24 (by norm_num) (by norm_num)
  have h9 : Real.Gamma 9 = 40320 := by
    rw [show (9:ℝ) = ((8:ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  have h := Real.convexOn_Gamma.le_max_of_mem_segment (x := 3 / 4) (y := 9) (z := x)
    (by norm_num) (by norm_num) (by rw [segment_eq_Icc (by norm_num)]; exact ⟨h1, h2⟩)
  rw [h9] at h
  exact h.trans (max_le (by linarith) le_rfl)

/-- `|sin z| ≤ 1.18 |z| e^{|ℑz|}`. -/
theorem norm_sin_le_mul (z : ℂ) : ‖Complex.sin z‖ ≤ 1.18 * ‖z‖ * Real.exp |z.im| := by
  have he : 1 ≤ Real.exp |z.im| := Real.one_le_exp (abs_nonneg _)
  by_cases h : ‖z‖ ≤ 1
  · have hb := Complex.sin_bound h
    have h1 : ‖Complex.sin z‖ ≤ ‖z - z ^ 3 / 6‖ + ‖z‖ ^ 5 / 100 := by
      have := norm_sub_norm_le (Complex.sin z) (z - z ^ 3 / 6); linarith
    have h2 : ‖z - z ^ 3 / 6‖ ≤ ‖z‖ + ‖z‖ ^ 3 / 6 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_div, norm_pow]; norm_num
    have hz0 := norm_nonneg z
    have h3 : ‖z‖ ^ 3 ≤ ‖z‖ := by nlinarith [pow_le_one₀ hz0 h (n := 2)]
    have h5 : ‖z‖ ^ 5 ≤ ‖z‖ := by nlinarith [pow_le_one₀ hz0 h (n := 4)]
    nlinarith
  · push Not at h
    refine (norm_sin_le_exp z).trans ?_
    nlinarith [Real.exp_pos |z.im|]

/-- The functional equation for `zetaF`: for `w ≠ 0`, `ℜw ≤ 1/4`,
`zetaF(w) = (w − 1) · 2 (2π)^{w−1} Γ(1−w) sin(πw/2) · zetaF(1 − w)/(−w)`. -/
theorem zetaF_left_eq {w : ℂ} (hw0 : w ≠ 0) (hre : w.re ≤ 1 / 4) :
    zetaF w = (w - 1) * (2 * (2 * π) ^ (-(1 - w)) * Complex.Gamma (1 - w) *
      Complex.sin (π * w / 2) * (zetaF (1 - w) / (-w))) := by
  have hw1 : w ≠ 1 := by intro h; rw [h] at hre; simp at hre; linarith
  have h1w : 1 - w ≠ 1 := by intro h; apply hw0; linear_combination -h
  have hFE := riemannZeta_one_sub (s := 1 - w) (fun n h => by
    have := congrArg Complex.re h; simp at this; have : (0:ℝ) ≤ n := Nat.cast_nonneg n; linarith) h1w
  rw [show 1 - (1 - w) = w by ring] at hFE
  rw [C1.1.2.2.2.2.2 w hw1, hFE, C1.1.2.2.2.2.2 (1 - w) h1w]
  have hcos : Complex.cos (π * (1 - w) / 2) = Complex.sin (π * w / 2) := by
    rw [show (π : ℂ) * (1 - w) / 2 = π / 2 - π * w / 2 by ring, Complex.cos_pi_div_two_sub]
  rw [hcos]
  field_simp
  ring

/-- **Growth on the left**: for `−8 ≤ ℜw ≤ 1/4`,
`|zetaF(w)| ≤ 1.18·π·40320 · |w − 1| e^{π|ℑw|/2} (|1 − w| + |1 − w||w|/(1 − ℜw))`. -/
theorem norm_zetaF_left {w : ℂ} (h1 : -8 ≤ w.re) (h2 : w.re ≤ 1 / 4) :
    ‖zetaF w‖ ≤ 1.18 * π * 40320 * ‖w - 1‖ * Real.exp (π * |w.im| / 2) *
      (‖1 - w‖ + ‖1 - w‖ * ‖w‖ / (1 - w.re)) := by
  have hpi := Real.pi_gt_three
  have hR0 : 0 < 1 - w.re := by linarith
  by_cases hw0 : w = 0
  · subst hw0
    have h0 : zetaF 0 = 1 / 2 := by
      rw [C1.1.2.2.2.2.2 0 (by norm_num), riemannZeta_zero]; norm_num
    rw [h0]
    simp only [zero_sub, norm_neg, norm_one, Complex.zero_im, abs_zero, mul_zero, zero_div,
      Real.exp_zero, mul_one, sub_zero, norm_zero, Complex.zero_re, div_one, add_zero]
    norm_num
    nlinarith
  rw [zetaF_left_eq hw0 h2]
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have hcp : ‖(2 * (π : ℂ)) ^ (-(1 - w))‖ ≤ 1 := by
    rw [show (2 * (π : ℂ)) = ((2 * π : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
    apply Real.rpow_le_one_of_one_le_of_nonpos (by linarith)
    simp; linarith
  have hG : ‖Complex.Gamma (1 - w)‖ ≤ 40320 := by
    have hre1 : (1 - w).re = 1 - w.re := by simp
    refine (norm_Gamma_le_Gamma_re (by rw [hre1]; linarith)).trans ?_
    rw [hre1]; exact Gamma_le_40320 (by linarith) (by linarith)
  have hsin : ‖Complex.sin (π * w / 2)‖ ≤ 1.18 * (π / 2 * ‖w‖) * Real.exp (π * |w.im| / 2) := by
    refine (norm_sin_le_mul _).trans (le_of_eq ?_)
    have hn : ‖(π : ℂ) * w / 2‖ = π / 2 * ‖w‖ := by
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      norm_num; ring
    have him : ((π : ℂ) * w / 2).im = π * w.im / 2 := by simp
    rw [hn, him, abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_two]
  have hZ : ‖zetaF (1 - w)‖ ≤ ‖1 - w‖ + ‖1 - w‖ * ‖w‖ / (1 - w.re) := by
    have hre1 : (1 - w).re = 1 - w.re := by simp
    have := norm_zetaF_le (s := 1 - w) (by rw [hre1]; linarith)
    rwa [hre1, show (1 - w - 1) = -w by ring, norm_neg] at this
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_div, norm_neg, Complex.norm_ofNat]
  have hZ0 : 0 ≤ ‖1 - w‖ + ‖1 - w‖ * ‖w‖ / (1 - w.re) := by positivity
  have hE := Real.exp_pos (π * |w.im| / 2)
  calc ‖w - 1‖ * (2 * ‖(2 * (π : ℂ)) ^ (-(1 - w))‖ * ‖Complex.Gamma (1 - w)‖ *
        ‖Complex.sin (π * w / 2)‖ * (‖zetaF (1 - w)‖ / ‖w‖))
      = ‖w - 1‖ * (2 * ‖(2 * (π : ℂ)) ^ (-(1 - w))‖ * ‖Complex.Gamma (1 - w)‖ *
          (‖Complex.sin (π * w / 2)‖ / ‖w‖) * ‖zetaF (1 - w)‖) := by ring
    _ ≤ ‖w - 1‖ * (2 * 1 * 40320 * (1.18 * (π / 2) * Real.exp (π * |w.im| / 2)) *
          (‖1 - w‖ + ‖1 - w‖ * ‖w‖ / (1 - w.re))) := by
        gcongr
        rw [div_le_iff₀ hwn]
        calc ‖Complex.sin (π * w / 2)‖ ≤ 1.18 * (π / 2 * ‖w‖) * Real.exp (π * |w.im| / 2) := hsin
          _ = _ := by ring
    _ = _ := by ring

theorem norm_zetaF_le_Bz (T : ℝ) {w : ℂ} (hw : w ∈ closedBall (2 + T * I) 10) :
    ‖zetaF w‖ ≤ Bz T := by
  rw [mem_closedBall, dist_eq_norm] at hw
  have hre := Complex.abs_re_le_norm (w - (2 + T * I))
  have him := Complex.abs_im_le_norm (w - (2 + T * I))
  simp only [Complex.sub_re, Complex.add_re, Complex.re_ofNat, Complex.mul_re, Complex.ofReal_re,
    Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, Complex.sub_im,
    Complex.add_im, Complex.im_ofNat, Complex.mul_im, zero_add, add_zero] at hre him
  have hwim1 : |w.im| ≤ |T| + 10 := by
    have := abs_sub_abs_le_abs_sub w.im T; linarith [abs_sub_comm w.im T]
  have hre1 : -8 ≤ w.re := by linarith [neg_abs_le (w.re - 2)]
  have hre2 : w.re ≤ 12 := by linarith [le_abs_self (w.re - 2)]
  have hT0 := abs_nonneg T
  have hwn : ‖w‖ ≤ |T| + 22 := by
    refine (Complex.norm_le_abs_re_add_abs_im w).trans ?_
    have : |w.re| ≤ 12 := abs_le.2 ⟨by linarith, hre2⟩
    linarith
  have hw1 : ‖w - 1‖ ≤ |T| + 22 := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have : |(w - 1).re| ≤ 11 := by simp; rw [abs_le]; constructor <;> linarith
    have h2 : |(w - 1).im| = |w.im| := by simp
    linarith
  have h1w : ‖1 - w‖ ≤ |T| + 22 := by rw [norm_sub_rev]; exact hw1
  have hB := Bz_ge T
  rcases le_total w.re (1 / 4) with h | h
  · refine (norm_zetaF_left hre1 h).trans ?_
    have hR : 3 / 4 ≤ 1 - w.re := by linarith
    have hX : ‖1 - w‖ + ‖1 - w‖ * ‖w‖ / (1 - w.re) ≤ 1.38 * (|T| + 22) ^ 2 := by
      have h3 : ‖1 - w‖ * ‖w‖ / (1 - w.re) ≤ (|T| + 22) * (|T| + 22) / (3 / 4) := by
        apply div_le_div₀ (by positivity) (mul_le_mul h1w hwn (norm_nonneg _) (by positivity))
          (by norm_num) hR
      nlinarith
    have hE : Real.exp (π * |w.im| / 2) ≤ Real.exp (π * (|T| + 10) / 2) :=
      Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
    have hpi := Real.pi_lt_d4
    calc 1.18 * π * 40320 * ‖w - 1‖ * Real.exp (π * |w.im| / 2) *
          (‖1 - w‖ + ‖1 - w‖ * ‖w‖ / (1 - w.re))
        ≤ 1.18 * 3.1416 * 40320 * (|T| + 22) * Real.exp (π * (|T| + 10) / 2) *
          (1.38 * (|T| + 22) ^ 2) := by gcongr
      _ ≤ Bz T := by
          unfold Bz
          have hE0 := Real.exp_pos (π * (|T| + 10) / 2)
          have : (1.18 * 3.1416 * 40320 * 1.38 : ℝ) ≤ 4e5 := by norm_num
          have hx : 0 ≤ (|T| + 22) ^ 3 * Real.exp (π * (|T| + 10) / 2) := by positivity
          calc 1.18 * 3.1416 * 40320 * (|T| + 22) * Real.exp (π * (|T| + 10) / 2) *
                (1.38 * (|T| + 22) ^ 2)
              = (1.18 * 3.1416 * 40320 * 1.38) * ((|T| + 22) ^ 3 * Real.exp (π * (|T| + 10) / 2)) := by
                ring
            _ ≤ 4e5 * ((|T| + 22) ^ 3 * Real.exp (π * (|T| + 10) / 2)) :=
                mul_le_mul_of_nonneg_right this hx
            _ = _ := by ring
  · refine (norm_zetaF_le (by linarith)).trans ?_
    have h3 : ‖w‖ * ‖w - 1‖ / w.re ≤ (|T| + 22) * (|T| + 22) / (1 / 4) :=
      div_le_div₀ (by positivity) (mul_le_mul hwn hw1 (norm_nonneg _) (by positivity)) (by norm_num) h
    have : ‖w‖ + ‖w‖ * ‖w - 1‖ / w.re ≤ 5 * (|T| + 22) ^ 2 := by nlinarith
    refine this.trans ?_
    have : 5 * (|T| + 22) ^ 2 ≤ 4e5 * (|T| + 22) ^ 3 := by
      have h22 : (22:ℝ) ≤ |T| + 22 := by linarith
      nlinarith [sq_nonneg (|T| + 22)]
    linarith

/-! ## `ζ` on `ℜs = 2` and `ζ'/ζ` on `ℜs = 3/2` via the trivial character -/

theorem one_le_Bz (T : ℝ) : 1 ≤ Bz T := by
  have := Bz_ge T
  have h : (1:ℝ) ≤ 4e5 * (|T| + 22) ^ 3 := by
    have : (22:ℝ) ^ 3 ≤ (|T| + 22) ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith [abs_nonneg T]) 3
    nlinarith
  linarith

theorem Bz_mono {T T' : ℝ} (h : |T| ≤ |T'|) : Bz T ≤ Bz T' := by
  unfold Bz
  have h1 : (|T| + 22) ^ 3 ≤ (|T'| + 22) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
  have h2 : Real.exp (π * (|T| + 10) / 2) ≤ Real.exp (π * (|T'| + 10) / 2) :=
    Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
  exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2 (by positivity) (by positivity)

theorem hc2 : (∑' n : ℕ, (1:ℂ) / (n:ℂ) ^ (2:ℂ)) = ((π:ℂ) ^ 2 / 6) := by
  rw [← zeta_eq_tsum_one_div_nat_cpow (s := 2) (by norm_num)]
  exact riemannZeta_two

theorem norm_inv_cpow_two {n : ℕ} {s : ℂ} (hs : s.re = 2) :
    ‖(1:ℂ)/(n:ℂ) ^ s‖ = (1:ℝ)/(n:ℝ) ^ 2 := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    have hs0 : s ≠ 0 := by intro hh; rw [hh] at hs; simp at hs
    simp [Complex.zero_cpow hs0]
  · have hn : (0:ℝ) < (n:ℝ) := by exact_mod_cast h
    have hcast : (n:ℂ) = ((n:ℝ):ℂ) := by push_cast; ring
    rw [hcast, norm_div, norm_one,
      Complex.norm_cpow_eq_rpow_re_of_pos hn s, hs]
    norm_num

theorem hR : (∑' n : ℕ, (1:ℝ) / (n:ℝ) ^ 2) = π ^ 2 / 6 := by
  have hcast : ((∑' n : ℕ, (1:ℝ) / (n:ℝ) ^ 2 : ℝ) : ℂ) = ((π:ℂ) ^ 2 / 6) := by
    rw [Complex.ofReal_tsum]
    calc ∑' a : ℕ, ↑((1:ℝ) / (a:ℝ) ^ 2) = ∑' a : ℕ, (1:ℂ) / (a:ℂ) ^ (2:ℂ) := by
          refine tsum_congr fun n => ?_
          push_cast
          rw [Complex.cpow_two]
      _ = ((π:ℂ) ^ 2 / 6) := hc2
  have h2 : ((∑' n : ℕ, (1:ℝ) / (n:ℝ) ^ 2 : ℝ) : ℂ) = ((π ^ 2 / 6 : ℝ) : ℂ) := by
    rw [hcast]
    push_cast
    ring
  exact Complex.ofReal_inj.mp h2

theorem norm_zeta_two_le' {s : ℂ} (hs : s.re = 2) : ‖riemannZeta s‖ ≤ π ^ 2 / 6 := by
  have h1 : 1 < s.re := by rw [hs]; norm_num
  rw [zeta_eq_tsum_one_div_nat_cpow h1]
  have hsr : Summable fun n : ℕ => (1:ℝ) / (n:ℝ) ^ 2 :=
    (Real.summable_one_div_nat_pow (p := 2)).2 (by norm_num)
  have hnorm : Summable fun n : ℕ => ‖(1:ℂ) / (n:ℂ) ^ s‖ :=
    hsr.congr fun n => (norm_inv_cpow_two hs).symm
  have hsum_eq : (∑' n : ℕ, ‖(1:ℂ) / (n:ℂ) ^ s‖) = (∑' n : ℕ, (1:ℝ) / (n:ℝ) ^ 2) :=
    tsum_congr fun n => norm_inv_cpow_two hs
  calc ‖∑' n : ℕ, (1:ℂ) / (n:ℂ) ^ s‖ ≤ ∑' n : ℕ, ‖(1:ℂ) / (n:ℂ) ^ s‖ :=
        norm_tsum_le_tsum_norm hnorm
    _ = ∑' n : ℕ, (1:ℝ) / (n:ℝ) ^ 2 := hsum_eq
    _ = π ^ 2 / 6 := hR

theorem zetaF_center_lt_l (T : ℝ) : ‖zetaF (2 + T * I)‖ < Bz T := by
  have hne : (2 : ℂ) + T * I ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp at this
  rw [C1.1.2.2.2.2.2 (2 + T * I) hne, norm_mul]
  have h1 : ‖(2 : ℂ) + T * I - 1‖ ≤ 1 + |T| := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp; norm_num
  have h2 := norm_zeta_two_le' (s := 2 + T * I) (by simp)
  have hpi := Real.pi_lt_d4
  have h3 : π ^ 2 / 6 ≤ 1.65 := by nlinarith [Real.pi_pos]
  have hB := Bz_ge T
  have hT0 := abs_nonneg T
  have h4 : (1 + |T|) * 1.65 < 4e5 * (|T| + 22) ^ 3 := by nlinarith [sq_nonneg (|T| + 22)]
  calc ‖(2 : ℂ) + T * I - 1‖ * ‖riemannZeta (2 + T * I)‖ ≤ (1 + |T|) * 1.65 :=
        mul_le_mul h1 (h2.trans h3) (norm_nonneg _) (by positivity)
    _ < _ := by linarith

theorem log_Bz_le_l (T : ℝ) : Real.log (Bz T / 0.355) ≤ 2 + 37 + 2.6 * |T| := by
  have hT0 := abs_nonneg T
  have e : Bz T / 0.355 = (4e5 / 0.355) * (|T| + 22) ^ 3 * Real.exp (π * (|T| + 10) / 2) := by
    unfold Bz; ring
  rw [e, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul (by norm_num) (by positivity),
    Real.log_exp, Real.log_pow]
  have h1 : Real.log (4e5 / 0.355) ≤ 13.94 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have h := Real.exp_one_gt_d9
    have e13 : Real.exp 13.94 = Real.exp 1 ^ 13 * Real.exp 0.94 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
    have h094 : 2.5588 ≤ Real.exp 0.94 := by
      have := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.94) 6
      norm_num [Finset.sum_range_succ, Nat.factorial] at this ⊢; linarith
    rw [e13]
    have : (2.7182818283 : ℝ) ^ 13 ≤ Real.exp 1 ^ 13 := pow_le_pow_left₀ (by norm_num) h.le 13
    nlinarith [pow_pos (Real.exp_pos 1) 13]
  have h2 : Real.log (|T| + 22) ≤ Real.log 22 + |T| / 22 := by
    have : Real.log (|T| + 22) - Real.log 22 ≤ |T| / 22 := by
      rw [← Real.log_div (by positivity) (by norm_num)]
      have := Real.log_le_sub_one_of_pos (show (0:ℝ) < (|T| + 22) / 22 by positivity)
      linarith [show (|T| + 22) / 22 - 1 = |T| / 22 by ring]
    linarith
  have h22 : Real.log 22 ≤ 3.0911 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have h := Real.exp_one_gt_d9
    have e3 : Real.exp 3.0911 = Real.exp 1 ^ 3 * Real.exp 0.0911 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
    have h09 : 1.09537 ≤ Real.exp 0.0911 := by
      have := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.0911) 4
      norm_num [Finset.sum_range_succ, Nat.factorial] at this ⊢; linarith
    rw [e3]
    have : (2.7182818283 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) h.le 3
    nlinarith [pow_pos (Real.exp_pos 1) 3]
  have hpi := Real.pi_lt_d4
  push_cast
  nlinarith

theorem summable_g : Summable fun n : ℕ => (1:ℝ) / (n:ℝ) ^ 2 :=
  (Real.summable_one_div_nat_pow (p := 2)).2 (by norm_num)

theorem tail_R : (∑' n : ℕ, (1:ℝ) / ((n:ℝ) + 2) ^ 2) = π ^ 2 / 6 - 1 := by
  have hs := summable_g
  have hsh : Summable fun n : ℕ => (1:ℝ) / ((n:ℝ) + 1) ^ 2 := by
    have hcomp := hs.comp_injective Nat.succ_injective
    refine hcomp.congr fun n => ?_
    simp [Nat.cast_add, Nat.cast_one]
  have h1 : (∑' n : ℕ, (1:ℝ) / (n:ℝ) ^ 2) = (∑' n : ℕ, (1:ℝ) / ((n:ℝ) + 1) ^ 2) := by
    have h := hs.tsum_eq_zero_add
    simpa using h
  have h2 : (∑' n : ℕ, (1:ℝ) / ((n:ℝ) + 1) ^ 2) =
      1 + (∑' n : ℕ, (1:ℝ) / ((n:ℝ) + 1 + 1) ^ 2) := by
    have h := hsh.tsum_eq_zero_add
    simpa using h
  have htail : (∑' n : ℕ, (1:ℝ) / ((n:ℝ) + 1 + 1) ^ 2) =
      (∑' n : ℕ, (1:ℝ) / ((n:ℝ) + 2) ^ 2) := by
    refine tsum_congr fun n => ?_
    rw [show ((n:ℝ) + 1 + 1) = ((n:ℝ) + 2) by ring]
  have key : π ^ 2 / 6 = 1 + (∑' n : ℕ, (1:ℝ) / ((n:ℝ) + 2) ^ 2) := by
    rw [← hR, h1, h2, htail]
  linarith

theorem tail_R1 : (∑' n : ℕ, (1:ℝ) / ((n:ℝ) + 1 + 1) ^ 2) = π ^ 2 / 6 - 1 := by
  have h : (∑' n : ℕ, (1:ℝ) / ((n:ℝ) + 1 + 1) ^ 2) =
      (∑' n : ℕ, (1:ℝ) / ((n:ℝ) + 2) ^ 2) := by
    refine tsum_congr fun n => ?_
    rw [show ((n:ℝ) + 1 + 1) = ((n:ℝ) + 2) by ring]
  rw [h, tail_R]

theorem tail_R2 : (∑' n : ℕ, (1:ℝ) / ((n + 2 : ℕ):ℝ) ^ 2) = π ^ 2 / 6 - 1 := by
  have h : (∑' n : ℕ, (1:ℝ) / ((n + 2 : ℕ):ℝ) ^ 2) =
      (∑' n : ℕ, (1:ℝ) / ((n:ℝ) + 2) ^ 2) := by
    refine tsum_congr fun n => ?_
    simp [Nat.cast_add]
  rw [h, tail_R]

theorem norm_inv_cpow2 {n : ℕ} {s : ℂ} (hs : s.re = 2) :
    ‖(1:ℂ)/(n:ℂ) ^ s‖ = (1:ℝ)/(n:ℝ) ^ 2 := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    have hs0 : s ≠ 0 := by intro hh; rw [hh] at hs; simp at hs
    simp [Complex.zero_cpow hs0]
  · have hn : (0:ℝ) < (n:ℝ) := by exact_mod_cast h
    have hcast : (n:ℂ) = ((n:ℝ):ℂ) := by push_cast; ring
    rw [hcast, norm_div, norm_one,
      Complex.norm_cpow_eq_rpow_re_of_pos hn s, hs]
    norm_num

theorem norm_zeta_two_ge_l {s : ℂ} (hs : s.re = 2) : 0.355 ≤ ‖riemannZeta s‖ := by
  have h1 : 1 < s.re := by rw [hs]; norm_num
  have hs0 : s ≠ 0 := by intro hh; rw [hh] at hs; simp at hs
  have hnorm : Summable fun n : ℕ => ‖(1:ℂ)/(n:ℂ) ^ s‖ :=
    summable_g.congr fun n => (norm_inv_cpow2 hs).symm
  have hsc : Summable fun n : ℕ => (1:ℂ)/(n:ℂ) ^ s := hnorm.of_norm
  have hsplit := hsc.sum_add_tsum_nat_add 2
  have hsum2 : (∑ i ∈ Finset.range 2, (1:ℂ)/((i:ℕ):ℂ) ^ s) = 1 := by
    simp [Finset.sum_range_succ, Complex.zero_cpow hs0]
  set t : ℂ := ∑' n : ℕ, (1:ℂ)/((n + 2 : ℕ):ℂ) ^ s with ht
  have hval : (∑' n : ℕ, (1:ℂ)/(n:ℂ) ^ s) = 1 + t := by
    rw [← hsplit, hsum2]
  have htailn : Summable fun n : ℕ => ‖(1:ℂ)/((n + 2 : ℕ):ℂ) ^ s‖ := by
    have hs2 := summable_g.comp_injective (fun a b h => Nat.add_right_cancel h : Function.Injective fun n : ℕ => n + 2)
    refine hs2.congr fun n => ?_
    simpa [Nat.cast_add] using (norm_inv_cpow2 (n := n + 2) hs).symm
  have htailv : (∑' n : ℕ, ‖(1:ℂ)/((n + 2 : ℕ):ℂ) ^ s‖) =
      (∑' n : ℕ, (1:ℝ)/((n + 2 : ℕ):ℝ) ^ 2) :=
    tsum_congr fun n => norm_inv_cpow2 hs
  have htb : ‖t‖ ≤ π ^ 2 / 6 - 1 := by
    refine (norm_tsum_le_tsum_norm htailn).trans ?_
    rw [htailv, tail_R2]
  have hbig : ‖(1:ℂ) + t‖ ≥ 1 - (π ^ 2 / 6 - 1) := by
    have hle : ‖(1:ℂ)‖ ≤ ‖(1:ℂ) + t‖ + ‖t‖ := by
      have := norm_add_le ((1:ℂ) + t) (-t)
      simpa using this
    rw [norm_one] at hle
    linarith
  have hnum : 0.355 ≤ 1 - (π ^ 2 / 6 - 1) := by
    have hpi := Real.pi_lt_d4
    nlinarith [Real.pi_pos]
  calc 0.355 ≤ 1 - (π ^ 2 / 6 - 1) := hnum
    _ ≤ ‖(1:ℂ) + t‖ := hbig
    _ = ‖riemannZeta s‖ := by
        rw [zeta_eq_tsum_one_div_nat_cpow h1, hval]

theorem zetaF_center_ge_l (T : ℝ) : 0.355 ≤ ‖zetaF (2 + T * I)‖ := by
  have hne : (2 : ℂ) + T * I ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp at this
  rw [C1.1.2.2.2.2.2 (2 + T * I) hne, norm_mul]
  have h1 : 1 ≤ ‖(2 : ℂ) + T * I - 1‖ := by
    have := Complex.abs_re_le_norm ((2 : ℂ) + T * I - 1)
    simp at this
    norm_num at this
    linarith
  have h2 := norm_zeta_two_ge_l (s := 2 + T * I) (by simp)
  have hpos := norm_nonneg (riemannZeta (2 + T * I))
  nlinarith

noncomputable def C3t : ℝ := ∑' n : ℕ, (Λ n) * (n : ℝ) ^ (-(3 / 2 : ℝ))

theorem summable_C3t : Summable fun n : ℕ => (Λ n) * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have hΛ := ArithmeticFunction.LSeriesSummable_vonMangoldt (s := ((3 / 2 : ℝ) : ℂ)) (by norm_num)
  refine hΛ.norm.congr fun n => ?_
  rw [LSeries.norm_term_eq]
  split_ifs with h0
  · simp [h0]
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
      Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]
    simp

theorem right_bound_zeta (y : ℝ) :
    ‖logDeriv riemannZeta (((3 / 2 : ℝ) : ℂ) + y * I)‖ ≤ C3t := by
  set s : ℂ := ((3 / 2 : ℝ) : ℂ) + y * I with hs
  have hs1 : 1 < s.re := by simp [hs]; norm_num
  have hsre : s.re = 3 / 2 := by simp [hs]
  have hL := DirichletCharacter.LSeries_twist_vonMangoldt_eq (1 : DirichletCharacter ℂ 1) hs1
  rw [← DirichletCharacter.LFunction_eq_LSeries (1 : DirichletCharacter ℂ 1) hs1,
    ← DirichletCharacter.deriv_LFunction_eq_deriv_LSeries (1 : DirichletCharacter ℂ 1) hs1] at hL
  rw [DirichletCharacter.LFunction_modOne_eq] at hL
  have e : logDeriv riemannZeta s =
      -LSeries ((fun n : ℕ => (1 : DirichletCharacter ℂ 1) n) * fun n : ℕ => (Λ n : ℂ)) s := by
    rw [hL, logDeriv_apply]; ring
  rw [e, norm_neg]
  have hsum := DirichletCharacter.LSeriesSummable_twist_vonMangoldt (1 : DirichletCharacter ℂ 1) hs1
  refine (norm_tsum_le_tsum_norm hsum.norm).trans ?_
  refine hsum.norm.tsum_le_tsum (fun n => ?_) summable_C3t
  rw [LSeries.norm_term_eq]
  split_ifs with h0
  · simp [h0]
  · have hχ1 : ‖((1 : DirichletCharacter ℂ 1)) n‖ ≤ 1 :=
      DirichletCharacter.norm_le_one (1 : DirichletCharacter ℂ 1) n
    rw [hsre, Pi.mul_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, Real.rpow_neg (Nat.cast_nonneg n),
      div_eq_mul_inv]
    have hΛ : 0 ≤ Λ n := ArithmeticFunction.vonMangoldt_nonneg
    gcongr
    exact mul_le_of_le_one_left hΛ hχ1

theorem logDeriv_zetaF_eq_l {s : ℂ} (hs : s ≠ 1) (hz : riemannZeta s ≠ 0) :
    logDeriv zetaF s = 1 / (s - 1) + logDeriv riemannZeta s := by
  have hev : zetaF =ᶠ[𝓝 s] fun s => (s - 1) * riemannZeta s := by
    filter_upwards [isOpen_ne.mem_nhds hs] with t ht using C1.1.2.2.2.2.2 t ht
  have hd : deriv zetaF s = 1 * riemannZeta s + (s - 1) * deriv riemannZeta s := by
    rw [hev.deriv_eq]
    exact (((hasDerivAt_id s).sub_const 1).mul
      (differentiableAt_riemannZeta hs).hasDerivAt).deriv
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.2 hs
  rw [logDeriv_apply, logDeriv_apply, hd]
  simp only [C1.1.2.2.2.2.2 s hs]
  field_simp

theorem norm_logDeriv_zetaF_right_l (y : ℝ) :
    ‖logDeriv zetaF (((3 / 2 : ℝ) : ℂ) + y * I)‖ ≤ C3t + 2 := by
  set s : ℂ := ((3 / 2 : ℝ) : ℂ) + y * I with hs
  have hsre : s.re = 3 / 2 := by simp [hs]
  have hs1 : s ≠ 1 := by intro h; rw [h] at hsre; simp at hsre; norm_num at hsre
  rw [logDeriv_zetaF_eq_l hs1 (riemannZeta_ne_zero_of_one_lt_re (by rw [hsre]; norm_num))]
  have h1 : ‖1 / (s - 1)‖ ≤ 2 := by
    rw [norm_div, norm_one, div_le_iff₀ (norm_pos_iff.2 (sub_ne_zero.2 hs1))]
    have := Complex.abs_re_le_norm (s - 1)
    rw [Complex.sub_re, hsre] at this
    norm_num at this ⊢; linarith
  have h2 := right_bound_zeta y
  refine (norm_add_le _ _).trans ?_
  linarith


theorem zetaF_ne_zero_right_l {s : ℂ} (hs : 1 < s.re) : Helfgott.zetaF s ≠ 0 := by
  have hne : s ≠ 1 := by intro h; rw [h] at hs; simp at hs
  rw [C1.1.2.2.2.2.2 s hne]
  exact mul_ne_zero (sub_ne_zero.2 hne) (riemannZeta_ne_zero_of_one_lt_re hs)

theorem zetaF_ne_zero_strip_l {s : ℂ} (h1 : -1 < s.re) (h2 : s.re < 0) : Helfgott.zetaF s ≠ 0 := by
  have hs0 : s ≠ 0 := by intro h; rw [h] at h2; simp at h2
  have hs1 : s ≠ 1 := by intro h; rw [h] at h2; simp at h2; linarith
  rw [C1.1.2.2.1 s hs0 (by linarith)]
  have hre1 : (1 - s).re = 1 - s.re := by simp
  refine mul_ne_zero (sub_ne_zero.2 hs1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    two_ne_zero ?_) ?_) ?_) (div_ne_zero (zetaF_ne_zero_right_l (by rw [hre1]; linarith)) (neg_ne_zero.2 hs0)))
  · rw [Complex.cpow_ne_zero_iff]; left
    exact mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)
  · apply Complex.Gamma_ne_zero
    intro m hm
    have := congrArg Complex.re hm
    rw [hre1] at this; simp at this
    have : (0:ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  · rw [Ne, Complex.sin_eq_zero_iff]
    rintro ⟨k, hk⟩
    have h := congrArg Complex.re hk
    simp at h
    have hk' : s.re = 2 * k := by
      have hp := Real.pi_pos
      field_simp at h
      nlinarith
    have hk1 : (k : ℝ) < 0 := by linarith
    have hk2 : -1 / 2 < (k : ℝ) := by linarith
    have : k < 0 := by exact_mod_cast hk1
    have : -1 < k := by
      have : (-1 : ℝ) < k := by linarith
      exact_mod_cast this
    omega

theorem solution : LDatum zetaF Bz 2 (C3t + 2) where
  diff := differentiable_zetaF
  center_ge := zetaF_center_ge_l
  center_lt := zetaF_center_lt_l
  bound := fun T w hw => norm_zetaF_le_Bz T hw
  B_ge := one_le_Bz
  B_mono := fun T T' h => Bz_mono h
  logB_lin := log_Bz_le_l
  D_nonneg := by norm_num
  nz_strip := fun s h1 h2 => zetaF_ne_zero_strip_l h1 h2
  nz_right := fun s h => zetaF_ne_zero_right_l h
  right_bound := norm_logDeriv_zetaF_right_l
