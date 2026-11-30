-- Prove2me | solution 1 for RoughSurfaceScattering.stationary_phase_interior
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-27T07:36:19.162814+00:00
-- url     : https://prove2.me/submissions/f504a04c-3c22-450b-959d-8d03a1c2bf9e

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic
import Theorems.hex_2c.hex_e4.Thm_RoughSurfaceScattering_stationary_phase_local

open MeasureTheory Metric Filter Topology
open RoughSurfaceScattering



/-- non-stationary phase: integration by parts gives `O(1/x)` -/
lemma nonstat (φ g : ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (a b : ℝ) (hab : a ≤ b) (hne : ∀ t ∈ Set.Icc a b, deriv φ t ≠ 0) :
    Tendsto (fun x : ℝ => (Real.sqrt x : ℂ) *
      ∫ t in a..b, Complex.exp (Complex.I * (x * φ t)) * (g t : ℂ)) atTop (𝓝 0) := by
  have hφ1 : ContDiff ℝ (⊤ : ℕ∞) (deriv φ) := by
    simpa using ContDiff.iterate_deriv 1 hφ
  have hφ2 : ContDiff ℝ (⊤ : ℕ∞) (deriv (deriv φ)) := by
    simpa using ContDiff.iterate_deriv 2 hφ
  have hg1 : ContDiff ℝ (⊤ : ℕ∞) (deriv g) := by
    simpa using ContDiff.iterate_deriv 1 hg
  have hdφ : ∀ t, HasDerivAt φ (deriv φ t) t := fun t =>
    (hφ.differentiable (by simp)).differentiableAt.hasDerivAt
  have hdφ1 : ∀ t, HasDerivAt (deriv φ) (deriv (deriv φ) t) t := fun t =>
    (hφ1.differentiable (by simp)).differentiableAt.hasDerivAt
  have hdg : ∀ t, HasDerivAt g (deriv g t) t := fun t =>
    (hg.differentiable (by simp)).differentiableAt.hasDerivAt
  set uR : ℝ → ℝ := fun t => g t / deriv φ t
  set uR' : ℝ → ℝ := fun t =>
    (deriv g t * deriv φ t - g t * deriv (deriv φ) t) / (deriv φ t) ^ 2
  have hu : ∀ t ∈ Set.uIcc a b, HasDerivAt (fun t => (uR t : ℂ)) (uR' t : ℂ) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    exact ((hdg t).div (hdφ1 t) (hne t ht)).ofReal_comp
  have hu'c : ContinuousOn uR' (Set.Icc a b) :=
    (((hg1.continuous.mul hφ1.continuous).sub (hg.continuous.mul hφ2.continuous)).continuousOn).div
      (hφ1.continuous.pow 2).continuousOn (fun t ht => pow_ne_zero 2 (hne t ht))
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hu'c
  set K : ℝ := ‖uR b‖ + ‖uR a‖ + M * (b - a)
  have hbound : ∀ x : ℝ, 0 < x →
      ‖∫ t in a..b, Complex.exp (Complex.I * (x * φ t)) * (g t : ℂ)‖ ≤ K / x := by
    intro x hx
    have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    have hIx : Complex.I * (x : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hx0
    set v : ℝ → ℂ := fun t => Complex.exp (Complex.I * (x * φ t)) / (Complex.I * x)
    set v' : ℝ → ℂ := fun t => Complex.exp (Complex.I * (x * φ t)) * ((deriv φ t : ℝ) : ℂ)
    have hv : ∀ t ∈ Set.uIcc a b, HasDerivAt v (v' t) t := by
      intro t _
      have h1 : HasDerivAt (fun t : ℝ => Complex.I * ((x : ℂ) * (φ t : ℂ)))
          (Complex.I * ((x : ℂ) * ((deriv φ t : ℝ) : ℂ))) t :=
        (((hdφ t).ofReal_comp).const_mul (x : ℂ)).const_mul Complex.I
      have h2 := (h1.cexp).div_const (Complex.I * x)
      refine h2.congr_deriv ?_
      simp only [v']
      field_simp
    have hnorm_v : ∀ t, ‖v t‖ = 1 / x := by
      intro t
      simp only [v, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hx]
      rw [show Complex.I * ((x : ℂ) * (φ t : ℂ)) = ((x * φ t : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    have hcongr : ∫ t in a..b, Complex.exp (Complex.I * (x * φ t)) * (g t : ℂ) =
        ∫ t in a..b, (uR t : ℂ) * v' t := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le hab] at ht
      have hd : ((deriv φ t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hne t ht
      simp only [uR, v']
      push_cast
      field_simp
    have hu'i : IntervalIntegrable (fun t => (uR' t : ℂ)) volume a b := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hab]
      exact Complex.continuous_ofReal.comp_continuousOn hu'c
    have hv'i : IntervalIntegrable v' volume a b :=
      (Continuous.intervalIntegrable (by
        have := hφ.continuous; have := hφ1.continuous; fun_prop) a b)
    rw [hcongr, intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu'i hv'i]
    have hI : ‖∫ t in a..b, (uR' t : ℂ) * v t‖ ≤ M / x * |b - a| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
      rw [Set.uIoc_of_le hab] at ht
      rw [norm_mul, hnorm_v, Complex.norm_real]
      have := hM t ⟨ht.1.le, ht.2⟩
      calc ‖uR' t‖ * (1 / x) ≤ M * (1 / x) := by gcongr
        _ = M / x := by ring
    have e1 : ‖(uR b : ℂ) * v b‖ = ‖uR b‖ / x := by
      rw [norm_mul, hnorm_v, Complex.norm_real]; ring
    have e2 : ‖(uR a : ℂ) * v a‖ = ‖uR a‖ / x := by
      rw [norm_mul, hnorm_v, Complex.norm_real]; ring
    calc ‖(uR b : ℂ) * v b - (uR a : ℂ) * v a - ∫ t in a..b, (uR' t : ℂ) * v t‖
        ≤ ‖(uR b : ℂ) * v b‖ + ‖(uR a : ℂ) * v a‖ + ‖∫ t in a..b, (uR' t : ℂ) * v t‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ ‖uR b‖ / x + ‖uR a‖ / x + M / x * |b - a| := by rw [e1, e2]; gcongr
      _ = K / x := by rw [abs_of_nonneg (by linarith)]; simp only [K]; field_simp
  have hlim : Tendsto (fun x : ℝ => K / Real.sqrt x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hss : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
  calc Real.sqrt x * ‖∫ t in a..b, Complex.exp (Complex.I * (x * φ t)) * (g t : ℂ)‖
      ≤ Real.sqrt x * (K / x) := mul_le_mul_of_nonneg_left (hbound x hx) hs.le
    _ = K / Real.sqrt x := by
        field_simp
        linear_combination K * hss

theorem solution (φ g : ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (a b c : ℝ) (hac : a < c) (hcb : c < b)
    (hcrit : ∀ t ∈ Set.Icc a b, deriv φ t = 0 ↔ t = c) (h2 : deriv (deriv φ) c < 0) :
    Filter.Tendsto (fun x : ℝ => (Real.sqrt x : ℂ) *
        (∫ t in a..b, Complex.exp (Complex.I * (x * φ t)) * (g t : ℂ)) -
        ((Real.sqrt (2 * Real.pi / |deriv (deriv φ) c|) * g c : ℝ) : ℂ) *
          Complex.exp (Complex.I * (x * φ c - Real.pi / 4))) Filter.atTop (nhds 0) := by
  obtain ⟨δ0, hδ0, hL⟩ := stationary_phase_local φ g hφ hg c
    ((hcrit c ⟨hac.le, hcb.le⟩).mpr rfl) h2
  set δ := min δ0 (min (c - a) (b - c) / 2) with hδdef
  have hm : 0 < min (c - a) (b - c) := lt_min (by linarith) (by linarith)
  have hδ : 0 < δ := lt_min hδ0 (by linarith)
  have hδle : δ ≤ δ0 := min_le_left _ _
  have hδ2 : δ ≤ min (c - a) (b - c) / 2 := min_le_right _ _
  have hδa : a < c - δ := by
    have := min_le_left (c - a) (b - c); linarith
  have hδb : c + δ < b := by
    have := min_le_right (c - a) (b - c); linarith
  have L := hL δ hδ hδle
  have N1 := nonstat φ g hφ hg a (c - δ) hδa.le (fun t ht h => by
    have := (hcrit t ⟨ht.1, by linarith [ht.2]⟩).mp h
    linarith [ht.2])
  have N3 := nonstat φ g hφ hg (c + δ) b hδb.le (fun t ht h => by
    have := (hcrit t ⟨by linarith [ht.1], ht.2⟩).mp h
    linarith [ht.1])
  have hsum := (N1.add L).add N3
  rw [add_zero, zero_add] at hsum
  refine hsum.congr fun x => ?_
  have hint : ∀ p q : ℝ, IntervalIntegrable
      (fun t => Complex.exp (Complex.I * ((x : ℂ) * (φ t : ℂ))) * (g t : ℂ)) volume p q :=
    fun p q => Continuous.intervalIntegrable (by
      have := hφ.continuous; have := hg.continuous; fun_prop) p q
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint a (c - δ)) (hint (c - δ) b),
    ← intervalIntegral.integral_add_adjacent_intervals (hint (c - δ) (c + δ)) (hint (c + δ) b)]
  ring
