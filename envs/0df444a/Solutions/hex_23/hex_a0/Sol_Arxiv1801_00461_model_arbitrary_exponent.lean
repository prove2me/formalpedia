-- Prove2me | solution 1 for Arxiv1801_00461.model_arbitrary_exponent
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-02T22:35:07.6497+00:00
-- url     : https://prove2.me/submissions/b6fb6606-69d1-4ff5-af4f-5c7b70aaf282

import Mathlib
import Definitions.hex_02.hex_70.Def_Arxiv1801_00461_Basic
import Theorems.hex_39.hex_c9.Thm_Arxiv1801_00461_model_apparent_conductivity_deviation

open MeasureTheory Filter Topology Arxiv1801_00461

private lemma omegaEpsDev_of_pos (eps0 kappa x ω : ℝ) (hω : 0 < ω) :
    omegaEpsDev eps0 kappa x ω = kappa / ω ^ (1 + x) := by
  unfold omegaEpsDev epsModel
  rw [add_sub_cancel_left, abs_of_pos hω]
  have hpow : ω ^ (2 + x) = ω * ω ^ (1 + x) := by
    rw [show (2 : ℝ) + x = 1 + (1 + x) by ring, Real.rpow_add hω, Real.rpow_one]
  rw [hpow]
  have hω0 : ω ≠ 0 := hω.ne'
  have hωx : ω ^ (1 + x) ≠ 0 := (Real.rpow_pos_of_pos hω (1 + x)).ne'
  field_simp

theorem solution (s eps0 kappa x : ℝ) (heps0 : 0 < eps0) (hkappa : 0 < kappa)
    (hx1 : -1 < x) (hx2 : x < 1) (hk1 : kappaOne kappa x ≠ 0) :
    (∀ ω : ℝ, 0 < ω → ∃ v : ℝ, HasHilbert (omegaEpsDev eps0 kappa x) ω v) ∧
    ∃ C : ℝ,
      (∀ ω : ℝ, 0 < ω → omegaEpsDev eps0 kappa x ω / appCondDevModel eps0 kappa x ω = C) ∧
      (∀ ω : ℝ, 0 < ω → appAdmModel s eps0 kappa x ω =
        (appCondDevModel eps0 kappa x ω : ℂ) * (1 + C * Complex.I) + appAdmModelInf s eps0 ω) ∧
      ¬ ∃ φ₀ : ℝ, ∀ ω : ℝ, 0 < ω → Complex.arg (appAdmModel s eps0 kappa x ω) = φ₀ := by
  have hm12 := (model_apparent_conductivity_deviation eps0 kappa x heps0 hkappa.le hx1 hx2).2
  have hcond : ∀ ω : ℝ, 0 < ω →
      appCondDevModel eps0 kappa x ω = -(kappaOne kappa x / ω ^ (1 + x)) := by
    intro ω hω
    unfold appCondDevModel hilbert
    rw [(hm12 ω hω).2.limUnder_eq]
  refine ⟨fun ω hω => ⟨_, hm12 ω hω⟩, -kappa / kappaOne kappa x, ?_, ?_, ?_⟩
  · intro ω hω
    rw [omegaEpsDev_of_pos eps0 kappa x ω hω, hcond ω hω]
    have hpow : ω ^ (1 + x) ≠ 0 := (Real.rpow_pos_of_pos hω (1 + x)).ne'
    field_simp
  · intro ω hω
    have hratio : omegaEpsDev eps0 kappa x ω =
        (-kappa / kappaOne kappa x) * appCondDevModel eps0 kappa x ω := by
      rw [omegaEpsDev_of_pos eps0 kappa x ω hω, hcond ω hω]
      have hpow : ω ^ (1 + x) ≠ 0 := (Real.rpow_pos_of_pos hω (1 + x)).ne'
      field_simp
    unfold appAdmModel appAdmModelInf
    have heps : (ω : ℂ) * (epsModel eps0 kappa x ω : ℂ) =
        (omegaEpsDev eps0 kappa x ω : ℂ) + (ω : ℂ) * (eps0 : ℂ) := by
      unfold omegaEpsDev
      push_cast
      ring
    rw [mul_assoc, heps, hratio]
    push_cast
    ring
  · rintro ⟨φ₀, hφ⟩
    have hre : ∀ ω : ℝ, 0 < ω →
        (appAdmModel s eps0 kappa x ω).re = s - kappaOne kappa x / ω ^ (1 + x) := by
      intro ω hω
      unfold appAdmModel
      rw [hcond ω hω]
      simp [Complex.mul_re]
      ring
    have him : ∀ ω : ℝ, 0 < ω →
        (appAdmModel s eps0 kappa x ω).im = ω * eps0 + kappa / ω ^ (1 + x) := by
      intro ω hω
      unfold appAdmModel
      have heps : ω * epsModel eps0 kappa x ω = ω * eps0 + kappa / ω ^ (1 + x) := by
        have h := omegaEpsDev_of_pos eps0 kappa x ω hω
        unfold omegaEpsDev at h
        linarith
      simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im, Complex.I_re,
        Complex.I_im, Complex.ofReal_re, one_mul, mul_zero]
      exact heps
    have hrel : ∀ ω : ℝ, 0 < ω →
        (appAdmModel s eps0 kappa x ω).re * Real.sin φ₀ =
          (appAdmModel s eps0 kappa x ω).im * Real.cos φ₀ := by
      intro ω hω
      let z := appAdmModel s eps0 kappa x ω
      have hzim_pos : 0 < z.im := by
        rw [him ω hω]
        have h1 : 0 < ω * eps0 := mul_pos hω heps0
        have h2 : 0 < kappa / ω ^ (1 + x) := div_pos hkappa (Real.rpow_pos_of_pos hω _)
        linarith
      have hz_ne : z ≠ 0 := fun hz => by simp [hz] at hzim_pos
      have hcos : Real.cos φ₀ = z.re / ‖z‖ := by
        rw [← hφ ω hω]
        exact Complex.cos_arg hz_ne
      have hsin : Real.sin φ₀ = z.im / ‖z‖ := by
        rw [← hφ ω hω]
        exact Complex.sin_arg z
      rw [hcos, hsin]
      ring
    -- Divide by ω and take ω → +∞ to conclude cos φ₀ = 0
    have h2px : 0 < 2 + x := by linarith
    have ht_rpow : Tendsto (fun ω : ℝ => (ω ^ (2 + x))⁻¹) atTop (𝓝 0) :=
      (tendsto_rpow_atTop h2px).inv_tendsto_atTop
    have ht_re : Tendsto (fun ω : ℝ => (appAdmModel s eps0 kappa x ω).re / ω * Real.sin φ₀)
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun ω : ℝ => (s * ω⁻¹ - kappaOne kappa x * (ω ^ (2 + x))⁻¹) * Real.sin φ₀)
          atTop (𝓝 0) := by
        have ha : Tendsto (fun ω : ℝ => s * ω⁻¹) atTop (𝓝 (s * 0)) :=
          tendsto_const_nhds.mul tendsto_inv_atTop_zero
        have hb : Tendsto (fun ω : ℝ => kappaOne kappa x * (ω ^ (2 + x))⁻¹) atTop (𝓝 (kappaOne kappa x * 0)) :=
          tendsto_const_nhds.mul ht_rpow
        have hc := (ha.sub hb).mul_const (Real.sin φ₀)
        simpa using hc
      refine h1.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with ω hω
      rw [hre ω hω]
      have hpow : ω ^ (1 + x) * ω = ω ^ (2 + x) := by
        rw [show (2 : ℝ) + x = (1 + x) + 1 by ring, Real.rpow_add hω (1 + x) 1, Real.rpow_one]
      have hω0 : ω ≠ 0 := hω.ne'
      have hωx : ω ^ (1 + x) ≠ 0 := (Real.rpow_pos_of_pos hω _).ne'
      rw [← hpow]
      field_simp
    have ht_im : Tendsto (fun ω : ℝ => (appAdmModel s eps0 kappa x ω).im / ω * Real.cos φ₀)
        atTop (𝓝 (eps0 * Real.cos φ₀)) := by
      have h1 : Tendsto (fun ω : ℝ => (eps0 + kappa * (ω ^ (2 + x))⁻¹) * Real.cos φ₀)
          atTop (𝓝 ((eps0 + kappa * 0) * Real.cos φ₀)) :=
        (tendsto_const_nhds.add (tendsto_const_nhds.mul ht_rpow)).mul_const (Real.cos φ₀)
      simp only [mul_zero, add_zero] at h1
      refine h1.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with ω hω
      rw [him ω hω]
      have hpow : ω ^ (1 + x) * ω = ω ^ (2 + x) := by
        rw [show (2 : ℝ) + x = (1 + x) + 1 by ring, Real.rpow_add hω (1 + x) 1, Real.rpow_one]
      have hω0 : ω ≠ 0 := hω.ne'
      have hωx : ω ^ (1 + x) ≠ 0 := (Real.rpow_pos_of_pos hω _).ne'
      rw [← hpow]
      field_simp
    have hsame : Tendsto (fun ω : ℝ => (appAdmModel s eps0 kappa x ω).re / ω * Real.sin φ₀)
        atTop (𝓝 (eps0 * Real.cos φ₀)) := by
      refine ht_im.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with ω hω
      have h := hrel ω hω
      calc (appAdmModel s eps0 kappa x ω).im / ω * Real.cos φ₀
          = (appAdmModel s eps0 kappa x ω).im * Real.cos φ₀ / ω := by ring
        _ = (appAdmModel s eps0 kappa x ω).re * Real.sin φ₀ / ω := by rw [h]
        _ = (appAdmModel s eps0 kappa x ω).re / ω * Real.sin φ₀ := by ring
    have heq0 : (0 : ℝ) = eps0 * Real.cos φ₀ := tendsto_nhds_unique ht_re hsame
    have hcos0 : Real.cos φ₀ = 0 := by nlinarith
    have hsin_ne : Real.sin φ₀ ≠ 0 := by
      intro hsin0
      have := Real.sin_sq_add_cos_sq φ₀
      rw [hsin0, hcos0] at this
      norm_num at this
    have hre_zero : ∀ ω : ℝ, 0 < ω → s - kappaOne kappa x / ω ^ (1 + x) = 0 := by
      intro ω hω
      have h := hrel ω hω
      rw [hcos0, mul_zero, hre ω hω] at h
      exact (mul_eq_zero.mp h).resolve_right hsin_ne
    have h1 := hre_zero 1 zero_lt_one
    have h2 := hre_zero 2 (by norm_num)
    simp only [Real.one_rpow, div_one] at h1
    have hgt1 : (1 : ℝ) < (2 : ℝ) ^ (1 + x) := Real.one_lt_rpow (by norm_num) (by linarith)
    have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (1 + x) := by linarith
    have hdiff : kappaOne kappa x = kappaOne kappa x / (2 : ℝ) ^ (1 + x) := by linarith
    have hmul : kappaOne kappa x * (2 : ℝ) ^ (1 + x) = kappaOne kappa x := by
      have := congrArg (fun u => u * (2 : ℝ) ^ (1 + x)) hdiff
      rwa [div_mul_cancel₀ _ hpos2.ne'] at this
    have hprod : kappaOne kappa x * ((2 : ℝ) ^ (1 + x) - 1) = 0 := by linarith
    exact hk1 ((mul_eq_zero.mp hprod).resolve_right (by linarith))
