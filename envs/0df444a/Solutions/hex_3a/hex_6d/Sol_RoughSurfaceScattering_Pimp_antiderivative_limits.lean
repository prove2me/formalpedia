-- Prove2me | solution 1 for RoughSurfaceScattering.Pimp_antiderivative_limits
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-04T09:01:01.1505+00:00
-- url     : https://prove2.me/submissions/2cac740e-54c3-4822-9ca5-54aa7f984cb0

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory Filter Topology
open RoughSurfaceScattering

theorem PAL_key (k ρ b : ℝ) (hk : 0 < k) (hb : 0 < b) (hbρ : b ≤ ρ) :
    ContinuousWithinAt (fun s : ℝ => ((Complex.I / Real.pi) * Complex.exp (Complex.I * k * ρ * (1 + Complex.I * ((s : ℝ) : ℂ))) *
        (-(((Real.sqrt (s) : ℝ) : ℂ) * (((s : ℝ) : ℂ) - 2 * Complex.I) ^ (1 / 2 : ℂ))) *
        (Complex.I * k * ((ρ : ℂ) + (b : ℂ) * (1 + Complex.I * ((s : ℝ) : ℂ))) /
            ((ρ : ℂ) * (1 + Complex.I * ((s : ℝ) : ℂ)) + (b : ℂ)) ^ 2 +
          ((1 + Complex.I * ((s : ℝ) : ℂ)) * (b : ℂ) * ρ + 2 * (ρ : ℂ) ^ 2 - (b : ℂ) ^ 2) /
            ((ρ : ℂ) * ((ρ : ℂ) * (1 + Complex.I * ((s : ℝ) : ℂ)) + (b : ℂ)) ^ 3)))) (Set.Ici 0) 0 ∧
    (fun s : ℝ => ((Complex.I / Real.pi) * Complex.exp (Complex.I * k * ρ * (1 + Complex.I * ((s : ℝ) : ℂ))) *
        (-(((Real.sqrt (s) : ℝ) : ℂ) * (((s : ℝ) : ℂ) - 2 * Complex.I) ^ (1 / 2 : ℂ))) *
        (Complex.I * k * ((ρ : ℂ) + (b : ℂ) * (1 + Complex.I * ((s : ℝ) : ℂ))) /
            ((ρ : ℂ) * (1 + Complex.I * ((s : ℝ) : ℂ)) + (b : ℂ)) ^ 2 +
          ((1 + Complex.I * ((s : ℝ) : ℂ)) * (b : ℂ) * ρ + 2 * (ρ : ℂ) ^ 2 - (b : ℂ) ^ 2) /
            ((ρ : ℂ) * ((ρ : ℂ) * (1 + Complex.I * ((s : ℝ) : ℂ)) + (b : ℂ)) ^ 3)))) 0 = 0 ∧
    Tendsto (fun s : ℝ => ((Complex.I / Real.pi) * Complex.exp (Complex.I * k * ρ * (1 + Complex.I * ((s : ℝ) : ℂ))) *
        (-(((Real.sqrt (s) : ℝ) : ℂ) * (((s : ℝ) : ℂ) - 2 * Complex.I) ^ (1 / 2 : ℂ))) *
        (Complex.I * k * ((ρ : ℂ) + (b : ℂ) * (1 + Complex.I * ((s : ℝ) : ℂ))) /
            ((ρ : ℂ) * (1 + Complex.I * ((s : ℝ) : ℂ)) + (b : ℂ)) ^ 2 +
          ((1 + Complex.I * ((s : ℝ) : ℂ)) * (b : ℂ) * ρ + 2 * (ρ : ℂ) ^ 2 - (b : ℂ) ^ 2) /
            ((ρ : ℂ) * ((ρ : ℂ) * (1 + Complex.I * ((s : ℝ) : ℂ)) + (b : ℂ)) ^ 3)))) atTop (𝓝 0) := by
  have hρ : 0 < ρ := hb.trans_le hbρ
  set T : ℝ → ℂ := fun s => 1 + Complex.I * ((s : ℝ) : ℂ) with hT
  have hDre : ∀ s : ℝ, ((ρ : ℂ) * T s + (b : ℂ)).re = ρ + b := by
    intro s; simp [hT]
  have hDne : ∀ s : ℝ, (ρ : ℂ) * T s + (b : ℂ) ≠ 0 := by
    intro s h; have := hDre s; rw [h] at this; simp at this; linarith
  have hDge : ∀ s : ℝ, ρ ≤ ‖(ρ : ℂ) * T s + (b : ℂ)‖ := by
    intro s; have := Complex.re_le_norm ((ρ : ℂ) * T s + (b : ℂ)); rw [hDre s] at this; linarith
  have hslit : ∀ s : ℝ, ((s : ℂ) - 2 * Complex.I) ∈ Complex.slitPlane := by
    intro s; refine Or.inr ?_; simp
  set Q : ℝ → ℂ := fun s => ((Complex.I / Real.pi) * Complex.exp (Complex.I * k * ρ * T s) *
        (-(((Real.sqrt (s) : ℝ) : ℂ) * (((s : ℝ) : ℂ) - 2 * Complex.I) ^ (1 / 2 : ℂ))) *
        (Complex.I * k * ((ρ : ℂ) + (b : ℂ) * T s) / ((ρ : ℂ) * T s + (b : ℂ)) ^ 2 +
          (T s * (b : ℂ) * ρ + 2 * (ρ : ℂ) ^ 2 - (b : ℂ) ^ 2) /
            ((ρ : ℂ) * ((ρ : ℂ) * T s + (b : ℂ)) ^ 3))) with hQ
  have hTc : Continuous T := by rw [hT]; fun_prop
  have hcont : Continuous Q := by
    have h1 : Continuous fun s : ℝ => ((s : ℂ) - 2 * Complex.I) ^ (1 / 2 : ℂ) :=
      continuous_iff_continuousAt.mpr fun s =>
        ContinuousAt.comp (g := fun w : ℂ => w ^ (1 / 2 : ℂ)) (f := fun t : ℝ => (t : ℂ) - 2 * Complex.I)
          (x := s) (continuousAt_cpow_const (hslit s))
          (Complex.continuous_ofReal.sub continuous_const).continuousAt
    have h2 : Continuous fun s : ℝ => ((ρ : ℂ) * T s + (b : ℂ)) := by fun_prop
    have h3 : Continuous fun s : ℝ => ((ρ : ℂ) * T s + (b : ℂ)) ^ 2 := h2.pow 2
    have h4 : Continuous fun s : ℝ => (ρ : ℂ) * ((ρ : ℂ) * T s + (b : ℂ)) ^ 3 :=
      continuous_const.mul (h2.pow 3)
    have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
    refine ((continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul hTc))).mul
      ((Complex.continuous_ofReal.comp Real.continuous_sqrt).mul h1).neg).mul
      (((continuous_const.mul (continuous_const.add (continuous_const.mul hTc))).div h3
        fun s => pow_ne_zero _ (hDne s)).add
      ((((hTc.mul continuous_const).mul continuous_const).add continuous_const |>.sub
        continuous_const).div h4 fun s => mul_ne_zero hρc (pow_ne_zero _ (hDne s))))
  have hQ0 : Q 0 = 0 := by simp [hQ]
  refine ⟨hcont.continuousAt.continuousWithinAt, hQ0, ?_⟩
  -- decay
  set a : ℝ := k * ρ with ha
  have hapos : 0 < a := mul_pos hk hρ
  set K : ℝ := k * (ρ + b) / ρ ^ 2 + (b * ρ + 2 * ρ ^ 2 + b ^ 2) / ρ ^ 4 with hK
  have hKnn : 0 ≤ K := by positivity
  have hbound : ∀ s : ℝ, 0 ≤ s → ‖Q s‖ ≤ 3 * K / Real.pi * ((1 + s) ^ 3 * Real.exp (-a * s)) := by
    intro s hs
    have hTn : ‖T s‖ ≤ 1 + s := by
      rw [hT]; refine (norm_add_le _ _).trans ?_
      simp [Complex.norm_real, abs_of_nonneg hs]
    have nE : ‖Complex.exp (Complex.I * k * ρ * T s)‖ = Real.exp (-a * s) := by
      rw [Complex.norm_exp]; congr 1; simp [hT, ha]
    have nC : ‖(((s : ℝ) : ℂ) - 2 * Complex.I) ^ (1 / 2 : ℂ)‖ ≤ s + 3 := by
      refine (Complex.norm_cpow_le _ _).trans ?_
      have him : (1 / 2 : ℂ).im = 0 := by norm_num
      have hre : (1 / 2 : ℂ).re = 1 / 2 := by norm_num
      rw [him, hre, mul_zero, Real.exp_zero, div_one]
      have hn : ‖((s : ℝ) : ℂ) - 2 * Complex.I‖ ≤ s + 2 := by
        refine (norm_sub_le _ _).trans ?_
        simp [Complex.norm_real, abs_of_nonneg hs]
      set x := ‖((s : ℝ) : ℂ) - 2 * Complex.I‖
      have hx0 : 0 ≤ x := norm_nonneg _
      rcases le_or_gt x 1 with h1 | h1
      · have := Real.rpow_le_one hx0 h1 (by norm_num : (0 : ℝ) ≤ 1 / 2); linarith
      · have := Real.rpow_le_rpow_of_exponent_le h1.le (by norm_num : (1 / 2 : ℝ) ≤ 1)
        rw [Real.rpow_one] at this; linarith
    have nR : ‖((Real.sqrt s : ℝ) : ℂ)‖ ≤ s + 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      rw [Real.sqrt_le_left (by linarith)]; nlinarith
    have nB : ‖Complex.I * k * ((ρ : ℂ) + (b : ℂ) * T s) / ((ρ : ℂ) * T s + (b : ℂ)) ^ 2 +
          (T s * (b : ℂ) * ρ + 2 * (ρ : ℂ) ^ 2 - (b : ℂ) ^ 2) /
            ((ρ : ℂ) * ((ρ : ℂ) * T s + (b : ℂ)) ^ 3)‖ ≤ K * (1 + s) := by
      have hD := hDge s
      set D := (ρ : ℂ) * T s + (b : ℂ)
      have hDn : 0 < ‖D‖ := hρ.trans_le hD
      have e1 : ‖Complex.I * k * ((ρ : ℂ) + (b : ℂ) * T s) / D ^ 2‖ ≤ k * (ρ + b) / ρ ^ 2 * (1 + s) := by
        rw [norm_div, norm_pow, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_of_nonneg hk.le]
        have hnum : ‖(ρ : ℂ) + (b : ℂ) * T s‖ ≤ (ρ + b) * (1 + s) := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hρ.le,
            Real.norm_of_nonneg hb.le]
          nlinarith [mul_le_mul_of_nonneg_left hTn hb.le]
        rw [div_le_iff₀ (by positivity)]
        calc k * ‖(ρ : ℂ) + (b : ℂ) * T s‖ ≤ k * ((ρ + b) * (1 + s)) :=
              mul_le_mul_of_nonneg_left hnum hk.le
          _ = k * (ρ + b) / ρ ^ 2 * (1 + s) * ρ ^ 2 := by field_simp
          _ ≤ k * (ρ + b) / ρ ^ 2 * (1 + s) * ‖D‖ ^ 2 := by
              gcongr
      have e2 : ‖(T s * (b : ℂ) * ρ + 2 * (ρ : ℂ) ^ 2 - (b : ℂ) ^ 2) / ((ρ : ℂ) * D ^ 3)‖ ≤
          (b * ρ + 2 * ρ ^ 2 + b ^ 2) / ρ ^ 4 * (1 + s) := by
        rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ.le]
        have hnum : ‖T s * (b : ℂ) * ρ + 2 * (ρ : ℂ) ^ 2 - (b : ℂ) ^ 2‖ ≤
            (b * ρ + 2 * ρ ^ 2 + b ^ 2) * (1 + s) := by
          refine (norm_sub_le _ _).trans ?_
          refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
          simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ.le,
            Real.norm_of_nonneg hb.le, Complex.norm_ofNat]
          nlinarith [mul_le_mul_of_nonneg_right hTn (mul_nonneg hb.le hρ.le),
            mul_nonneg (sq_nonneg ρ) hs, mul_nonneg (sq_nonneg b) hs]
        rw [div_le_iff₀ (by positivity)]
        calc _ ≤ (b * ρ + 2 * ρ ^ 2 + b ^ 2) * (1 + s) := hnum
          _ = (b * ρ + 2 * ρ ^ 2 + b ^ 2) / ρ ^ 4 * (1 + s) * (ρ * ρ ^ 3) := by field_simp
          _ ≤ _ := by gcongr
      refine (norm_add_le _ _).trans ?_
      exact (add_le_add e1 e2).trans_eq (by rw [hK]; ring)
    have hQs : ‖Q s‖ = (1 / Real.pi) * Real.exp (-a * s) *
        (‖((Real.sqrt s : ℝ) : ℂ)‖ * ‖(((s : ℝ) : ℂ) - 2 * Complex.I) ^ (1 / 2 : ℂ)‖) *
        ‖Complex.I * k * ((ρ : ℂ) + (b : ℂ) * T s) / ((ρ : ℂ) * T s + (b : ℂ)) ^ 2 +
          (T s * (b : ℂ) * ρ + 2 * (ρ : ℂ) ^ 2 - (b : ℂ) ^ 2) /
            ((ρ : ℂ) * ((ρ : ℂ) * T s + (b : ℂ)) ^ 3)‖ := by
      rw [hQ]; dsimp only
      rw [norm_mul, norm_mul, norm_mul, norm_neg, norm_mul, nE, norm_div, Complex.norm_I,
        Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    rw [hQs]
    have hpi : 0 < 1 / Real.pi := by positivity
    have he : 0 < Real.exp (-a * s) := Real.exp_pos _
    calc _ ≤ (1 / Real.pi) * Real.exp (-a * s) * ((s + 1) * (s + 3)) * (K * (1 + s)) := by
          gcongr
      _ ≤ (1 / Real.pi) * Real.exp (-a * s) * (3 * (1 + s) ^ 2) * (K * (1 + s)) := by
          have hpoly : (s + 1) * (s + 3) ≤ 3 * (1 + s) ^ 2 := by nlinarith
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpoly (by positivity))
            (by positivity)
      _ = 3 * K / Real.pi * ((1 + s) ^ 3 * Real.exp (-a * s)) := by ring
  have hg : Tendsto (fun s : ℝ => 3 * K / Real.pi * ((1 + s) ^ 3 * Real.exp (-a * s))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ => a * (1 + s)) atTop atTop :=
      (tendsto_atTop_add_const_left _ 1 tendsto_id).const_mul_atTop hapos
    have h2 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).comp h1).const_mul
      (3 * K / Real.pi * Real.exp a / a ^ 3)
    rw [mul_zero] at h2
    refine h2.congr fun s => ?_
    simp only [Function.comp]
    have : Real.exp (-(a * (1 + s))) = Real.exp (-a * s) / Real.exp a := by
      rw [eq_div_iff (Real.exp_pos a).ne', ← Real.exp_add]; ring_nf
    rw [this]; field_simp
  exact squeeze_zero_norm' (Filter.eventually_atTop.mpr ⟨0, hbound⟩) hg

theorem solution (k : ℝ) (hk : 0 < k) (z : R2) (hz : 0 < z 1) :
    ContinuousWithinAt (fun s : ℝ => ((Complex.I / Real.pi) * Complex.exp (Complex.I * k * ‖z‖ * (1 + Complex.I * ((s : ℝ) : ℂ))) *
        (-(((Real.sqrt (s) : ℝ) : ℂ) * (((s : ℝ) : ℂ) - 2 * Complex.I) ^ (1 / 2 : ℂ))) *
        (Complex.I * k * ((‖z‖ : ℂ) + ((z) 1 : ℂ) * (1 + Complex.I * ((s : ℝ) : ℂ))) /
            ((‖z‖ : ℂ) * (1 + Complex.I * ((s : ℝ) : ℂ)) + ((z) 1 : ℂ)) ^ 2 +
          ((1 + Complex.I * ((s : ℝ) : ℂ)) * ((z) 1 : ℂ) * ‖z‖ + 2 * (‖z‖ : ℂ) ^ 2 - ((z) 1 : ℂ) ^ 2) /
            ((‖z‖ : ℂ) * ((‖z‖ : ℂ) * (1 + Complex.I * ((s : ℝ) : ℂ)) + ((z) 1 : ℂ)) ^ 3)))) (Set.Ici 0) 0 ∧
    (fun s : ℝ => ((Complex.I / Real.pi) * Complex.exp (Complex.I * k * ‖z‖ * (1 + Complex.I * ((s : ℝ) : ℂ))) *
        (-(((Real.sqrt (s) : ℝ) : ℂ) * (((s : ℝ) : ℂ) - 2 * Complex.I) ^ (1 / 2 : ℂ))) *
        (Complex.I * k * ((‖z‖ : ℂ) + ((z) 1 : ℂ) * (1 + Complex.I * ((s : ℝ) : ℂ))) /
            ((‖z‖ : ℂ) * (1 + Complex.I * ((s : ℝ) : ℂ)) + ((z) 1 : ℂ)) ^ 2 +
          ((1 + Complex.I * ((s : ℝ) : ℂ)) * ((z) 1 : ℂ) * ‖z‖ + 2 * (‖z‖ : ℂ) ^ 2 - ((z) 1 : ℂ) ^ 2) /
            ((‖z‖ : ℂ) * ((‖z‖ : ℂ) * (1 + Complex.I * ((s : ℝ) : ℂ)) + ((z) 1 : ℂ)) ^ 3)))) 0 = 0 ∧
    Tendsto (fun s : ℝ => ((Complex.I / Real.pi) * Complex.exp (Complex.I * k * ‖z‖ * (1 + Complex.I * ((s : ℝ) : ℂ))) *
        (-(((Real.sqrt (s) : ℝ) : ℂ) * (((s : ℝ) : ℂ) - 2 * Complex.I) ^ (1 / 2 : ℂ))) *
        (Complex.I * k * ((‖z‖ : ℂ) + ((z) 1 : ℂ) * (1 + Complex.I * ((s : ℝ) : ℂ))) /
            ((‖z‖ : ℂ) * (1 + Complex.I * ((s : ℝ) : ℂ)) + ((z) 1 : ℂ)) ^ 2 +
          ((1 + Complex.I * ((s : ℝ) : ℂ)) * ((z) 1 : ℂ) * ‖z‖ + 2 * (‖z‖ : ℂ) ^ 2 - ((z) 1 : ℂ) ^ 2) /
            ((‖z‖ : ℂ) * ((‖z‖ : ℂ) * (1 + Complex.I * ((s : ℝ) : ℂ)) + ((z) 1 : ℂ)) ^ 3)))) atTop (𝓝 0) := by
  have hbρ : z 1 ≤ ‖z‖ := by
    have := PiLp.norm_apply_le z 1
    rw [Real.norm_eq_abs] at this
    exact (le_abs_self _).trans this
  exact PAL_key k ‖z‖ (z 1) hk hz hbρ
