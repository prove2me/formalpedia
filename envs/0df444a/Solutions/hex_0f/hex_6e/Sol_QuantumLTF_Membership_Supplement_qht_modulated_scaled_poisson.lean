-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.qht_modulated_scaled_poisson
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-06T19:21:35.457763+00:00
-- url     : https://prove2.me/submissions/d2797175-ce8a-446c-8b71-b051c6d9a9e7

import Mathlib
open MeasureTheory Asymptotics Filter TopologicalSpace
open scoped FourierTransform
set_option autoImplicit false

theorem solution (f : ℝ → ℂ) (hf : Continuous f) {h : ℝ} (hh : 0 < h) (s : ℝ)
    (hdec : (fun x : ℝ => Complex.exp ((↑(-2*Real.pi*x*s):ℂ)*Complex.I)*f (h*x))
      =O[cocompact ℝ] (fun x : ℝ => |x|^(-(2:ℝ))))
    (hs : Summable (fun n : ℤ => 𝓕 f (((n:ℝ)+s)/h))) :
    (h:ℂ)*(∑' n : ℤ, Complex.exp ((↑(-2*Real.pi*(n:ℝ)*s):ℂ)*Complex.I)*f (h*n)) =
      ∑' n : ℤ, 𝓕 f (((n:ℝ)+s)/h) := by
  let g (x : ℝ) := Complex.exp ((↑(-2*Real.pi*x*s):ℂ)*Complex.I)*f (h*x)
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hfscaled (u : ℝ) :
      𝓕 g u = (↑(h⁻¹):ℂ)*(𝓕 f ((u+s)/h)) := by
    let V (y : ℝ) := Complex.exp ((↑(-2*Real.pi*y*((u+s)/h)):ℂ)*Complex.I)*f y
    have hV : Continuous V := by dsimp [V]; fun_prop
    have hm : Continuous (fun x : ℝ => h*x) := continuous_const.mul continuous_id
    have hchange := integral_map (μ := volume) hm.aemeasurable hV.aestronglyMeasurable
    rw [Real.map_volume_mul_left hh.ne',integral_smul_measure,abs_of_pos (inv_pos.mpr hh),
      ENNReal.toReal_ofReal (inv_nonneg.mpr hh.le),Complex.real_smul] at hchange
    rw [Real.fourier_real_eq_integral_exp_smul,Real.fourier_real_eq_integral_exp_smul]
    simp only [smul_eq_mul]
    change (∫ x, Complex.exp ((↑(-2*Real.pi*x*u):ℂ)*Complex.I)*g x) =
      (↑(h⁻¹):ℂ)*(∫ y, V y)
    rw [hchange]
    apply integral_congr_ae
    filter_upwards [] with x
    unfold g V
    rw [← mul_assoc,← Complex.exp_add]
    congr 2
    push_cast
    field_simp [hh.ne']
    ring
  have hgs : Summable (fun n : ℤ => 𝓕 g n) := by
    simp_rw [hfscaled]
    exact hs.mul_left _
  have H := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable
    hg (by norm_num : (1:ℝ) < 2) hdec hgs 0
  simp only [zero_add,AddCircle.coe_zero,fourier_eval_zero,mul_one] at H
  simp_rw [hfscaled,tsum_mul_left] at H
  change (h:ℂ)*(∑' n : ℤ, g n) = _
  rw [H,← mul_assoc,Complex.ofReal_inv,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hh.ne'),one_mul]
