-- Prove2me | Definitions.hex_0a.hex_b9.Def_Helfgott_MinorEtaU3
-- name    : Helfgott_MinorEtaU3
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-10T05:55:16.471915+00:00
-- url     : https://prove2.me/theorems/0ab98fe6-1413-5aa3-922c-8db4a0803865
-- title:
--   Unscaled eta kernel
-- statement:
--   未缩放的平滑核 $\eta(u)=\int_0^\infty \eta_2(u/w)\phi(w)\,dw/w$ 及其与 `etaStar` 的关系 `etaStar t = etaU(κt)`（$\kappa=49$）；附带 $e(t)=e^{2\pi it}$ 的加法性、连续性、Fourier 变换的积分表达与仿射变换公式，以及 $\phi$ 的非负性与可积性。

import Mathlib
import Definitions.hex_03.hex_d6.Def_Helfgott_EtaCore3

open Real MeasureTheory FourierTransform Complex Filter
open scoped BigOperators

namespace TernaryGoldbach

theorem e_add (s t : ℝ) : e (s + t) = e s * e t := by
  simp only [e, ofReal_add, mul_add, Complex.exp_add]

theorem e_zero : e 0 = 1 := by simp [e]

theorem continuous_e : Continuous e := by
  unfold e; fun_prop

theorem fourierChar_eq_e (x : ℝ) : (Real.fourierChar x : ℂ) = e x := by
  rw [Real.fourierChar_apply, e]; congr 1; push_cast; ring

theorem fourier_eq_integral_e (f : ℝ → ℂ) (ξ : ℝ) : 𝓕 f ξ = ∫ v, e (-(v * ξ)) * f v := by
  rw [Real.fourier_real_eq]
  simp_rw [Circle.smul_def, fourierChar_eq_e, smul_eq_mul]

theorem integral_comp_affine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : ℝ → E)
    {lam : ℝ} (hlam : 0 < lam) (μ : ℝ) : ∫ v, g (lam * v + μ) = lam⁻¹ • ∫ w, g w := by
  rw [Measure.integral_comp_mul_left (fun v => g (v + μ)) lam, integral_add_right_eq_self,
    abs_of_pos (inv_pos.2 hlam)]

theorem norm_fourier_comp_affine (h : ℝ → ℂ) {lam : ℝ} (hlam : 0 < lam) (μ t : ℝ) :
    ‖𝓕 (fun u => h (lam * u + μ)) t‖ = lam⁻¹ * ‖𝓕 h (t / lam)‖ := by
  rw [fourier_eq_integral_e, fourier_eq_integral_e]
  have hfac : ∀ v, e (-(v * t)) * h (lam * v + μ) =
      e (μ * t / lam) * (fun w => e (-(w * (t / lam))) * h w) (lam * v + μ) := by
    intro v; simp only
    rw [← mul_assoc, ← e_add]; congr 2; field_simp; ring
  simp_rw [hfac]
  rw [integral_const_mul, integral_comp_affine (fun w => e (-(w * (t / lam))) * h w) hlam, norm_mul,
    norm_e, one_mul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hlam)]

end TernaryGoldbach

namespace TernaryGoldbach.MinorArcs

open TernaryGoldbach.Helfgott

theorem phi_nonneg (t : ℝ) : 0 ≤ phi t := by unfold phi; positivity

theorem integrable_phi : Integrable phi := by
  have := integrable_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num) (s := 2) (by norm_num)
  refine this.congr (Filter.Eventually.of_forall fun t => ?_)
  simp only [phi, Real.rpow_two]
  ring_nf

theorem mellinConv_eq_swap (f g : ℝ → ℝ) {t : ℝ} (ht : 0 < t) :
    mellinConv f g t = ∫ w in Set.Ioi (0:ℝ), f (t / w) * g w / w := by
  unfold mellinConv
  have h1 := integral_comp_rpow_Ioi (fun w => f (t / w) * g w / w) (p := -1) (by norm_num)
  have h2 := integral_comp_mul_left_Ioi (fun r => f r * g (t / r) / r) 0 ht
  rw [mul_zero] at h2
  rw [← h1]
  have h3 : ∫ r in Set.Ioi (0:ℝ), f r * g (t / r) / r =
      ∫ x in Set.Ioi (0:ℝ), t * (f (t * x) * g (t / (t * x)) / (t * x)) := by
    rw [integral_const_mul, h2, smul_eq_mul, mul_inv_cancel_left₀ ht.ne']
  rw [h3]
  refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) => ?_
  have e1 : x ^ (-1 - 1 : ℝ) = (x ^ 2)⁻¹ := by
    rw [show (-1 - 1 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hx.le, Real.rpow_natCast]
  simp only [smul_eq_mul, e1, Real.rpow_neg_one, abs_neg, abs_one, one_mul]
  rw [div_inv_eq_mul, show t / (t * x) = x⁻¹ by field_simp]
  field_simp

/-- `η(u) = ∫_0^∞ η₂(u/w) φ(w) dw/w`. -/
noncomputable def etaU (u : ℝ) : ℝ := ∫ w in Set.Ioi (0:ℝ), eta2 (u / w) * phi w / w

theorem etaStar_eq_etaU {t : ℝ} (ht : 0 < t) : etaStar t = etaU (TernaryGoldbach.Helfgott.κ * t) := by
  unfold etaStar etaU
  have hκ : (0:ℝ) < TernaryGoldbach.Helfgott.κ := by
    rw [TernaryGoldbach.Helfgott.κ]; norm_num
  rw [mellinConv_eq_swap _ _ (by positivity)]

end TernaryGoldbach.MinorArcs


