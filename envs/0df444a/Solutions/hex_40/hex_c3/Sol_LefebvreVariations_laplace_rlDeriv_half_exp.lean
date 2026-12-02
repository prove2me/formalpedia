-- Prove2me | solution 1 for LefebvreVariations.laplace_rlDeriv_half_exp
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-01T22:07:11.797918+00:00
-- url     : https://prove2.me/submissions/5a949cae-ca9e-48ac-8025-7d373192365f

import Mathlib
import Definitions.hex_93.hex_63.Def_FractionalCalc_rlIntegral
import Definitions.hex_f2.hex_24.Def_FractionalCalc_caputoDeriv
import Definitions.hex_70.hex_17.Def_FractionalCalc_rlDeriv
import Definitions.hex_0f.hex_c5.Def_FractionalCalc_mittagLeffler
import Definitions.hex_9d.hex_ab.Def_QueueingFundamentals_Transient_laplace


open MeasureTheory Set Classical QueueingFundamentals.Transient

namespace LRHalfExp

/-- The unnormalised half-integral `∫₀ˣ (x-t)^{-1/2} e^{-t} dt`. -/
noncomputable def G (x : ℝ) : ℝ := ∫ t in Ioo 0 x, (x - t) ^ ((1 / 2 : ℝ) - 1) * Real.exp (-t)

/-- `∫₀ˣ u^{-1/2} e^u du`. -/
noncomputable def H (x : ℝ) : ℝ := ∫ u in (0 : ℝ)..x, u ^ ((1 / 2 : ℝ) - 1) * Real.exp u

lemma G_eq {x : ℝ} (hx : 0 < x) : G x = Real.exp (-x) * H x := by
  unfold G H
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx.le]
  calc ∫ t in (0:ℝ)..x, (x - t) ^ ((1/2:ℝ)-1) * Real.exp (-t)
      = ∫ t in (0:ℝ)..x, (fun u : ℝ => u ^ ((1/2:ℝ)-1) * Real.exp (u - x)) (x - t) := by
        congr 1; ext t; simp only; congr 2; ring
    _ = ∫ u in (0:ℝ)..x, u ^ ((1/2:ℝ)-1) * Real.exp (u - x) := by
        exact (intervalIntegral.integral_comp_sub_left
          (fun u : ℝ => u ^ ((1/2:ℝ)-1) * Real.exp (u - x)) x).trans (by simp)
    _ = _ := by
        rw [← intervalIntegral.integral_const_mul]; congr 1; ext u
        rw [show u - x = u + -x by ring, Real.exp_add]; ring

lemma H_hasDerivAt {x : ℝ} (hx : 0 < x) :
    HasDerivAt H (x ^ ((1 / 2 : ℝ) - 1) * Real.exp x) x := by
  have hint : IntervalIntegrable (fun u : ℝ => u ^ ((1/2:ℝ)-1) * Real.exp u) volume 0 x :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).mul_continuousOn
      Real.continuous_exp.continuousOn
  have hcont : ContinuousOn (fun u : ℝ => u ^ ((1/2:ℝ)-1) * Real.exp u) (Ioi 0) :=
    fun u hu => ((Real.continuousAt_rpow_const _ _ (Or.inl (ne_of_gt hu))).mul
      Real.continuous_exp.continuousAt).continuousWithinAt
  exact intervalIntegral.integral_hasDerivAt_right hint
    (hcont.stronglyMeasurableAtFilter isOpen_Ioi x hx) (hcont.continuousAt (Ioi_mem_nhds hx))

lemma rlDeriv_eq {x : ℝ} (hx : 0 < x) :
    FractionalCalc.rlDeriv 0 (1 / 2 : ℝ) (fun t : ℝ => Real.exp (-t)) x =
      (Real.Gamma (1 / 2))⁻¹ * x ^ ((1 / 2 : ℝ) - 1) - (Real.Gamma (1 / 2))⁻¹ * G x := by
  have hn : Nat.floor (1/2 : ℝ) = 0 := Nat.floor_eq_zero.mpr (by norm_num)
  unfold FractionalCalc.rlDeriv
  simp only [hn, zero_add, Nat.cast_one, iteratedDeriv_one]
  rw [show (1:ℝ) - 1/2 = 1/2 by norm_num]
  set c := (Real.Gamma (1/2))⁻¹
  have heq : FractionalCalc.rlIntegral 0 (1/2) (fun t => Real.exp (-t)) =ᶠ[nhds x]
      fun y => c * (Real.exp (-y) * H y) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    simp only [FractionalCalc.rlIntegral, if_neg (by norm_num : (1/2:ℝ) ≠ 0)]
    rw [← G_eq hy]; rfl
  have hd : HasDerivAt (fun y => c * (Real.exp (-y) * H y))
      (c * (-Real.exp (-x) * H x + Real.exp (-x) * (x ^ ((1/2:ℝ)-1) * Real.exp x))) x := by
    have := ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).mul (H_hasDerivAt hx)
    exact (this.const_mul c).congr_deriv (by simp only [Function.comp_apply]; ring)
  rw [heq.deriv_eq, hd.deriv, G_eq hx]
  rw [show Real.exp (-x) * (x ^ ((1/2:ℝ)-1) * Real.exp x) = x ^ ((1/2:ℝ)-1) by
    rw [mul_left_comm, ← Real.exp_add]; simp]
  ring

lemma integrable_I1 (s : ℂ) (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ => Complex.exp (-s * t) * ((t ^ ((1 / 2 : ℝ) - 1) : ℝ) : ℂ)) (Ioi 0) := by
  have hb := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (1/2:ℝ)-1) (b := s.re)
    (by norm_num) one_pos hs
  refine Integrable.mono' hb ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro t ht
    refine ContinuousAt.continuousWithinAt ?_
    exact (Continuous.continuousAt (by fun_prop)).mul (Complex.continuous_ofReal.continuousAt.comp
      (Real.continuousAt_rpow_const _ _ (Or.inl (ne_of_gt ht))))
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun t ht => ?_)
    apply le_of_eq
    have ht' : (0:ℝ) < t := ht
    rw [norm_mul, Complex.norm_exp, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg ht'.le _), Real.rpow_one]
    simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero]
    rw [mul_comm]

lemma integral_I1 (s : ℂ) (hs : 0 < s.re) :
    ∫ t in Ioi (0 : ℝ), Complex.exp (-s * t) * ((t ^ ((1 / 2 : ℝ) - 1) : ℝ) : ℂ) =
      ((Real.pi : ℂ) / s) ^ (1 / 2 : ℂ) := by
  rw [← integral_comp_rpow_Ioi _ (two_ne_zero : (2:ℝ) ≠ 0)]
  have : ∀ x ∈ Ioi (0:ℝ), ((|(2:ℝ)| * x ^ ((2:ℝ) - 1)) • (Complex.exp (-s * ↑(x ^ (2:ℝ))) *
      ((((x ^ (2:ℝ)) ^ ((1/2:ℝ)-1)) : ℝ) : ℂ))) = 2 * Complex.exp (-s * (x:ℂ)^2) := by
    intro x hx
    have hx' : (0:ℝ) < x := hx
    rw [← Real.rpow_mul hx'.le, Real.rpow_two]
    norm_num
    rw [Real.rpow_neg_one]
    push_cast
    field_simp
    exact div_self (Complex.ofReal_ne_zero.mpr hx'.ne')
  rw [setIntegral_congr_fun measurableSet_Ioi this, integral_const_mul,
    integral_gaussian_complex_Ioi hs]
  ring

lemma integrable_I0 (s : ℂ) (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ => Complex.exp (-s * t) * ((Real.exp (-t) : ℝ) : ℂ)) (Ioi 0) := by
  have hf : (fun t : ℝ => Complex.exp (-s * t) * ((Real.exp (-t) : ℝ) : ℂ)) =
      fun t : ℝ => Complex.exp ((-(s+1)) * t) := by
    funext t; rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
  have hre : (-(s+1)).re < 0 := by simp; linarith
  rw [hf]; exact integrableOn_exp_mul_complex_Ioi hre 0

lemma integral_I0 (s : ℂ) (hs : 0 < s.re) :
    ∫ t in Ioi (0 : ℝ), Complex.exp (-s * t) * ((Real.exp (-t) : ℝ) : ℂ) = 1 / (s + 1) := by
  have hf : (fun t : ℝ => Complex.exp (-s * t) * ((Real.exp (-t) : ℝ) : ℂ)) =
      fun t : ℝ => Complex.exp ((-(s+1)) * t) := by
    funext t; rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
  have hre : (-(s+1)).re < 0 := by simp; linarith
  rw [hf, integral_exp_mul_complex_Ioi hre 0]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  rw [neg_div_neg_eq]

lemma conv_pointwise (s : ℂ) {x : ℝ} (hx : 0 < x) :
    ∫ t in (0 : ℝ)..x, Complex.exp (-s * t) * ((Real.exp (-t) : ℝ) : ℂ) *
        (Complex.exp (-s * ↑(x - t)) * (((x - t) ^ ((1 / 2 : ℝ) - 1) : ℝ) : ℂ)) =
      Complex.exp (-s * x) * (G x : ℂ) := by
  rw [G, ← integral_complex_ofReal, ← integral_const_mul, intervalIntegral.integral_of_le hx.le,
    integral_Ioc_eq_integral_Ioo]
  congr 1; ext t
  have h : Complex.exp (-s * t) * Complex.exp (-s * ↑(x - t)) = Complex.exp (-s * x) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [Complex.ofReal_mul]
  linear_combination (((Real.exp (-t) : ℝ) : ℂ) * (((x - t) ^ ((1 / 2 : ℝ) - 1) : ℝ) : ℂ)) * h

lemma integral_I2 (s : ℂ) (hs : 0 < s.re) :
    ∫ t in Ioi (0 : ℝ), Complex.exp (-s * t) * (G t : ℂ) =
      1 / (s + 1) * ((Real.pi : ℂ) / s) ^ (1 / 2 : ℂ) := by
  have conv := integral_posConvolution (μ := volume) (ν := volume) (integrable_I0 s hs)
    (integrable_I1 s hs) (ContinuousLinearMap.mul ℝ ℂ)
  simp only [ContinuousLinearMap.mul_apply'] at conv
  rw [integral_I0 s hs, integral_I1 s hs] at conv
  rw [← conv]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  exact (conv_pointwise s hx).symm

lemma integrable_I2 (s : ℂ) (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ => Complex.exp (-s * t) * (G t : ℂ)) (Ioi 0) := by
  have hi := (integrable_posConvolution (μ := volume) (ν := volume) (integrable_I0 s hs)
    (integrable_I1 s hs) (ContinuousLinearMap.mul ℝ ℂ)).integrableOn (s := Ioi 0)
  refine hi.congr_fun (fun x hx => ?_) measurableSet_Ioi
  simp only [posConvolution, indicator_of_mem hx, ContinuousLinearMap.mul_apply']
  exact conv_pointwise s hx

lemma final_algebra (s : ℂ) (hs : 0 < s.re) :
    ((Real.Gamma (1 / 2))⁻¹ : ℝ) * ((Real.pi : ℂ) / s) ^ (1 / 2 : ℂ) -
      ((Real.Gamma (1 / 2))⁻¹ : ℝ) * (1 / (s + 1) * ((Real.pi : ℂ) / s) ^ (1 / 2 : ℂ)) =
      s ^ (1 / 2 : ℂ) / (s + 1) := by
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs
  have hs1 : s + 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have harg : s.arg ≠ Real.pi := by
    have := (Complex.abs_arg_lt_pi_div_two_iff).mpr (Or.inl hs)
    have := (abs_lt.mp this).2
    intro h; rw [h] at this; linarith [Real.pi_pos]
  have hP : ((Real.pi : ℂ) / s) ^ (1 / 2 : ℂ) = ((Real.sqrt Real.pi : ℝ) : ℂ) * (s ^ (1/2 : ℂ))⁻¹ := by
    have hpi0 : (Real.pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    have hsi : s⁻¹ ≠ 0 := inv_ne_zero hs0
    have hmul : ((Real.pi:ℂ) * s⁻¹) ^ (1/2:ℂ) = (Real.pi:ℂ)^(1/2:ℂ) * (s⁻¹)^(1/2:ℂ) := by
      rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hpi0 hsi), Complex.cpow_def_of_ne_zero hpi0,
        Complex.cpow_def_of_ne_zero hsi, Complex.log_ofReal_mul Real.pi_pos hsi, ← Complex.exp_add,
        Complex.ofReal_log Real.pi_pos.le]
      ring_nf
    rw [div_eq_mul_inv, hmul, Complex.inv_cpow _ _ harg,
      Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_pos.le]
    push_cast; ring_nf
  have hs2 : s ^ (1/2 : ℂ) * s ^ (1/2 : ℂ) = s := by
    rw [← Complex.cpow_add _ _ hs0]; norm_num
  have hsq : s ^ (1/2 : ℂ) ≠ 0 := by
    intro h; rw [h, zero_mul] at hs2; exact hs0 hs2.symm
  have hpi : ((Real.sqrt Real.pi : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [hP, Real.Gamma_one_half_eq]
  push_cast
  field_simp
  linear_combination (-1 : ℂ) * hs2

end LRHalfExp

theorem solution (s : ℂ) (hs : 0 < s.re) :
    laplace (FractionalCalc.rlDeriv 0 (1 / 2 : ℝ) (fun t : ℝ => Real.exp (-t))) s =
      s ^ (1 / 2 : ℂ) / (s + 1) := by
  open LRHalfExp in
  unfold laplace
  set c : ℝ := (Real.Gamma (1 / 2))⁻¹
  have h1 : ∫ t in Ioi (0 : ℝ), Complex.exp (-s * t) *
      ((FractionalCalc.rlDeriv 0 (1 / 2 : ℝ) (fun t : ℝ => Real.exp (-t)) t : ℝ) : ℂ) =
      ∫ t in Ioi (0 : ℝ), ((c : ℂ) * (Complex.exp (-s * t) * ((t ^ ((1 / 2 : ℝ) - 1) : ℝ) : ℂ)) -
        (c : ℂ) * (Complex.exp (-s * t) * (G t : ℂ))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [rlDeriv_eq ht]
    simp only [c]
    push_cast
    ring
  rw [h1, integral_sub ((integrable_I1 s hs).const_mul _) ((integrable_I2 s hs).const_mul _),
    integral_const_mul, integral_const_mul, integral_I1 s hs, integral_I2 s hs]
  exact final_algebra s hs
