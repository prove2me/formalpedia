-- Prove2me | solution 1 for rogozinBetaPrimeDiscountedLaplaceV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T22:10:18.239481+00:00
-- url     : https://prove2.me/submissions/b51556ed-5ed2-461c-8faa-db5d86384d94

import Theorems.hex_f0.hex_29.Thm_Kyprianou_Ch05_positiveDilationSetLIntegralV1
import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution (p a b : ℝ)
    (hp : 0 < p) (hp1 : p < 1) (ha : 0 < a) (hb : 0 < b) :
    (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal
      ((Real.sin (Real.pi*p)/Real.pi) * a^p * t^(-p)/(a+t) * Real.exp (-b*(a+t)))) =
      ENNReal.ofReal (b^p / Real.Gamma p) *
      (∫⁻ y in Ioi a, ENNReal.ofReal (y^(p-1)*Real.exp (-b*y))) := by
  have rbTailExp (b d : ℝ) (hd : 0 < d) :
      (∫⁻ s in Ioi b, ENNReal.ofReal (Real.exp (-s*d))) =
        ENNReal.ofReal (Real.exp (-b*d) / d) := by
    have he : (fun s : ℝ => Real.exp (-s*d)) = (fun s : ℝ => Real.exp ((-d)*s)) := by
      funext s; congr 1; ring
    have hi : IntegrableOn (fun s : ℝ => Real.exp (-s*d)) (Ioi b) := by
      rw [he]; exact integrableOn_exp_mul_Ioi (neg_neg_of_pos hd) b
    rw [← ofReal_integral_eq_lintegral_ofReal hi
       (Filter.Eventually.of_forall (fun _ => Real.exp_nonneg _)),he,
       integral_exp_mul_Ioi (neg_neg_of_pos hd)]
    congr 1
    rw [neg_div_neg_eq,show -d*b = -b*d by ring]

  have rbGammaWeighted (p s : ℝ) (hp1 : p < 1) (hs : 0 < s) :
      (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t^(-p)*Real.exp (-s*t))) =
        ENNReal.ofReal (s^(p-1) * Real.Gamma (1-p)) := by
    have he : (1-p)-1 = -p := by ring
    have hp0 : 0 < 1-p := sub_pos.mpr hp1
    have hI := Real.integral_rpow_mul_exp_neg_mul_Ioi hp0 hs
    simp only [he, neg_mul] at hI
    have hi : IntegrableOn (fun t : ℝ => t^(-p)*Real.exp (-s*t)) (Ioi (0:ℝ)) := by
      by_contra! h
      have hI0 : (∫ (t : ℝ) in Ioi 0, t^(-p)*Real.exp (-(s*t))) = 0 := by
        simpa only [neg_mul] using (integral_undef h)
      rw [hI0] at hI
      have hpz : 0 < (1/s)^(1-p) * Real.Gamma (1-p) :=
        mul_pos (Real.rpow_pos_of_pos (one_div_pos.mpr hs) _) (Real.Gamma_pos_of_pos hp0)
      linarith
    have hnn : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), 0 ≤ t^(-p)*Real.exp (-s*t) := by
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
      exact mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp ht).le _) (Real.exp_nonneg _)
    rw [← ofReal_integral_eq_lintegral_ofReal hi hnn]
    simp only [neg_mul,hI]
    congr 1
    rw [one_div,Real.inv_rpow hs.le,← Real.rpow_neg hs.le]
    rw [show -(1-p) = p-1 by ring]
  let c := Real.sin (Real.pi*p)/Real.pi
  have hSin : 0 < Real.sin (Real.pi*p) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hp)
      (by simpa using mul_lt_mul_of_pos_left hp1 Real.pi_pos)
  have hc : 0 < c := div_pos hSin Real.pi_pos
  have hca : 0 ≤ c*a^p := mul_nonneg hc.le (Real.rpow_nonneg ha.le _)
  let Q (t s : ℝ) := ENNReal.ofReal (c * a^p * t^(-p) * Real.exp (-s*(a+t)))
  have hQ : Measurable (Function.uncurry Q) := by unfold Q Function.uncurry; fun_prop
  have he1 :
      (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal
         (c*a^p*t^(-p)/(a+t)*Real.exp (-b*(a+t)))) =
      ∫⁻ t in Ioi (0:ℝ), ∫⁻ s in Ioi b, Q t s := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ht
    let d := c*a^p*t^(-p)
    have hd0 : 0 ≤ d := mul_nonneg hca (Real.rpow_nonneg ht0.le _)
    change ENNReal.ofReal (d/(a+t)*Real.exp (-b*(a+t))) =
      ∫⁻ s in Ioi b, ENNReal.ofReal (d*Real.exp (-s*(a+t)))
    simp only [ENNReal.ofReal_mul hd0]
    rw [lintegral_const_mul _ (by fun_prop), rbTailExp b (a+t) (by linarith),
      ← ENNReal.ofReal_mul hd0]
    congr 1
    ring
  have he2 :
      (∫⁻ s in Ioi b, ∫⁻ t in Ioi (0:ℝ), Q t s) =
      ENNReal.ofReal (c*a^p*Real.Gamma (1-p)) *
        (∫⁻ s in Ioi b, ENNReal.ofReal (s^(p-1)*Real.exp (-a*s))) := by
    rw [← lintegral_const_mul _ (by fun_prop)]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with s hs
    have hs0 : 0 < s := hb.trans hs
    let d := c * a^p * Real.exp (-a*s)
    have hd0 : 0 ≤ d := mul_nonneg hca (Real.exp_nonneg _)
    have hqeq (t : ℝ) : Q t s = ENNReal.ofReal d *
       ENNReal.ofReal (t^(-p)*Real.exp (-s*t)) := by
      rw [← ENNReal.ofReal_mul hd0]
      congr 1
      dsimp [Q,d]
      rw [show -s*(a+t) = -a*s + (-s*t) by ring,Real.exp_add]
      ring
    simp_rw [hqeq]
    rw [lintegral_const_mul _ (by fun_prop),rbGammaWeighted p s hp1 hs0,
      ← ENNReal.ofReal_mul hd0,
      ← ENNReal.ofReal_mul (mul_nonneg hca (Real.Gamma_pos_of_pos (sub_pos.mpr hp1)).le)]
    congr 1
    dsimp [d]; ring_nf
  change (∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal
    (c*a^p*t^(-p)/(a+t)*Real.exp (-b*(a+t)))) = _
  rw [he1,lintegral_lintegral_swap hQ.aemeasurable,he2]
  let d := b/a
  have hd : 0 < d := div_pos hb ha
  have hab : a*d = b := by unfold d; field_simp [ha.ne']
  have hba : b/d = a := by unfold d; field_simp [hb.ne']
  have hPre : (fun s : ℝ => s/d) ⁻¹' Ioi a = Ioi b := by
    ext s
    simp only [mem_preimage,mem_Ioi,lt_div_iff₀ hd,hab]
  have hScale :
      (∫⁻ s in Ioi b, ENNReal.ofReal (s^(p-1)*Real.exp (-a*s))) =
      ENNReal.ofReal (d^p) * (∫⁻ y in Ioi a, ENNReal.ofReal (y^(p-1)*Real.exp (-b*y))) := by
    rw [← hPre, Kyprianou.Ch05.positiveDilationSetLIntegralV1 d hd _
       (by fun_prop) (Ioi a) measurableSet_Ioi,
      ← lintegral_const_mul _ (by fun_prop),← lintegral_const_mul _ (by fun_prop)]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with y hy
    have hy0 : 0 < y := ha.trans hy
    rw [← ENNReal.ofReal_mul hd.le, ← ENNReal.ofReal_mul (Real.rpow_nonneg hd.le _)]
    congr 1
    rw [Real.mul_rpow hd.le hy0.le, show -a*(d*y) = -b*y by rw [← hab]; ring]
    have hdPow : d*d^(p-1) = d^p := by
      calc
        _ = d^(1:ℝ)*d^(p-1) := by rw [Real.rpow_one]
        _ = d^(1+(p-1)) := (Real.rpow_add hd _ _).symm
        _ = _ := by congr 1; ring
    calc
      _ = (d*d^(p-1)) * (y^(p-1)*Real.exp (-b*y)) := by ring
      _ = _ := by rw [hdPow]
  rw [hScale, ← mul_assoc,
    ← ENNReal.ofReal_mul (mul_nonneg hca (Real.Gamma_pos_of_pos (sub_pos.mpr hp1)).le)]
  have hpNonzero : Real.Gamma p ≠ 0 := (Real.Gamma_pos_of_pos hp).ne'
  have hNorm : c * Real.Gamma (1-p) * Real.Gamma p = 1 := by
    rw [mul_assoc,mul_comm (Real.Gamma (1-p)), Real.Gamma_mul_Gamma_one_sub]
    unfold c
    field_simp [hSin.ne',Real.pi_ne_zero]
  have hRel : a^p*d^p = b^p := by rw [← Real.mul_rpow ha.le hd.le,hab]
  have hFin : c*a^p*Real.Gamma (1-p)*d^p = b^p / Real.Gamma p := by
    rw [show c*a^p*Real.Gamma (1-p)*d^p = (c*Real.Gamma (1-p))*(a^p*d^p) by ring,hRel]
    apply (eq_div_iff hpNonzero).2
    calc
      _ = (c*Real.Gamma (1-p)*Real.Gamma p)*b^p := by ring
      _ = _ := by rw [hNorm,one_mul]
  rw [hFin]
