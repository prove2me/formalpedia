-- Prove2me | solution 1 for Kyprianou.Ch06.stableCharacteristicSineIntegral
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T00:19:31.744247+00:00
-- url     : https://prove2.me/submissions/b0227cb1-c117-4d93-b496-52b9fe935d77

import Theorems.hex_78.hex_11.Thm_CohnElkies_integral_complexFrullaniKernel
import Theorems.hex_65.hex_9e.Thm_CohnElkies_complexFrullaniKernel_integrable
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
open MeasureTheory Filter Set Complex
open scoped NNReal ENNReal Topology
set_option autoImplicit false
theorem solution
    (alpha : ℝ) (hAlpha : 1 < alpha ∧ alpha < 2) :
    let f : ℝ → ℂ := fun t => Complex.exp (((t : ℂ) * Complex.I) ^ (alpha : ℂ))
    Tendsto f atTop (nhds 0) ∧
    IntegrableOn (fun t : ℝ => (f t).im / t) (Ioi 0) ∧
    (∫ t in Ioi (0 : ℝ), (f t).im / t) = Real.pi / alpha - Real.pi / 2 := by
  dsimp only
  let a := Real.pi * alpha / 2
  let z := Complex.exp (((a - Real.pi : ℝ) : ℂ) * I)
  have hp := Real.pi_pos
  have ha : Real.pi / 2 < a := by dsimp [a]; nlinarith [mul_pos hp (sub_pos.mpr hAlpha.1)]
  have ha' : a < Real.pi := by dsimp [a]; nlinarith [mul_pos hp (sub_pos.mpr hAlpha.2)]
  have hal : 0 < alpha := by linarith [hAlpha.1]
  have hz : 0 < z.re := by
    dsimp [z]
    rw [Complex.exp_re]
    simp only [mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero, zero_mul, sub_zero, mul_one, add_zero, Real.exp_zero, one_mul]
    exact Real.cos_pos_of_mem_Ioo (by constructor <;> linarith)
  have hlog : (Complex.log z).im = a - Real.pi := by
    dsimp [z]
    rw [Complex.log_exp]
    · simp
    · simp; linarith
    · simp; linarith
  have hzpow : ∀ t : ℝ, 0 < t →
      ((t : ℂ) * I) ^ (alpha : ℂ) = -z * ((t ^ alpha : ℝ) : ℂ) := by
    intro t ht
    have ht' : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
    rw [Complex.cpow_def_of_ne_zero (mul_ne_zero ht' I_ne_zero)]
    rw [Complex.log_mul ht' I_ne_zero]
    · rw [add_mul, Complex.exp_add, Complex.log_I]
      have h1 : Complex.exp (Complex.log (t : ℂ) * (alpha : ℂ)) =
          ((t ^ alpha : ℝ) : ℂ) := by
        rw [← Complex.cpow_def_of_ne_zero ht', ← Complex.ofReal_cpow ht.le]
      rw [h1]
      have h2 : Complex.exp ((↑Real.pi / 2 * I) * (alpha : ℂ)) = -z := by
        dsimp [z,a]
        rw [show (↑Real.pi / 2 * I) * (alpha : ℂ) =
          ((↑(Real.pi * alpha / 2 - Real.pi) : ℂ) * I) + (↑Real.pi * I) by push_cast; ring]
        rw [Complex.exp_add, Complex.exp_pi_mul_I]
        ring
      rw [h2]
      ring
    · rw [Complex.arg_ofReal_of_nonneg ht.le, Complex.arg_I, zero_add]
      constructor <;> linarith
  let f : ℝ → ℂ := fun t => Complex.exp (((t : ℂ) * I) ^ (alpha : ℂ))
  let k : ℝ → ℂ := CohnElkies.complexFrullaniKernel z 1
  let g : ℝ → ℝ := fun u => (k u).im
  have hk : IntegrableOn k (Ioi 0) := CohnElkies.complexFrullaniKernel_integrable hz (by simp)
  have hg : IntegrableOn g (Ioi 0) := imCLM.integrable_comp hk
  have hgi : (∫ u in Ioi (0 : ℝ), g u) = Real.pi - a := by
    change (∫ u in Ioi (0 : ℝ), imCLM (k u)) = _
    rw [imCLM.integral_comp_comm hk]
    change (∫ u in Ioi (0 : ℝ), CohnElkies.complexFrullaniKernel z 1 u).im = _
    rw [CohnElkies.integral_complexFrullaniKernel hz (by simp)]
    simp [hlog]
  have hsubst : ∀ t : ℝ, 0 < t →
      (alpha * t ^ (alpha - 1)) • g (t ^ alpha) = alpha * ((f t).im / t) := by
    intro t ht
    have htα := Real.rpow_pos_of_pos ht alpha
    dsimp [g,k,f,CohnElkies.complexFrullaniKernel]
    rw [hzpow t ht, Complex.div_ofReal_im, Complex.sub_im]
    simp only [neg_mul, one_mul, ← ofReal_neg, Complex.exp_ofReal_im, sub_zero]
    rw [Real.rpow_sub ht, Real.rpow_one]
    field_simp
  have heq : (fun t : ℝ => (alpha * t ^ (alpha - 1)) • g (t ^ alpha)) =ᵐ[volume.restrict (Ioi 0)]
      (fun t => alpha * ((f t).im / t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hsubst t ht
  have hi := (integrableOn_Ioi_comp_rpow_iff g hal.ne').mpr hg
  rw [abs_of_pos hal] at hi
  have hia : IntegrableOn (fun t => alpha * ((f t).im / t)) (Ioi 0) := hi.congr heq
  have hib : IntegrableOn (fun t => (f t).im / t) (Ioi 0) := by
    have hh := hia.const_mul alpha⁻¹
    change Integrable _ (volume.restrict (Ioi 0))
    simpa only [← mul_assoc, inv_mul_cancel₀ hal.ne', one_mul] using hh
  have hval := integral_comp_rpow_Ioi_of_pos (g := g) hal
  rw [integral_congr_ae heq, integral_const_mul, hgi] at hval
  have hdec : Tendsto f atTop (nhds 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hh : Tendsto (fun t : ℝ => Real.exp (-z.re * t ^ alpha)) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp ((tendsto_rpow_atTop hal).const_mul_atTop_of_neg (neg_neg_of_pos hz))
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    dsimp [f]
    rw [hzpow t ht, Complex.norm_exp]
    congr 1
    simp
  refine ⟨hdec, hib, ?_⟩
  dsimp [a] at hval
  change (∫ t in Ioi (0 : ℝ), (f t).im / t) = _
  have hv := (eq_div_iff hal.ne').2 (by simpa only [mul_comm] using hval)
  rw [hv]
  field_simp
  <;> ring
