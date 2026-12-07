-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.subcritical_tilted_laplace_limit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T16:18:45.228528+00:00
-- url     : https://prove2.me/submissions/d7f12bea-f945-413a-b1f1-79df62c6de32

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Theorems.hex_e0.hex_57.Thm_Kyprianou_Ch10_Grey_positive_laplace_kernel_continuous
import Theorems.hex_0c.hex_fc.Thm_Kyprianou_Ch10_Grey_lower_cutoff_nonnegative_integral_limit
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology Interval
open Kyprianou.Ch10

theorem solution (ψ : ℝ → ℝ) (ρ q x : ℝ) (hρ : 0 < ρ) (hq : 0 < q)
    (hψ : Continuous ψ) (hLow : ∀ s : ℝ, 0 < s → ρ*s ≤ ψ s)
    (v : Time → ℝ) (hv : ∀ t : Time, 0 < v t) (hV : ∀ t, v t ≤ q)
    (hMono : Antitone v) (hLim : Tendsto v atTop (nhds 0))
    (hSlope : Tendsto (fun t => ψ (v t) / v t) atTop (nhds ρ))
    (hGap : ∀ t : Time, Real.exp (ρ*(t : ℝ))*v t =
      q * Real.exp (-ρ * ∫ s in v t..q, (1/(ρ*s)-1/ψ s))) :
    Tendsto (fun t : Time => ENNReal.ofReal (Real.exp (-x*v t+ρ*(t : ℝ)) * ψ (v t)/ψ q))
      atTop
      (nhds (ENNReal.ofReal (ρ*q/ψ q) *
        expNegMass 1 (ENNReal.ofReal ρ *
          ∫⁻ s in Ioc (0 : ℝ) q, ENNReal.ofReal (1/(ρ*s)-1/ψ s) ∂volume))) := by
  let R := fun s : ℝ => 1/(ρ*s)-1/ψ s
  let B := fun t : Time => ∫⁻ s in Ioc (v t) q, ENNReal.ofReal (R s) ∂volume
  let BL := ∫⁻ s in Ioc (0 : ℝ) q, ENNReal.ofReal (R s) ∂volume
  have hPos (s : ℝ) (hs : 0 < s) : 0 < ψ s := (mul_pos hρ hs).trans_le (hLow s hs)
  have hR (s : ℝ) (hs : 0 < s) : 0 ≤ R s :=
    sub_nonneg.mpr (one_div_le_one_div_of_le (mul_pos hρ hs) (hLow s hs))
  have hB (t : Time) : B t = ENNReal.ofReal (∫ s in v t..q, R s) := by
    rw [intervalIntegral.integral_of_le (hV t)]
    symm
    refine ofReal_integral_eq_lintegral_ofReal ?_ ?_
    · apply (intervalIntegrable_iff_integrableOn_Ioc_of_le (hV t)).mp
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le (hV t)]
      unfold R
      exact (continuousOn_const.div (continuous_const.mul continuous_id).continuousOn
        (fun s hs => (mul_pos hρ ((hv t).trans_le hs.1)).ne')).sub
        (continuousOn_const.div hψ.continuousOn (fun s hs => (hPos s ((hv t).trans_le hs.1)).ne'))
    · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioc (v t) q) measurableSet_Ioc] with s hs
      exact hR s ((hv t).trans hs.1)
  have hBlim : Tendsto B atTop (nhds BL) :=
    Kyprianou.Ch10.Grey.lower_cutoff_nonnegative_integral_limit _ q v (fun t => (hv t).le) hMono hLim
  have hF : ∀ t : Time, expNegMass 1 (ENNReal.ofReal ρ * B t) =
      ENNReal.ofReal (Real.exp (-ρ * ∫ s in v t..q, R s)) := by
    intro t
    rw [hB,← ENNReal.ofReal_mul hρ.le]
    have hI : 0 ≤ ∫ s in v t..q, R s := by
      rw [intervalIntegral.integral_of_le (hV t)]
      exact setIntegral_nonneg measurableSet_Ioc fun s hs => hR s ((hv t).trans hs.1)
    simp [expNegMass, ENNReal.toReal_ofReal (mul_nonneg hρ.le hI),neg_mul]
  let A := fun t : Time => ENNReal.ofReal (Real.exp (-x * v t) * (ψ (v t)/v t) * q/ψ q)
  have hAlim : Tendsto A atTop (nhds (ENNReal.ofReal (ρ*q/ψ q))) := by
    have hE : Tendsto (fun t => Real.exp (-x*v t)) atTop (nhds 1) := by
      simpa [Function.comp_def] using (Real.continuous_exp.continuousAt.tendsto.comp (hLim.const_mul (-x)))
    have H := ((hE.mul hSlope).mul_const q).div_const (ψ q)
    simpa [A,Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp H
  have hElim : Tendsto (fun t => expNegMass 1 (ENNReal.ofReal ρ * B t)) atTop
      (nhds (expNegMass 1 (ENNReal.ofReal ρ * BL))) := by
    have H := (ENNReal.continuousAt_mul_const (a := ENNReal.ofReal ρ) (b := BL)
      (Or.inl ENNReal.ofReal_ne_top)).tendsto.comp hBlim
    simpa only [Function.comp_def,mul_comm] using
      ((Kyprianou.Ch10.Grey.positive_laplace_kernel_continuous 1 zero_lt_one).1.continuousAt.tendsto.comp H)
  have HH := ENNReal.Tendsto.mul hAlim (Or.inl (ENNReal.ofReal_pos.mpr (div_pos (mul_pos hρ hq) (hPos q hq))).ne') hElim (Or.inr ENNReal.ofReal_ne_top)
  refine HH.congr' (Eventually.of_forall fun t => ?_)
  change (ENNReal.ofReal (Real.exp (-x*v t) * (ψ (v t)/v t) * q / ψ q)) *
    expNegMass 1 (ENNReal.ofReal ρ * B t) =
      ENNReal.ofReal (Real.exp (-x*v t+ρ*(t : ℝ)) * ψ (v t)/ψ q)
  have hA0 : 0 ≤ Real.exp (-x*v t) * (ψ (v t)/v t) * q / ψ q :=
    div_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le (div_nonneg (hPos _ (hv t)).le (hv t).le)) hq.le)
      (hPos q hq).le
  rw [hF,← ENNReal.ofReal_mul hA0]
  rw [Real.exp_add]
  congr 1
  have he := hGap t
  change Real.exp (ρ*(t : ℝ))*v t = q * Real.exp (-ρ * ∫ s in v t..q, R s) at he
  calc
    _ = (Real.exp (-x*v t)*ψ (v t) / (ψ q*v t)) *
        (q * Real.exp (-ρ * ∫ s in v t..q, R s)) := by
      field_simp [(hv t).ne', (hPos q hq).ne'] <;> ring
    _ = _ := by
      rw [← he]
      field_simp [(hv t).ne', (hPos q hq).ne'] <;> ring
