-- Prove2me | solution 1 for Noba2018.Periodic.smoothFitFunctionTendsZero
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:14:38.303371+00:00
-- url     : https://prove2.me/submissions/82169b30-4aeb-481c-aa41-e3acefe58ca7

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal Topology Interval
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (q r : ℝ) (hr : 0 < r) (W : ℝ → ℝ)
    (hW : IsScaleFunction L q W)
    (hθ : 0 ≤ phi L (q+r)) (hRoot : L.ψ (phi L (q+r)) = q+r)
    (hLW : Tendsto (fun b => Real.exp (-phi L (q+r)*b)*W b) atTop (𝓝 0))
    (hLWd : Tendsto (fun b => Real.exp (-phi L (q+r)*b)*deriv W b) atTop (𝓝 0)) :
    Tendsto (h L q r W) atTop (𝓝 0) := by
  let θ := phi L (q+r)
  let H : ℝ → ℝ := fun y => Real.exp (-θ*y)*W y
  have hψ : q < L.ψ θ := by change q < L.ψ (phi L (q+r)); rw [hRoot]; linarith
  obtain ⟨hI,hint⟩ := hW.2.2.2.2 θ hθ hψ
  have hI' : IntegrableOn H (Ioi 0) := by simpa only [H, neg_mul] using hI
  have hfull : (∫ y in Ioi (0 : ℝ), H y) = r⁻¹ := by
    have Hval : (∫ y in Ioi (0 : ℝ), H y) = (L.ψ θ-q)⁻¹ := by
      simpa only [H, neg_mul] using hint
    rw [Hval]
    congr 1
    change L.ψ (phi L (q+r))-q = r
    rw [hRoot]
    ring
  have hweighted (b : ℝ) (hb : 0 ≤ b) :
      Real.exp (-θ*b)*Ztilt L q r W b = r*(∫ y in Ioi b, H y) := by
    have hsplit := intervalIntegral.integral_interval_add_Ioi hI'
      (hI'.mono_set (Ioi_subset_Ioi hb))
    have hIaux : (∫ y in (0:ℝ)..b, Real.exp (θ*(b-y))*W y) =
        Real.exp (θ*b)*(∫ y in (0:ℝ)..b, H y) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro y _hy
      change Real.exp (θ*(b-y))*W y = Real.exp (θ*b)*(Real.exp (-θ*y)*W y)
      rw [← mul_assoc, ← Real.exp_add]
      congr 2
      ring
    unfold Ztilt AvramDividend.Penalty2015.exponentialScale
    rw [if_neg (not_lt.mpr hb),hRoot]
    change Real.exp (-θ*b)*(Real.exp (θ*b)+(q-(q+r))*
      (∫ y in (0:ℝ)..b, Real.exp (θ*(b-y))*W y)) = _
    rw [hIaux]
    have hexp : Real.exp (-θ*b)*Real.exp (θ*b) = 1 := by rw [← Real.exp_add]; simp [neg_mul]
    rw [← hsplit] at hfull
    have hmul := congrArg (fun z : ℝ => r*z) hfull
    simp only [mul_add,mul_inv_cancel₀ hr.ne'] at hmul
    linear_combination (1-r*(∫ y in (0:ℝ)..b, H y))*hexp - hmul
  have htail : Tendsto (fun b => ∫ y in Ioi b, H y) atTop (𝓝 0) :=
    tendsto_integral_Ioi_zero tendsto_id
  have hh :
      Tendsto (fun b => r*(Real.exp (-θ*b)*deriv W b) -
        θ^2*r*(∫ y in Ioi b, H y) + θ*r*(Real.exp (-θ*b)*W b)) atTop (𝓝 0) := by
    simpa only [mul_zero,sub_zero,add_zero] using
      (((hLWd.const_mul r).sub (htail.const_mul (θ^2*r))).add (hLW.const_mul (θ*r)))
  refine hh.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with b hb
  have hp := hweighted b hb
  unfold h g
  change r*(Real.exp (-θ*b)*deriv W b) - θ^2*r*(∫ y in Ioi b, H y) +
    θ*r*(Real.exp (-θ*b)*W b) =
    Real.exp (-θ*b)*(r*deriv W b-θ*(θ*Ztilt L q r W b-r*W b))
  linear_combination (θ^2) * hp

