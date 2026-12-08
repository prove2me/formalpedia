-- Prove2me | solution 1 for Noba2018.Periodic.smoothFitZeroRateLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:34:22.730172+00:00
-- url     : https://prove2.me/submissions/785b17f8-a494-4010-aa01-38f66d7d25a7

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal Topology Interval
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (q : ℝ) (W : ℝ → ℝ) (hW : ContinuousOn W (Ici 0))
    (hroot : ∀ r > 0, L.ψ (phi L (q+r)) = q+r)
    (hθ : Tendsto (fun r => phi L (q+r)) (𝓝[>] (0 : ℝ)) (𝓝 (phi L q)))
    (b : ℝ) (hb : 0 < b) :
    Tendsto (fun r => h L q r W b) (𝓝[>] (0 : ℝ)) (𝓝 (-(phi L q)^2)) := by
  let θ (r : ℝ) := phi L (q+r)
  let α := phi L q
  let Wext (y : ℝ) := W (max y 0)
  have hwc : Continuous Wext := by
    exact hW.comp_continuous (continuous_id.max continuous_const)
      (fun y => (le_max_right y 0 : 0 ≤ max y 0))
  let I (a : ℝ) := ∫ y in (0 : ℝ)..b, Real.exp (a*(b-y))*Wext y
  have hI : Continuous I := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    have he : Continuous (fun p : ℝ × ℝ => Real.exp (p.1*(b-p.2))) := by fun_prop
    exact he.mul (hwc.comp continuous_snd)
  have hIr : Tendsto (fun r => I (θ r)) (𝓝[>] (0 : ℝ)) (𝓝 (I α)) :=
    hI.continuousAt.tendsto.comp hθ
  have hr0 : Tendsto (id : ℝ → ℝ) (𝓝[>] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have hZ : Tendsto (fun r => Real.exp (θ r*b)-r*I (θ r))
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.exp (α*b))) := by
    simpa only [id_eq, Function.comp_apply, θ, α, zero_mul, sub_zero] using
      ((Real.continuous_exp.continuousAt.tendsto.comp (hθ.mul_const b)).sub (hr0.mul hIr))
  have ht := (Real.continuous_exp.continuousAt.tendsto.comp (hθ.neg.mul_const b)).mul
    ((hr0.mul ((tendsto_const_nhds : Tendsto (fun _ : ℝ => deriv W b) _ _).add
      (hθ.mul_const (W b)))).sub ((hθ.pow 2).mul hZ))
  have hh : Real.exp (-α*b)*(0*(deriv W b+α*W b)-α^2*Real.exp (α*b)) = -α^2 := by
    have he : Real.exp (-α*b)*Real.exp (α*b) = 1 := by
      rw [← Real.exp_add, show -α*b+α*b = 0 by ring, Real.exp_zero]
    linear_combination -α^2*he
  rw [hh] at ht
  refine ht.congr' ?_
  filter_upwards [(self_mem_nhdsWithin : ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioi 0)] with r hr
  have hII : I (θ r) = ∫ y in (0 : ℝ)..b, Real.exp (θ r*(b-y))*W y := by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le hb.le] at hy
    simp [Wext, max_eq_left hy.1]
  unfold h g Ztilt AvramDividend.Penalty2015.exponentialScale
  rw [if_neg hb.not_gt, hroot r hr]
  change Real.exp (-(θ r)*b)*(r*(deriv W b+θ r*W b)-(θ r)^2*(Real.exp (θ r*b)-r*I (θ r))) = _
  rw [hII]
  ring

#print axioms solution
