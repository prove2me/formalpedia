-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.discountedExpSample_tendsto_of_rightClock
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T11:20:40.81953+00:00
-- url     : https://prove2.me/submissions/8f298567-4265-48f5-b46c-1bee6a03c2ee

import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.SpecialFunctions.Exp

open Filter Set
open scoped Topology NNReal ENNReal


/-- Discounted exponential path rewards sampled at clocks approaching a finite
time from the right converge to the reward at that time. An infinite entry
has payoff zero, and convergence to a finite clock makes such entries eventually absent. -/
theorem solution
    {ι : Type*} (L : Filter ι) (clock : ι → ℝ≥0∞)
    (Y : ℝ≥0 → ℝ) (t : ℝ≥0) (q θ : ℝ)
    (hrc : ContinuousWithinAt Y (Ici t) t)
    (hclock : Tendsto clock L (𝓝 (t : ℝ≥0∞)))
    (hge : ∀ᶠ n in L, (t : ℝ≥0∞) ≤ clock n) :
    Tendsto (fun n => if clock n = ⊤ then 0 else
      Real.exp (-q * ((clock n).toNNReal : ℝ) - θ * Y (clock n).toNNReal)) L
      (𝓝 (Real.exp (-q * (t : ℝ) - θ * Y t))) := by
  have hfin : ∀ᶠ n in L, clock n ≠ ⊤ :=
    ((tendsto_order.mp hclock).2 ⊤ ENNReal.coe_lt_top).mono (fun _ h => h.ne)
  have hclockReal : Tendsto (fun n => (clock n).toNNReal) L (𝓝 t) := by
    simpa only [ENNReal.toNNReal_coe, Function.comp_def] using
      (ENNReal.tendsto_toNNReal ENNReal.coe_ne_top).comp hclock
  have hfromRight : Tendsto (fun n => (clock n).toNNReal) L (𝓝[Ici t] t) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hclockReal, ?_⟩
    filter_upwards [hge, hfin] with n hn hfn
    exact ENNReal.coe_le_coe.mp (by rwa [ENNReal.coe_toNNReal hfn])
  have hpay : ContinuousWithinAt
      (fun r : ℝ≥0 => Real.exp (-q * (r : ℝ) - θ * Y r)) (Ici t) t :=
    (Real.continuous_exp.continuousAt.comp_continuousWithinAt <|
      ((continuousWithinAt_const.mul NNReal.continuous_coe.continuousWithinAt).sub
        (continuousWithinAt_const.mul hrc)))
  exact (hpay.tendsto.comp hfromRight).congr' <|
    hfin.mono fun n hn => by simp [hn]

