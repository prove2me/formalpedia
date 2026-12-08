-- Prove2me | solution 1 for Noba2018.Periodic.pickQuotientOriginLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T19:01:47.361017+00:00
-- url     : https://prove2.me/submissions/bbf109ae-4286-4970-ac88-0bf620177500

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
set_option autoImplicit false

/-- A finite strictly-positive Bernstein frequency measure contributes zero
at the origin from the right, no division by a possible atom at zero. -/
theorem solution (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : ∀ᵐ t ∂μ, 0 < t)
    (d k : ℝ) (hd : 0 < d) :
    Tendsto (fun s : ℝ => (d+k*s+∫ t, s*(1+t)/(s+t) ∂μ)⁻¹)
      (𝓝[>] (0:ℝ)) (𝓝 d⁻¹) := by
  let ν := 𝓝[>] (0 : ℝ)
  let F (s t : ℝ) := s*(1+t)/(s+t)
  have hs : ∀ᶠ s in ν, s ∈ Ioo (0:ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  have hF (s : ℝ) : AEStronglyMeasurable (F s) μ := by
    have hm : Measurable (F s) := by unfold F; fun_prop
    exact hm.aestronglyMeasurable
  have hFle : ∀ᶠ s in ν, ∀ᵐ t ∂μ, ‖F s t‖ ≤ 1 := by
    filter_upwards [hs] with s hst
    exact hμ.mono fun t ht => by
      have hp : 0 < s+t := add_pos hst.1 ht
      rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg hst.1.le (add_pos zero_lt_one ht).le) hp.le)]
      apply (div_le_one hp).2
      nlinarith [mul_nonneg (sub_nonneg.mpr hst.2.le) ht.le]
  have hlim : ∀ᵐ t ∂μ, Tendsto (fun s => F s t) ν (𝓝 0) := by
    filter_upwards [hμ] with t ht
    have hc : ContinuousAt (fun s : ℝ => F s t) 0 := by
      unfold F
      apply (continuousAt_id.mul continuousAt_const).div (continuousAt_id.add continuousAt_const)
      simpa only [Pi.add_apply,id_eq,zero_add] using ht.ne'
    have hF0 : F (0:ℝ) t = 0 := by simp [F]
    exact hF0 ▸ hc.tendsto.mono_left nhdsWithin_le_nhds
  have hInt : Tendsto (fun s => ∫ t, F s t ∂μ) ν (𝓝 0) := by
    simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence
      (fun _ => (1:ℝ)) (Eventually.of_forall hF) hFle (integrable_const _) hlim
  have h0 : Tendsto (id : ℝ → ℝ) ν (𝓝 0) := nhdsWithin_le_nhds
  have hsum : Tendsto (fun s : ℝ => d+k*s+∫ t, F s t ∂μ) ν (𝓝 d) := by
    simpa only [id_eq,mul_zero,add_zero] using ((h0.const_mul k).const_add d).add hInt
  exact hsum.inv₀ hd.ne'

