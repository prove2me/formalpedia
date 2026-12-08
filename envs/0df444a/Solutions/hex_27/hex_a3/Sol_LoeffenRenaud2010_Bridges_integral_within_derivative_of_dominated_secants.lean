-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.integral_within_derivative_of_dominated_secants
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T12:54:29.310484+00:00
-- url     : https://prove2.me/submissions/008532d8-71ae-4409-b57b-bb6100643d8f

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false

theorem solution {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (F : ℝ → α → ℝ) (D B : α → ℝ) (s : Set ℝ) (x : ℝ)
    (hF : Integrable (F x) μ)
    (hFi : ∀ᶠ z in 𝓝[s \ {x}] x, Integrable (F z) μ)
    (hD : ∀ᵐ a ∂μ, HasDerivWithinAt (fun z => F z a) (D a) s x)
    (hB : Integrable B μ)
    (hbound : ∀ᶠ z in 𝓝[s \ {x}] x, ∀ᵐ a ∂μ,
      ‖slope (fun u => F u a) x z‖ ≤ B a) :
    HasDerivWithinAt (fun z => ∫ a, F z a ∂μ) (∫ a, D a ∂μ) s x := by
  let L := 𝓝[s \ {x}] x
  let K := fun z a => slope (fun u => F u a) x z
  have hm : ∀ᶠ z in L, AEStronglyMeasurable (K z) μ := by
    filter_upwards [hFi] with z hz
    simp only [K,slope_def_field,div_eq_mul_inv]
    exact (hz.aestronglyMeasurable.sub hF.aestronglyMeasurable).mul aestronglyMeasurable_const
  have ht : ∀ᵐ a ∂μ, Tendsto (fun z => K z a) L (𝓝 (D a)) := by
    filter_upwards [hD] with a ha
    exact hasDerivWithinAt_iff_tendsto_slope.mp ha
  have H := tendsto_integral_filter_of_dominated_convergence B hm hbound hB ht
  apply hasDerivWithinAt_iff_tendsto_slope.mpr
  refine H.congr' ?_
  filter_upwards [hFi] with z hz
  simp only [K,slope_def_field,div_eq_mul_inv]
  rw [integral_mul_const,integral_sub hz hF]
