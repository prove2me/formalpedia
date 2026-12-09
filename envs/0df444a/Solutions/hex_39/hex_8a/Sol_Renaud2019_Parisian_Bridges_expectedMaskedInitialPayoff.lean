-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.expectedMaskedInitialPayoff
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T01:51:05.735125+00:00
-- url     : https://prove2.me/submissions/63a0a9a7-b4cb-4a51-ad06-24a99b3163c1

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.MeasureTheory.Measure.Prod

open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
set_option autoImplicit false

open scoped Classical in
theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (S : ℝ → Set Ω) (hS : ∀ s, MeasurableSet (S s))
    (B U : ℝ → Ω → ℝ) (U₀ : Ω → ℝ)
    (hmB : ∀ s, Measurable (B s)) (hmU : ∀ s, Measurable (U s))
    (hB : ∀ s ω, 0 ≤ B s ω ∧ B s ω ≤ 1) (f : ℝ → ℝ)
    (hf : Continuous f) (hfb : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hinit : ∀ᵐ ω ∂P, (∀ᶠ s in 𝓝[>] (0:ℝ), ω ∈ S s) ∧
      Tendsto (fun s => U s ω) (𝓝[>] (0:ℝ)) (𝓝 (U₀ ω)) ∧
      Tendsto (fun s => B s ω) (𝓝[>] (0:ℝ)) (𝓝 1)) :
    Tendsto (fun s => ∫ ω in S s, B s ω*f (U s ω) ∂P) (𝓝[>] (0:ℝ))
      (𝓝 (∫ ω,f (U₀ ω) ∂P)) := by
  let F (s : ℝ) := (S s).indicator (fun ω => B s ω*f (U s ω))
  have he (s : ℝ) : (∫ ω in S s, B s ω*f (U s ω) ∂P) = ∫ ω,F s ω ∂P :=
    (integral_indicator (hS s)).symm
  simp_rw [he]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
  · exact Eventually.of_forall (fun s => (((hmB s).mul (hf.measurable.comp (hmU s))).indicator
      (hS s)).aestronglyMeasurable)
  · apply Eventually.of_forall
    intro s
    apply Eventually.of_forall
    intro ω
    change ‖F s ω‖ ≤ 1
    by_cases hw : ω ∈ S s
    · rw [show F s ω = B s ω*f (U s ω) from indicator_of_mem hw _,
        Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hB s ω).1 (hfb _).1)]
      exact mul_le_one₀ (hB s ω).2 (hfb _).1 (hfb _).2
    · rw [show F s ω = 0 from indicator_of_notMem hw _,norm_zero]
      exact zero_le_one
  · exact integrable_const _
  · filter_upwards [hinit] with ω hω
    let l := 𝓝[>] (0:ℝ)
    have he : (fun s => F s ω) =ᶠ[l] (fun s => B s ω*f (U s ω)) := by
      filter_upwards [hω.1] with s hs
      exact indicator_of_mem hs _
    simpa only [one_mul] using ((hω.2.2.mul (hf.continuousAt.tendsto.comp hω.2.1)).congr' he.symm)
