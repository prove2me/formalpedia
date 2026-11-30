-- Prove2me | solution 1 for subGaussian_tail_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:07:08.216735+00:00
-- url     : https://prove2.me/submissions/16d62d9e-67a3-4fd8-9f40-0e55c83e5b1b

import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Topology.Order.OrderClosed
import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Theorems.hex_63.hex_df.Thm_subGaussian_tail_bound_one_sided

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Metric Filter
open scoped ENNReal BigOperators NNReal Topology
noncomputable section
universe u v
variable {Ω : Type u} [MeasurableSpace Ω] {A : Type v} [PseudoMetricSpace A]
theorem _root_.solution {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : A → Ω → ℝ} {σ : ℝ} (hσ : 0 < σ)
    (hX : IsSubGaussianProcess μ X σ)
    (s t : A) (u : ℝ) (hu : 0 < u) (hd : 0 < dist s t)
    (h_int : ∀ l : ℝ, Integrable (fun ω => exp (l * (X s ω - X t ω))) μ)
    (h_int' : ∀ l : ℝ, Integrable (fun ω => exp (l * (X t ω - X s ω))) μ) :
    (μ {ω | |X s ω - X t ω| ≥ u}).toReal ≤ 2 * exp (-u^2 / (2 * σ^2 * (dist s t)^2)) := by
  -- Union bound over both tails: {|Y| ≥ u} ⊆ {Y ≥ u} ∪ {-Y ≥ u}
  have h_subset : {ω | |X s ω - X t ω| ≥ u} ⊆
      {ω | X s ω - X t ω ≥ u} ∪ {ω | X t ω - X s ω ≥ u} := by
    intro ω hω
    simp only [ge_iff_le, mem_setOf_eq, mem_union] at hω ⊢
    by_cases h' : u ≤ X s ω - X t ω
    · left; exact h'
    · right
      push Not at h'
      -- We have h' : X s ω - X t ω < u and hω : u ≤ |X s ω - X t ω|
      -- If X s ω - X t ω ≥ 0, then |X s ω - X t ω| = X s ω - X t ω < u, contradiction with hω
      -- So X s ω - X t ω < 0
      have h_neg : X s ω - X t ω < 0 := by
        by_contra h_nonneg
        push Not at h_nonneg
        have : |X s ω - X t ω| = X s ω - X t ω := abs_of_nonneg h_nonneg
        linarith
      have habs : |X s ω - X t ω| = -(X s ω - X t ω) := abs_of_neg h_neg
      rw [habs] at hω
      linarith
  -- Bound by sum of individual tails using measure_union_le
  have h_bound1 := subGaussian_tail_bound_one_sided hσ hX s t u hu hd h_int
  have hd' : 0 < dist t s := by rw [dist_comm]; exact hd
  have h_bound2 := subGaussian_tail_bound_one_sided hσ hX t s u hu hd' h_int'
  calc (μ {ω | |X s ω - X t ω| ≥ u}).toReal
    _ ≤ (μ ({ω | X s ω - X t ω ≥ u} ∪ {ω | X t ω - X s ω ≥ u})).toReal := by
        apply ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono h_subset)
    _ ≤ (μ {ω | X s ω - X t ω ≥ u} + μ {ω | X t ω - X s ω ≥ u}).toReal := by
        apply ENNReal.toReal_mono
        · exact ENNReal.add_ne_top.mpr ⟨measure_ne_top μ _, measure_ne_top μ _⟩
        · exact measure_union_le _ _
    _ = (μ {ω | X s ω - X t ω ≥ u}).toReal + (μ {ω | X t ω - X s ω ≥ u}).toReal := by
        rw [ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)]
    _ ≤ exp (-u^2 / (2 * σ^2 * (dist s t)^2)) + exp (-u^2 / (2 * σ^2 * (dist t s)^2)) := by
        apply add_le_add h_bound1 h_bound2
    _ = 2 * exp (-u^2 / (2 * σ^2 * (dist s t)^2)) := by
        rw [dist_comm t s]
        ring
