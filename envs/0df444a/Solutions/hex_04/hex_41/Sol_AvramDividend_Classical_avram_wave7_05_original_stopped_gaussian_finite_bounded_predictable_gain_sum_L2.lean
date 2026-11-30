-- Prove2me | solution 1 for AvramDividend.Classical.avram_wave7_05_original_stopped_gaussian_finite_bounded_predictable_gain_sum_L2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-02T14:30:29.07245+00:00
-- url     : https://prove2.me/submissions/62415988-bca2-4d2e-aae4-a7f03d8938ad

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_78.hex_51.Thm_AvramDividend_Classical_isStoppingTime_withTop_of_le_events
import Theorems.hex_ab.hex_5f.Thm_AvramDividend_Classical_avram_wave5_03a_actual_rightCont_stopped_gaussian_bounded_weighted_true_increment_MemLp_two

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory ProbabilityTheory Filter Topology AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hν : X.ν = 0)
    (τ : Ω → ℝ≥0)
    (hτ : ∀ s : ℝ≥0, MeasurableSet[𝓕.rightCont s] {ω : Ω | τ ω ≤ s})
    (T : ℝ≥0) (hbounded : ∀ ω, τ ω ≤ T)
    {ι : Type*} (S : Finset ι)
    (h : ι → ℝ≥0) (G : ι → Ω → ℝ)
    (hGstop : ∀ i ∈ S,
      Measurable[(isStoppingTime_withTop_of_le_events τ hτ).measurableSpace] (G i))
    (hGglobal : ∀ i ∈ S, Measurable (G i))
    (K : ι → ℝ) (hK : ∀ i ∈ S, 0 ≤ K i)
    (hGbound : ∀ i ∈ S, ∀ ω, |G i ω| ≤ K i) :
    let F : ι → Ω → ℝ := fun i ω =>
      G i ω * (X.X (τ ω + h i) ω - X.X (τ ω) ω - (h i : ℝ) * X.c)
    MemLp (fun ω => ∑ i ∈ S, F i ω) 2 P := by
  classical
  let F : ι → Ω → ℝ := fun i ω =>
    G i ω * (X.X (τ ω + h i) ω - X.X (τ ω) ω - (h i : ℝ) * X.c)
  have hEach : ∀ i ∈ S, MemLp (F i) 2 P := by
    intro i hi
    exact
      avram_wave5_03a_actual_rightCont_stopped_gaussian_bounded_weighted_true_increment_MemLp_two
        X hν τ (isStoppingTime_withTop_of_le_events τ hτ)
          T hbounded (h i) (G i) (hGglobal i hi).stronglyMeasurable
          (K i) (hK i hi) (hGbound i hi)
  change MemLp (fun ω => ∑ i ∈ S, F i ω) 2 P
  exact memLp_finset_sum S hEach
