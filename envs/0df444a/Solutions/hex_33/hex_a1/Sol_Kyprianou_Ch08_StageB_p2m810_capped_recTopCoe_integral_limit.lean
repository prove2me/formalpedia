-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.p2m810_capped_recTopCoe_integral_limit
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-12-01T01:35:36.883687+00:00
-- url     : https://prove2.me/submissions/9a589bfb-76e1-4ded-9183-b71de563bfd9

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (τ : Ω → WithTop ℝ≥0) (f : ℝ≥0 → Ω → ℝ)
    (hb : ∀ t ω, 0 ≤ f t ω ∧ f t ω ≤ 1)
    (hm : ∀ n : ℕ, Measurable (fun ω =>
      if τ ω ≤ ((n : ℝ≥0) : WithTop ℝ≥0) then
        f (WithTop.untopD 0 (min (τ ω) ((n : ℝ≥0) : WithTop ℝ≥0))) ω else 0)) :
    Tendsto (fun n : ℕ => ∫ ω,
      if τ ω ≤ ((n : ℝ≥0) : WithTop ℝ≥0) then
        f (WithTop.untopD 0 (min (τ ω) ((n : ℝ≥0) : WithTop ℝ≥0))) ω else 0 ∂P)
      atTop (𝓝 (∫ ω, WithTop.recTopCoe (C := fun _ => ℝ) 0
        (fun t => f t ω) (τ ω) ∂P)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    (fun n => (hm n).aestronglyMeasurable) (integrable_const 1) ?_ ?_
  · intro n
    refine Filter.Eventually.of_forall fun ω => ?_
    rw [Real.norm_eq_abs]
    split_ifs
    · rw [abs_of_nonneg (hb _ _).1]; exact (hb _ _).2
    · simp
  · refine Filter.Eventually.of_forall fun ω => ?_
    by_cases htop : τ ω = ⊤
    · rw [htop]
      have hn : ∀ n : ℕ, ¬ ((⊤ : WithTop ℝ≥0) ≤ ((n : ℝ≥0) : WithTop ℝ≥0)) :=
        fun n => fun h => WithTop.coe_ne_top (top_le_iff.mp h)
      simp only [hn, if_false]
      exact tendsto_const_nhds
    · obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp htop
      rw [← ht]
      show Tendsto _ atTop (𝓝 (f t ω))
      obtain ⟨N, hN⟩ := exists_nat_ge (t : ℝ)
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop N] with n hn
      have htn : t ≤ (n : ℝ≥0) := by
        rw [← NNReal.coe_le_coe]; push_cast
        exact hN.trans (by exact_mod_cast hn)
      have h1 : ((t : WithTop ℝ≥0)) ≤ ((n : ℝ≥0) : WithTop ℝ≥0) := WithTop.coe_le_coe.mpr htn
      rw [if_pos h1, min_eq_left h1]
      rfl
