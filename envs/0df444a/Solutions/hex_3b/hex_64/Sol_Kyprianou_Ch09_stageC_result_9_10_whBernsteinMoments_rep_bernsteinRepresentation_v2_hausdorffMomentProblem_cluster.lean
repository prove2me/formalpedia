-- Prove2me | solution 1 for Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_bernsteinRepresentation_v2_hausdorffMomentProblem_cluster
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-05T22:12:03.429821+00:00
-- url     : https://prove2.me/submissions/4271c6f0-0163-4b4f-ac03-40d11aa2f890

import Mathlib
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

theorem solution :
    ∀ (μ : ℕ → FiniteMeasure ℝ) (C : ℝ≥0),
      (∀ n : ℕ, (μ n : Measure ℝ) (Set.Icc 0 1)ᶜ = 0) →
      (∀ n : ℕ, (μ n : Measure ℝ) Set.univ ≤ C) →
      ∃ γ : FiniteMeasure ℝ, (γ : Measure ℝ) (Set.Icc 0 1)ᶜ = 0 ∧
        MapClusterPt γ atTop μ := by
  intro μ C hsupp hmass
  have hS : IsCompact {ν : FiniteMeasure ℝ | ν.mass ≤ C ∧ ν (Set.Icc 0 1)ᶜ = 0} :=
    isCompact_setOfPred_finiteMeasure_le_of_isCompact C isCompact_Icc
  have hmem : ∀ n : ℕ, μ n ∈ {ν : FiniteMeasure ℝ | ν.mass ≤ C ∧ ν (Set.Icc 0 1)ᶜ = 0} := by
    intro n
    refine ⟨?_, ?_⟩
    · rw [← ENNReal.coe_le_coe, FiniteMeasure.ennreal_mass]
      exact hmass n
    · exact (FiniteMeasure.null_iff_toMeasure_null (μ n) _).mpr (hsupp n)
  have hf : Filter.map μ Filter.atTop ≤
      𝓟 {ν : FiniteMeasure ℝ | ν.mass ≤ C ∧ ν (Set.Icc 0 1)ᶜ = 0} := by
    rw [Filter.le_principal_iff, Filter.mem_map]
    exact Filter.Eventually.of_forall hmem
  obtain ⟨γ, hγS, hγcl⟩ := hS.exists_mapClusterPt hf
  exact ⟨γ, (FiniteMeasure.null_iff_toMeasure_null γ _).mp hγS.2, hγcl⟩
