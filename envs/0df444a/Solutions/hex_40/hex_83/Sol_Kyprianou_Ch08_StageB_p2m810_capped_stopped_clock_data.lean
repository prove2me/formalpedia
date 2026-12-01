-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.p2m810_capped_stopped_clock_data
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-12-01T01:33:36.67216+00:00
-- url     : https://prove2.me/submissions/f06aa665-a34a-4357-b26d-f2a4ccbde0be

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Definitions.hex_a1.hex_51.Def_AvramDividend_Classical_TwoSidedExit
import Mathlib.Probability.Process.Stopping
open MeasureTheory ProbabilityTheory Set Filter Topology
open Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {Ω : Type} [mΩ : MeasurableSpace Ω] (F : Filtration ℝ≥0 mΩ)
    (τ : Ω → WithTop ℝ≥0) (hτ : MeasureTheory.IsStoppingTime F τ) (n : ℝ≥0) :
    let ρ := fun ω => WithTop.untopD 0 (min (τ ω) (n : WithTop ℝ≥0))
    MeasureTheory.IsStoppingTime F (fun ω => (ρ ω : WithTop ℝ≥0)) ∧
      (∀ ω, ρ ω ≤ n) ∧
      (∀ ω, τ ω ≤ (n : WithTop ℝ≥0) → (ρ ω : WithTop ℝ≥0) = τ ω) ∧
      ∀ s : ℝ≥0,
        MeasurableSet[F s] ({ω | τ ω ≤ (n : WithTop ℝ≥0)} ∩ {ω | ρ ω ≤ s}) := by
  intro ρ
  have hρ : ∀ ω, (ρ ω : WithTop ℝ≥0) = min (τ ω) (n : WithTop ℝ≥0) := by
    intro ω
    have hne : min (τ ω) (n : WithTop ℝ≥0) ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right _ _)
    obtain ⟨x, hx⟩ := WithTop.ne_top_iff_exists.mp hne
    simp only [ρ]; rw [← hx]; rfl
  have hρn : ∀ ω, ρ ω ≤ n := by
    intro ω
    have := hρ ω
    have h2 : (ρ ω : WithTop ℝ≥0) ≤ n := by rw [this]; exact min_le_right _ _
    exact WithTop.coe_le_coe.mp h2
  refine ⟨?_, hρn, ?_, ?_⟩
  · intro i
    have hset : {ω | (ρ ω : WithTop ℝ≥0) ≤ (i : WithTop ℝ≥0)} =
        {ω | τ ω ≤ i} ∪ {ω | ((n : WithTop ℝ≥0)) ≤ i} := by
      ext ω; simp only [mem_setOf_eq, mem_union, hρ ω, min_le_iff]
    rw [hset]
    refine (hτ i).union ?_
    by_cases hni : (n : WithTop ℝ≥0) ≤ i
    · simp only [hni, setOf_true]; exact @MeasurableSet.univ _ (F i)
    · simp only [hni, setOf_false]; exact @MeasurableSet.empty _ (F i)
  · intro ω h
    rw [hρ ω, min_eq_left h]
  · intro s
    by_cases hns : n ≤ s
    · have : {ω | τ ω ≤ (n : WithTop ℝ≥0)} ∩ {ω | ρ ω ≤ s} = {ω | τ ω ≤ (n : WithTop ℝ≥0)} := by
        ext ω; simp only [mem_inter_iff, mem_setOf_eq, and_iff_left_iff_imp]
        intro _; exact (hρn ω).trans hns
      rw [this]
      exact F.mono hns _ (hτ n)
    · push_neg at hns
      have : {ω | τ ω ≤ (n : WithTop ℝ≥0)} ∩ {ω | ρ ω ≤ s} = {ω | τ ω ≤ (s : WithTop ℝ≥0)} := by
        ext ω
        simp only [mem_inter_iff, mem_setOf_eq]
        constructor
        · rintro ⟨_, h⟩
          have h' : min (τ ω) (n : WithTop ℝ≥0) ≤ (s : WithTop ℝ≥0) := by
            rw [← hρ ω]; exact WithTop.coe_le_coe.mpr h
          rcases min_le_iff.mp h' with h'' | h''
          · exact h''
          · exact absurd (WithTop.coe_le_coe.mp h'') (not_le.mpr hns)
        · intro h
          refine ⟨h.trans (by exact_mod_cast hns.le), ?_⟩
          have : (ρ ω : WithTop ℝ≥0) ≤ s := by rw [hρ ω]; exact min_le_of_left_le h
          exact WithTop.coe_le_coe.mp this
      rw [this]
      exact hτ s
