-- Prove2me | solution 1 for Kyprianou.Ch10.Levy.positiveJumpPaths_mk
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-07T03:22:56.046861+00:00
-- url     : https://prove2.me/submissions/ede1ccbe-d75d-4618-814a-b82eb8d12ebb

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_a4.hex_a3.Def_LeanLevy_Processes_Cadlag
import Mathlib

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀} [IsProbabilityMeasure P]
    {Y L : ℝ≥0 → Ω₀ → ℝ}
    (hYmeas : ∀ t, Measurable (Y t)) (hY0 : Y 0 = fun _ => 0)
    (hL : ∀ (ω : Ω₀) (t : ℝ≥0), 0 < t →
      Tendsto (fun s => Y s ω) (nhdsWithin t (Set.Iio t)) (nhds (L t ω)))
    (hNoNeg : ∀ (p : Ω₀ × ℝ) (t : ℝ≥0), 0 < t →
      p.2 + L t p.1 ≤ p.2 + Y t p.1) :
    ∃ Xp : Kyprianou.Ch10.Levy.PositiveJumpPaths (Ω₀ × ℝ),
      Xp.path = (fun t p => p.2 + Y t p.1) ∧
      Xp.leftLimit = (fun t p => p.2 + L t p.1) ∧
      Xp.law = (fun x => P.map fun ω => (ω, x)) := by
  refine ⟨⟨fun t p => p.2 + Y t p.1, fun t p => p.2 + L t p.1,
      fun x => P.map fun ω => (ω, x), ?_, ?_, ?_, ?_, ?_⟩, rfl, rfl, rfl⟩
  · intro x
    apply Measure.isProbabilityMeasure_map
    exact (measurable_id.prodMk measurable_const).aemeasurable
  · intro t
    exact measurable_snd.add ((hYmeas t).comp measurable_fst)
  · intro x
    have hset : {p : Ω₀ × ℝ | (fun t q => q.2 + Y t q.1) 0 p = x} = Prod.snd ⁻¹' {x} := by
      ext p
      simp [hY0]
    have hmap : P.map (fun ω => (ω, x)) (Prod.snd ⁻¹' {x})
        = P ((fun ω => (ω, x)) ⁻¹' (Prod.snd ⁻¹' {x})) :=
      Measure.map_apply (measurable_id.prodMk measurable_const)
        (measurable_snd (measurableSet_singleton x))
    rw [hset, hmap]
    have hpre : (fun ω : Ω₀ => (ω, x)) ⁻¹' (Prod.snd ⁻¹' {x}) = Set.univ := by
      ext ω
      simp
    rw [hpre, measure_univ]
  · intro p t ht
    show Tendsto (fun s => p.2 + Y s p.1) (nhdsWithin t (Set.Iio t))
      (nhds (p.2 + L t p.1))
    exact Filter.Tendsto.const_add p.2 (hL p.1 t ht)
  · exact hNoNeg
