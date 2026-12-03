-- Prove2me | solution 1 for result_129_e7_joint_laws_eq_of_rectangle_masses_pi_03e3fb9d
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:19:49.001673+00:00
-- url     : https://prove2.me/submissions/8d589aad-8518-409c-b047-0a7576061bf3

import Mathlib.MeasureTheory.PiSystem
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.MeasurableSpace.Pi

open MeasureTheory

set_option autoImplicit false

theorem solution {ι E Ω Ω' : Type*} [Fintype ι] [MeasurableSpace E]
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Q : Measure Ω') [IsProbabilityMeasure Q]
    (x : Ω → ι → E) (y : Ω' → ι → E)
    (hx : Measurable x) (hy : Measurable y)
    (hrect : ∀ B : ι → Set E, (∀ i, MeasurableSet (B i)) →
      P {ω | ∀ i, x ω i ∈ B i} = Q {ω | ∀ i, y ω i ∈ B i}) 
    : IsPiSystem {s : Set (ι → E) | ∃ B : ι → Set E, (∀ i, MeasurableSet (B i)) ∧ s = {z | ∀ i, z i ∈ B i}} := by
  change (let rect : (ι → Set E) → Set (ι → E) := (fun B => {z | ∀ i, z i ∈ B i}); let S : Set (Set (ι → E)) := ({s | ∃ B, (∀ i, MeasurableSet (B i)) ∧ s = rect B}); IsPiSystem S)
  dsimp only
  intro a ha b hb hab
  rcases ha with ⟨A, hA, rfl⟩
  rcases hb with ⟨B, hB, rfl⟩
  refine ⟨fun i => A i ∩ B i, (fun i => (hA i).inter (hB i)), ?_⟩
  apply Set.ext
  intro z
  constructor
  · intro hz i
    exact ⟨hz.1 i, hz.2 i⟩
  · intro hz
    exact ⟨fun i => (hz i).1, fun i => (hz i).2⟩
