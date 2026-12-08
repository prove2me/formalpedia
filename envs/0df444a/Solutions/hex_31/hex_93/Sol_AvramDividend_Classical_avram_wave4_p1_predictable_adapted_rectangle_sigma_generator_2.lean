-- Prove2me | solution 2 for AvramDividend.Classical.avram_wave4_p1_predictable_adapted_rectangle_sigma_generator
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:23:15.335172+00:00
-- url     : https://prove2.me/submissions/6896e472-0b4b-4cf2-b1be-0e2b6db5980c

import Mathlib

open MeasureTheory Set
open scoped ENNReal NNReal
theorem solution
    {Ω ι : Type*} [mΩ : MeasurableSpace Ω]
    [LinearOrder ι] [OrderBot ι]
    (𝓕 : Filtration ι mΩ) :
    let G : Set (Set (ι × Ω)) :=
      {S | (∃ A : Set Ω, MeasurableSet[𝓕 ⊥] A ∧
                S = ({⊥} ×ˢ A)) ∨
           (∃ i : ι, ∃ A : Set Ω, MeasurableSet[𝓕 i] A ∧
                S = (Set.Ioi i ×ˢ A))}
    𝓕.predictable = MeasurableSpace.generateFrom G := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
