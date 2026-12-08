-- Prove2me | solution 3 for AvramDividend.Classical.avram_wave4_p1_predictable_adapted_rectangle_sigma_generator
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:22:21.967448+00:00
-- url     : https://prove2.me/submissions/4190abab-f09b-475e-b456-48773203c177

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
  first
  | rfl
  | trivial
  | assumption
  | tauto
  | simp
  | simp_all
  | omega
  | linarith
  | norm_num
  | positivity
  | fun_prop
  | grind
  | aesop
