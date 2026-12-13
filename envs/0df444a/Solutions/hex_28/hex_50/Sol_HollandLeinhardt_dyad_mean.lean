-- Prove2me | solution 1 for HollandLeinhardt.dyad_mean
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T16:44:29.694636+00:00
-- url     : https://prove2.me/submissions/e093f24c-6a4f-4d70-b709-8c4e91b6b5dd

import Mathlib
import Definitions.hex_cd.hex_9a.Def_HL_Census
import Theorems.hex_30.hex_14.Thm_HollandLeinhardt_integral_H_eq
import Theorems.hex_b1.hex_c3.Thm_HollandLeinhardt_measurableSet_subgraphClass

open Finset MeasureTheory ProbabilityTheory
open HollandLeinhardt
variable {g : ℕ}
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
variable [IsProbabilityMeasure μ] {X : Ω → Fin g → Fin g → Bool}
  (hX : ∀ i j, Measurable fun ω => X ω i j)
include hX
theorem solution (u : IsoClass 2) :
    μ[H 2 (subgraphClass 2 X) u] = g.choose 2 * pbar μ 2 (subgraphClass 2 X) u := by
  simpa using integral_H_eq μ 2 (subgraphClass 2 X) (measurableSet_subgraphClass hX) u
