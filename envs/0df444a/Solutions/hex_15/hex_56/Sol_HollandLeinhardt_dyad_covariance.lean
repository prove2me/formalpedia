-- Prove2me | solution 1 for HollandLeinhardt.dyad_covariance
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T16:46:34.874213+00:00
-- url     : https://prove2.me/submissions/be226504-9f54-49f9-86a4-0498a920d286

import Mathlib
import Definitions.hex_cd.hex_9a.Def_HL_Census
import Theorems.hex_d0.hex_86.Thm_HollandLeinhardt_covariance_H
import Theorems.hex_b1.hex_c3.Thm_HollandLeinhardt_measurableSet_subgraphClass

open Finset MeasureTheory ProbabilityTheory
open HollandLeinhardt
variable {g : ℕ}
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
variable [IsProbabilityMeasure μ] {X : Ω → Fin g → Fin g → Bool}
  (hX : ∀ i j, Measurable fun ω => X ω i j)
include hX
theorem solution {u v : IsoClass 2} (huv : u ≠ v) :
    cov[H 2 (subgraphClass 2 X) u, H 2 (subgraphClass 2 X) v; μ] = g.choose 2 *
      (-(pbar μ 2 (subgraphClass 2 X) u * pbar μ 2 (subgraphClass 2 X) v) +
        (g - 2).choose 2 * (pbarj μ 2 (subgraphClass 2 X) 0 u v -
          pbar μ 2 (subgraphClass 2 X) u * pbar μ 2 (subgraphClass 2 X) v) +
        2 * (g - 2 : ℕ) * (pbarj μ 2 (subgraphClass 2 X) 1 u v -
          pbar μ 2 (subgraphClass 2 X) u * pbar μ 2 (subgraphClass 2 X) v)) := by
  rw [covariance_H μ 2 _ (measurableSet_subgraphClass hX) huv]
  simp only [Fintype.card_fin, sum_range_succ, range_zero, sum_empty, zero_add, Nat.reduceSub,
    Nat.choose_zero_right, Nat.choose_one_right, show Nat.choose 2 1 = 2 from rfl]
  push_cast
  ring
