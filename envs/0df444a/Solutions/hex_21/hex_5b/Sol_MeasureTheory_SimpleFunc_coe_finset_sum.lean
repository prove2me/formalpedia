-- Prove2me | solution 1 for MeasureTheory.SimpleFunc.coe_finset_sum
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T14:05:25.57336+00:00
-- url     : https://prove2.me/submissions/43c0229f-f3c8-4384-a50a-3de029c11f18

import Definitions.hex_53.hex_75.Def_SourceProof_822ec96899cfe27de9a209b1
import Definitions.hex_d8.hex_4c.Def_BrownianMotion_StochasticIntegral_Cadlag_F000_BM8fd8dc52
import Definitions.hex_c4.hex_cf.Def_BrownianMotion_StochasticIntegral_Cadlag_F001_BM8fd8dc52
import Definitions.hex_32.hex_7c.Def_BrownianMotion_StochasticIntegral_Cadlag_F002
import Mathlib.Probability.Process.Adapted

/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-! # Strong measurability of the path map of a right-continuous process

A process `X : ι → Ω → E` can be seen as a path-valued random variable `Ω → (ι → E)`, where
`ι → E` carries the product topology. We show that if each `X i` is strongly measurable and
every path `X · ω` is right-continuous, then that path map is strongly measurable.

## Main results

* `stronglyMeasurable_path_of_isRightContinuous`: the path map of a right-continuous process
  with strongly measurable marginals is strongly measurable.
* `MeasureTheory.StronglyAdapted.stronglyMeasurable_path`: the same statement for a strongly
  adapted process with right-continuous paths.

-/


open Filter Function Set TopologicalSpace
open scoped Topology

open MeasureTheory

theorem solution {α β γ : Type*} {_ : MeasurableSpace α} [AddCommMonoid β]
    (f : γ → SimpleFunc α β) (s : Finset γ) :
    ⇑(∑ t ∈ s, f t) = ∑ t ∈ s, ⇑(f t) := by
  first
  | exact Prove2MeSourceProof.h_822ec96899cfe27de9a209b1
  | apply Prove2MeSourceProof.h_822ec96899cfe27de9a209b1 <;> assumption
