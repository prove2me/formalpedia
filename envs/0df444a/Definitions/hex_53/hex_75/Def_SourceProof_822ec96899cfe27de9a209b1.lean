-- Prove2me | Definitions.hex_53.hex_75.Def_SourceProof_822ec96899cfe27de9a209b1
-- name    : SourceProof_822ec96899cfe27de9a209b1
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T00:46:20.885993+00:00
-- url     : https://prove2.me/theorems/5375a811-d093-446f-ae19-b401914559ee
-- title:
--   Source proof: coe finset sum
-- statement:
--   This module preserves the source proof of coe finset sum in the Strongly Measurable Path development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/StronglyMeasurablePath.lean#L33-L39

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

@[expose] public section

open Filter Function Set TopologicalSpace
open scoped Topology

namespace MeasureTheory

namespace SimpleFunc
theorem _root_.Prove2MeSourceProof.h_822ec96899cfe27de9a209b1 {α β γ : Type*} {_ : MeasurableSpace α} [AddCommMonoid β]
    (f : γ → SimpleFunc α β) (s : Finset γ) :
    ⇑(∑ t ∈ s, f t) = ∑ t ∈ s, ⇑(f t) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, SimpleFunc.coe_add, ih]
end SimpleFunc

section PathApprox

variable {ι Ω E : Type*} [LinearOrder ι] {mΩ : MeasurableSpace Ω}
  [MeasurableSpace E] [PseudoEMetricSpace E] [OpensMeasurableSpace E] [AddCommMonoid E]
  {X : ι → Ω → E} {e : ℕ → E} {s : Finset ι} {n : ℕ}

end PathApprox

section RightContinuous

variable {ι Ω E : Type*} [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E] {X : ι → Ω → E}

end RightContinuous

end MeasureTheory


