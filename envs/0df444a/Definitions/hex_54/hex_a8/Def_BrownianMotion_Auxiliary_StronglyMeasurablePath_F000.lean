-- Prove2me | Definitions.hex_54.hex_a8.Def_BrownianMotion_Auxiliary_StronglyMeasurablePath_F000
-- name    : BrownianMotion_Auxiliary_StronglyMeasurablePath_F000
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:01:06.059807+00:00
-- url     : https://prove2.me/theorems/54a893d3-2e35-4dcd-b1d0-772d41dbbc69
-- title:
--   BrownianMotion definitions: Strongly Measurable Path
-- statement:
--   This module preserves the definitions and supporting declarations in the Strongly Measurable Path development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/StronglyMeasurablePath.lean#L47-L66

import Definitions.hex_d8.hex_4c.Def_BrownianMotion_StochasticIntegral_Cadlag_F000_BM8fd8dc52
import Definitions.hex_c4.hex_cf.Def_BrownianMotion_StochasticIntegral_Cadlag_F001_BM8fd8dc52
import Definitions.hex_32.hex_7c.Def_BrownianMotion_StochasticIntegral_Cadlag_F002
import Definitions.hex_53.hex_75.Def_SourceProof_822ec96899cfe27de9a209b1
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

section PathApprox

variable {ι Ω E : Type*} [LinearOrder ι] {mΩ : MeasurableSpace Ω}
  [MeasurableSpace E] [PseudoEMetricSpace E] [OpensMeasurableSpace E] [AddCommMonoid E]
  {X : ι → Ω → E} {e : ℕ → E} {s : Finset ι} {n : ℕ}

/-- The simple function sending `ω` to the step function taking at `i` the value
`SimpleFunc.nearestPt e n (X t ω)`, where `t` is the smallest element of `s` with `i ≤ t`
(and the value `0` if `s` has no element `≥ i`). -/
private noncomputable def pathApprox (X : ι → Ω → E) (hX : ∀ t, Measurable (X t)) (e : ℕ → E)
    (s : Finset ι) (n : ℕ) :
    SimpleFunc Ω (ι → E) :=
  ∑ t ∈ s, ((SimpleFunc.nearestPt e n).comp (X t) (hX t)).map
    fun w i ↦ if i ≤ t ∧ ∀ u ∈ s, i ≤ u → t ≤ u then w else 0
private lemma pathApprox_apply (hX : ∀ t, Measurable (X t)) (ω : Ω) (i : ι) :
    pathApprox X hX e s n ω i =
      ∑ t ∈ s, if i ≤ t ∧ ∀ u ∈ s, i ≤ u → t ≤ u then SimpleFunc.nearestPt e n (X t ω) else 0 := by
  simp [pathApprox, _root_.Prove2MeSourceProof.h_822ec96899cfe27de9a209b1]
/-- Evaluation of `pathApprox` at a time `i` for which `t₀` is the smallest element of `s`
that is `≥ i`. -/
private lemma pathApprox_apply_of_isLeast (hX : ∀ t, Measurable (X t)) {ω : Ω} {i t₀ : ι}
    (ht₀s : t₀ ∈ s) (hit₀ : i ≤ t₀) (hmin : ∀ u ∈ s, i ≤ u → t₀ ≤ u) :
    pathApprox X hX e s n ω i = SimpleFunc.nearestPt e n (X t₀ ω) := by
  rw [pathApprox_apply hX, Finset.sum_eq_single t₀] <;> grind
end PathApprox

section RightContinuous

variable {ι Ω E : Type*} [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E] {X : ι → Ω → E}

end RightContinuous

end MeasureTheory


