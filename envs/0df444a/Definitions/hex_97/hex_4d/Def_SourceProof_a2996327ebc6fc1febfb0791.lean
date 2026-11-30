-- Prove2me | Definitions.hex_97.hex_4d.Def_SourceProof_a2996327ebc6fc1febfb0791
-- name    : SourceProof_a2996327ebc6fc1febfb0791
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T02:07:11.220178+00:00
-- url     : https://prove2.me/theorems/974d21b0-d09e-5d09-8ec0-50b21dd698ba
-- title:
--   Source proof: set Of debut ne top eq
-- statement:
--   This module preserves the source proof of set Of debut ne top eq in the Debut development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Choquet/Debut.lean#L165-L170

import Definitions.hex_62.hex_79.Def_SourceProof_091a8bfe3985bbe32aaccaca

/-
Copyright (c) 2025 Lorenzo Luccioli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lorenzo Luccioli, Rémy Degenne
-/

/-!
# The debut of a set

The debut after `n` of a set `E ⊆ ι × Ω` is the random time `ω ↦ inf {t ≥ n | (t, ω) ∈ E}`.

## Main definitions

* `MeasureTheory.debut E n`: the debut of `E` after `n`.
* `MeasureTheory.ProgMeasurableSet E 𝓕`: the set `E` is progressively measurable for the
  filtration `𝓕`.

## Main statements

* `MeasureTheory.IsPavingAnalytic.nullMeasurable_debut`: the debut of an analytic set is
  null-measurable with respect to any s-finite measure.
* `MeasureTheory.isStoppingTime_debut`: **debut theorem**. The debut of a progressively measurable
  set is a stopping time, for a filtration that is right-continuous and complete with respect to an
  s-finite measure.
* `MeasureTheory.IsStronglyProgressive.isStoppingTime_hittingAfter`: the hitting time of a
  measurable set by a progressively measurable process is a stopping time, under the same
  assumptions on the filtration.

## Implementation notes

We follow the implementation of hitting times in `Mathlib.Probability.Process.HittingTime`.
The debut has values in `WithTop ι`, ensuring that it is always well-defined.

## References

* [S. He, J. Wang and J. Yan, *Semimartingale theory and stochastic calculus*][he2019semimartingale]
-/

@[expose] public section

open Filter
open scoped ENNReal NNReal Topology

namespace MeasureTheory

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

section Debut

section Inequalities

variable [ConditionallyCompleteLinearOrder ι] {E : Set (ι × Ω)} {n t : ι} {ω : Ω}

variable (E n) in
theorem _root_.Prove2MeSourceProof.h_a2996327ebc6fc1febfb0791 :
    {ω | debut E n ω ≠ ⊤} = Prod.snd '' (E ∩ (Set.Ici n ×ˢ .univ)) := by
  ext
  simp [_root_.Prove2MeSourceProof.h_091a8bfe3985bbe32aaccaca]
  grind
end Inequalities

-- TODO: change the name to reflect the `IsStronglyProgressive` new name

end Debut

section HittingTime

end HittingTime

end MeasureTheory


