-- Prove2me | Definitions.hex_6d.hex_ab.Def_SourceProof_6906461383ad6c80599cbe40
-- name    : SourceProof_6906461383ad6c80599cbe40
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T02:11:09.408063+00:00
-- url     : https://prove2.me/theorems/6dab5f09-b5fc-400a-bac1-6934994d24ab
-- title:
--   Source proof: set Of debut ne top eq of is Bot
-- statement:
--   This module preserves the source proof of set Of debut ne top eq of is Bot in the Debut development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Choquet/Debut.lean#L156-L157

import Definitions.hex_3c.hex_0a.Def_SourceProof_fc8968d7716263a46abbd2ab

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

theorem _root_.Prove2MeSourceProof.h_6906461383ad6c80599cbe40 (hn : IsBot n) : {ω | debut E n ω ≠ ⊤} = Prod.snd '' E :=
  Set.ext fun _ ↦ _root_.Prove2MeSourceProof.h_fc8968d7716263a46abbd2ab hn
end Inequalities

-- TODO: change the name to reflect the `IsStronglyProgressive` new name

end Debut

section HittingTime

end HittingTime

end MeasureTheory


