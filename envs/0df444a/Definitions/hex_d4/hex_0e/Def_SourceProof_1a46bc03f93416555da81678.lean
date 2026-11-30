-- Prove2me | Definitions.hex_d4.hex_0e.Def_SourceProof_1a46bc03f93416555da81678
-- name    : SourceProof_1a46bc03f93416555da81678
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T02:03:35.868804+00:00
-- url     : https://prove2.me/theorems/d40e50a3-f010-46bf-82da-dc758ca76190
-- title:
--   Source proof: set Of debut lt eq
-- statement:
--   This module preserves the source proof of set Of debut lt eq in the Debut development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Choquet/Debut.lean#L159-L163

import Definitions.hex_cb.hex_28.Def_SourceProof_dd1b93e42b53b5926948504f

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

variable (E n t) in
theorem _root_.Prove2MeSourceProof.h_1a46bc03f93416555da81678 : {ω | debut E n ω < t} = Prod.snd '' (E ∩ (Set.Ico n t ×ˢ .univ)) := by
  ext
  simp [_root_.Prove2MeSourceProof.h_dd1b93e42b53b5926948504f]
  grind
end Inequalities

-- TODO: change the name to reflect the `IsStronglyProgressive` new name

end Debut

section HittingTime

end HittingTime

end MeasureTheory


