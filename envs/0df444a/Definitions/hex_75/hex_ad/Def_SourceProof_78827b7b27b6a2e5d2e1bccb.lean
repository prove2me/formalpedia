-- Prove2me | Definitions.hex_75.hex_ad.Def_SourceProof_78827b7b27b6a2e5d2e1bccb
-- name    : SourceProof_78827b7b27b6a2e5d2e1bccb
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T02:36:28.13583+00:00
-- url     : https://prove2.me/theorems/75adfa01-7a99-45b9-9415-d893e5f27a02
-- title:
--   Source proof: null Measurable debut
-- statement:
--   This module preserves the source proof of null Measurable debut in the Debut development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Choquet/Debut.lean#L325-L340

import Definitions.hex_db.hex_f6.Def_SourceProof_22fb843324868ca236b7fdcb
import Definitions.hex_fa.hex_7f.Def_SourceProof_3315244f5ae39e20c7cf2d7f
import Definitions.hex_97.hex_4d.Def_SourceProof_a2996327ebc6fc1febfb0791
import Definitions.hex_ee.hex_5c.Def_SourceProof_a33e20d70bcf20a8093e8e74
import Definitions.hex_1c.hex_2f.Def_SourceProof_d610c7ac41bfbef1754515b2
import Definitions.hex_9f.hex_50.Def_SourceProof_ed430cc1ffd0c6ae4f0ca989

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

end Inequalities

-- TODO: change the name to reflect the `IsStronglyProgressive` new name

namespace IsPavingAnalytic

theorem _root_.Prove2MeSourceProof.h_78827b7b27b6a2e5d2e1bccb {ι : Type*} [ConditionallyCompleteLinearOrder ι]
    [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι] [MeasurableSpace ι]
    [BorelSpace ι]
    {P : Measure Ω} [SFinite P] {s : Set (ι × Ω)}
    (hs : IsPavingAnalytic {t | MeasurableSet t} s) (u : ι) :
    NullMeasurable (debut s u) P := by
  refine _root_.Prove2MeSourceProof.h_22fb843324868ca236b7fdcb fun x ↦ ?_
  cases x with
  | top =>
    -- `{debut < ⊤}` is the projection of `s ∩ (Ici u ×ˢ univ)`
    simp_rw [Set.preimage, Set.mem_Iio, lt_top_iff_ne_top, _root_.Prove2MeSourceProof.h_a2996327ebc6fc1febfb0791]
    exact _root_.Prove2MeSourceProof.h_a33e20d70bcf20a8093e8e74
      ((_root_.Prove2MeSourceProof.h_3315244f5ae39e20c7cf2d7f (hs := hs)) (_root_.Prove2MeSourceProof.h_ed430cc1ffd0c6ae4f0ca989 (measurableSet_Ici.prod .univ))) P
  | coe r => exact (_root_.Prove2MeSourceProof.h_d610c7ac41bfbef1754515b2 (hE := hs)) u r
end IsPavingAnalytic

end Debut

section HittingTime

end HittingTime

end MeasureTheory


