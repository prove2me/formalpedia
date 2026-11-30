-- Prove2me | Definitions.hex_db.hex_2b.Def_BrownianMotion_Choquet_Debut_F002
-- name    : BrownianMotion_Choquet_Debut_F002
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:56:35.320052+00:00
-- url     : https://prove2.me/theorems/db2b8495-eac4-48dd-9f53-80fa59c20c30
-- title:
--   BrownianMotion definitions: Debut
-- statement:
--   This module preserves the definitions and supporting declarations in the Debut development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Choquet/Debut.lean#L194-L197

import Definitions.hex_f8.hex_82.Def_BrownianMotion_Choquet_Capacity_F001
import Definitions.hex_f7.hex_09.Def_BrownianMotion_Choquet_Capacity_F002
import Definitions.hex_bd.hex_5a.Def_BrownianMotion_Choquet_Capacity_F003
import Definitions.hex_a6.hex_8e.Def_BrownianMotion_StochasticIntegral_Predictable_F001
import Definitions.hex_59.hex_13.Def_BrownianMotion_StochasticIntegral_Predictable_F003
import Definitions.hex_31.hex_fb.Def_BrownianMotion_StochasticIntegral_Predictable_F004
import Mathlib.Order.CompletePartialOrder
import Mathlib.Probability.Martingale.BorelCantelli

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
/-- A set `E : Set ι × Ω` is progressively measurable with respect to a filtration `𝓕` if the
indicator function of `E` is a progressively measurable process with respect to `𝓕`. -/
def ProgMeasurableSet [Preorder ι] [MeasurableSpace ι] (E : Set (ι × Ω)) (𝓕 : Filtration ι mΩ) :=
  IsStronglyProgressive 𝓕 (E.indicator fun _ ↦ 1).curry
end Debut

section HittingTime

end HittingTime

end MeasureTheory


