-- Prove2me | Definitions.hex_db.hex_f6.Def_SourceProof_22fb843324868ca236b7fdcb
-- name    : SourceProof_22fb843324868ca236b7fdcb
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T02:01:37.581126+00:00
-- url     : https://prove2.me/theorems/dbf68e20-d581-4e58-b707-82eeac6ec6b3
-- title:
--   Source proof: null Measurable of Iio
-- statement:
--   This module preserves the source proof of null Measurable of Iio in the Debut development.
-- source:
--   https://github.com/leanprover-community/mathlib4/blob/6135ffb78e8bcd3fcc8ec02f3f82ea0b0737358b/Mathlib/MeasureTheory/Constructions/BorelSpace/Order.lean#L700-L702

import Definitions.hex_8c.hex_7f.Def_SourceProof_4a72c115715ea22a81d0bf65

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

theorem _root_.Prove2MeSourceProof.h_22fb843324868ca236b7fdcb {α δ : Type*} [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α]
    [LinearOrder α] [OrderTopology α] [SecondCountableTopology α]
    {mδ : MeasurableSpace δ} {μ : Measure δ}
    {f : δ → α} (hf : ∀ x, NullMeasurableSet (f ⁻¹' Set.Iio x) μ) : NullMeasurable f μ := by
  convert _root_.Prove2MeSourceProof.h_4a72c115715ea22a81d0bf65 (α := δ) _
  · exact BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Iio _)
  · rintro _ ⟨x, rfl⟩; exact hf x
variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

section Debut

section Inequalities

variable [ConditionallyCompleteLinearOrder ι] {E : Set (ι × Ω)} {n t : ι} {ω : Ω}

end Inequalities

-- TODO: change the name to reflect the `IsStronglyProgressive` new name

end Debut

section HittingTime

end HittingTime

end MeasureTheory


