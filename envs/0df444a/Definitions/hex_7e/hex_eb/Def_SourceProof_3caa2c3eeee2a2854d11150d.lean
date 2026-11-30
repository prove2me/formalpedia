-- Prove2me | Definitions.hex_7e.hex_eb.Def_SourceProof_3caa2c3eeee2a2854d11150d
-- name    : SourceProof_3caa2c3eeee2a2854d11150d
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T02:07:34.998812+00:00
-- url     : https://prove2.me/theorems/7eeb8c78-0c20-42b5-b38a-d391519782fa
-- title:
--   Source proof: debut mem of is Closed
-- statement:
--   This module preserves the source proof of debut mem of is Closed in the Debut development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Choquet/Debut.lean#L174-L191

import Definitions.hex_62.hex_79.Def_SourceProof_091a8bfe3985bbe32aaccaca
import Definitions.hex_5b.hex_58.Def_SourceProof_9c4df7ad4dd803b8a7ad730f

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

theorem _root_.Prove2MeSourceProof.h_3caa2c3eeee2a2854d11150d {𝓧 ι : Type*} [TopologicalSpace ι] [ConditionallyCompleteLinearOrder ι]
    [OrderTopology ι] [FirstCountableTopology ι]
    {s : Set (ι × 𝓧)} {ω : 𝓧} {n : ι}
    (hs : IsClosed {t | n ≤ t ∧ (t, ω) ∈ s}) (hω : debut s n ω ≠ ⊤) :
    ((debut s n ω).untopA, ω) ∈ s := by
  obtain ⟨t₀, ht₀⟩ : ∃ t ≥ n, (t, ω) ∈ s := _root_.Prove2MeSourceProof.h_091a8bfe3985bbe32aaccaca.mp hω
  obtain ⟨u, _, hu_tendso, hu_mem⟩ : ∃ u : ℕ → ι, Antitone u ∧
      Tendsto u atTop (𝓝 ((MeasureTheory.debut s n ω).untopA)) ∧ (∀ i, n ≤ u i ∧ (u i, ω) ∈ s) := by
    simp only [_root_.Prove2MeSourceProof.h_9c4df7ad4dd803b8a7ad730f, ge_iff_le]
    rw [if_pos (_root_.Prove2MeSourceProof.h_091a8bfe3985bbe32aaccaca.mp hω)]
    have : ((sInf {t : ι |  n ≤ t ∧ (t, ω) ∈ s} : ι) : WithTop ι).untopA =
        sInf {t | n ≤ t ∧ (t, ω) ∈ s} := by
      rw [WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
    rw [this]
    exact exists_seq_tendsto_sInf (S := {t | n ≤ t ∧ (t, ω) ∈ s}) (_root_.Prove2MeSourceProof.h_091a8bfe3985bbe32aaccaca.mp hω)
      ⟨n, mem_lowerBounds.mpr (by grind)⟩
  suffices (MeasureTheory.debut s n ω).untopA ∈ {t | n ≤ t ∧ (t, ω) ∈ s} from this.2
  exact IsClosed.mem_of_tendsto (f := u) hs hu_tendso (.of_forall hu_mem)
-- TODO: change the name to reflect the `IsStronglyProgressive` new name

end Debut

section HittingTime

end HittingTime

end MeasureTheory


