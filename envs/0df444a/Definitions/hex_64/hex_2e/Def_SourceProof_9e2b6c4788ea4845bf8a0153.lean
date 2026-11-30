-- Prove2me | Definitions.hex_64.hex_2e.Def_SourceProof_9e2b6c4788ea4845bf8a0153
-- name    : SourceProof_9e2b6c4788ea4845bf8a0153
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:53:16.676897+00:00
-- url     : https://prove2.me/theorems/642eb9bb-b71c-4222-b1aa-1b784a3dbabf
-- title:
--   Source proof: fst
-- statement:
--   This module preserves the source proof of fst in the Capacity development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Choquet/Capacity.lean#L197-L207

import Definitions.hex_f7.hex_09.Def_BrownianMotion_Choquet_Capacity_F002
import Definitions.hex_bd.hex_5a.Def_BrownianMotion_Choquet_Capacity_F003
import Definitions.hex_e4.hex_8e.Def_SourceProof_16157dae546ce7423641c7b1

/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
# Choquet capacities and the capacitability theorem

A capacity for a paving `p` is a monotone set function `m : Set 𝓧 → ℝ≥0∞` that is continuous along
increasing sequences of sets, and along decreasing sequences of sets of `p`. A set `s` is
capacitable if `m s` is the supremum of `m t` over the sets `t ⊆ s` that are countable intersections
of sets of `p`.

## Main definitions

* `MeasureTheory.Capacity p`: capacities for the paving `p`.
* `MeasureTheory.Measure.capacity`: the capacity defined by a finite measure.
* `MeasureTheory.Capacity.compFst`: the composition of a capacity with the projection `Prod.fst`.
* `MeasureTheory.IsCapacitable m s`: the set `s` is capacitable for the capacity `m`.

## Main statements

* `MeasureTheory.IsPavingAnalytic.isCapacitable`: **Choquet's capacitability theorem**. If the
  paving `p` contains `∅` and is closed under binary unions and intersections, then every analytic
  set for `p` is capacitable for every capacity for `p`.
* `MeasureTheory.IsPavingAnalytic.nullMeasurableSet`: a set that is analytic for the paving of
  measurable sets is null-measurable for every s-finite measure.
* `MeasurableSet.nullMeasurableSet_fst`: **measurable projection theorem**. The projection of a
  measurable set of `𝓧 × 𝓨`, with `𝓨` a standard Borel space, is null-measurable for every
  s-finite measure on `𝓧`.

## References

* [K. Bichteler, *Stochastic integration with jumps*][bichteler2002stochastic]
* [S. He, J. Wang and J. Yan, *Semimartingale theory and stochastic calculus*][he2019semimartingale]
-/

@[expose] public section

open Filter
open scoped ENNReal NNReal Topology

variable {𝓧 𝓚 : Type*} {p : Set (Set 𝓧)} {q : Set (Set 𝓚)}
  {s t : Set 𝓧} {f : ℕ → Set 𝓧}

namespace MeasureTheory

variable {m : Capacity p}

namespace Capacity

end Capacity

namespace IsCapacitable

theorem _root_.Prove2MeSourceProof.h_9e2b6c4788ea4845bf8a0153 (hp_empty : ∅ ∈ p) (hp_inter : InfClosed p) (hp_union : SupClosed p)
    (m : Capacity p) (hq_inter : InfClosed q) (hq : IsCompactSystem q)
    {s : Set (𝓧 × 𝓚)} (hs : IsCapacitable (m.compFst hp_empty hp_union hq) s) :
    IsCapacitable m (Prod.fst '' s) := by
  intro a ha
  obtain ⟨t, ht_mem, ht_subset, ht_le⟩ := hs a ha
  exact ⟨Prod.fst '' t,
    _root_.Prove2MeSourceProof.h_16157dae546ce7423641c7b1 hp_empty hp_inter hp_union hq_inter hq ht_mem,
    Set.image_mono ht_subset, ht_le⟩
end IsCapacitable

end MeasureTheory


