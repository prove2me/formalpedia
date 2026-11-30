-- Prove2me | Definitions.hex_7b.hex_d3.Def_SourceProof_bdb55f05753b978e089c8627
-- name    : SourceProof_bdb55f05753b978e089c8627
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T02:01:02.251442+00:00
-- url     : https://prove2.me/theorems/7bd34748-2d4c-4f78-923d-9693af699568
-- title:
--   Source proof: is Capacitable
-- statement:
--   This module preserves the source proof of is Capacitable in the Capacity development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Choquet/Capacity.lean#L222-L229

import Definitions.hex_79.hex_0c.Def_BrownianMotion_Choquet_AnalyticSet_F000
import Definitions.hex_bd.hex_5a.Def_BrownianMotion_Choquet_Capacity_F003
import Definitions.hex_7a.hex_9e.Def_SourceProof_7bf666eeebe77f7a24d7d369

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

namespace IsPavingAnalytic

theorem _root_.Prove2MeSourceProof.h_bdb55f05753b978e089c8627 (hp_empty : ∅ ∈ p) (hp_inter : InfClosed p)
    (hp_union : SupClosed p) (hs : IsPavingAnalytic p s) :
    IsCapacitable m s := by
  obtain ⟨𝓚, hs𝓚⟩ := hs
  exact (fun p2mMethodArg0 p2mMethodArg1 p2mMethodArg2 => _root_.Prove2MeSourceProof.h_7bf666eeebe77f7a24d7d369 p2mMethodArg0 p2mMethodArg1 p2mMethodArg2 hs𝓚) hp_empty hp_inter hp_union
end IsPavingAnalytic

end MeasureTheory


