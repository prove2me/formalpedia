-- Prove2me | Definitions.hex_7a.hex_9e.Def_SourceProof_7bf666eeebe77f7a24d7d369
-- name    : SourceProof_7bf666eeebe77f7a24d7d369
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:57:32.087471+00:00
-- url     : https://prove2.me/theorems/7a9e4efb-2b60-4561-9e73-ed4c000a646d
-- title:
--   Source proof: is Capacitable
-- statement:
--   This module preserves the source proof of is Capacitable in the Capacity development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Choquet/Capacity.lean#L209-L220

import Definitions.hex_79.hex_0c.Def_BrownianMotion_Choquet_AnalyticSet_F000
import Definitions.hex_3d.hex_77.Def_SourceProof_76e9a5bb456d4f286854c087
import Definitions.hex_64.hex_2e.Def_SourceProof_9e2b6c4788ea4845bf8a0153
import Definitions.hex_72.hex_84.Def_SourceProof_dfc0f4dbee119e8f538875d0
import Definitions.hex_21.hex_81.Def_SourceProof_ebcebea3907c1f96f9c53029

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

namespace IsPavingAnalyticFor

theorem _root_.Prove2MeSourceProof.h_7bf666eeebe77f7a24d7d369 (hp_empty : ∅ ∈ p) (hp_inter : InfClosed p)
    (hp_union : SupClosed p) (hs : IsPavingAnalyticFor p 𝓚 s) :
    IsCapacitable m s := by
  obtain ⟨q, hq, A, hA, rfl⟩ := hs
  -- replace `q` by `infClosure q`, so that the paving `p × q` is closed under intersections
  refine _root_.Prove2MeSourceProof.h_9e2b6c4788ea4845bf8a0153 hp_empty hp_inter hp_union m infClosed_infClosure (_root_.Prove2MeSourceProof.h_dfc0f4dbee119e8f538875d0 (hS := hq)) ?_
  refine _root_.Prove2MeSourceProof.h_ebcebea3907c1f96f9c53029 _ ?_ ?_ ?_
  · exact InfClosed.supClosure ((_root_.Prove2MeSourceProof.h_76e9a5bb456d4f286854c087 (hp_inter := hp_inter)) infClosed_infClosure)
  · exact fun s hs t ht ↦ supClosed_supClosure hs ht
  · exact countableInfClosure_mono (countableSupClosure_mono
      ((Set.image2_subset_left subset_infClosure).trans subset_supClosure)) hA
end IsPavingAnalyticFor

end MeasureTheory


