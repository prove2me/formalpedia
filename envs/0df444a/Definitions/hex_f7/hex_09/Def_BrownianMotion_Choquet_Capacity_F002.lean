-- Prove2me | Definitions.hex_f7.hex_09.Def_BrownianMotion_Choquet_Capacity_F002
-- name    : BrownianMotion_Choquet_Capacity_F002
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T00:56:05.86322+00:00
-- url     : https://prove2.me/theorems/f709bd1a-d263-5749-adf0-38c386d499d4
-- title:
--   BrownianMotion definitions: Capacity
-- statement:
--   This module preserves the definitions and supporting declarations in the Capacity development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Choquet/Capacity.lean#L99-L113

import Definitions.hex_ff.hex_bb.Def_BrownianMotion_Choquet_Capacity_F000
import Definitions.hex_7f.hex_f9.Def_SourceProof_042912100f9f839e31347edb
import Definitions.hex_57.hex_e7.Def_SourceProof_064801c839953db404bab0e4
import Definitions.hex_76.hex_9b.Def_SourceProof_084570060323d72008c0a2cf
import Definitions.hex_32.hex_fd.Def_SourceProof_7ff606306e5df9345061442c
import Definitions.hex_06.hex_8b.Def_SourceProof_ba872cd9546b4617c9d4d03a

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

/-- The capacity obtained by composition of a capacity with the projection `Prod.fst`, for the
paving of finite unions of products `A ×ˢ K` with `A ∈ p` and `K` in a compact system `q`.
See Theorem A.5.8 (ii) of [bichteler2002stochastic] and Theorem 1.35 of [he2019semimartingale]. -/
def Capacity.compFst (hp_empty : ∅ ∈ p) (hp_union : SupClosed p)
    (m : Capacity p) (hq : IsCompactSystem q) :
    Capacity (supClosure (Set.image2 (· ×ˢ ·) p q)) where
  capacityOf s := m (Prod.fst '' s)
  mono' s t hst := (_root_.Prove2MeSourceProof.h_064801c839953db404bab0e4 (m := m)) (Set.image_mono hst)
  capacityOf_iUnion f hf := by
    simp only [Set.image_iUnion]
    exact _root_.Prove2MeSourceProof.h_7ff606306e5df9345061442c fun i j hij ↦ Set.image_mono (hf hij)
  capacityOf_iInter f hf hp := by
    rw [(_root_.Prove2MeSourceProof.h_ba872cd9546b4617c9d4d03a (hq := hq)) hf hp]
    exact _root_.Prove2MeSourceProof.h_084570060323d72008c0a2cf (fun n m hnm ↦ Set.image_mono (hf hnm))
      fun n ↦ _root_.Prove2MeSourceProof.h_042912100f9f839e31347edb hp_empty hp_union (hp n)
end MeasureTheory


