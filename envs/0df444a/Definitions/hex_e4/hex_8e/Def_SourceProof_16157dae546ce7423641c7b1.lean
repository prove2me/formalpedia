-- Prove2me | Definitions.hex_e4.hex_8e.Def_SourceProof_16157dae546ce7423641c7b1
-- name    : SourceProof_16157dae546ce7423641c7b1
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:34:28.856189+00:00
-- url     : https://prove2.me/theorems/e48e294e-134d-4777-95a0-fe6a26dc7acb
-- title:
--   Source proof: fst image mem countable Inf Closure
-- statement:
--   This module preserves the source proof of fst image mem countable Inf Closure in the Capacity development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Choquet/Capacity.lean#L182-L195

import Definitions.hex_ff.hex_bb.Def_BrownianMotion_Choquet_Capacity_F000
import Definitions.hex_7f.hex_f9.Def_SourceProof_042912100f9f839e31347edb
import Definitions.hex_3d.hex_77.Def_SourceProof_76e9a5bb456d4f286854c087
import Definitions.hex_06.hex_8b.Def_SourceProof_ba872cd9546b4617c9d4d03a
import Definitions.hex_80.hex_d6.Def_SourceProof_caf1397a997f76eccd43a681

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


theorem _root_.Prove2MeSourceProof.h_16157dae546ce7423641c7b1 {s : Set (𝓧 × 𝓚)}
    (hp_empty : ∅ ∈ p) (hp_inter : InfClosed p) (hp_union : SupClosed p)
    (hq_inter : InfClosed q) (hq : IsCompactSystem q)
    (hs : s ∈ countableInfClosure (supClosure (Set.image2 (· ×ˢ ·) p q))) :
    Prod.fst '' s ∈ countableInfClosure p := by
  rw [(_root_.Prove2MeSourceProof.h_caf1397a997f76eccd43a681 (hS := ((_root_.Prove2MeSourceProof.h_76e9a5bb456d4f286854c087 (hp_inter := hp_inter)) hq_inter).supClosure))] at hs
  obtain ⟨A, hA, hA_anti, rfl⟩ := hs
  rw [Set.iInf_eq_iInter, (_root_.Prove2MeSourceProof.h_ba872cd9546b4617c9d4d03a (hq := hq)) hA_anti hA,
    mem_countableInfClosure_iff_iInf]
  exact ⟨fun n ↦ Prod.fst '' A n,
    fun n ↦ _root_.Prove2MeSourceProof.h_042912100f9f839e31347edb hp_empty hp_union (hA n), rfl⟩
end MeasureTheory


