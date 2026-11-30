-- Prove2me | Definitions.hex_48.hex_6f.Def_SourceProof_de6bcf14222a18a1a82ff342
-- name    : SourceProof_de6bcf14222a18a1a82ff342
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T02:05:17.631045+00:00
-- url     : https://prove2.me/theorems/486fd018-88e6-5d16-bf2e-6224de5115f2
-- title:
--   Source proof: null Measurable Set
-- statement:
--   This module preserves the source proof of null Measurable Set in the Capacity development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Choquet/Capacity.lean#L271-L280

import Definitions.hex_f8.hex_82.Def_BrownianMotion_Choquet_Capacity_F001
import Definitions.hex_ef.hex_a2.Def_SourceProof_3353548746d550bf7cc7bf21
import Definitions.hex_3e.hex_c0.Def_SourceProof_574371c0eb245741652bd3dc
import Definitions.hex_7b.hex_d3.Def_SourceProof_bdb55f05753b978e089c8627
import Definitions.hex_10.hex_dc.Def_SourceProof_c7155d768e344a54dcf4e26b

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

theorem _root_.Prove2MeSourceProof.h_de6bcf14222a18a1a82ff342 {m𝓧 : MeasurableSpace 𝓧}
    (hs : IsPavingAnalytic {t | MeasurableSet t} s) (μ : Measure 𝓧) [SFinite μ] :
    NullMeasurableSet s μ := by
  -- reduce to the finite measure `μ.toFinite`, which has the same null sets as `μ`
  refine NullMeasurableSet.mono_ac ?_ (absolutelyContinuous_toFinite μ)
  rw [← (_root_.Prove2MeSourceProof.h_574371c0eb245741652bd3dc (μ := μ.toFinite))]
  exact _root_.Prove2MeSourceProof.h_bdb55f05753b978e089c8627 (p := {t : Set 𝓧 | MeasurableSet t}) MeasurableSet.empty
    _root_.Prove2MeSourceProof.h_c7155d768e344a54dcf4e26b _root_.Prove2MeSourceProof.h_3353548746d550bf7cc7bf21 hs
end IsPavingAnalytic

end MeasureTheory


