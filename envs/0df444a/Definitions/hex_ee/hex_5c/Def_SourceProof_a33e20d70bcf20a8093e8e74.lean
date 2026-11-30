-- Prove2me | Definitions.hex_ee.hex_5c.Def_SourceProof_a33e20d70bcf20a8093e8e74
-- name    : SourceProof_a33e20d70bcf20a8093e8e74
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T02:22:32.202921+00:00
-- url     : https://prove2.me/theorems/ee5c7a3a-4565-45eb-8a40-a04cc975e894
-- title:
--   Source proof: null Measurable Set snd
-- statement:
--   This module preserves the source proof of null Measurable Set snd in the Capacity development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Choquet/Capacity.lean#L301-L311

import Definitions.hex_33.hex_4a.Def_SourceProof_81911ac19e27b07398927fc5
import Definitions.hex_52.hex_f6.Def_SourceProof_8dccbaa54cf9f50d0f1ca118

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

theorem _root_.Prove2MeSourceProof.h_a33e20d70bcf20a8093e8e74 {ι : Type*} [LinearOrder ι]
    [TopologicalSpace ι] [SecondCountableTopology ι] [OrderTopology ι] [CompactIccSpace ι]
    {mι : MeasurableSpace ι} [BorelSpace ι]
    {m𝓧 : MeasurableSpace 𝓧} {s : Set (ι × 𝓧)}
    (hs : IsPavingAnalytic {t | MeasurableSet t} s) (μ : Measure 𝓧) [SFinite μ] :
    NullMeasurableSet (Prod.snd '' s) μ := by
  have h_eq : Prod.snd '' s = Prod.fst '' (Prod.swap '' s) := by rw [Set.image_image]; rfl
  rw [h_eq]
  exact (_root_.Prove2MeSourceProof.h_8dccbaa54cf9f50d0f1ca118 (hs := (_root_.Prove2MeSourceProof.h_81911ac19e27b07398927fc5 (hs := hs)))) μ
end IsPavingAnalytic

end MeasureTheory


