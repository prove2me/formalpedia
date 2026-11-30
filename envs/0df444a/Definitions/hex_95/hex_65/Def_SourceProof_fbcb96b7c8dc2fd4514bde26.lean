-- Prove2me | Definitions.hex_95.hex_65.Def_SourceProof_fbcb96b7c8dc2fd4514bde26
-- name    : SourceProof_fbcb96b7c8dc2fd4514bde26
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:28:47.403041+00:00
-- url     : https://prove2.me/theorems/9565c358-3b0b-5fd1-94f3-51a08207fa5b
-- title:
--   Source proof: of absolutely Continuous
-- statement:
--   This module preserves the source proof of of absolutely Continuous in the Predictable development.
-- source:
--   https://github.com/leanprover-community/mathlib4/blob/6135ffb78e8bcd3fcc8ec02f3f82ea0b0737358b/Mathlib/Probability/Process/Filtration.lean#L413-L416

import Definitions.hex_18.hex_8b.Def_BrownianMotion_StochasticIntegral_Predictable_F002

/-
Copyright (c) 2025 Kexing Ying. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kexing Ying, Greg Neustroev, Shehzad Hathi
-/

/-!
# Progressively Measurable σ-algebra

This file defines the progressively measurable σ-algebra associated to a filtration, as well as the
notion of predictable processes. We prove that predictable processes are progressively measurable
and adapted. We also give an equivalent characterization of predictability for discrete processes.

## Main definitions

* `Filtration.rightCont`: The right continuation of a filtration.
* `Filtration.Predictable`: The predictable σ-algebra associated to a filtration.
* `Filtration.IsPredictable`: A process is predictable if it is measurable with respect to the
  predictable σ-algebra.

## Main results

* `Filtration.IsPredictable.progMeasurable`: A predictable process is progressively measurable.
* `Filtration.IsPredictable.measurable_succ`: `u` is a discrete predictable process iff
  `u (n + 1)` is `𝓕 n`-measurable and `u 0` is `𝓕 0`-measurable.
* `MeasureTheory.StronglyAdapted.isPredictable_of_leftContinuous`: A left-continuous adapted
  process is predictable if the index set is `DenselyOrdered`.

## Implementation note

To avoid requiring a `TopologicalSpace` instance on `ι` in the definition of `rightCont`,
we endow `ι` with the order topology `Preorder.topology` inside the definition.
Say you write a statement about `𝓕₊` which does not require a `TopologicalSpace` structure on `ι`,
but you wish to use a statement which requires a topology (such as `rightCont_def`).
Then you can endow `ι` with the order topology by writing
```lean
  letI := Preorder.topology ι
  haveI : OrderTopology ι := ⟨rfl⟩
```

## Notation

* Given a filtration `𝓕`, its right continuation is denoted `𝓕₊` (type `₊` with `;_+`).
-/

@[expose] public section

open Filter Function MeasureTheory Order Set TopologicalSpace

open scoped NNReal ENNReal Topology

namespace MeasureTheory

section IsStronglyPredictable

variable {ι Ω E : Type*} [Preorder ι] [OrderBot ι] [TopologicalSpace E]

end IsStronglyPredictable

variable {ι : Type*} [LinearOrder ι] [OrderBot ι]

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ι mΩ}

variable {β : Type*} {mβ : MeasurableSpace β} [TopologicalSpace β] [PseudoMetrizableSpace β]
variable {X : ι → Ω → β}

/- a 'rounded down' function is predictable -/

variable [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι] [DenselyOrdered ι]

section StoppedProcess

variable [MeasurableSpace ι] [BorelSpace ι] [PseudoMetrizableSpace ι] [AddMonoid β]
  [ContinuousAdd β] {τ : Ω → WithTop ι}

end StoppedProcess

end MeasureTheory

namespace MeasureTheory.Filtration

section BackportFiltrationComplete
variable {ι Ω : Type*} {m : MeasurableSpace Ω}
section IsComplete

variable [Preorder ι] {𝓕 : Filtration ι m} {μ ν : Measure Ω}

namespace IsComplete

theorem _root_.Prove2MeSourceProof.h_fbcb96b7c8dc2fd4514bde26 [𝓕.IsComplete μ] (hμν : μ ≪ ν) : 𝓕.IsComplete ν :=
  ⟨fun _ hs t ↦ MeasureTheory.Filtration.IsComplete.measurableSet_of_null (hμν hs) t⟩
end IsComplete

end IsComplete

end BackportFiltrationComplete

variable {Ω ι : Type*} {m : MeasurableSpace Ω} {E : Type*} [TopologicalSpace E] [PartialOrder ι]

variable {Ω ι : Type*} {m : MeasurableSpace Ω} [LinearOrder ι] [OrderBot ι]

end MeasureTheory.Filtration


