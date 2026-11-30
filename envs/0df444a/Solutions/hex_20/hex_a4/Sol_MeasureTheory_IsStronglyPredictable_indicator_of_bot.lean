-- Prove2me | solution 1 for MeasureTheory.IsStronglyPredictable.indicator_of_bot
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T18:17:20.676423+00:00
-- url     : https://prove2.me/submissions/43a4e34f-8516-4b08-bfb0-498384b84a8a

import Theorems.hex_65.hex_25.Thm_MeasureTheory_measurableSet_predictable_Iic_prod
import Theorems.hex_94.hex_8c.Thm_MeasureTheory_measurableSet_predictable_univ_prod
import Mathlib.MeasureTheory.Measure.WithDensityFinite
import Mathlib.MeasureTheory.SetSemiring
import Mathlib.Probability.Process.Adapted
import Mathlib.Probability.Process.Filtration
import Mathlib.Probability.Process.Predictable
import Mathlib.Probability.Process.Stopping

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


open Filter Function MeasureTheory Order Set TopologicalSpace

open scoped NNReal ENNReal Topology

open MeasureTheory

section IsStronglyPredictable

variable {ι Ω E : Type*} [Preorder ι] [OrderBot ι] [TopologicalSpace E]

end IsStronglyPredictable

variable {ι : Type*} [LinearOrder ι] [OrderBot ι]

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ι mΩ}


theorem solution {E : Type*} [TopologicalSpace E] [Zero E]
    {X : ι → Ω → E} (hX : IsStronglyPredictable 𝓕 X) {s : Set Ω} (hs : MeasurableSet[𝓕 ⊥] s) :
    IsStronglyPredictable 𝓕 (fun i ↦ s.indicator (X i)) := by
  have h_eq : uncurry (fun i ↦ s.indicator (X i)) = (univ ×ˢ s).indicator (uncurry X) := by
    ext ⟨t, ω⟩
    by_cases hp : ω ∈ s <;> simp [hp]
  rw [IsStronglyPredictable, h_eq]
  exact StronglyMeasurable.indicator hX (measurableSet_predictable_univ_prod hs)
