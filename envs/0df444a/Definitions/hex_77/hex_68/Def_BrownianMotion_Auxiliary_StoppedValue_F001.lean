-- Prove2me | Definitions.hex_77.hex_68.Def_BrownianMotion_Auxiliary_StoppedValue_F001
-- name    : BrownianMotion_Auxiliary_StoppedValue_F001
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T02:03:21.008872+00:00
-- url     : https://prove2.me/theorems/7768b1ca-ca29-55c3-9ea7-b07496a6d60a
-- title:
--   BrownianMotion definitions: Stopped Value
-- statement:
--   This module preserves the definitions and supporting declarations in the Stopped Value development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/StoppedValue.lean#L95-L113

import Definitions.hex_54.hex_a8.Def_BrownianMotion_Auxiliary_StronglyMeasurablePath_F000
import Definitions.hex_ce.hex_1d.Def_BrownianMotion_P2MCompat_Mathlib_Probability_Process_LimitProcess_F001
import Definitions.hex_e6.hex_d3.Def_BrownianMotion_P2MCompat_Mathlib_Probability_Process_LimitProcess_F002
import Definitions.hex_9f.hex_a1.Def_BrownianMotion_P2MCompat_Mathlib_Probability_Process_LimitProcess_F004
import Mathlib.Probability.Process.Stopping

/-
Copyright (c) 2026 Etienne Marion. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Etienne Marion
-/

/-!

# Stopped value of a stochastic process

In mathlib, given a stochastic process `X : ι → Ω → E` and `τ : Ω → WithTop ι` a stopping time,
we define `stoppedValue X τ ω` as `X (τ ω)` if `τ ω ≠ ⊤`, and an arbitrary value otherwise.
This is not well suited in a number of context where `X` converges almost surely at infinity,
and we would expect the stopped value to be equal to the limit random variable when `τ ω = ⊤`
(this is for example true if `X` is a uniformly integrable martingale).

This limit process is always defined in mathlib as `𝓕.limitProcess X P`, with a default value
when it does not make sense. In this file we define `𝓕.stoppedValue' X τ P ω` to be equal
to `X (τ ω)` if `τ ω ≠ ⊤`, and `𝓕.limitProcess X P ω` otherwise.

-/

public section

open MeasureTheory

namespace MeasureTheory

variable {ι Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {X Y : ι → Ω → E} {τ : Ω → WithTop ι} {ω : Ω} {t : ι}

namespace Filtration

section Def

/-! ### Definition of the stopped value -/

variable [TopologicalSpace E] [Zero E] [Preorder ι] {𝓕 : Filtration ι mΩ}

end Def

end Filtration

section Measurability

/-! ### Strong measurability of the stopped value with respect to the stopped sigma-algebra -/

variable [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι]
  {𝓕 : Filtration ι mΩ} [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E]

private lemma IsStoppingTime.stronglyMeasurable_limitProcess_indicator_eq_top
    [Zero E] (hτ : IsStoppingTime 𝓕 τ) :
    StronglyMeasurable[hτ.measurableSpace] ({ω | τ ω = ⊤}.indicator (𝓕.limitProcess X P)) := by
  borelize E
  rw [stronglyMeasurable_iff_measurable_separable]
  refine ⟨fun s hs ↦ (hτ.measurableSet _).2 ⟨?_, fun t ↦ ?_⟩,
    (𝓕.stronglyMeasurable_limit_process'.indicator hτ.measurableSet_eq_top).isSeparable_range⟩
  · exact hs.preimage (𝓕.stronglyMeasurable_limitProcess.measurable.indicator
      hτ.measurableSet_eq_top')
  have : MeasurableSet[𝓕 t] ({ω | 0 ∈ s} ∩ {ω | τ ω ≤ t}) := by
    by_cases h : 0 ∈ s
    · simpa [h] using hτ t
    · simp [h]
  convert this using 1
  ext ω
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, and_congr_left_iff]
  intro h
  have : τ ω ≠ ⊤ := ne_top_of_le_ne_top (by simp) h
  simp [Set.indicator, this]
variable [MeasurableSpace ι] [BorelSpace ι]

end Measurability

end MeasureTheory


