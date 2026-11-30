-- Prove2me | Definitions.hex_83.hex_e1.Def_SourceProof_4474de6754d69f5f03205600
-- name    : SourceProof_4474de6754d69f5f03205600
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:56:44.577052+00:00
-- url     : https://prove2.me/theorems/83e1b3b5-3d70-5a35-9dd3-1107f2a1286e
-- title:
--   Source proof: is Localizing Sequence bi Inf
-- statement:
--   This module preserves the source proof of is Localizing Sequence bi Inf in the Localizing Sequence development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/LocalizingSequence.lean#L41-L54

import Definitions.hex_a6.hex_8e.Def_BrownianMotion_StochasticIntegral_Predictable_F001
import Definitions.hex_59.hex_13.Def_BrownianMotion_StochasticIntegral_Predictable_F003
import Definitions.hex_31.hex_fb.Def_BrownianMotion_StochasticIntegral_Predictable_F004
import Definitions.hex_35.hex_8d.Def_SourceProof_98073f2be88767ff1b08b2b0
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Probability.Process.LocalProperty
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.LeftRightLim

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne, Kexing Ying
-/

/-! # Localizing sequences of stopping times

-/

@[expose] public section

open MeasureTheory Filter Filtration
open scoped ENNReal Topology

namespace ProbabilityTheory

variable {ι Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

section LinearOrder

variable [LinearOrder ι] {𝓕 : Filtration ι mΩ} {X : ι → Ω → E} {p q : (ι → Ω → E) → Prop}

end LinearOrder

section ConditionallyCompleteLinearOrderBot

/-! The lemmas of this section with a name ending in `'` are versions of the Mathlib lemmas of the
same name without the hypothesis `DenselyOrdered ι`. They use `IsStoppingTime.biInf'`. -/

variable [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  {𝓕 : Filtration ι mΩ} {X : ι → Ω → E} {p q : (ι → Ω → E) → Prop}

namespace IsPreLocalizingSequence
theorem _root_.Prove2MeSourceProof.h_4474de6754d69f5f03205600 [FirstCountableTopology ι]
    {τ : ℕ → Ω → WithTop ι} [IsRightContinuous 𝓕] (hτ : IsPreLocalizingSequence 𝓕 τ P) :
    IsLocalizingSequence 𝓕 (fun i ω ↦ ⨅ j ≥ i, τ j ω) P where
  isStoppingTime n := _root_.Prove2MeSourceProof.h_98073f2be88767ff1b08b2b0 (Set.to_countable {j | j ≥ n})
    (fun j _ ↦ hτ.isStoppingTime j)
  mono := ae_of_all _ <| fun ω n m hnm ↦ biInf_mono fun k hk ↦ hnm.trans hk
  tendsto_top := by
    filter_upwards [hτ.tendsto_top] with ω hω
    replace hω := hω.liminf_eq
    rw [liminf_eq_iSup_iInf_of_nat] at hω
    rw [← hω]
    refine tendsto_atTop_iSup fun n m hnm ↦ ?_
    simp [iInf_le_iff]
    grind
end IsPreLocalizingSequence

section

variable [SecondCountableTopology ι] [IsFiniteMeasure P] [NoMaxOrder ι] [Zero E]

end

end ConditionallyCompleteLinearOrderBot

section cadlag

section LinearOrder

variable [LinearOrder ι] [OrderBot ι] {𝓕 : Filtration ι mΩ} {X : ι → Ω → E} {p : (ι → Ω → E) → Prop}

variable [TopologicalSpace ι] [OrderTopology ι]

end LinearOrder

end cadlag

end ProbabilityTheory


