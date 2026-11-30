-- Prove2me | Definitions.hex_82.hex_88.Def_SourceProof_dfed2a2c41cef06acf5bb665_BM8fd8dc52
-- name    : SourceProof_dfed2a2c41cef06acf5bb665_BM8fd8dc52
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:28:59.545038+00:00
-- url     : https://prove2.me/theorems/8288d4b0-0668-4385-a554-fa73baa999e4
-- title:
--   Source proof: measurable
-- statement:
--   This module preserves the source proof of measurable in the Limit Modification development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Continuity/LimitModification.lean#L171-L186

import Definitions.hex_da.hex_1b.Def_BrownianMotion_Continuity_LimitModification_F001_BM8fd8dc52
import Definitions.hex_ed.hex_6c.Def_SourceProof_a17fcbf1b16fb1d4c0229fe3
import Definitions.hex_a4.hex_d7.Def_SourceProof_f84bcff81c971d2453944477

/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
#

-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

section aux

end aux

namespace ProbabilityTheory

variable {T Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {X : T → Ω → E} {c : ℝ≥0∞}
  {U : Set T}

section IndicatorProcess

variable {A : Set Ω} [hE : Nonempty E]

end IndicatorProcess

variable [PseudoEMetricSpace E] [hE : Nonempty E]
  [TopologicalSpace T] [SecondCountableTopology T]

namespace IsLimitOfIndicator
theorem _root_.Prove2MeSourceProof.h_dfed2a2c41cef06acf5bb665 [MeasurableSpace E] [BorelSpace E] {Y X : T → Ω → E}
    (hX : ∀ t, Measurable (X t)) (hY : IsLimitOfIndicator Y X P U) (t : T) :
    Measurable (Y t) := by
  obtain ⟨A, hA, hA_ae, hY_tendsto, hYU, hYUc⟩ := hY
  change Measurable (fun ω ↦ Y t ω)
  by_cases htU : t ∈ U
  · specialize hYU t htU
    refine _root_.Prove2MeSourceProof.h_f84bcff81c971d2453944477 ?_ hYU
    refine _root_.Prove2MeSourceProof.h_a17fcbf1b16fb1d4c0229fe3
      (f := fun (t' : denseCountable T) ω ↦ ProbabilityTheory.indicatorProcess X A t' ω) (fun ω ↦ ?_) (fun t' ↦ ?_)
    · by_cases hω : ω ∈ A
      · simpa [hω, ProbabilityTheory.indicatorProcess] using hY_tendsto t htU ω hω
      · simp only [ProbabilityTheory.indicatorProcess, hω, ↓reduceIte]
        exact ⟨hE.some, tendsto_const_nhds⟩
    · exact Measurable.ite hA (hX t') measurable_const
  · exact _root_.Prove2MeSourceProof.h_f84bcff81c971d2453944477 (X := fun _ ↦ hE.some) measurable_const (hYUc t htU)
end IsLimitOfIndicator

end ProbabilityTheory


