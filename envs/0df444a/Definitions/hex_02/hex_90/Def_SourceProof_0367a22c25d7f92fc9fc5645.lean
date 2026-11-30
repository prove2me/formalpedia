-- Prove2me | Definitions.hex_02.hex_90.Def_SourceProof_0367a22c25d7f92fc9fc5645
-- name    : SourceProof_0367a22c25d7f92fc9fc5645
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:09:49.235562+00:00
-- url     : https://prove2.me/theorems/02901268-c7aa-49d4-92fa-b3314e8ee095
-- title:
--   Source proof: measurable pair lim Under indicator Process
-- statement:
--   This module preserves the source proof of measurable pair lim Under indicator Process in the Limit Modification development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Continuity/LimitModification.lean#L221-L249

import Definitions.hex_1a.hex_ca.Def_SourceProof_3da9e517147e799610e034e7
import Definitions.hex_8c.hex_ba.Def_SourceProof_4996c5cbc260179acd81970e
import Definitions.hex_46.hex_03.Def_SourceProof_8654dcfda69bf63d243ff820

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

theorem _root_.Prove2MeSourceProof.h_0367a22c25d7f92fc9fc5645
    {T : Type*} [PseudoEMetricSpace T] [SecondCountableTopology T]
    [MeasurableSpace E] [BorelSpace E]
    {X X' : T → Ω → E}
    (hX : ∀ t, Measurable (X t)) (hX' : ∀ t, Measurable (X' t))
    (hX_pair : ∀ i j, Measurable[_, borel (E × E)] fun ω ↦ (X i ω, X' j ω))
    {A₁ A₂ : Set Ω} (hA₁ : MeasurableSet A₁) (hA₂ : MeasurableSet A₂)
    (s t : T)
    (h_tendsto₁ : ∀ ω ∈ A₁, ∃ c, Tendsto (fun t' : denseCountable T ↦ X t' ω)
      (comap Subtype.val (𝓝 s)) (𝓝 c))
    (h_tendsto₂ : ∀ ω ∈ A₂, ∃ c, Tendsto (fun t' : denseCountable T ↦ X' t' ω)
      (comap Subtype.val (𝓝 t)) (𝓝 c)) :
    Measurable[_, borel (E × E)] fun ω ↦
      (limUnder (comap Subtype.val (𝓝 s)) fun t' : denseCountable T ↦ indicatorProcess X A₁ t' ω,
        limUnder (comap Subtype.val (𝓝 t))
          fun t' : denseCountable T ↦ indicatorProcess X' A₂ t' ω) := by
  refine _root_.Prove2MeSourceProof.h_3da9e517147e799610e034e7 _root_.Prove2MeSourceProof.h_4996c5cbc260179acd81970e ?_ _ _ ?_ ?_
    (X₁ := ProbabilityTheory.indicatorProcess X A₁)
  · exact fun i j ↦ _root_.Prove2MeSourceProof.h_8654dcfda69bf63d243ff820 hX hX' hX_pair hA₁ hA₂ i j
  · intro ω
    by_cases hω : ω ∈ A₁
    · simpa [hω, ProbabilityTheory.indicatorProcess] using h_tendsto₁ ω hω
    · simp only [ProbabilityTheory.indicatorProcess, hω, ↓reduceIte]
      exact ⟨hE.some, tendsto_const_nhds⟩
  · intro ω
    by_cases hω : ω ∈ A₂
    · simpa [hω, ProbabilityTheory.indicatorProcess] using h_tendsto₂ ω hω
    · simp only [ProbabilityTheory.indicatorProcess, hω, ↓reduceIte]
      exact ⟨hE.some, tendsto_const_nhds⟩
end ProbabilityTheory


