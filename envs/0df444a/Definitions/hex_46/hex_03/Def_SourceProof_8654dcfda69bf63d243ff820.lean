-- Prove2me | Definitions.hex_46.hex_03.Def_SourceProof_8654dcfda69bf63d243ff820
-- name    : SourceProof_8654dcfda69bf63d243ff820
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T00:56:07.441069+00:00
-- url     : https://prove2.me/theorems/46033c5f-2def-5325-8fe6-3151f66a5b16
-- title:
--   Source proof: measurable pair indicator Process
-- statement:
--   This module preserves the source proof of measurable pair indicator Process in the Limit Modification development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Continuity/LimitModification.lean#L118-L141

import Definitions.hex_19.hex_9e.Def_SourceProof_f011298829b01d4d413ab36f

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

theorem _root_.Prove2MeSourceProof.h_8654dcfda69bf63d243ff820 {T₁ T₂ : Type*}
    [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] {X₁ : T₁ → Ω → E} {X₂ : T₂ → Ω → E}
    (hX₁ : ∀ t, Measurable (X₁ t)) (hX₂ : ∀ t, Measurable (X₂ t))
    (hX₁₂ : ∀ i j, Measurable[_, borel (E × E)] fun ω ↦ (X₁ i ω, X₂ j ω))
    {A₁ A₂ : Set Ω} (hA₁ : MeasurableSet A₁) (hA₂ : MeasurableSet A₂) (s : T₁) (t : T₂) :
    Measurable[_, borel (E × E)]
      (fun ω ↦ (indicatorProcess X₁ A₁ s ω, indicatorProcess X₂ A₂ t ω)) := by
  classical
  borelize (E × E)
  have h_eq : (fun ω ↦ (ProbabilityTheory.indicatorProcess X₁ A₁ s ω, ProbabilityTheory.indicatorProcess X₂ A₂ t ω)) =
      fun ω ↦ if ω ∈ A₁ then if ω ∈ A₂ then (X₁ s ω, X₂ t ω) else (X₁ s ω, hE.some)
        else if ω ∈ A₂ then (hE.some, X₂ t ω) else (hE.some, hE.some) := by
    ext ω <;> by_cases hω₁ : ω ∈ A₁ <;> by_cases hω₂ : ω ∈ A₂ <;> simp [hω₁, hω₂]
  rw [h_eq]
  refine Measurable.ite hA₁ ?_ ?_
  · refine Measurable.ite hA₂ (hX₁₂ s t) ?_
    change Measurable ((fun x : E ↦ (x, hE.some)) ∘ X₁ s)
    refine Measurable.comp ?_ (hX₁ _)
    fun_prop
  · refine Measurable.ite hA₂ ?_ measurable_const
    change Measurable ((fun x : E ↦ (hE.some, x)) ∘ X₂ t)
    refine Measurable.comp ?_ (hX₂ _)
    clear hX₁₂
    fun_prop
end IndicatorProcess

variable [PseudoEMetricSpace E] [hE : Nonempty E]
  [TopologicalSpace T] [SecondCountableTopology T]

end ProbabilityTheory


