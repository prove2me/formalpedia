-- Prove2me | Definitions.hex_f9.hex_ed.Def_SourceProof_6de5881474f4bde36f7bedb6
-- name    : SourceProof_6de5881474f4bde36f7bedb6
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T00:31:59.08017+00:00
-- url     : https://prove2.me/theorems/f9ed4866-b179-5ef2-8071-dc00d6b10a29
-- title:
--   Source proof: edist lim Under prod eq zero
-- statement:
--   This module preserves the source proof of edist lim Under prod eq zero in the Limit Modification development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Continuity/LimitModification.lean#L68-L87

import Definitions.hex_4c.hex_6a.Def_BrownianMotion_Auxiliary_DenseCountable_F000_BM8fd8dc52
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic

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

theorem _root_.Prove2MeSourceProof.h_6de5881474f4bde36f7bedb6 {α β E : Type*} [PseudoEMetricSpace E] [Nonempty E]
    {l₁ : Filter α} {l₂ : Filter β}
    [l₁.NeBot] [l₂.NeBot]
    {f : α → E} {g : β → E} (hf : ∃ c, Tendsto f l₁ (𝓝 c)) (hg : ∃ c, Tendsto g l₂ (𝓝 c)) :
    edist (limUnder (l₁ ×ˢ l₂) fun p : α × β ↦ (f p.1, g p.2))
      (limUnder l₁ f, limUnder l₂ g) = 0 := by
  have h_prod : ∃ c, Tendsto (fun p : α × β ↦ (f p.1, g p.2)) (l₁ ×ˢ l₂) (𝓝 c) := by
    obtain ⟨c₀, h₀⟩ := hf
    obtain ⟨c₁, h₁⟩ := hg
    use (c₀, c₁)
    rw [nhds_prod_eq]
    apply Filter.Tendsto.prodMk
    · exact h₀.comp tendsto_fst
    · exact h₁.comp tendsto_snd
  rw [← EMetric.inseparable_iff]
  refine tendsto_nhds_unique_inseparable (f := fun p : α × β ↦ (f p.1, g p.2)) (l := l₁ ×ˢ l₂) ?_ ?_
  · exact tendsto_nhds_limUnder h_prod
  · refine Tendsto.prodMk_nhds ?_ ?_
    · exact (tendsto_nhds_limUnder hf).comp tendsto_fst
    · exact (tendsto_nhds_limUnder hg).comp tendsto_snd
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

end ProbabilityTheory


