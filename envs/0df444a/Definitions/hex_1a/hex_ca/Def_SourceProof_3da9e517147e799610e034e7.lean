-- Prove2me | Definitions.hex_1a.hex_ca.Def_SourceProof_3da9e517147e799610e034e7
-- name    : SourceProof_3da9e517147e799610e034e7
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T00:48:26.897477+00:00
-- url     : https://prove2.me/theorems/1acad974-39c8-5d53-858a-daf3874dd2c8
-- title:
--   Source proof: measurable pair lim Under comap
-- statement:
--   This module preserves the source proof of measurable pair lim Under comap in the Limit Modification development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Continuity/LimitModification.lean#L188-L219

import Definitions.hex_f9.hex_ed.Def_SourceProof_6de5881474f4bde36f7bedb6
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

theorem _root_.Prove2MeSourceProof.h_3da9e517147e799610e034e7 {T : Type*} [PseudoEMetricSpace T]
    {X₁ X₂ : T → Ω → E} {T' : Set T} (hT'_dense : Dense T')
    (hX₁₂ : ∀ i j, Measurable[_, borel (E × E)] fun ω ↦ (X₁ i ω, X₂ j ω))
    (s t : T)
    (hX₁_tendsto : ∀ ω, ∃ x, Tendsto (fun t' : T' ↦ X₁ t' ω) (comap Subtype.val (𝓝 s)) (𝓝 x))
    (hX₂_tendsto : ∀ ω, ∃ x, Tendsto (fun t' : T' ↦ X₂ t' ω) (comap Subtype.val (𝓝 t)) (𝓝 x)) :
    Measurable[_, borel (E × E)] fun ω ↦
      (limUnder (comap Subtype.val (𝓝 s)) fun t' : T' ↦ X₁ t' ω,
        limUnder (comap Subtype.val (𝓝 t)) fun t' : T' ↦ X₂ t' ω) := by
  have : @NeBot { x // x ∈ T' } (comap Subtype.val (𝓝 s)) := by
    apply IsDenseInducing.comap_nhds_neBot (Dense.isDenseInducing_val hT'_dense)
  have : @NeBot { x // x ∈ T' } (comap Subtype.val (𝓝 t)) := by
    apply IsDenseInducing.comap_nhds_neBot (Dense.isDenseInducing_val hT'_dense)
  let f (x : T' × T') (ω : Ω) := (X₁ x.1 ω, X₂ x.2 ω)
  have hf_tendsto ω : ∃ c,
      Tendsto (f · ω) (comap Subtype.val (𝓝 s) ×ˢ comap Subtype.val (𝓝 t)) (𝓝 c) := by
    obtain ⟨c₀, h₀⟩ := hX₁_tendsto ω
    obtain ⟨c₁, h₁⟩ := hX₂_tendsto ω
    use (c₀, c₁)
    rw [nhds_prod_eq]
    apply Filter.Tendsto.prodMk
    · exact h₀.comp tendsto_fst
    · exact h₁.comp tendsto_snd
  have h_edist_zero ω : edist ((limUnder (comap Subtype.val (𝓝 s)) fun (t' : T') ↦ X₁ t' ω,
        limUnder (comap Subtype.val (𝓝 t)) fun (t' : T') ↦ X₂ t' ω))
      (limUnder ((comap Subtype.val (𝓝 s)) ×ˢ (comap Subtype.val (𝓝 t)))
        fun (p : T' × T') ↦ (X₁ p.1 ω, X₂ p.2 ω)) = 0 := by
    have h := _root_.Prove2MeSourceProof.h_6de5881474f4bde36f7bedb6 (hX₁_tendsto ω) (hX₂_tendsto ω)
    rwa [edist_comm] at h
  borelize (E × E)
  refine _root_.Prove2MeSourceProof.h_f84bcff81c971d2453944477 ?_ h_edist_zero
  exact _root_.Prove2MeSourceProof.h_a17fcbf1b16fb1d4c0229fe3 hf_tendsto (fun i ↦ hX₁₂ i.1 i.2)
end ProbabilityTheory


