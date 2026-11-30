-- Prove2me | Definitions.hex_8f.hex_c5.Def_SourceProof_1bd86707b36fe8af2e0c458d_BM8fd8dc52
-- name    : SourceProof_1bd86707b36fe8af2e0c458d_BM8fd8dc52
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:28:54.769885+00:00
-- url     : https://prove2.me/theorems/8fc5cd42-c7a5-40e3-a614-93a5f1299a6b
-- title:
--   Source proof: measurable pair
-- statement:
--   This module preserves the source proof of measurable pair in the Limit Modification development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Continuity/LimitModification.lean#L251-L325

import Definitions.hex_da.hex_1b.Def_BrownianMotion_Continuity_LimitModification_F001_BM8fd8dc52
import Definitions.hex_02.hex_90.Def_SourceProof_0367a22c25d7f92fc9fc5645
import Definitions.hex_32.hex_7b.Def_SourceProof_2df325bd8d9ea20704f57c56
import Definitions.hex_8c.hex_ba.Def_SourceProof_4996c5cbc260179acd81970e
import Definitions.hex_19.hex_9e.Def_SourceProof_f011298829b01d4d413ab36f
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
theorem _root_.Prove2MeSourceProof.h_1bd86707b36fe8af2e0c458d
    {T : Type*} [PseudoEMetricSpace T] [SecondCountableTopology T]
    [MeasurableSpace E] [BorelSpace E]
    {Y X Z X' : T → Ω → E} {U₁ U₂ : Set T}
    (hX : ∀ t, Measurable (X t)) (hX' : ∀ t, Measurable (X' t))
    (hX_pair : ∀ i j, Measurable[_, borel (E × E)] fun ω ↦ (X i ω, X' j ω))
    (hY : IsLimitOfIndicator Y X P U₁) (hZ : IsLimitOfIndicator Z X' P U₂)
    (s t : T) :
    Measurable[_, borel (E × E)] (fun ω ↦ (Y s ω, Z t ω)) := by
  have : @NeBot { x // x ∈ denseCountable T } (comap Subtype.val (𝓝 s)) := by
    apply IsDenseInducing.comap_nhds_neBot (Dense.isDenseInducing_val _root_.Prove2MeSourceProof.h_4996c5cbc260179acd81970e)
  have : @NeBot { x // x ∈ denseCountable T } (comap Subtype.val (𝓝 t)) := by
    apply IsDenseInducing.comap_nhds_neBot (Dense.isDenseInducing_val _root_.Prove2MeSourceProof.h_4996c5cbc260179acd81970e)
  obtain ⟨A₁, hA₁, hA₁_ae, hY_tendsto, hYU, hYUc⟩ := hY
  obtain ⟨A₂, hA₂, hA₂_ae, hZ_tendsto, hZU, hZUc⟩ := hZ
  by_cases hsU₁ : s ∈ U₁ <;> by_cases htU₂ : t ∈ U₂
  · specialize hYU s hsU₁
    specialize hZU t htU₂
    have h_eq ω : edist (Y s ω, Z t ω)
        (_root_.Prove2MeSourceProof.h_4996c5cbc260179acd81970e.extend (fun (t' : denseCountable T) ↦ ProbabilityTheory.indicatorProcess X A₁ t' ω) s,
          _root_.Prove2MeSourceProof.h_4996c5cbc260179acd81970e.extend (fun (t' : denseCountable T) ↦ ProbabilityTheory.indicatorProcess X' A₂ t' ω) t)
        = 0 := by
      simpa [Prod.edist_eq] using ⟨hYU ω, hZU ω⟩
    borelize (E × E)
    refine _root_.Prove2MeSourceProof.h_f84bcff81c971d2453944477 ?_ h_eq
    simp only [Dense.extend, IsDenseInducing.extend]
    exact _root_.Prove2MeSourceProof.h_0367a22c25d7f92fc9fc5645 hX hX' hX_pair hA₁ hA₂ s t (hY_tendsto s hsU₁)
      (hZ_tendsto t htU₂)
  · specialize hYU s hsU₁
    specialize hZUc t htU₂
    have h_eq ω : edist (Y s ω, Z t ω)
        (_root_.Prove2MeSourceProof.h_4996c5cbc260179acd81970e.extend (fun (t' : denseCountable T) ↦ ProbabilityTheory.indicatorProcess X A₁ t' ω) s,
          hE.some)
        = 0 := by
      simpa [Prod.edist_eq] using ⟨hYU ω, hZUc ω⟩
    borelize (E × E)
    refine _root_.Prove2MeSourceProof.h_f84bcff81c971d2453944477 ?_ h_eq
    suffices Measurable[_, borel (E × E)] fun ω ↦
        (limUnder (comap Subtype.val (𝓝 s)) fun t' : denseCountable T ↦ ProbabilityTheory.indicatorProcess X A₁ t' ω,
        limUnder (comap Subtype.val (𝓝 t))
          fun t' : denseCountable T ↦ ProbabilityTheory.indicatorProcess X' ∅ t' ω) by
      simp only [_root_.Prove2MeSourceProof.h_f011298829b01d4d413ab36f, Set.mem_empty_iff_false, ↓reduceIte] at this
      refine (_root_.Prove2MeSourceProof.h_f84bcff81c971d2453944477 (hX := this)) fun ω ↦ ?_
      rw [Prod.edist_eq]
      simp only [max_eq_zero]
      rw [edist_comm hE.some, _root_.Prove2MeSourceProof.h_2df325bd8d9ea20704f57c56]
      simp only [and_true]
      exact edist_self _
    exact _root_.Prove2MeSourceProof.h_0367a22c25d7f92fc9fc5645 hX hX' hX_pair hA₁ MeasurableSet.empty s t
      (hY_tendsto s hsU₁) (by simp)
  · specialize hYUc s hsU₁
    specialize hZU t htU₂
    have h_eq ω : edist (Y s ω, Z t ω) (hE.some,
        _root_.Prove2MeSourceProof.h_4996c5cbc260179acd81970e.extend (fun (t' : denseCountable T) ↦ ProbabilityTheory.indicatorProcess X' A₂ t' ω) t)
        = 0 := by
      simpa [Prod.edist_eq] using ⟨hYUc ω, hZU ω⟩
    borelize (E × E)
    refine _root_.Prove2MeSourceProof.h_f84bcff81c971d2453944477 ?_ h_eq
    suffices Measurable[_, borel (E × E)] fun ω ↦
        (limUnder (comap Subtype.val (𝓝 s)) fun t' : denseCountable T ↦ ProbabilityTheory.indicatorProcess X ∅ t' ω,
        limUnder (comap Subtype.val (𝓝 t))
          fun t' : denseCountable T ↦ ProbabilityTheory.indicatorProcess X' A₂ t' ω) by
      simp only [_root_.Prove2MeSourceProof.h_f011298829b01d4d413ab36f, Set.mem_empty_iff_false, ↓reduceIte] at this
      refine (_root_.Prove2MeSourceProof.h_f84bcff81c971d2453944477 (hX := this)) fun ω ↦ ?_
      rw [Prod.edist_eq]
      simp only [max_eq_zero]
      rw [edist_comm hE.some, _root_.Prove2MeSourceProof.h_2df325bd8d9ea20704f57c56]
      simp only [true_and]
      exact edist_self _
    exact _root_.Prove2MeSourceProof.h_0367a22c25d7f92fc9fc5645 hX hX' hX_pair MeasurableSet.empty hA₂ s t
      (by simp) (hZ_tendsto t htU₂)
  · borelize (E × E)
    refine _root_.Prove2MeSourceProof.h_f84bcff81c971d2453944477 (measurable_const : Measurable fun ω ↦ (hE.some, hE.some)) ?_
    intro ω
    simpa [Prod.edist_eq] using ⟨hYUc s hsU₁ ω, hZUc t htU₂ ω⟩
end IsLimitOfIndicator

end ProbabilityTheory


