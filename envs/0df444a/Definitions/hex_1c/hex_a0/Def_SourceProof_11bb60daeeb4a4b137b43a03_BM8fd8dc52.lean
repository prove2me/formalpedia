-- Prove2me | Definitions.hex_1c.hex_a0.Def_SourceProof_11bb60daeeb4a4b137b43a03_BM8fd8dc52
-- name    : SourceProof_11bb60daeeb4a4b137b43a03_BM8fd8dc52
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T00:45:58.803986+00:00
-- url     : https://prove2.me/theorems/1ca061f2-98e0-415d-a5e8-780f6dfb453c
-- title:
--   Source proof: indicator Process
-- statement:
--   This module preserves the source proof of indicator Process in the Limit Modification development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Continuity/LimitModification.lean#L341-L362

import Definitions.hex_da.hex_1b.Def_BrownianMotion_Continuity_LimitModification_F001_BM8fd8dc52
import Definitions.hex_32.hex_7b.Def_SourceProof_2df325bd8d9ea20704f57c56
import Definitions.hex_8c.hex_ba.Def_SourceProof_4996c5cbc260179acd81970e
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

end IndicatorProcess

variable [PseudoEMetricSpace E] [hE : Nonempty E]
  [TopologicalSpace T] [SecondCountableTopology T]

namespace IsLimitOfIndicator
theorem _root_.Prove2MeSourceProof.h_11bb60daeeb4a4b137b43a03 {Y X : T → Ω → E}
    (hY : IsLimitOfIndicator Y X P U) (A : Set Ω) (hA_meas : MeasurableSet A)
    (hA_ae : ∀ᵐ ω ∂P, ω ∈ A) :
    IsLimitOfIndicator (fun t ↦ indicatorProcess Y A t) X P U := by
  obtain ⟨A', hA', hA'_ae, hY_tendsto, hYU, hYUc⟩ := hY
  classical
  refine ⟨A ∩ A', MeasurableSet.inter hA_meas hA', ?_, fun t htU ω hω ↦ ?_, fun t htU ω ↦ ?_,
    fun t htUc ω ↦ ?_⟩
  · filter_upwards [hA_ae, hA'_ae] with ω hω₁ hω₂ using ⟨hω₁, hω₂⟩
  · exact hY_tendsto t htU ω hω.2
  · by_cases hω : ω ∈ A
    · specialize hYU t htU ω
      simpa [_root_.Prove2MeSourceProof.h_f011298829b01d4d413ab36f, hω] using hYU
    · simp only [_root_.Prove2MeSourceProof.h_f011298829b01d4d413ab36f, hω, ↓reduceIte, Dense.extend, IsDenseInducing.extend,
        Set.mem_inter_iff, false_and]
      rw [edist_comm]
      have : @NeBot { x // x ∈ denseCountable T } (comap Subtype.val (𝓝 t)) := by
        apply IsDenseInducing.comap_nhds_neBot (Dense.isDenseInducing_val _root_.Prove2MeSourceProof.h_4996c5cbc260179acd81970e)
      exact _root_.Prove2MeSourceProof.h_2df325bd8d9ea20704f57c56
  · by_cases hω : ω ∈ A
    · simpa [_root_.Prove2MeSourceProof.h_f011298829b01d4d413ab36f, hω] using hYUc t htUc ω
    · simp [_root_.Prove2MeSourceProof.h_f011298829b01d4d413ab36f, hω]
end IsLimitOfIndicator

end ProbabilityTheory


