-- Prove2me | solution 1 for ProbabilityTheory.classDL_iff_norm
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T18:36:53.025209+00:00
-- url     : https://prove2.me/submissions/5201deec-248b-457c-8701-c474ec14da56

import Theorems.hex_2c.hex_96.Thm_MeasureTheory_uniformIntegrable_iff_norm
import Theorems.hex_d9.hex_08.Thm_ProbabilityTheory_ClassD_uniformIntegrable_u0027__p2m_03818afe8c2b
import Definitions.hex_32.hex_52.Def_BrownianMotion_StochasticIntegral_ClassD_F004

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-! # Locally integrable, class D, class DL

-/


open MeasureTheory Filter Function TopologicalSpace
open scoped ENNReal Topology

namespace MeasureTheory

variable {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [MeasurableSpace ι] [BorelSpace ι] [NormedAddCommGroup E] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {X : ι → Ω → E} {τ : Ω → WithTop ι} {𝓕 : Filtration ι mΩ}

end MeasureTheory

open ProbabilityTheory

variable {ι Ω E : Type*} [NormedAddCommGroup E] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {X : ι → Ω → E}

section Defs

variable [Preorder ι] [Nonempty ι] [MeasurableSpace ι]

end Defs



variable [LinearOrder ι] {𝓕 : Filtration ι mΩ}



variable [OrderBot ι] [MeasurableSpace ι]

variable [TopologicalSpace ι] [SecondCountableTopology ι] [OrderTopology ι]

theorem solution [BorelSpace ι] (hX : IsStronglyProgressive 𝓕 X) :
    ClassDL X 𝓕 P ↔ ClassDL (fun t ω ↦ ‖X t ω‖) 𝓕 P := by
  refine ⟨fun h ↦ ⟨h.1.norm, ?_⟩, fun h ↦ ⟨hX, ?_⟩⟩
  · simp_rw [stoppedValue_norm]
    intro t
    rw [← uniformIntegrable_iff_norm]
    · exact h.uniformIntegrable t
    · intro τ
      exact ((stronglyMeasurable_stoppedValue_of_le hX τ.property.1 τ.property.2).mono
        (𝓕.le' t)).aestronglyMeasurable
  · intro t
    rw [uniformIntegrable_iff_norm]
    · exact h.uniformIntegrable t
    · intro τ
      exact ((stronglyMeasurable_stoppedValue_of_le hX τ.property.1 τ.property.2).mono
        (𝓕.le' t)).aestronglyMeasurable
