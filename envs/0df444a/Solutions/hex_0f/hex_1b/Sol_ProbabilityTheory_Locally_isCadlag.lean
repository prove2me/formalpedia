-- Prove2me | solution 1 for ProbabilityTheory.Locally.isCadlag
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T20:50:45.578845+00:00
-- url     : https://prove2.me/submissions/0acb5ae2-d7ea-42b7-ba4d-e60a3898ac8a

import Definitions.hex_d8.hex_4c.Def_BrownianMotion_StochasticIntegral_Cadlag_F000_BM8fd8dc52
import Definitions.hex_c4.hex_cf.Def_BrownianMotion_StochasticIntegral_Cadlag_F001_BM8fd8dc52
import Definitions.hex_32.hex_7c.Def_BrownianMotion_StochasticIntegral_Cadlag_F002
import Definitions.hex_1a.hex_eb.Def_BrownianMotion_StochasticIntegral_LocalizingSequence_F000
import Theorems.hex_71.hex_22.Thm_ProbabilityTheory_Locally_left_limit
import Theorems.hex_70.hex_ae.Thm_ProbabilityTheory_Locally_rightContinuous
open MeasureTheory Filter
open scoped ENNReal Topology
open ProbabilityTheory
variable {ι Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
section LinearOrder
variable [Zero E] [TopologicalSpace ι] [LinearOrder ι] [OrderBot ι] [OrderTopology ι]
  {𝓕 : Filtration ι mΩ} {X : ι → Ω → E} {p q : (ι → Ω → E) → Prop}
end LinearOrder
variable [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [Zero E] {𝓕 : Filtration ι mΩ} {X : ι → Ω → E} {p : (ι → Ω → E) → Prop}
variable [TopologicalSpace E]
theorem solution
    (hX : Locally (fun X ↦ ∀ ω, IsCadlag (X · ω)) 𝓕 X P) :
    ∀ᵐ ω ∂P, IsCadlag (X · ω) := by
  filter_upwards [(hX.mono <| fun X h ω ↦ (h ω).isRightContinuous).rightContinuous,
    (hX.mono <| fun X h ω ↦ (h ω).tendsto_nhdsLT).left_limit] with _ hω₁ hω₂ using ⟨hω₁, hω₂⟩
