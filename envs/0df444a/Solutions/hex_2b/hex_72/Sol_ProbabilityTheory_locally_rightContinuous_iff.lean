-- Prove2me | solution 1 for ProbabilityTheory.locally_rightContinuous_iff
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T21:13:08.554857+00:00
-- url     : https://prove2.me/submissions/cd1fc065-664c-4cdc-96f3-7eaca8325086

import Definitions.hex_d8.hex_4c.Def_BrownianMotion_StochasticIntegral_Cadlag_F000_BM8fd8dc52
import Definitions.hex_c4.hex_cf.Def_BrownianMotion_StochasticIntegral_Cadlag_F001_BM8fd8dc52
import Definitions.hex_32.hex_7c.Def_BrownianMotion_StochasticIntegral_Cadlag_F002
import Definitions.hex_1a.hex_eb.Def_BrownianMotion_StochasticIntegral_LocalizingSequence_F000
import Theorems.hex_70.hex_ae.Thm_ProbabilityTheory_Locally_rightContinuous
import Theorems.hex_70.hex_0c.Thm_ProbabilityTheory_locally_of_ae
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
variable [𝓕.IsComplete P]
theorem solution :
    Locally (fun X ↦ ∀ ω, IsRightContinuous (X · ω)) 𝓕 X P ↔
      ∀ᵐ ω ∂P, IsRightContinuous (X · ω) :=
  ⟨fun h ↦ h.rightContinuous, fun h ↦ locally_of_ae h <| fun _ ↦ continuousWithinAt_const⟩
