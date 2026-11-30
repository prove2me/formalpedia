-- Prove2me | solution 1 for ProbabilityTheory.isStable_isCadlag
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T21:03:42.374676+00:00
-- url     : https://prove2.me/submissions/bb831227-de7a-49b7-b19d-fb441dff832f

import Definitions.hex_d8.hex_4c.Def_BrownianMotion_StochasticIntegral_Cadlag_F000_BM8fd8dc52
import Definitions.hex_c4.hex_cf.Def_BrownianMotion_StochasticIntegral_Cadlag_F001_BM8fd8dc52
import Definitions.hex_32.hex_7c.Def_BrownianMotion_StochasticIntegral_Cadlag_F002
import Definitions.hex_1a.hex_eb.Def_BrownianMotion_StochasticIntegral_LocalizingSequence_F000
import Theorems.hex_89.hex_e5.Thm_ProbabilityTheory_isStable_left_limit
import Theorems.hex_1f.hex_51.Thm_ProbabilityTheory_isStable_rightContinuous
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
theorem solution :
    IsStable 𝓕 (fun (X : ι → Ω → E) ↦ ∀ ω, IsCadlag (X · ω)) :=
  fun X hX τ hτ ω ↦
    ⟨isStable_rightContinuous X (fun ω' ↦ (hX ω').isRightContinuous) τ hτ ω,
      isStable_left_limit X (fun ω' ↦ (hX ω').tendsto_nhdsLT) τ hτ ω⟩
