-- Prove2me | solution 1 for ProbabilityTheory.isLocalizingSequence_of_isPreLocalizingSequence
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T20:43:11.273503+00:00
-- url     : https://prove2.me/submissions/09f588a2-1045-4eb8-a34b-3e6ad2ca97f0

import Definitions.hex_a6.hex_8e.Def_BrownianMotion_StochasticIntegral_Predictable_F001
import Definitions.hex_59.hex_13.Def_BrownianMotion_StochasticIntegral_Predictable_F003
import Definitions.hex_31.hex_fb.Def_BrownianMotion_StochasticIntegral_Predictable_F004
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Probability.Process.LocalProperty
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.LeftRightLim
import Theorems.hex_71.hex_81.Thm_ProbabilityTheory_IsPreLocalizingSequence_isLocalizingSequence_biInf_u0027__p2m_4474de6754d6


  
                                                     
                                                                   
                                  
  

open MeasureTheory Filter Filtration
open scoped ENNReal Topology

open ProbabilityTheory

variable {ι Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

variable [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  {𝓕 : Filtration ι mΩ} {X : ι → Ω → E} {p q : (ι → Ω → E) → Prop}
theorem solution [FirstCountableTopology ι]
    {τ : ℕ → Ω → WithTop ι} (h𝓕 : IsRightContinuous 𝓕) (hτ : IsPreLocalizingSequence 𝓕 τ P) :
    IsLocalizingSequence 𝓕 (fun i ω ↦ ⨅ j ≥ i, τ j ω) P :=
  (ProbabilityTheory.IsPreLocalizingSequence.isLocalizingSequence_biInf_u0027__p2m_4474de6754d6 hτ)
