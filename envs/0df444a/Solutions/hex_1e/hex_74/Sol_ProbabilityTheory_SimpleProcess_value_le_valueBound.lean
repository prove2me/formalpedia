-- Prove2me | solution 1 for ProbabilityTheory.SimpleProcess.value_le_valueBound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T20:42:35.083004+00:00
-- url     : https://prove2.me/submissions/240a5434-745f-4481-a24f-cab6f0218421

import Definitions.hex_76.hex_e7.Def_BrownianMotion_StochasticIntegral_SimpleProcess_F003


  
                                                     
                                                                   
                                 
  

open MeasureTheory Finset Filter ContinuousLinearMap
open scoped ENNReal Topology

open ProbabilityTheory

variable {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι] {mΩ : MeasurableSpace Ω}
variable [NormedAddCommGroup E] [mE : MeasurableSpace E]
                                                                                                
variable [NormedSpace ℝ E] [BorelSpace E] [SecondCountableTopology E]
variable {𝓕 : Filtration ι mΩ}

attribute [local measurability]
  measurableSet_predictable_singleton_bot_prod
  measurableSet_predictable_Ioi_prod
  measurableSet_predictable_Ioc_prod

namespace ElementaryPredictableSet

end ElementaryPredictableSet

open ProbabilityTheory.SimpleProcess
theorem solution (V : SimpleProcess E 𝓕) (p : ι × ι) (ω : Ω) :
    ‖V.value p ω‖ ≤ V.valueBound := by
  by_cases hp : p ∈ V.value.support
  · exact le_max_of_le_right (V.bounded_value.choose_spec p hp ω)
  · apply le_max_of_le_left
    rw [show V.value p = 0 by simpa using hp]
    simp
