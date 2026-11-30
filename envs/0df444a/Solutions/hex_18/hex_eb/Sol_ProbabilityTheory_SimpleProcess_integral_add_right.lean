-- Prove2me | solution 1 for ProbabilityTheory.SimpleProcess.integral_add_right
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T22:17:34.084237+00:00
-- url     : https://prove2.me/submissions/6f7f3785-7723-4302-a447-75e2a61e467c

import Definitions.hex_1f.hex_04.Def_BrownianMotion_StochasticIntegral_SimpleProcess_F005
import Theorems.hex_32.hex_03.Thm_MeasureTheory_stoppedProcess_of_eq_coe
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
section Module
end Module
section ToFun
end ToFun
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {B : E →L[ℝ] F →L[ℝ] G}
theorem solution (V : SimpleProcess E 𝓕) (X Y : ι → Ω → F) :
    integral B V (X + Y) = integral B V X + integral B V Y := by
  ext; simp [ProbabilityTheory.SimpleProcess.integral]; abel
