-- Prove2me | solution 1 for ProbabilityTheory.SimpleProcess.integralEval_assoc
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T00:02:33.860186+00:00
-- url     : https://prove2.me/submissions/4d29b418-f068-42f4-a5f7-1a5da8213279

import Definitions.hex_1f.hex_04.Def_BrownianMotion_StochasticIntegral_SimpleProcess_F005
import Definitions.hex_82.hex_75.Def_BrownianMotion_StochasticIntegral_SimpleProcess_F007
import Theorems.hex_9e.hex_f7.Thm_ProbabilityTheory_SimpleProcess_integral_assoc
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
section Bilin
variable [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
variable {I : Type*} [NormedAddCommGroup I] [NormedSpace ℝ I]
variable {J : Type*} [NormedAddCommGroup J] [NormedSpace ℝ J]
variable [MeasurableSpace J] [BorelSpace J] [SecondCountableTopology J]
end Bilin
variable [SecondCountableTopology (F →L[ℝ] G)]
variable [SecondCountableTopology (E →L[ℝ] F)]
variable [SecondCountableTopology (E →L[ℝ] G)]
omit mE [SecondCountableTopology E]
theorem solution (X : ι → Ω → E) (V : SimpleProcess (F →L[ℝ] G) 𝓕)
    (W : SimpleProcess (E →L[ℝ] F) 𝓕) :
    integralEval V (integralEval W X) = integralEval (comp V W) X := by
  apply integral_assoc
  simp
