-- Prove2me | solution 1 for ProbabilityTheory.ElementaryPredictableSet.coe_IocProd
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T20:25:05.326151+00:00
-- url     : https://prove2.me/submissions/24cce87b-a007-4cd7-acd2-934ea431bc9b

import Definitions.hex_a6.hex_81.Def_BrownianMotion_StochasticIntegral_SimpleProcess_F001_BM8fd8dc52


/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne, Thomas Zhu
-/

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

open ProbabilityTheory.ElementaryPredictableSet
theorem solution (i j : ι) {B : Set Ω} (hB : MeasurableSet[𝓕 i] B) :
    ↑(IocProd i j hB) = (Set.Ioc i j) ×ˢ B := by
  unfold IocProd
  split_ifs with h
  · simp [toSet]
  · simp [toSet, Set.Ioc_eq_empty_of_le (not_le.1 h).le]
