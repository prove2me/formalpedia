-- Prove2me | solution 1 for ae_tendsto_weight_sum_predictableSeqStep
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T20:51:41.758625+00:00
-- url     : https://prove2.me/submissions/0d9ca6e3-99fa-46fc-a48c-3b361f2e3971

import Definitions.hex_31.hex_1b.Def_BrownianMotion_StochasticIntegral_DoobMeyer_F013
import Theorems.hex_ce.hex_9f.Thm_exists_martingalPart_lim
open MeasureTheory Filter Order ProbabilityTheory Convexity
open scoped NNReal ENNReal Topology
section DenseMesh
end DenseMesh
section Estimate
section equation5
end equation5
end Estimate
section UniformIntegrability
end UniformIntegrability
section StepProcesses
end StepProcesses
variable {ι Ω : Type*} [TopologicalSpace ι] [SecondCountableTopology ι]
  [MeasurableSpace ι] [LinearOrder ι] [OrderBot ι] [OrderTop ι] [OrderTopology ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {S : ι → Ω → ℝ} {𝓕 : Filtration ι mΩ}
theorem solution (hd : ClassD S 𝓕 P) (hs : Submartingale S 𝓕 P) :
    ∀ᵐ ω ∂P, ∀ t ∈ denseSet ι, Tendsto (fun n ↦ ((weight hd hs n).weights.sum
      fun m r ↦ r • predictableSeqStep P S 𝓕 m) t ω) atTop
      (𝓝 (S t ω - P[martingaleLim hd hs | 𝓕 t] ω)) :=
  (exists_martingalPart_lim hd hs).choose_spec.choose_spec.2.2.2
