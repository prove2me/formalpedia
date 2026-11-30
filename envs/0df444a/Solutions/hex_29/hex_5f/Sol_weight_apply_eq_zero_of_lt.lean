-- Prove2me | solution 1 for weight_apply_eq_zero_of_lt
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T20:57:51.284143+00:00
-- url     : https://prove2.me/submissions/6022d641-0596-4a3e-8055-55b7049f9e90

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
theorem solution (hd : ClassD S 𝓕 P) (hs : Submartingale S 𝓕 P) {m n : ℕ}
    (hmn : m < n) : (weight hd hs n).weights m = 0 :=
  (exists_martingalPart_lim hd hs).choose_spec.choose_spec.2.1 n m hmn
