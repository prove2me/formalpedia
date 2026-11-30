-- Prove2me | solution 1 for ProbabilityTheory.measurable_pair_holderModification_self
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T20:45:56.057158+00:00
-- url     : https://prove2.me/submissions/f2a140ae-195a-41a1-b204-9757e2f1390e

import Definitions.hex_1f.hex_9e.Def_BrownianMotion_Continuity_KolmogorovChentsov_F001_BM8fd8dc52
import Theorems.hex_1e.hex_71.Thm_ProbabilityTheory_measurable_pair_holderModification
open MeasureTheory Filter
open Metric (HasCoveringExponent)
open scoped ENNReal NNReal Topology Asymptotics
section aux
end aux
open ProbabilityTheory
variable {T Ω E : Type*} {mΩ : MeasurableSpace Ω}
  {X : T → Ω → E} {c : ℝ≥0∞} {d p q : ℝ} {M β : ℝ≥0} {P : Measure Ω}
  {U : Set T}
variable [PseudoEMetricSpace T] [PseudoEMetricSpace E]
section HolderSet
end HolderSet
variable [MeasurableSpace E] [BorelSpace E] [CompleteSpace E] [hE : Nonempty E]
  [SecondCountableTopology T]
theorem solution
    (hT : HasCoveringExponent U c d) [DecidablePred (· ∈ U)] (hU : IsOpen U)
    (hX : IsKolmogorovProcess X P p q M)
    (hc : c ≠ ∞) (hd_pos : 0 < d) (hdq_lt : d < q) (hβ_pos : 0 < β) (hβ_lt : β < (q - d) / p)
    (s t : T) :
    Measurable[_, borel (E × E)]
      (fun ω ↦ (holderModification X β p U s ω, holderModification X β p U t ω)) :=
  measurable_pair_holderModification hU hU hT hT hX hX hc hc hd_pos hd_pos hdq_lt hdq_lt
    hβ_pos hβ_pos hβ_lt hβ_lt hX.measurablePair s t
