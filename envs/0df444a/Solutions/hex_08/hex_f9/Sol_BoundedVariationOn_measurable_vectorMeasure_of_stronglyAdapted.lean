-- Prove2me | solution 1 for BoundedVariationOn.measurable_vectorMeasure_of_stronglyAdapted
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T21:12:55.240073+00:00
-- url     : https://prove2.me/submissions/735f1537-beea-4d8e-afc0-c48a56539c15

import Definitions.hex_b6.hex_98.Def_BrownianMotion_StochasticIntegral_MonotoneProcess_F003
import Theorems.hex_d0.hex_60.Thm_BoundedVariationOn_measurable_vectorMeasure_of_stronglyMeasurable
open MeasureTheory Filter Function Set Topology ProbabilityTheory
open scoped ENNReal
variable {ι Ω E : Type*} [TopologicalSpace ι] [LinearOrder ι] {a b : ι}
variable {mΩ : MeasurableSpace Ω} {ℱ : Filtration ι mΩ}
variable {X : ι → Ω → ℝ} {Y : ι → Ω → E}
open BoundedVariationOn
variable [OrderTopology ι] [DenselyOrdered ι] [MeasurableSpace ι] [BorelSpace ι]
   [CompactIccSpace ι] [SecondCountableTopology ι]
variable [NormedAddCommGroup E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
theorem solution
    (ha : StronglyAdapted ℱ Y) (hvar : ∀ ω, BoundedVariationOn (Y · ω) univ) :
    Measurable fun ω => (hvar ω).vectorMeasure :=
  measurable_vectorMeasure_of_stronglyMeasurable (fun _ ↦ ha.stronglyMeasurable) hvar
