-- Prove2me | solution 1 for MeasureTheory.IsStronglyProgressive.isStoppingTime_hittingAfter
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T21:02:46.61041+00:00
-- url     : https://prove2.me/submissions/f0713b4e-c6ae-4c66-8052-31a58338d98b

import Definitions.hex_f8.hex_82.Def_BrownianMotion_Choquet_Capacity_F001
import Definitions.hex_f7.hex_09.Def_BrownianMotion_Choquet_Capacity_F002
import Definitions.hex_bd.hex_5a.Def_BrownianMotion_Choquet_Capacity_F003
import Definitions.hex_a6.hex_8e.Def_BrownianMotion_StochasticIntegral_Predictable_F001
import Definitions.hex_59.hex_13.Def_BrownianMotion_StochasticIntegral_Predictable_F003
import Definitions.hex_31.hex_fb.Def_BrownianMotion_StochasticIntegral_Predictable_F004
import Mathlib.Order.CompletePartialOrder
import Mathlib.Probability.Martingale.BorelCantelli
import Theorems.hex_09.hex_c7.Thm_MeasurableSet_progMeasurableSet_preimage
import Theorems.hex_5f.hex_fc.Thm_MeasureTheory_hittingAfter_eq_debut
import Theorems.hex_01.hex_2d.Thm_MeasureTheory_isStoppingTime_debut
open Filter
open scoped ENNReal NNReal Topology
open MeasureTheory
variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
section Debut
end Debut
theorem solution [MeasurableSpace ι]
    [ConditionallyCompleteLinearOrder ι]
    [TopologicalSpace ι] [OrderTopology ι] [PolishSpace ι] [BorelSpace ι]
    {β : Type*} [TopologicalSpace β] [MeasurableSpace β] [TopologicalSpace.PseudoMetrizableSpace β]
    [BorelSpace β]
    (P : Measure Ω) [SFinite P] {𝓕 : Filtration ι mΩ} [𝓕.IsComplete P] [𝓕.IsRightContinuous]
    {X : ι → Ω → β} (hX : IsStronglyProgressive 𝓕 X) {s : Set β} (hs : MeasurableSet s) (n : ι) :
    IsStoppingTime 𝓕 (hittingAfter X s n) := by
  rw [hittingAfter_eq_debut]
  refine isStoppingTime_debut P ?_ n
  exact hs.progMeasurableSet_preimage hX
