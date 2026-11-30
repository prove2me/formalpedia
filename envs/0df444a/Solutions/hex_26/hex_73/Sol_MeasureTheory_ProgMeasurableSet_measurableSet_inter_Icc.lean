-- Prove2me | solution 1 for MeasureTheory.ProgMeasurableSet.measurableSet_inter_Icc
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T20:36:24.443323+00:00
-- url     : https://prove2.me/submissions/449d9ea1-c28a-4819-82f2-3a5f175aa3a5

import Definitions.hex_db.hex_2b.Def_BrownianMotion_Choquet_Debut_F002
import Theorems.hex_be.hex_f1.Thm_MeasureTheory_Capacity_mono
import Theorems.hex_8d.hex_e0.Thm_MeasureTheory_MeasurableSpace_prod_mono
import Theorems.hex_c3.hex_67.Thm_MeasureTheory_ProgMeasurableSet_measurableSet_inter_Iic
import Theorems.hex_6e.hex_df.Thm_MeasureTheory_ProgMeasurableSet_measurableSet_inter_Iio


  
                                                         
                                                                   
                                       
  

open Filter
open scoped ENNReal NNReal Topology

open MeasureTheory

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
theorem solution [ConditionallyCompleteLinearOrder ι]
    [TopologicalSpace ι] [FirstCountableTopology ι] [OrderTopology ι]
    {mι : MeasurableSpace ι} [OpensMeasurableSpace ι]
    {E : Set (ι × Ω)} {𝓕 : Filtration ι mΩ} (hE : ProgMeasurableSet E 𝓕) (s t : ι) :
    MeasurableSet[mι.prod (𝓕 t)] (E ∩ (Set.Icc s t ×ˢ .univ)) := by
  rcases le_or_gt s t with h_st | h_ts
  swap; · simp [h_ts]
                                                                   
  have h_meas_s : MeasurableSet[mι.prod (𝓕 t)] (E ∩ (Set.Iio s ×ˢ .univ)) := by
    have hs := hE.measurableSet_inter_Iio s
    have h_le : mι.prod (𝓕 s) ≤ mι.prod (𝓕 t) := MeasurableSpace.prod_mono le_rfl (𝓕.mono h_st)
    exact h_le _ hs
  convert (hE.measurableSet_inter_Iic t).diff h_meas_s using 1
  ext
  simp
  grind
