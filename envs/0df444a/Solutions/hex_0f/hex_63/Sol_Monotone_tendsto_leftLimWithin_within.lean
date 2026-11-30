-- Prove2me | solution 1 for Monotone.tendsto_leftLimWithin_within
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T20:36:42.158193+00:00
-- url     : https://prove2.me/submissions/dafec943-322f-4daf-962c-98e818ef2eae

import Definitions.hex_05.hex_a5.Def_BrownianMotion_Auxiliary_LeftLimWithin_F000_BM8fd8dc52
import Theorems.hex_8a.hex_f2.Thm_Monotone_le_leftLimWithin
import Theorems.hex_a1.hex_16.Thm_Monotone_tendsto_leftLimWithin


  
                                                     
                                                                   
                     
  

open Set Filter

open Topology

section

variable {α β : Type*} [LinearOrder α] [TopologicalSpace β]

open Function

end

open Function

open Monotone

variable {α β : Type*} [LinearOrder α] [ConditionallyCompleteLinearOrder β] [TopologicalSpace β]
  [OrderTopology β] {f : α → β} (hf : Monotone f) {s : Set α} {x y : α}
include hf

variable [TopologicalSpace α] [OrderTopology α]
theorem solution (x : α) :
    Tendsto f (𝓝[Iio x ∩ s] x) (𝓝[≤] leftLimWithin f s x) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within f (hf.tendsto_leftLimWithin x)
  filter_upwards [self_mem_nhdsWithin] with y hy using hf.le_leftLimWithin hy.1
