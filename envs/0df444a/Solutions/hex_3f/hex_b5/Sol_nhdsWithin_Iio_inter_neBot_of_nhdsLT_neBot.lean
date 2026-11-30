-- Prove2me | solution 1 for nhdsWithin_Iio_inter_neBot_of_nhdsLT_neBot
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T15:10:49.037276+00:00
-- url     : https://prove2.me/submissions/1769ae97-f00f-45c0-8227-c68438481b0e

import Definitions.hex_f3.hex_85.Def_SourceProof_be6fbd85f9424b4be60cda00
import Definitions.hex_05.hex_a5.Def_BrownianMotion_Auxiliary_LeftLimWithin_F000_BM8fd8dc52

/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
# Left and right limits within a set
-/


open Set Filter

open Topology



variable {α β : Type*} [LinearOrder α] [TopologicalSpace β]

open Function

/-! ### The within-neighbourhood filter is `NeBot` under a density hypothesis -/


theorem solution [TopologicalSpace α] [OrderTopology α]
    {s : Set α} (hs : Dense s) (a : α) [(𝓝[<] a).NeBot] :
    (𝓝[Iio a ∩ s] a).NeBot := by
  first
  | exact Prove2MeSourceProof.h_be6fbd85f9424b4be60cda00
  | apply Prove2MeSourceProof.h_be6fbd85f9424b4be60cda00 <;> assumption
