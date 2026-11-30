-- Prove2me | solution 1 for leftLimWithin_eq_of_nhdsLT_eq_bot
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T15:05:57.556129+00:00
-- url     : https://prove2.me/submissions/09992bcb-cdbd-476e-b74e-4cf33489c993

import Definitions.hex_ff.hex_f1.Def_SourceProof_a375b8343512a1ac3ba084d9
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

/-! ### Basic characterisations of the within left/right limit -/


theorem solution [TopologicalSpace α] [OrderTopology α] (f : α → β)
    (s : Set α) {a : α} (h : 𝓝[<] a = ⊥) : leftLimWithin f s a = f a := by
  first
  | exact Prove2MeSourceProof.h_a375b8343512a1ac3ba084d9
  | apply Prove2MeSourceProof.h_a375b8343512a1ac3ba084d9 <;> assumption
