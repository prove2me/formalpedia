-- Prove2me | solution 1 for Monotone.leftLimWithin
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T20:24:51.823561+00:00
-- url     : https://prove2.me/submissions/ea6271ea-39d0-47ec-b18a-97af932f09ca

import Definitions.hex_05.hex_a5.Def_BrownianMotion_Auxiliary_LeftLimWithin_F000_BM8fd8dc52
import Theorems.hex_8a.hex_f2.Thm_Monotone_le_leftLimWithin
import Theorems.hex_1b.hex_d9.Thm_Monotone_leftLimWithin_le


/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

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
theorem solution : Monotone (leftLimWithin f s) := by
  intro x y h
  rcases eq_or_lt_of_le h with (rfl | hxy)
  · exact le_rfl
  · exact (hf.leftLimWithin_le le_rfl).trans (hf.le_leftLimWithin hxy)
