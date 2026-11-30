-- Prove2me | solution 1 for jump_congr
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T18:11:47.532141+00:00
-- url     : https://prove2.me/submissions/d75c219c-e260-4d78-b901-d8126f7e0f51

import Theorems.hex_5c.hex_bc.Thm_leftLim_congr
import Definitions.hex_52.hex_d7.Def_BrownianMotion_StochasticIntegral_Jump_F000

/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/


open Filter

open scoped Topology

variable {T E : Type*} [ConditionallyCompleteLinearOrder T] {f : T → E} {t : T}

open Function

variable [TopologicalSpace T] [OrderTopology T] [AddGroup E] [TopologicalSpace E]

theorem solution {E : Type*} [AddGroup E] [TopologicalSpace E] [T2Space E] {f g : T → E}
    (h : ∀ s ≤ t, f s = g s) :
    Δ f t = Δ g t := by
  unfold jump
  split_ifs with h_covBy
  · rw [h t le_rfl, h _ h_covBy.choose_spec.1.le]
  · rw [h t le_rfl, leftLim_congr h]
