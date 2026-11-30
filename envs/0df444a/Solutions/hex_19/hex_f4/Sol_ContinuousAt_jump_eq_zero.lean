-- Prove2me | solution 1 for ContinuousAt.jump_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T18:30:42.479397+00:00
-- url     : https://prove2.me/submissions/3926ce5f-4885-4938-9f33-eed03a2fb8d5

import Theorems.hex_ad.hex_f8.Thm_ContinuousWithinAt_jump_eq_zero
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

theorem solution [T2Space E] (h' : 𝓝[<] t ≠ ⊥) (h : ContinuousAt f t) : Δ f t = 0 :=
  h.continuousWithinAt.jump_eq_zero h'
