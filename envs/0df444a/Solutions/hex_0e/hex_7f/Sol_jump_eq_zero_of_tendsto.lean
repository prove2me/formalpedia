-- Prove2me | solution 1 for jump_eq_zero_of_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T18:17:04.15705+00:00
-- url     : https://prove2.me/submissions/8fab3817-2b9b-45e2-89a5-3defdf396d38

import Theorems.hex_9a.hex_f6.Thm_jump_nat
import Theorems.hex_69.hex_07.Thm_jump_of_nhdsLT_ne_bot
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

theorem solution [T2Space E] (h : 𝓝[<] t ≠ ⊥) (h' : Tendsto f (𝓝[<] t) (𝓝 (f t))) :
    Δ f t = 0 := by
  have : (𝓝[<] t).NeBot := ⟨h⟩
  rw [jump_of_nhdsLT_ne_bot h, leftLim_eq_of_tendsto h', sub_self]
