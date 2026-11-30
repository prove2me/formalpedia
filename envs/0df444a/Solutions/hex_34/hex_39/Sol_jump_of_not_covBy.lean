-- Prove2me | solution 1 for jump_of_not_covBy
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T17:31:06.02611+00:00
-- url     : https://prove2.me/submissions/043ab1bd-dc13-4a5e-aeb5-206c2b39caaf

import Theorems.hex_40.hex_8a.Thm_leftLim_bot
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

theorem solution [AddGroup E] [TopologicalSpace E] (h : ∀ s, ¬ s ⋖ t) :
    Δ f t = f t - Function.leftLim f t := by
  rw [jump, dif_neg (by simp [h])]
