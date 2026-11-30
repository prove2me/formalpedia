-- Prove2me | solution 1 for jump_zero_u0027__p2m_81260a54610b
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T18:14:10.613247+00:00
-- url     : https://prove2.me/submissions/77588c53-17ef-45e2-be6d-f59fbcc0f7b7

import Definitions.hex_52.hex_d7.Def_BrownianMotion_StochasticIntegral_Jump_F000
import Mathlib.Tactic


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

@[simp]
theorem _root_.solution [T2Space E] : Δ (0 : T → E) t = 0  := by
  unfold Function.jump
  split
  · simp
  · have : Function.leftLim (0 : T → E) t = 0 := by
      by_cases h : nhdsWithin t (Set.Iio t) = ⊥
      · exact leftLim_eq_of_eq_bot _ h
      · have : (nhdsWithin t (Set.Iio t)).NeBot := ⟨h⟩
        exact leftLim_eq_of_tendsto (tendsto_const_nhds (x := (0:E)))
    simp [this]


