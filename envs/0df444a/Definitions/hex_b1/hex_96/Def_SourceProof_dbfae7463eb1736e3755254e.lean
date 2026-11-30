-- Prove2me | Definitions.hex_b1.hex_96.Def_SourceProof_dbfae7463eb1736e3755254e
-- name    : SourceProof_dbfae7463eb1736e3755254e
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T00:07:03.009261+00:00
-- url     : https://prove2.me/theorems/b196dfa9-bf94-49f9-a095-ff7ed33e6e6c
-- title:
--   Source proof: hitting Btwn self
-- statement:
--   This module preserves the source proof of hitting Btwn self in the Upcrossing development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/Upcrossing.lean#L17-L24

import Mathlib.Probability.Martingale.Upcrossing

/-
Copyright (c) 2026 Rohit Manokaran. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rohit Manokaran
-/

@[expose] public section

namespace MeasureTheory

variable {ι Ω β : Type*} {mΩ : MeasurableSpace Ω}
  {f g : ℕ → Ω → ℝ} {a b : ℝ} {N : ℕ} {ω : Ω}

@[simp]
theorem _root_.Prove2MeSourceProof.h_dbfae7463eb1736e3755254e [ConditionallyCompletePartialOrderInf ι]
    (f : ι → Ω → β) (s : Set β) (n : ι) (ω : Ω) :
    hittingBtwn f s n n ω = n := by
  rw [hittingBtwn]
  simp only [Set.Icc_self, Set.mem_singleton_iff, exists_eq_left, ite_eq_right_iff]
  intro h
  simp [h]
end MeasureTheory


