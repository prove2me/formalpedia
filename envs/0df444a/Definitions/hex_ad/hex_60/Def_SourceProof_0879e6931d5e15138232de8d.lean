-- Prove2me | Definitions.hex_ad.hex_60.Def_SourceProof_0879e6931d5e15138232de8d
-- name    : SourceProof_0879e6931d5e15138232de8d
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-27T23:57:21.46573+00:00
-- url     : https://prove2.me/theorems/ad60606f-3b42-5d60-b763-387b9dfdb5f5
-- title:
--   Source proof: hitting Btwn congr
-- statement:
--   This module preserves the source proof of hitting Btwn congr in the Upcrossing development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/Upcrossing.lean#L26-L32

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


theorem _root_.Prove2MeSourceProof.h_0879e6931d5e15138232de8d {s : Set ℝ}
    (h : ∀ i ω, f i ω ∈ s ↔ g i ω ∈ s) (n m : ℕ) :
    hittingBtwn f s n m = hittingBtwn g s n m := by
  ext
  unfold hittingBtwn
  congr <;> ext <;> simp [h]
end MeasureTheory


