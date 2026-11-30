-- Prove2me | Definitions.hex_78.hex_c1.Def_SourceProof_fe999cb8170900d5fe5aa7da_BM8fd8dc52
-- name    : SourceProof_fe999cb8170900d5fe5aa7da_BM8fd8dc52
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:29:06.854962+00:00
-- url     : https://prove2.me/theorems/78c11743-6494-452c-85d4-ea98fae81efd
-- title:
--   Source proof: le upcrossings Before of alternating
-- statement:
--   This module preserves the source proof of le upcrossings Before of alternating in the Upcrossing development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/Upcrossing.lean#L144-L167

import Definitions.hex_59.hex_ff.Def_SourceProof_93b72155554b9e3d1c9c9395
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


theorem _root_.Prove2MeSourceProof.h_fe999cb8170900d5fe5aa7da (hab : a < b) {m : ℕ} {c : ℕ → ℕ}
    (hmono : ∀ i, i + 1 < 2 * m → c i < c (i + 1)) (hN : ∀ i < 2 * m, c i < N)
    (ha : ∀ i < m, f (c (2 * i)) ω ≤ a) (hb : ∀ i < m, b ≤ f (c (2 * i + 1)) ω) :
    m ≤ upcrossingsBefore a b f N ω := by
  rcases m with _ | m
  · simp
  have key i : i < m + 1 → i + 1 ≤ upcrossingsBefore a b f (c (2 * i + 1) + 1) ω := by
    induction i with
    | zero =>
      intro h0
      have := _root_.Prove2MeSourceProof.h_93b72155554b9e3d1c9c9395 (f := f) (ω := ω) (N := 0) hab
        (by lia) (ha 0 h0) (hmono 0 (by lia)).le (hb 0 h0)
      lia
    | succ i ih =>
      intro hi
      have h2 := _root_.Prove2MeSourceProof.h_93b72155554b9e3d1c9c9395 (f := f) (ω := ω)
        (N := c (2 * i + 1) + 1) hab (hmono (2 * i + 1) (by lia)) (ha (i + 1) hi)
        (hmono (2 * (i + 1)) (by lia)).le (hb (i + 1) hi)
      lia
  refine (key m (by lia)).trans ?_
  exact upcrossingsBefore_mono (f := f) hab (hN (2 * m + 1) (by lia)) ω
end MeasureTheory


