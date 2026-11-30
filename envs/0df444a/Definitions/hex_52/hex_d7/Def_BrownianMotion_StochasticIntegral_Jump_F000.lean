-- Prove2me | Definitions.hex_52.hex_d7.Def_BrownianMotion_StochasticIntegral_Jump_F000
-- name    : BrownianMotion_StochasticIntegral_Jump_F000
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-27T23:56:11.253811+00:00
-- url     : https://prove2.me/theorems/52d798e0-72e1-4edc-941e-869e6a11024d
-- title:
--   BrownianMotion supporting definitions in Jump
-- statement:
--   BrownianMotion supporting definitions in Jump. The module retains the original source declarations and hypotheses, with the certified source proof where a supporting lemma is required.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/Jump.lean#L19-L32

import Mathlib.Topology.Instances.Discrete
import Mathlib.Topology.Order.LeftRightLim

/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

@[expose] public section

open Filter

open scoped Topology

variable {T E : Type*} [ConditionallyCompleteLinearOrder T] {f : T → E} {t : T}

open Classical in
/-- The jump of a function at a point `t`, defined as the difference between the value of
the function at that point and its left limit at the least upper bound of the set of points
strictly smaller.
If the point is not isolated from the left, then it is `f t - leftLim f t`.
If the point is isolated from the left, and the l.u.b. or the strictly smaller points is `s < t`,
then the jump is `f t - f s`. It there is no such point `s` because `t` is a bottom element, then
the jump is `0` (since `f ⊥ - leftLim f ⊥ = 0`). -/
noncomputable def Function.jump [TopologicalSpace E] [AddGroup E]
    (f : T → E) (t : T) : E :=
  if h : ∃ s, s ⋖ t then f t - f h.choose else f t - Function.leftLim f t
@[inherit_doc Function.jump]
scoped[Function] notation "Δ" => Function.jump
open Function

variable [TopologicalSpace T] [OrderTopology T] [AddGroup E] [TopologicalSpace E]


