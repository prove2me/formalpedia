-- Prove2me | solution 1 for leftLim_bot
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-28T10:52:43.368038+00:00
-- url     : https://prove2.me/submissions/d4622498-b7e1-4e64-858f-4bacce073c5b

import Mathlib.Topology.Instances.Discrete
import Mathlib.Topology.Order.LeftRightLim

open Filter
open scoped Topology
open Function

theorem solution {T E : Type*} [ConditionallyCompleteLinearOrderBot T] [TopologicalSpace E]
    (f : T → E) :
    leftLim f ⊥ = f ⊥ := by
  rw [Function.leftLim]
  simp
