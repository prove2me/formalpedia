-- Prove2me | solution 2 for SoficGroups.measurableSet_shifted_floor_drop
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:26:11.452738+00:00
-- url     : https://prove2.me/submissions/1a954f23-d3a6-44e4-aaeb-c947de7050c8

import Mathlib
import Definitions.hex_55.hex_eb.Def_NonSoficGroup
set_option autoImplicit true
noncomputable section
open SoficGroups
open Filter Topology
universe u v w
open scoped Pointwise commutatorElement symmDiff
theorem solution (u v H : ℝ) :
    MeasurableSet
      {r : ℝ | ⌊(v + r) / H⌋ < ⌊(u + r) / H⌋} := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
