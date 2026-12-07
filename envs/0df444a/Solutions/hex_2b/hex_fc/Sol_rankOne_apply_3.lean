-- Prove2me | solution 3 for rankOne_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:44:04.269631+00:00
-- url     : https://prove2.me/submissions/aaaada14-dfbb-41fd-bee6-2b36354a1598

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology
theorem solution (a x : L2N) : rankOne a x = ⟪a, x⟫_ℂ • a := by 
  rfl
