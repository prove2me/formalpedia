-- Prove2me | solution 2 for rankOne_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:27:12.989672+00:00
-- url     : https://prove2.me/submissions/06f97dbb-3109-4dc6-9b88-eef116cdbc86

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution (a x : L2N) : rankOne a x = ⟪a, x⟫_ℂ • a := rfl
