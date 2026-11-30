-- Prove2me | solution 1 for rankOne_apply
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-11-29T18:04:26.439861+00:00
-- url     : https://prove2.me/submissions/68fb82c3-3590-48cf-b821-9488db911c99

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
