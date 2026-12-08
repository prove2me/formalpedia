-- Prove2me | solution 4 for rankOne_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:29:13.001095+00:00
-- url     : https://prove2.me/submissions/62df71f4-8108-45e5-8bc4-c7a77c39a452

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
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold rankOne; first | rfl | simp_all | ring | omega | grind | aesop)
