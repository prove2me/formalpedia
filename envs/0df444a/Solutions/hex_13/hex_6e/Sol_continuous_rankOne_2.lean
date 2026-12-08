-- Prove2me | solution 2 for continuous_rankOne
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:05:50.738246+00:00
-- url     : https://prove2.me/submissions/edcf0f1b-107c-48f0-8e2c-a9a1a5e3096f

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology
variable {G : ℂ → ℂ} (k : ℝ)
theorem solution : Continuous rankOne := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold rankOne; first | fun_prop | continuity | measurability | simp_all | aesop)
