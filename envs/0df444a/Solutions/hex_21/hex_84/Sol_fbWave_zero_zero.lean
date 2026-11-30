-- Prove2me | solution 1 for fbWave_zero_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:30:24.047122+00:00
-- url     : https://prove2.me/submissions/a8059fd8-5f0b-421b-98e5-c31f23e2ac01

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_75.hex_51.Thm_herglotzDir_apply
public import Theorems.hex_8b.hex_eb.Thm_herglotzWave_eq_integral

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution (k : ℝ) : fbWave k 0 0 = 1 := by
  simp [fbWave, herglotzWave_eq_integral, herglotzDir_apply]
