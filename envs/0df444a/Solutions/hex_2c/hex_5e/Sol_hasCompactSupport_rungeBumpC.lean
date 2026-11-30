-- Prove2me | solution 1 for hasCompactSupport_rungeBumpC
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:35:42.569419+00:00
-- url     : https://prove2.me/submissions/ae725901-b4ab-4e54-a86f-35e3e93fc1da

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_8a.hex_dc.Thm_hasCompactSupport_rungeBump

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate Convolution ContDiff
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution {ρ1 : ℝ} (hρ1 : 0 < ρ1) :
    HasCompactSupport fun y => (rungeBump ρ1 y : ℂ) :=
  (hasCompactSupport_rungeBump hρ1).comp_left (g := ((↑) : ℝ → ℂ)) (by simp)
