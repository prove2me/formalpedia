-- Prove2me | solution 1 for continuous_herglotzWave
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:33:50.995383+00:00
-- url     : https://prove2.me/submissions/683c6a3a-9aa3-4bfa-a556-3ad35e4979da

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_dd.hex_ce.Thm_hasFDerivAt_herglotzWave


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution (k : ℝ) (a : CircFun) : Continuous (herglotzWave k a) :=
  continuous_iff_continuousAt.2 fun z => (hasFDerivAt_herglotzWave k a z).continuousAt
