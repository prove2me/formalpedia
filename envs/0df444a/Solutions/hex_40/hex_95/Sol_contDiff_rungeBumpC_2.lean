-- Prove2me | solution 2 for contDiff_rungeBumpC
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:36:41.118036+00:00
-- url     : https://prove2.me/submissions/ca4b73df-e421-4fbf-ad49-c618c577780e

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_c2.hex_0a.Thm_contDiff_rungeBump

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate Convolution ContDiff
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution (ρ1 : ℝ) {n : ℕ∞} : ContDiff ℝ n fun y => (rungeBump ρ1 y : ℂ) :=
  ofRealCLM.contDiff.comp (contDiff_rungeBump ρ1)
