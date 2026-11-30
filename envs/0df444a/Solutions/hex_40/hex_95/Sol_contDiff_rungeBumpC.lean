-- Prove2me | solution 1 for contDiff_rungeBumpC
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-11-29T18:05:52.385657+00:00
-- url     : https://prove2.me/submissions/f27ad545-aa71-48b9-a5ec-e3b4238c2a76

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate Convolution ContDiff
open MeasureTheory Set Real Metric Complex Filter Topology

theorem solution (ρ1 : ℝ) {n : ℕ∞} : ContDiff ℝ n fun y => (rungeBump ρ1 y : ℂ) := by
  unfold rungeBump rungeBump0
  exact Complex.ofRealCLM.contDiff.comp (Real.smoothTransition.contDiff.comp (contDiff_const.sub ((contDiff_norm_sq ℝ).div_const _)))
