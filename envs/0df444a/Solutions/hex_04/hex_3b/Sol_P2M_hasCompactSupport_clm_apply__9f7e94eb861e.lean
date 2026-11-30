-- Prove2me | solution 1 for P2M_hasCompactSupport_clm_apply__9f7e94eb861e
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:45:51.869872+00:00
-- url     : https://prove2.me/submissions/cfe08766-d300-4e9b-b8aa-36a543df1568

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate Manifold ContDiff
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution {L : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℂ} (h : HasCompactSupport L)
    (v w : ℂ) : HasCompactSupport fun x => L x v w :=
  h.comp_left (g := fun T : ℂ →L[ℝ] ℂ →L[ℝ] ℂ => T v w) (by simp)
