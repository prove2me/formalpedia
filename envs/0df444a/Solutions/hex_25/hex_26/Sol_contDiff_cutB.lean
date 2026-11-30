-- Prove2me | solution 1 for contDiff_cutB
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:35:17.108348+00:00
-- url     : https://prove2.me/submissions/43f8923f-27ae-4f97-b9ae-00ad4c5db008

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_2b.hex_f7.Thm_IsHelmholtzOn_sub

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
theorem _root_.solution (t : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (cutB t) :=
  Real.smoothTransition.contDiff.comp
    (((contDiff_const.sub (contDiff_norm_sq ℝ)).div_const t).sub contDiff_const)
