-- Prove2me | solution 1 for continuousOn_greenJ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:12:04.182299+00:00
-- url     : https://prove2.me/submissions/1081d1ca-5aa7-4a76-9ebd-85919dacad1f

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_1b.hex_78.Thm_IsHelmholtzOn_continuousOn
public import Theorems.hex_2b.hex_f7.Thm_IsHelmholtzOn_sub

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
theorem _root_.solution {O : Set ℂ} (hO : IsOpen O) {Ψ W : ℂ → ℝ} (hΨ1 : ContDiffOn ℝ 1 Ψ O)
    (hW1 : ContDiffOn ℝ 1 W O) (v : ℂ) : ContinuousOn (greenJ Ψ W v) O := by
  have h1 : ContinuousOn (fun y => fderiv ℝ W y v) O :=
    (hW1.continuousOn_fderiv_of_isOpen hO le_rfl).clm_apply continuousOn_const
  have h2 : ContinuousOn (fun y => fderiv ℝ Ψ y v) O :=
    (hΨ1.continuousOn_fderiv_of_isOpen hO le_rfl).clm_apply continuousOn_const
  exact (hΨ1.continuousOn.mul h1).sub (hW1.continuousOn.mul h2)
