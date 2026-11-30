-- Prove2me | solution 1 for fderiv_greenJ_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:11:58.370611+00:00
-- url     : https://prove2.me/submissions/0f8bf732-0446-4be0-9fdb-93cd7b75980f

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_36.hex_1a.Thm_IsHelmholtzOn_hasFDerivAt
public import Theorems.hex_2b.hex_f7.Thm_IsHelmholtzOn_sub
public import Theorems.hex_d5.hex_f2.Thm_hasFDerivAt_fderiv_apply

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
theorem _root_.solution {Ψ W : ℂ → ℝ} {z : ℂ} (hΨ : ContDiffAt ℝ 2 Ψ z)
    (hW : ContDiffAt ℝ 2 W z) (v : ℂ) :
    fderiv ℝ (greenJ Ψ W v) z v =
      Ψ z * fderiv ℝ (fderiv ℝ W) z v v - W z * fderiv ℝ (fderiv ℝ Ψ) z v v := by
  have hΨd := (hΨ.differentiableAt (by norm_num)).hasFDerivAt
  have hWd := (hW.differentiableAt (by norm_num)).hasFDerivAt
  have h := (hΨd.mul (hasFDerivAt_fderiv_apply hW v)).sub
    (hWd.mul (hasFDerivAt_fderiv_apply hΨ v))
  have e : greenJ Ψ W v = (Ψ * fun y => fderiv ℝ W y v) - W * fun y => fderiv ℝ Ψ y v := rfl
  rw [e, h.fderiv]
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.flip_apply, smul_eq_mul]
  ring
