-- Prove2me | solution 1 for norm_clm_le_one_I
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:46:07.046134+00:00
-- url     : https://prove2.me/submissions/db396036-2f40-4e6b-8203-c627a9ace074

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate FourierTransform ContDiff ENNReal SchwartzMap
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution (T : ℂ →L[ℝ] ℂ) : ‖T‖ ≤ ‖T 1‖ + ‖T I‖ := by
  refine T.opNorm_le_bound (by positivity) fun v => ?_
  have hv : v = v.re • (1 : ℂ) + v.im • I := by
    simp
  rw [hv, map_add, map_smul, map_smul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have h1 := Complex.abs_re_le_norm v
  have h2 := Complex.abs_im_le_norm v
  have : ‖v.re • (1 : ℂ) + v.im • I‖ = ‖v‖ := by rw [← hv]
  rw [this]
  nlinarith [norm_nonneg (T 1), norm_nonneg (T I)]
