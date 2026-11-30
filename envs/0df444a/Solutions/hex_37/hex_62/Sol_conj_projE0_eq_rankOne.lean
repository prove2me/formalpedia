-- Prove2me | solution 1 for conj_projE0_eq_rankOne
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:26:49.565677+00:00
-- url     : https://prove2.me/submissions/374d22c3-0d53-4154-b571-ff98dee137be

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_2b.hex_fc.Thm_rankOne_apply

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology
variable {G : ℂ → ℂ} (k : ℝ)
theorem _root_.solution (M W : L2N →L[ℂ] L2N) :
    M * (star W * projE0 * W) * star M = rankOne (M (star W e0)) := by
  ext1 x
  simp only [ContinuousLinearMap.mul_apply, rankOne_apply, projE0,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, map_smul,
    ContinuousLinearMap.star_eq_adjoint]
  congr 1
  rw [← ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
