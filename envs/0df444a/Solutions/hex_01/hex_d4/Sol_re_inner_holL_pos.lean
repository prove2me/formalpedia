-- Prove2me | solution 1 for re_inner_holL_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:23:35.179121+00:00
-- url     : https://prove2.me/submissions/7f83ed47-ca0a-4b7d-a8a8-32009fc68e8f

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_aa.hex_53.Thm_holA_pos
public import Theorems.hex_d9.hex_ff.Thm_holL_eq
public import Theorems.hex_5e.hex_a0.Thm_holM_mem_unitary


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology
variable {G : ℂ → ℂ} (k : ℝ)
theorem _root_.solution (hG : DifferentiableOn ℂ G (ball 0 1)) (hinj : InjOn G (ball 0 1))
    (hk : 0 < k) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) {v : L2N} (hv : v ≠ 0) :
    0 < RCLike.re ⟪v, holL G k r v⟫_ℂ := by
  have hr' := Ioo_subset_Ico_self hr
  set M := holH G k r * star (holR G k r) with hM
  have hMu : M ∈ unitary (L2N →L[ℂ] L2N) := holM_mem_unitary k hG hr'
  have hw : star M v ≠ 0 := by
    intro h
    apply hv
    have := congrArg M h
    rwa [← ContinuousLinearMap.mul_apply, Unitary.mul_star_self_of_mem hMu,
      ContinuousLinearMap.one_apply, map_zero] at this
  have hpos := holA_pos k hG hinj hk.ne' hr hw
  rw [holL_eq, ← hM]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.mul_apply, inner_smul_right]
  rw [ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.adjoint_inner_left,
    ← ContinuousLinearMap.star_eq_adjoint, RCLike.re_to_complex, Complex.re_ofReal_mul,
    ← RCLike.re_to_complex]
  exact mul_pos (by positivity) hpos
