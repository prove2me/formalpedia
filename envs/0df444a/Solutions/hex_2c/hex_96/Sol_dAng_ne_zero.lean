-- Prove2me | solution 1 for dAng_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:51:46.76021+00:00
-- url     : https://prove2.me/submissions/d0333432-e5c0-4499-83fa-d805398223c9

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_ff.hex_7a.Thm_deriv_ne_zero_of_injOn
public import Theorems.hex_27.hex_56.Thm_circ_mem_ball

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology
variable {G : ℂ → ℂ} (k : ℝ)
theorem _root_.solution (hG : DifferentiableOn ℂ G (ball 0 1)) (hinj : InjOn G (ball 0 1)) {r : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1) (θ : ℝ) : dAng G r θ ≠ 0 := by
  have h := deriv_ne_zero_of_injOn isOpen_ball hG hinj
    (circ_mem_ball (Ioo_subset_Ico_self hr) θ)
  unfold dAng
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.1.ne'
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero I_ne_zero hr0) (Complex.exp_ne_zero _)) h
