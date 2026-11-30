-- Prove2me | solution 1 for circ_mem_ball
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:59:26.730574+00:00
-- url     : https://prove2.me/submissions/b2b1d5f5-aee4-4edc-bbcc-806fa53f766f

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology
variable {G : ℂ → ℂ} (k : ℝ)
theorem _root_.solution {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) (θ : ℝ) :
    (r : ℂ) * exp (θ * I) ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball, dist_zero_right, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr.1]
  exact hr.2
