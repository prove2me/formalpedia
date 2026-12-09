-- Prove2me | solution 1 for Noba2021.Bridges.compensatedSmallExponentQuadratic
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T16:50:17.553035+00:00
-- url     : https://prove2.me/submissions/c8ff9089-c27a-4b53-9687-3574890d696f

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
set_option autoImplicit false

theorem solution (ν : Measure ℝ) (h2 : Integrable (fun z : ℝ => z^2) ν)
    (hS : ∀ᵐ z ∂ν, |z|≤1) (t : ℝ) (ht : 0 ≤ t) (ξ : ℝ) (hξ : |ξ|≤1) :
    ‖(t:ℂ)*(∫ z, Complex.exp ((↑(ξ*z):ℂ)*Complex.I)-1-((↑(ξ*z):ℂ)*Complex.I) ∂ν)‖ ≤
      t*ξ^2*(∫ z, z^2 ∂ν) := by
  let G (z : ℝ) := Complex.exp ((↑(ξ*z):ℂ)*Complex.I)-1-((↑(ξ*z):ℂ)*Complex.I)
  have hp : ∀ᵐ z ∂ν, ‖G z‖≤ξ^2*z^2 := by
    filter_upwards [hS] with z hz
    let w : ℂ := (↑(ξ*z):ℂ)*Complex.I
    have hw : ‖w‖ ≤ 1 := by
      unfold w
      rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_mul]
      exact mul_le_one₀ hξ (abs_nonneg _) hz
    have H := Complex.norm_exp_sub_one_sub_id_le hw
    change ‖G z‖ ≤ ‖w‖^2 at H
    unfold w at H
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_pow] at H
    exact H
  have H := norm_integral_le_of_norm_le (f:=G) (h2.const_mul (ξ^2)) hp
  change ‖(t:ℂ)*(∫ z, G z ∂ν)‖ ≤ _
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht]
  rw [integral_const_mul] at H
  exact (mul_le_mul_of_nonneg_left H ht).trans_eq (by ring)
