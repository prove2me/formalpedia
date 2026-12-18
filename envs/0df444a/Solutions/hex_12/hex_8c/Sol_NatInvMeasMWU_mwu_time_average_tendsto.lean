-- Prove2me | solution 1 for NatInvMeasMWU.mwu_time_average_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:34:45.534283+00:00
-- url     : https://prove2.me/submissions/87da281b-b8d3-44a5-b024-6939dc064c38

import Theorems.hex_07.hex_25.Thm_NatInvMeasMWU_mwu_cumulative_deviation_bounded

set_option autoImplicit false

open Filter Topology NatInvMeasMWU

theorem solution (a b : ℝ) (ha : 0 < a) (hb0 : 0 < b) (hb1 : b < 1)
    (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    Tendsto (fun m : ℕ => (m : ℝ)⁻¹ * ∑ k ∈ Finset.range m, mwuTraj a b x k) atTop (𝓝 b) := by
  obtain ⟨-, C, hC⟩ := mwu_cumulative_deviation_bounded a b ha hb0 hb1 x hx0 hx1
  have h0 : Tendsto (fun m : ℕ => (m : ℝ)⁻¹ * ∑ k ∈ Finset.range m, (mwuTraj a b x k - b))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun m : ℕ => (m : ℝ)⁻¹ * C) (fun m => ?_) ?_
    · rw [norm_mul, norm_inv, Real.norm_natCast, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hC m) (by positivity)
    · simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const C
  have h1 : Tendsto (fun m : ℕ => (m : ℝ)⁻¹ * ∑ k ∈ Finset.range m, (mwuTraj a b x k - b) + b)
      atTop (𝓝 (0 + b)) := h0.add_const b
  rw [zero_add] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm' : (m : ℝ) ≠ 0 := by positivity
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp
  ring
