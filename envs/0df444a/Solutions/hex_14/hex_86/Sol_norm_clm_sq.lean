-- Prove2me | solution 1 for norm_clm_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:37:26.151808+00:00
-- url     : https://prove2.me/submissions/d5fe0544-8864-4e40-9cba-dd3e2f65a051

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_b8.hex_1d.Thm_clm_apply_eq_re_im

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
theorem _root_.solution (L : ℂ →L[ℝ] ℝ) : ‖L‖ ^ 2 = L 1 ^ 2 + L Complex.I ^ 2 := by
  set r := √(L 1 ^ 2 + L Complex.I ^ 2)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hle : ‖L‖ ≤ r := by
    refine L.opNorm_le_bound hr0 fun v => ?_
    rw [clm_apply_eq_re_im L v, Real.norm_eq_abs]
    have h1 : |v.re * L 1 + v.im * L Complex.I| ≤ √(v.re ^ 2 + v.im ^ 2) * r := by
      rw [← Real.sqrt_mul (by positivity)]
      apply Real.abs_le_sqrt
      nlinarith [sq_nonneg (v.re * L Complex.I - v.im * L 1)]
    have h2 : √(v.re ^ 2 + v.im ^ 2) = ‖v‖ := by
      rw [Complex.norm_eq_sqrt_sq_add_sq]
    rw [h2] at h1; rwa [mul_comm r]
  have hge : r ≤ ‖L‖ := by
    by_cases hr : r = 0
    · rw [hr]; exact norm_nonneg _
    have hrpos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr)
    set v : ℂ := ⟨L 1 / r, L Complex.I / r⟩
    have hv : ‖v‖ = 1 := by
      rw [Complex.norm_eq_sqrt_sq_add_sq]
      simp only [v, div_pow]
      rw [← add_div, ← Real.sq_sqrt (show 0 ≤ L 1 ^ 2 + L Complex.I ^ 2 by positivity)]
      rw [div_self (by positivity), Real.sqrt_one]
    have h := L.le_opNorm v
    rw [hv, mul_one, clm_apply_eq_re_im L v, Real.norm_eq_abs] at h
    simp only [v] at h
    have : L 1 / r * L 1 + L Complex.I / r * L Complex.I = r := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, ← sq, ← sq,
        ← Real.sq_sqrt (show 0 ≤ L 1 ^ 2 + L Complex.I ^ 2 by positivity)]
      field_simp
      rfl
    rw [this, abs_of_pos hrpos] at h
    exact h
  rw [le_antisymm hle hge, Real.sq_sqrt (by positivity)]
