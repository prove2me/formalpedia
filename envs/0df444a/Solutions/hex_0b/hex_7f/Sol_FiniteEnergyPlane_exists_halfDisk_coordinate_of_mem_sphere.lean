-- Prove2me | solution 1 for FiniteEnergyPlane.exists_halfDisk_coordinate_of_mem_sphere
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-10T09:30:33.79769+00:00
-- url     : https://prove2.me/submissions/8d07790d-3d90-4d8e-9b24-d3e001e54cca

import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars



set_option autoImplicit false

namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

set_option maxHeartbeats 1000000 in
theorem exists_halfDisk_coordinate_of_mem_sphere_aux (z₀ : ℂ) (hz₀ : z₀ ∈ sphere (0 : ℂ) 1) (δ : ℝ)
    (hδ : 0 < δ) :
    ∃ (g h : ℂ → ℂ) (C r : ℝ), 0 < r ∧ ContDiffOn ℝ ∞ g {w : ℂ | ‖w‖ < 1 ∧ 0 ≤ w.im} ∧
      (∀ w : ℂ, ‖w‖ < 1 → 0 ≤ w.im → DifferentiableAt ℂ g w ∧ ‖fderiv ℝ g w‖ ≤ C ∧
        g w ∈ closedBall (0 : ℂ) 1 ∧ ‖g w - z₀‖ < δ) ∧
      (∀ w : ℂ, ‖w‖ < 1 → 0 < w.im → g w ∈ ball (0 : ℂ) 1) ∧
      (∀ w : ℂ, ‖w‖ < 1 → w.im = 0 → g w ∈ sphere (0 : ℂ) 1) ∧
      ContDiffOn ℝ ∞ h (ball z₀ (2 * r)) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, ‖z - z₀‖ < r → ‖h z‖ ≤ 1 / 2 ∧ 0 ≤ (h z).im ∧ g (h z) = z := by
  have hnsq : ∀ w : ℂ, ‖Complex.I + w‖ ^ 2 - ‖Complex.I - w‖ ^ 2 = 4 * w.im := fun w => by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.I_re,
      Complex.I_im]
    ring
  set m0 : ℂ → ℂ := fun w => (Complex.I - w) / (Complex.I + w) with hm0
  have hden : ∀ w : ℂ, 0 ≤ w.im → Complex.I + w ≠ 0 := fun w hw h => by
    have := congrArg Complex.im h
    simp at this; linarith
  have hnI1 : ∀ w : ℂ, 0 ≤ w.im → 1 ≤ ‖Complex.I + w‖ := fun w hw => by
    have h := Complex.abs_im_le_norm (Complex.I + w)
    simp only [Complex.add_im, Complex.I_im] at h
    rw [abs_of_nonneg (by linarith)] at h
    linarith
  have hnI : ∀ w : ℂ, 0 ≤ w.im → 0 < ‖Complex.I + w‖ := fun w hw =>
    lt_of_lt_of_le one_pos (hnI1 w hw)
  have hmn : ∀ w : ℂ, ‖m0 w‖ = ‖Complex.I - w‖ / ‖Complex.I + w‖ := fun w => by
    simp only [hm0, norm_div]
  have hmle : ∀ w : ℂ, 0 ≤ w.im → ‖m0 w‖ ≤ 1 := fun w hw => by
    rw [hmn w, div_le_one (hnI w hw)]
    have h := hnsq w
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by nlinarith)
  have hmlt : ∀ w : ℂ, 0 < w.im → ‖m0 w‖ < 1 := fun w hw => by
    rw [hmn w, div_lt_one (hnI w hw.le)]
    have h := hnsq w
    exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by nlinarith)
  have hmeq : ∀ w : ℂ, w.im = 0 → ‖m0 w‖ = 1 := fun w hw => by
    rw [hmn w, div_eq_one_iff_eq (hnI w hw.ge).ne']
    have h := hnsq w
    rw [hw, mul_zero, sub_eq_zero] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h.symm
  have hmsub2 : ∀ w : ℂ, 0 ≤ w.im → ‖m0 w - 1‖ ≤ 2 * ‖w‖ := fun w hw => by
    have he : m0 w - 1 = -2 * w / (Complex.I + w) := by
      simp only [hm0]; field_simp [hden w hw]; ring
    rw [he, norm_div, norm_mul, norm_neg]
    rw [show ‖(2 : ℂ)‖ = 2 by norm_num]
    exact div_le_self (by positivity) (hnI1 w hw)
  set n0 : ℂ → ℂ := fun z => Complex.I * (1 - z) / (1 + z) with hn0def
  have h1z : ∀ z : ℂ, ‖z - 1‖ < 1 → 1 ≤ ‖1 + z‖ := fun z hz => by
    have h := norm_sub_norm_le (2 : ℂ) (1 - z)
    have e2 : (2 : ℂ) - (1 - z) = 1 + z := by ring
    rw [e2] at h
    have : ‖(2 : ℂ)‖ = 2 := by simp
    rw [norm_sub_rev] at hz
    linarith
  have h1z0 : ∀ z : ℂ, ‖z - 1‖ < 1 → 1 + z ≠ 0 := fun z hz h => by
    have := h1z z hz; rw [h, norm_zero] at this; linarith
  have hmn' : ∀ z : ℂ, ‖z - 1‖ < 1 → m0 (n0 z) = z := by
    intro z hz
    have hz0 := h1z0 z hz
    have hIw : Complex.I + n0 z = 2 * Complex.I / (1 + z) := by
      rw [hn0def]; field_simp; ring
    have hIw0 : Complex.I + n0 z ≠ 0 := by
      rw [hIw]; exact div_ne_zero (by simp) hz0
    simp only [hm0]
    rw [div_eq_iff hIw0, hIw, hn0def]
    field_simp
    ring
  have hn0n : ∀ z : ℂ, ‖z - 1‖ < 1 → ‖n0 z‖ ≤ ‖z - 1‖ := fun z hz => by
    rw [hn0def, norm_div, norm_mul, Complex.norm_I, one_mul, norm_sub_rev]
    exact div_le_self (norm_nonneg _) (h1z z hz)
  have hn0im : ∀ z : ℂ, ‖z - 1‖ < 1 → ‖z‖ ≤ 1 → 0 ≤ (n0 z).im := fun z hz hz1 => by
    by_contra hneg
    push_neg at hneg
    have h := hnsq (n0 z)
    have hlt : ‖Complex.I + n0 z‖ < ‖Complex.I - n0 z‖ :=
      (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by nlinarith)
    have hpos : 0 < ‖Complex.I + n0 z‖ := by
      rw [norm_pos_iff]
      intro h0
      have := hmn' z hz
      simp only [hm0, h0, div_zero] at this
      rw [← this] at hz; norm_num at hz
    have hgt : 1 < ‖m0 (n0 z)‖ := by
      rw [hmn, one_lt_div hpos]; exact hlt
    rw [hmn' z hz] at hgt
    linarith
  have hz₀n : ‖z₀‖ = 1 := mem_sphere_zero_iff_norm.1 hz₀
  have hz₀0 : z₀ ≠ 0 := by rintro rfl; simp at hz₀n
  set ρ : ℝ := δ / 2 with hρdef
  have hρ : 0 < ρ := by positivity
  set m : ℂ → ℂ := fun w => z₀ * ((Complex.I - (ρ : ℂ) * w) / (Complex.I + (ρ : ℂ) * w))
    with hm
  have hmm0 : ∀ w, m w = z₀ * m0 ((ρ : ℂ) * w) := fun w => rfl
  have hρim : ∀ w : ℂ, ((ρ : ℂ) * w).im = ρ * w.im := fun w => Complex.im_ofReal_mul ρ w
  have hρn : ∀ w : ℂ, ‖(ρ : ℂ) * w‖ = ρ * ‖w‖ := fun w => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le]
  have hρim0 : ∀ w : ℂ, 0 ≤ w.im → 0 ≤ ((ρ : ℂ) * w).im := fun w hw => by
    rw [hρim]; exact mul_nonneg hρ.le hw
  have hmd : ∀ w : ℂ, 0 ≤ w.im → HasDerivAt m
      (z₀ * (((-(ρ : ℂ)) * (Complex.I + (ρ : ℂ) * w) - (Complex.I - (ρ : ℂ) * w) * (ρ : ℂ)) /
        (Complex.I + (ρ : ℂ) * w) ^ 2)) w := fun w hw => by
    have h0 : HasDerivAt (fun x : ℂ => (ρ : ℂ) * x) (ρ : ℂ) w := by
      simpa using (hasDerivAt_id w).const_mul (ρ : ℂ)
    exact ((h0.const_sub Complex.I).div (h0.const_add Complex.I) (hden _ (hρim0 w hw))).const_mul z₀
  set n : ℂ → ℂ := fun z => ((ρ⁻¹ : ℝ) : ℂ) * n0 (z₀⁻¹ * z) with hndef
  set r : ℝ := min (ρ / 2) (1 / 2) with hrdef
  have hr : 0 < r := lt_min (by positivity) (by norm_num)
  have hrρ : r ≤ ρ / 2 := min_le_left _ _
  have hr1 : r ≤ 1 / 2 := min_le_right _ _
  have hζ : ∀ z : ℂ, ‖z₀⁻¹ * z - 1‖ = ‖z - z₀‖ := fun z => by
    have : z₀⁻¹ * z - 1 = z₀⁻¹ * (z - z₀) := by field_simp
    rw [this, norm_mul, norm_inv, hz₀n, inv_one, one_mul]
  refine ⟨m, n, 2 * ρ, r, hr, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h : ContDiffOn ℂ ∞ m {w : ℂ | ‖w‖ < 1 ∧ 0 ≤ w.im} :=
      contDiffOn_const.mul ((contDiffOn_const.sub (contDiffOn_const.mul contDiffOn_id)).div
        (contDiffOn_const.add (contDiffOn_const.mul contDiffOn_id))
        fun w hw => hden _ (hρim0 w hw.2))
    exact h.restrict_scalars ℝ
  · intro w hw1 hw
    refine ⟨(hmd w hw).differentiableAt, ?_, ?_, ?_⟩
    · have hfd := ((hmd w hw).hasFDerivAt.restrictScalars ℝ).fderiv
      rw [hfd]
      have hnum : (-(ρ : ℂ)) * (Complex.I + (ρ : ℂ) * w) - (Complex.I - (ρ : ℂ) * w) * (ρ : ℂ) =
          -(2 * (ρ : ℂ) * Complex.I) := by ring
      rw [hnum]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
      have hge : 1 ≤ ‖Complex.I + (ρ : ℂ) * w‖ := hnI1 _ (hρim0 w hw)
      have hval : ‖z₀ * (-(2 * (ρ : ℂ) * Complex.I) / (Complex.I + (ρ : ℂ) * w) ^ 2)‖ ≤ 2 * ρ := by
        rw [norm_mul, hz₀n, one_mul, norm_div, norm_neg, norm_mul, norm_mul, Complex.norm_I,
          Complex.norm_real, Real.norm_of_nonneg hρ.le, norm_pow, mul_one,
          show ‖(2 : ℂ)‖ = 2 by norm_num]
        exact div_le_self (by positivity) (one_le_pow₀ hge)
      calc _ = ‖x * (z₀ * (-(2 * (ρ : ℂ) * Complex.I) / (Complex.I + (ρ : ℂ) * w) ^ 2))‖ := by
            simp
        _ ≤ 2 * ρ * ‖x‖ := by
            rw [norm_mul, mul_comm]
            exact mul_le_mul_of_nonneg_right hval (norm_nonneg _)
    · rw [mem_closedBall_zero_iff, hmm0, norm_mul, hz₀n, one_mul]
      exact hmle _ (hρim0 w hw)
    · have he : m w - z₀ = z₀ * (m0 ((ρ : ℂ) * w) - 1) := by rw [hmm0]; ring
      rw [he, norm_mul, hz₀n, one_mul]
      refine lt_of_le_of_lt (hmsub2 _ (hρim0 w hw)) ?_
      rw [hρn]
      have := mul_lt_mul_of_pos_left hw1 hρ
      linarith
  · intro w _ hw
    rw [mem_ball_zero_iff, hmm0, norm_mul, hz₀n, one_mul]
    refine hmlt _ ?_
    rw [hρim]; exact mul_pos hρ hw
  · intro w _ hw
    rw [mem_sphere_zero_iff_norm, hmm0, norm_mul, hz₀n, one_mul]
    exact hmeq _ (by rw [hρim, hw, mul_zero])
  · have h : ContDiffOn ℂ ∞ n (ball z₀ (2 * r)) := by
      refine contDiffOn_const.mul ((contDiffOn_const.mul (contDiffOn_const.sub
        (contDiffOn_const.mul contDiffOn_id))).div
        (contDiffOn_const.add (contDiffOn_const.mul contDiffOn_id)) fun z hz => ?_)
      refine h1z0 _ ?_
      show ‖z₀⁻¹ * z - 1‖ < 1
      rw [hζ, ← dist_eq_norm]
      exact lt_of_lt_of_le hz (by linarith)
    exact h.restrict_scalars ℝ
  · intro z hz hzr
    have hz' : ‖z₀⁻¹ * z - 1‖ < 1 := by rw [hζ]; linarith
    refine ⟨?_, ?_, ?_⟩
    · rw [hndef]; simp only
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hρ.le)]
      have h1 := hn0n _ hz'
      rw [hζ] at h1
      rw [inv_mul_le_iff₀ hρ]
      linarith
    · rw [hndef]; simp only
      rw [Complex.im_ofReal_mul]
      refine mul_nonneg (inv_nonneg.2 hρ.le) (hn0im _ hz' ?_)
      rw [norm_mul, norm_inv, hz₀n, inv_one, one_mul]
      exact mem_closedBall_zero_iff.1 hz
    · have hρn' : (ρ : ℂ) * n z = n0 (z₀⁻¹ * z) := by
        rw [hndef]; simp only
        rw [← mul_assoc, Complex.ofReal_inv, mul_inv_cancel₀ (by exact_mod_cast hρ.ne'), one_mul]
      rw [hmm0, hρn', hmn' _ hz']
      field_simp

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff

theorem solution (z₀ : ℂ) (hz₀ : z₀ ∈ sphere (0 : ℂ) 1) (δ : ℝ)
    (hδ : 0 < δ) :
    ∃ (g h : ℂ → ℂ) (C r : ℝ), 0 < r ∧ ContDiffOn ℝ ∞ g {w : ℂ | ‖w‖ < 1 ∧ 0 ≤ w.im} ∧
      (∀ w : ℂ, ‖w‖ < 1 → 0 ≤ w.im → DifferentiableAt ℂ g w ∧ ‖fderiv ℝ g w‖ ≤ C ∧
        g w ∈ closedBall (0 : ℂ) 1 ∧ ‖g w - z₀‖ < δ) ∧
      (∀ w : ℂ, ‖w‖ < 1 → 0 < w.im → g w ∈ ball (0 : ℂ) 1) ∧
      (∀ w : ℂ, ‖w‖ < 1 → w.im = 0 → g w ∈ sphere (0 : ℂ) 1) ∧
      ContDiffOn ℝ ∞ h (ball z₀ (2 * r)) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, ‖z - z₀‖ < r → ‖h z‖ ≤ 1 / 2 ∧ 0 ≤ (h z).im ∧ g (h z) = z :=
  exists_halfDisk_coordinate_of_mem_sphere_aux z₀ hz₀ δ hδ
