-- Prove2me | solution 1 for abs_le_boundary_dist
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:13:59.234139+00:00
-- url     : https://prove2.me/submissions/92d3346f-3aaf-412d-95e8-eebe88e1516d

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_6c.hex_d6.Thm_DiskNice_contDiffAt
public import Theorems.hex_7d.hex_a2.Thm_DiskNice_fderiv_continuousOn


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
theorem _root_.solution {w : ℂ → ℝ} (hw : DiskNice w) :
    ∃ L, 0 ≤ L ∧ (∀ z ∈ closedBall (0 : ℂ) 1, ‖fderiv ℝ w z‖ ≤ L) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, |w z| ≤ L * (1 - ‖z‖) := by
  obtain ⟨L0, hL0⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    hw.fderiv_continuousOn
  set L := max L0 0
  have hL : ∀ z ∈ closedBall (0 : ℂ) 1, ‖fderiv ℝ w z‖ ≤ L := fun z hz =>
    (by simpa using hL0 z hz : ‖fderiv ℝ w z‖ ≤ L0).trans (le_max_left _ _)
  refine ⟨L, le_max_right _ _, hL, fun z hz => ?_⟩
  have hz1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.1 hz
  obtain ⟨p, hp1, hzp⟩ : ∃ p : ℂ, ‖p‖ = 1 ∧ ‖z - p‖ = 1 - ‖z‖ := by
    by_cases h0 : z = 0
    · exact ⟨1, by simp, by simp [h0]⟩
    · have hn : (0 : ℝ) < ‖z‖ := norm_pos_iff.2 h0
      refine ⟨z / (‖z‖ : ℂ), by
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn, div_self hn.ne'], ?_⟩
      have e : z - z / (‖z‖ : ℂ) = ((‖z‖ - 1) / ‖z‖ : ℝ) • z := by
        have hc : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
        rw [Complex.real_smul]; push_cast; field_simp
      rw [e, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hn, abs_of_nonpos (by linarith)]
      field_simp
      ring
  have hpD : p ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hp1.le
  have h := (convex_closedBall (0 : ℂ) 1).norm_image_sub_le_of_norm_fderiv_le
    (fun x hx => (hw.contDiffAt hx).differentiableAt (by norm_num)) hL hpD hz
  obtain ⟨-, -, -, -, h0⟩ := hw
  rw [h0 p (mem_sphere_zero_iff_norm.2 hp1), sub_zero, Real.norm_eq_abs, hzp] at h
  exact h
