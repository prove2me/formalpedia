-- Prove2me | solution 1 for small_near_sphere
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:12:08.418192+00:00
-- url     : https://prove2.me/submissions/059ae86a-3658-4607-b2b5-173f012dcc69

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
theorem _root_.solution {f : ℂ → ℝ} (hc : ContinuousOn f (closedBall 0 1))
    (h0 : ∀ z ∈ sphere (0 : ℂ) 1, f z = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ z : ℂ, ‖z‖ ≤ 1 → 1 - δ < ‖z‖ → |f z| ≤ ε := by
  have huc := (isCompact_closedBall (0 : ℂ) 1).uniformContinuousOn_of_continuous hc
  obtain ⟨δ, hδ, hδc⟩ := Metric.uniformContinuousOn_iff.1 huc ε hε
  refine ⟨min δ (1 / 2), lt_min hδ (by norm_num), fun z hz1 hz2 => ?_⟩
  have hzpos : 0 < ‖z‖ := by linarith [min_le_right δ (1 / 2)]
  set w := z / (‖z‖ : ℂ)
  have hnorm : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast hzpos.ne'
  have hw : ‖w‖ = 1 := by
    simp only [w, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm]
    exact div_self hzpos.ne'
  have hJw : f w = 0 := h0 w (by simpa using hw)
  have hdist : dist z w < δ := by
    rw [dist_eq_norm]
    have : z - w = z * (1 - 1 / (‖z‖ : ℂ)) := by simp only [w]; field_simp
    rw [this, norm_mul]
    have e : (1 : ℂ) - 1 / (‖z‖ : ℂ) = ((1 - 1 / ‖z‖ : ℝ) : ℂ) := by push_cast; ring
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos]
    · have : ‖z‖ * -(1 - 1 / ‖z‖) = 1 - ‖z‖ := by field_simp; ring
      rw [this]; linarith [min_le_left δ (1 / 2)]
    · rw [sub_nonpos, le_div_iff₀ hzpos]; linarith
  have h := hδc z (by simpa using hz1) w (by simp [hw]) hdist
  rw [hJw, Real.dist_eq, sub_zero] at h
  exact h.le
