-- Prove2me | solution 1 for GaussianSobolevReal.smoothCutoffRReal_contDiff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:17:04.106143+00:00
-- url     : https://prove2.me/submissions/16c5a874-2527-4712-8e4b-cd50dba94ee5

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Definitions.hex_ba.hex_ab.Def_SLT_GaussianSobolevDense_Density
import Theorems.hex_7c.hex_92.Thm_GaussianSobolevReal_smoothCutoffRReal_eq_one_of_abs_le
import Theorems.hex_c4.hex_88.Thm_GaussianSobolev_smoothCutoff_contDiff


set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolevReal
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
namespace GaussianSobolevReal
theorem _root_.solution {R : ℝ} (hR : 0 < R) :
    ContDiff ℝ (⊤ : ℕ∞) (smoothCutoffRReal R) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : |x| < R
  · -- Case: |x| < R, so smoothCutoffRReal R is locally constant = 1
    have h_eq : ∀ᶠ y in nhds x, smoothCutoffRReal R y = 1 := by
      have hmem : Metric.ball x (R - |x|) ∈ nhds x := Metric.ball_mem_nhds x (by linarith)
      filter_upwards [hmem] with y hy
      apply smoothCutoffRReal_eq_one_of_abs_le hR
      rw [Metric.mem_ball, Real.dist_eq] at hy
      -- |y| ≤ |x| + |y - x| < |x| + (R - |x|) = R
      have h1 : |y| ≤ |x| + |y - x| := by
        calc |y| = |y - x + x| := by ring_nf
          _ ≤ |y - x| + |x| := abs_add_le _ _
          _ = |x| + |y - x| := add_comm _ _
      linarith
    have h_const : ContDiffAt ℝ (⊤ : ℕ∞) (fun _ : ℝ => (1 : ℝ)) x := contDiffAt_const
    apply h_const.congr_of_eventuallyEq
    filter_upwards [h_eq] with y hy
    simp [hy]
  · -- Case: |x| ≥ R, so x ≠ 0 and |·| is smooth at x
    push Not at hx
    have hx_ne : x ≠ 0 := by
      intro h
      rw [h, abs_zero] at hx
      linarith
    unfold smoothCutoffRReal
    -- Compose: smoothCutoff ∘ (· / R) ∘ |·|
    -- |·| is smooth at x ≠ 0
    have h_abs : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : ℝ => |y|) x := by
      rcases abs_cases x with ⟨habs, hpos⟩ | ⟨habs, hneg⟩
      · -- x ≥ 0, so x > 0 (since x ≠ 0), and |·| = id locally
        have hpos' : 0 < x := lt_of_le_of_ne hpos (Ne.symm hx_ne)
        have h_eq : ∀ᶠ y in nhds x, |y| = y := by
          filter_upwards [Ioi_mem_nhds hpos'] with y hy
          exact abs_of_pos hy
        exact contDiffAt_id.congr_of_eventuallyEq h_eq
      · -- x < 0, so |·| = -id locally
        have hneg' : x < 0 := hneg
        have h_eq : ∀ᶠ y in nhds x, |y| = -y := by
          filter_upwards [Iio_mem_nhds hneg'] with y hy
          exact abs_of_neg hy
        exact contDiff_neg.contDiffAt.congr_of_eventuallyEq h_eq
    have h_div : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => t / R) := contDiff_id.div_const R
    have h_comp1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : ℝ => |y| / R) x :=
      h_div.contDiffAt.comp x h_abs
    exact GaussianSobolev.smoothCutoff_contDiff.contDiffAt.comp x h_comp1
end GaussianSobolevReal
