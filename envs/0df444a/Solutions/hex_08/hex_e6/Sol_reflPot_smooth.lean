-- Prove2me | solution 1 for reflPot_smooth
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:08:24.048552+00:00
-- url     : https://prove2.me/submissions/cfca0d00-32c3-40c1-a0b1-5253ca6d1341

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_68.hex_62.Thm_BddSupp_integrable
public import Theorems.hex_38.hex_a7.Thm_logHolo_contDiffAt
public import Theorems.hex_d2.hex_85.Thm_logHolo_laplacian
public import Theorems.hex_f7.hex_93.Thm_measurable_reflA
public import Theorems.hex_c3.hex_b8.Thm_norm_reflA_le
public import Theorems.hex_40.hex_ff.Thm_reflPot_eq_logHolo

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate
variable {F : ℂ → ℝ} {M ρ : ℝ}
theorem _root_.solution (hf : BddSupp F M ρ) (hρ0 : 0 ≤ ρ) {w : ℂ} (hw : ρ * ‖w‖ < 1)
    {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (reflPot F) w ∧ Laplacian.laplacian (reflPot F) w = 0 := by
  set r := ‖w‖ + (1 - ρ * ‖w‖) / (2 * (ρ + 1))
  have hwr : w ∈ ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff]
    have : 0 < (1 - ρ * ‖w‖) / (2 * (ρ + 1)) := by
      apply div_pos <;> linarith
    linarith
  have hrA : r * ρ < 1 := by
    have h1 : (1 - ρ * ‖w‖) / (2 * (ρ + 1)) * ρ < 1 - ρ * ‖w‖ := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    calc r * ρ = ρ * ‖w‖ + (1 - ρ * ‖w‖) / (2 * (ρ + 1)) * ρ := by ring
      _ < 1 := by linarith
  rw [reflPot_eq_logHolo hf]
  exact ⟨logHolo_contDiffAt hf.integrable (measurable_reflA ρ) (norm_reflA_le hρ0) hrA hwr,
    logHolo_laplacian hf.integrable (measurable_reflA ρ) (norm_reflA_le hρ0) hrA hwr⟩
