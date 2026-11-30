-- Prove2me | solution 1 for tsum_sq_cf_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:41:14.096683+00:00
-- url     : https://prove2.me/submissions/8d751197-a404-4e5b-88c0-64f75647c5e4

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_9f.hex_8e.Thm_hasSum_sq_cf

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution {f : ℝ → ℂ} (hf : Continuous f) {B : ℝ} (hB : ∀ θ, ‖f θ‖ ≤ B) :
    ∑' m, ‖cf f m‖ ^ 2 ≤ B ^ 2 := by
  rw [(hasSum_sq_cf hf).tsum_eq]
  have h1 : ∫ θ in (0 : ℝ)..2 * π, ‖f θ‖ ^ 2 ≤ ∫ θ in (0 : ℝ)..2 * π, B ^ 2 :=
    intervalIntegral.integral_mono_on (by positivity)
      ((hf.norm.pow 2).intervalIntegrable _ _) intervalIntegrable_const
      (fun θ _ => pow_le_pow_left₀ (norm_nonneg _) (hB θ) 2)
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h1
  calc (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, ‖f θ‖ ^ 2 ≤ (2 * π)⁻¹ * (2 * π * B ^ 2) := by
        gcongr
    _ = B ^ 2 := by field_simp
