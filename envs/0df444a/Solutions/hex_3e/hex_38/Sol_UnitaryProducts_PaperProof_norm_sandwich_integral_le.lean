-- Prove2me | solution 1 for UnitaryProducts.PaperProof.norm_sandwich_integral_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:10:06.315161+00:00
-- url     : https://prove2.me/submissions/180edb83-37dd-477a-a68a-135d9c24231e

module
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Definitions.hex_1c.hex_ff.Def_UnitaryProducts_PaperProof_ResolventQuadratures
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
public import Theorems.hex_93.hex_70.Thm_UnitaryProducts_walkLogDenom_pos
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Real Set MeasureTheory
open UnitaryProducts.Paper UnitaryProducts.Prose
open UnitaryProducts UnitaryProducts.PaperProof
namespace UnitaryProducts.PaperProof
theorem _root_.solution {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (Z : ℝ → A) (D : A) {w : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π)
    (hZ : ∀ u ∈ Icc (0 : ℝ) 1, ‖Z u‖ ≤
      (Real.sqrt (1 - 2 * u * (1 - u) * (1 - Real.cos (w / 2))))⁻¹) :
    ‖∫ u : ℝ in (0 : ℝ)..1, Z u * D * Z u‖ ≤
      ‖D‖ * (∫ u : ℝ in (0 : ℝ)..1,
        ((Real.sqrt (1 - 2 * u * (1 - u) * (1 - Real.cos (w / 2))))⁻¹) ^ 2) := by
  have hc : -1 < Real.cos (w / 2) := by
    simpa only [Real.cos_pi] using Real.cos_lt_cos_of_nonneg_of_le_pi
      (by linarith : 0 ≤ w / 2) le_rfl (by linarith : w / 2 < π)
  have hpos (u : ℝ) := UnitaryProducts.walkLogDenom_pos (t := u) hc (Real.cos_le_one _)
  have hcont : Continuous (fun u : ℝ ↦
      ((Real.sqrt (1 - 2 * u * (1 - u) * (1 - Real.cos (w / 2))))⁻¹) ^ 2) := by
    apply Continuous.pow
    apply Continuous.inv₀ (by fun_prop)
    exact fun u ↦ (Real.sqrt_pos.mpr (hpos u)).ne'
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (Filter.Eventually.of_forall ?_) ((continuous_const.mul hcont).intervalIntegrable 0 1)
  intro u hu
  have hz := hZ u ⟨hu.1.le, hu.2⟩
  have hn : 0 ≤ (Real.sqrt (1 - 2 * u * (1 - u) * (1 - Real.cos (w / 2))))⁻¹ :=
    inv_nonneg.mpr (Real.sqrt_nonneg _)
  calc
    _ ≤ ‖Z u‖ * ‖D‖ * ‖Z u‖ := norm_mul₃_le
    _ ≤ (Real.sqrt (1 - 2 * u * (1 - u) * (1 - Real.cos (w / 2))))⁻¹ *
        ‖D‖ * (Real.sqrt (1 - 2 * u * (1 - u) * (1 - Real.cos (w / 2))))⁻¹ := by
      gcongr
    _ = _ := by dsimp only [Pi.mul_apply]; ring
end UnitaryProducts.PaperProof
