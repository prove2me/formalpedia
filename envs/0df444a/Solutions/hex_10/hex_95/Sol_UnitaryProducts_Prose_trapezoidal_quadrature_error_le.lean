-- Prove2me | solution 1 for UnitaryProducts.Prose.trapezoidal_quadrature_error_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:30:39.880201+00:00
-- url     : https://prove2.me/submissions/32f54061-2c11-43a1-ae87-e41a13f4b570

module
public import Definitions.hex_6f.hex_41.Def_UnitaryProducts_Prose_SharpnessExpansion
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
public import Definitions.hex_52.hex_c1.Def_UnitaryProducts_Prose_UnifiedQuadrature
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_55.hex_4e.Thm_UnitaryProducts_norm_intervalIntegral_le
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Real Set Matrix Filter MeasureTheory NormedSpace
open UnitaryProducts UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Prose
theorem _root_.solution {f : ℝ → 𝕄} {D : 𝕄} {C : ℝ}
    (hi : IntervalIntegrable f volume 0 1)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, ‖f t - f 0 - t • D‖ ≤ C) :
    ‖(1 / 2 : ℝ) • (f 0 + f 1) - ∫ t in (0 : ℝ)..1, f t‖ ≤ 3 / 2 * C := by
  let R := fun t ↦ f t - f 0 - t • D
  have hid : IntervalIntegrable (fun t : ℝ ↦ t • D) volume 0 1 :=
    (continuous_id.smul continuous_const).intervalIntegrable _ _
  have hR : (∫ t in (0 : ℝ)..1, R t) =
      (∫ t in (0 : ℝ)..1, f t) - f 0 - (1 / 2 : ℝ) • D := by
    rw [intervalIntegral.integral_sub (hi.sub intervalIntegrable_const) hid,
      intervalIntegral.integral_sub hi intervalIntegrable_const,
      intervalIntegral.integral_smul_const, integral_id]
    norm_num
  have hdecomp : (1 / 2 : ℝ) • (f 0 + f 1) - (∫ t in (0 : ℝ)..1, f t) =
      (1 / 2 : ℝ) • R 1 - ∫ t in (0 : ℝ)..1, R t := by
    rw [hR]
    dsimp [R]
    module
  have hint : ‖∫ t in (0 : ℝ)..1, R t‖ ≤ C := by
    simpa using norm_intervalIntegral_le zero_le_one hb
  have hend : ‖R 1‖ ≤ C := hb 1 ⟨zero_le_one, le_rfl⟩
  rw [hdecomp]
  calc
    ‖(1 / 2 : ℝ) • R 1 - ∫ t in (0 : ℝ)..1, R t‖ ≤
        ‖(1 / 2 : ℝ) • R 1‖ + ‖∫ t in (0 : ℝ)..1, R t‖ := norm_sub_le _ _
    _ ≤ 3 / 2 * C := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith
end UnitaryProducts.Prose
