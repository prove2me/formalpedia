-- Prove2me | solution 1 for UnitaryProducts.Prose.left_quadrature_error_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:30:34.380606+00:00
-- url     : https://prove2.me/submissions/5c1f6cee-4fb9-402a-831d-16a9875559b4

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
theorem _root_.solution {f : ℝ → 𝕄} {C : ℝ}
    (hi : IntervalIntegrable f volume 0 1)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, ‖f t - f 0‖ ≤ C) :
    ‖f 0 - ∫ t in (0 : ℝ)..1, f t‖ ≤ C := by
  have hint : ‖∫ t in (0 : ℝ)..1, f t - f 0‖ ≤ C := by
    simpa using norm_intervalIntegral_le zero_le_one hb
  rw [intervalIntegral.integral_sub hi intervalIntegrable_const] at hint
  simpa [norm_sub_rev] using hint
end UnitaryProducts.Prose
