-- Prove2me | solution 1 for UnitaryProducts.Prose.unit_rhs_le_step_polynomial
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T20:36:57.123661+00:00
-- url     : https://prove2.me/submissions/8a5b027a-f2a0-4415-8458-eba5e3cf4fca

module
public import Mathlib.Algebra.Order.Round
public import Definitions.hex_fc.hex_eb.Def_UnitaryProducts_Comparison_OneSize
public import Definitions.hex_42.hex_c6.Def_UnitaryProducts_Spectral_CircularBands
public import Definitions.hex_28.hex_7e.Def_UnitaryProducts_Prose_UnitStepsWalks

set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter MeasureTheory UnitaryProducts.Corrector
open scoped Topology Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
namespace UnitaryProducts.Prose
theorem _root_.solution {T N A B h : ℝ} (hT : 0 < T) (hN : 2 ≤ N)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hh : 0 ≤ h) :
    T / N ^ 2 * (A * h + B * T * h ^ 2 / N) ≤
      (A * h * (T / N) + B * h ^ 2 * (T / N) ^ 2) / 2 := by
  have hNp : 0 < N := by linarith
  have he : T / N ^ 2 * (A * h + B * T * h ^ 2 / N) =
      (A * h * (T / N) + B * h ^ 2 * (T / N) ^ 2) / N := by field_simp
  rw [he]
  apply div_le_div_of_nonneg_left (by positivity) (by norm_num) hN
end UnitaryProducts.Prose
