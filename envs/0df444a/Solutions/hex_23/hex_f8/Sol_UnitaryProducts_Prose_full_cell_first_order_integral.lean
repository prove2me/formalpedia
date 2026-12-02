-- Prove2me | solution 1 for UnitaryProducts.Prose.full_cell_first_order_integral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:46:01.201186+00:00
-- url     : https://prove2.me/submissions/7a3dfe44-7a29-4372-af2a-2093ab553cb2

module
public import Definitions.hex_77.hex_5e.Def_UnitaryProducts_Prose_FineSteps
public import Definitions.hex_73.hex_7e.Def_UnitaryProducts_Prose_UnitStepsCorrector
public import Definitions.hex_38.hex_a0.Def_UnitaryProducts_Prose_Discussion
public import Theorems.hex_ec.hex_2c.Thm_UnitaryProducts_Prose_full_cell_clock_integral

set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts UnitaryProducts.Prose
open Paper.UnitStepsProse MeasureTheory Set
namespace UnitaryProducts.Prose
theorem _root_.solution {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (j : ℤ) (D : E) :
    (∫ t in Ioo ((j : ℝ) - 1 / 2) ((j : ℝ) + 1 / 2),
      (t - (clock t : ℝ)) • D) = 0 := by
  have hScalar : (∫ t in Ioo ((j : ℝ) - 1 / 2) ((j : ℝ) + 1 / 2),
      t - (clock t : ℝ)) = 0 := by
    rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith : (j : ℝ) - 1 / 2 ≤ j + 1 / 2)]
    exact full_cell_clock_integral j
  rw [integral_smul_const, hScalar, zero_smul]
end UnitaryProducts.Prose
