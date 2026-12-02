-- Prove2me | solution 1 for UnitaryProducts.Prose.full_cell_clock_error
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:45:51.163878+00:00
-- url     : https://prove2.me/submissions/d4ab20c6-c4c1-4837-aaaa-77eee4f6c362

module
public import Definitions.hex_77.hex_5e.Def_UnitaryProducts_Prose_FineSteps
public import Definitions.hex_73.hex_7e.Def_UnitaryProducts_Prose_UnitStepsCorrector
public import Definitions.hex_38.hex_a0.Def_UnitaryProducts_Prose_Discussion
public import Theorems.hex_8e.hex_dc.Thm_UnitaryProducts_Paper_UnitStepsProse_clock_eq_of_abs_sub_lt


set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts UnitaryProducts.Prose
open Paper.UnitStepsProse
namespace UnitaryProducts.Prose
theorem _root_.solution (j : ℤ) {t : ℝ} (ht : |t - (j : ℝ)| < 1 / 2) :
    t - (clock t : ℝ) = t - (j : ℝ) ∧
      (2 * (j : ℝ) - t) - (clock (2 * (j : ℝ) - t) : ℝ) =
        -(t - (clock t : ℝ)) := by
  have hReflection : |2 * (j : ℝ) - t - j| < 1 / 2 := by
    have hDisplacement : 2 * (j : ℝ) - t - j = -(t - j) := by ring
    rwa [hDisplacement, abs_neg]
  have hClock := clock_eq_of_abs_sub_lt ht
  have hReflectedClock := clock_eq_of_abs_sub_lt hReflection
  rw [hClock, hReflectedClock]
  constructor
  · rfl
  · ring
end UnitaryProducts.Prose
