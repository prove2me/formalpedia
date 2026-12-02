-- Prove2me | solution 1 for UnitaryProducts.Prose.full_cell_opposite_signs
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:45:57.920458+00:00
-- url     : https://prove2.me/submissions/e1fbf42c-b854-40a0-bffb-3dc6da344212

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
theorem _root_.solution (j : ℤ) :
    ∃ tMinus tPlus : ℝ,
      |tMinus - (j : ℝ)| < 1 / 2 ∧ |tPlus - (j : ℝ)| < 1 / 2 ∧
      tMinus - (clock tMinus : ℝ) < 0 ∧ 0 < tPlus - (clock tPlus : ℝ) := by
  have hLeftMem : |((j : ℝ) - 1 / 4) - j| < 1 / 2 := by
    rw [sub_sub_cancel_left]
    norm_num
  have hRightMem : |((j : ℝ) + 1 / 4) - j| < 1 / 2 := by
    rw [add_sub_cancel_left]
    norm_num
  have hLeftClock : clock ((j : ℝ) - 1 / 4) = j :=
    clock_eq_of_abs_sub_lt hLeftMem
  have hRightClock : clock ((j : ℝ) + 1 / 4) = j :=
    clock_eq_of_abs_sub_lt hRightMem
  refine ⟨(j : ℝ) - 1 / 4, (j : ℝ) + 1 / 4, hLeftMem, hRightMem, ?_, ?_⟩
  · rw [hLeftClock, sub_sub_cancel_left]
    norm_num
  · rw [hRightClock, add_sub_cancel_left]
    norm_num
end UnitaryProducts.Prose
