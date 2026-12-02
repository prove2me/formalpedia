-- Prove2me | solution 1 for UnitaryProducts.Paper.rounded_clock_half_step_split
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T20:41:20.790102+00:00
-- url     : https://prove2.me/submissions/f3c8c445-6116-4851-9a2d-d5623831df41

module
public import Definitions.hex_4d.hex_8f.Def_UnitaryProducts_Comparison_UnitSteps
public import Definitions.hex_b5.hex_51.Def_UnitaryProducts_Evolution_RoundedClockEvolution
public import Theorems.hex_13.hex_71.Thm_UnitaryProducts_evol_add


set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open Complex Set Real Filter MeasureTheory
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Paper
theorem _root_.solution (A : 𝕄) (T : ℝ) (N : ℕ) :
    UnitaryProducts.evol A (T/(2*N)) =
      UnitaryProducts.evol A (T/N) * UnitaryProducts.evol A (-(T/(2*N))) := by
  rw [← UnitaryProducts.evol_add]; congr 1; ring
end UnitaryProducts.Paper
