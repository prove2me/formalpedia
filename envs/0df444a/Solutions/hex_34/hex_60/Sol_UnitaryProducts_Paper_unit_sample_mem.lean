-- Prove2me | solution 1 for UnitaryProducts.Paper.unit_sample_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T20:29:31.747324+00:00
-- url     : https://prove2.me/submissions/49eeadf2-f73d-427b-989d-a3efae35e8f4

module
public import Definitions.hex_4d.hex_8f.Def_UnitaryProducts_Comparison_UnitSteps
public import Definitions.hex_b5.hex_51.Def_UnitaryProducts_Evolution_RoundedClockEvolution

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
theorem _root_.solution {N j : ℕ} (hjN : j < N) : (j : ℝ) / N ∈ Icc (0 : ℝ) 1 := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le j) hjN)
  exact ⟨div_nonneg (Nat.cast_nonneg j) hN.le, (div_le_one hN).mpr (Nat.cast_le.mpr hjN.le)⟩
end UnitaryProducts.Paper
