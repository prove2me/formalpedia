-- Prove2me | solution 1 for UnitaryProducts.PaperProof.integral_abs_centered_half
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:21:21.448257+00:00
-- url     : https://prove2.me/submissions/c820c1ac-0611-42a5-b327-35eb00f04467

module
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Definitions.hex_83.hex_25.Def_UnitaryProducts_PaperProof_CenteredDuhamel

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Real Set Filter MeasureTheory Matrix
open scoped Topology Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Corrector
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution :
    (∫ τ in (-1 / 2 : ℝ)..(1 / 2 : ℝ), |τ|) = 1 / 4 := by
  have hleft : (∫ τ in (-1 / 2 : ℝ)..0, |τ|) = 1 / 8 := by
    rw [intervalIntegral.integral_congr (fun τ hτ ↦ abs_of_nonpos
      (show τ ≤ 0 from (uIcc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 0) ▸ hτ).2)),
      intervalIntegral.integral_neg, integral_id]
    norm_num
  have hright : (∫ τ in (0 : ℝ)..(1 / 2 : ℝ), |τ|) = 1 / 8 := by
    rw [intervalIntegral.integral_congr (fun τ hτ ↦ abs_of_nonneg
      (show 0 ≤ τ from (uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2) ▸ hτ).1)), integral_id]
    norm_num
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (continuous_abs.intervalIntegrable (-1 / 2) 0)
    (continuous_abs.intervalIntegrable 0 (1 / 2)), hleft, hright]
  norm_num
end UnitaryProducts.PaperProof
