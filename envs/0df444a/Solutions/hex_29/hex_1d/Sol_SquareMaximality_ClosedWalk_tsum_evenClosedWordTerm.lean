-- Prove2me | solution 1 for SquareMaximality.ClosedWalk.tsum_evenClosedWordTerm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:25:58.096213+00:00
-- url     : https://prove2.me/submissions/a2c5b760-7369-4cbc-801f-28409312bd8f

import Definitions.hex_7a.hex_37.Def_SquareMaximality_Boundary_DeterminantReduction
import Definitions.hex_3f.hex_9b.Def_SquareMaximality_ClosedWalk_Series
import Definitions.hex_30.hex_4b.Def_SquareMaximality_Rectangle_Entropy
import Mathlib.Analysis.SpecialFunctions.Integrals.LogTrigonometric
import Definitions.hex_0a.hex_74.Def_SquareMaximality_ClosedWalk_EntropySeries
import Theorems.hex_59.hex_f0.Thm_SquareMaximality_ClosedWalk_integral_centralLogGenerating_sin_sq_eq_tsum
import Theorems.hex_d3.hex_82.Thm_SquareMaximality_ClosedWalk_integral_centralLogGenerating_sin_sq_eq_logCosQuarter
import Theorems.hex_46.hex_6b.Thm_SquareMaximality_ClosedWalk_integral_log_cos_quarter
import Theorems.hex_3d.hex_34.Thm_SquareMaximality_ClosedWalk_log_four_eq_two_mul_log_two

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk
open Set MeasureTheory Filter
open scoped Interval Topology
namespace SquareMaximality.ClosedWalk
theorem _root_.solution :
    (∑' n : ℕ, Boundary.evenClosedWordTerm n) =
      Real.log 4 - squareLatticeEntropy := by
  have hseries :
      Real.pi * (∑' n : ℕ, Boundary.evenClosedWordTerm n) =
        -8 * (catalanConstant / 2 - Real.pi * Real.log 2 / 4) := by
    calc
      Real.pi * (∑' n : ℕ, Boundary.evenClosedWordTerm n) =
          ∫ θ in (0 : ℝ)..Real.pi / 2,
            centralLogGenerating (Real.sin θ ^ 2) :=
        integral_centralLogGenerating_sin_sq_eq_tsum.symm
      _ = -8 * (∫ u in (0 : ℝ)..Real.pi / 4, Real.log (Real.cos u)) :=
        integral_centralLogGenerating_sin_sq_eq_logCosQuarter
      _ = -8 * (catalanConstant / 2 - Real.pi * Real.log 2 / 4) := by
        rw [integral_log_cos_quarter]
  rw [squareLatticeEntropy, log_four_eq_two_mul_log_two]
  apply mul_left_cancel₀ (a := Real.pi) Real.pi_ne_zero
  calc
    Real.pi * (∑' n : ℕ, Boundary.evenClosedWordTerm n) =
        -8 * (catalanConstant / 2 - Real.pi * Real.log 2 / 4) := hseries
    _ = Real.pi * (2 * Real.log 2 - 4 * catalanConstant / Real.pi) := by
      field_simp [Real.pi_ne_zero]
      ring
end SquareMaximality.ClosedWalk
