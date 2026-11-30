-- Prove2me | Definitions.hex_6a.hex_5a.Def_SLT_LeastSquares_L1Regression_L1LocalizedBall
-- name    : SLT_LeastSquares_L1Regression_L1LocalizedBall
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T12:50:03.355163+00:00
-- url     : https://prove2.me/theorems/6a5a725c-1287-56d2-a68c-1d810677365e
-- title:
--   L1 Localized Ball
-- statement:
--   Definitions and structural lemmas for L1 Localized Ball, from Yuanhe Zhang, Jason D. Lee, Fanghui Liu and contributors (YuanheZ/lean-stat-learning-theory; see pinned Apache-2.0 LICENSE and source headers)'s pinned Statistical learning theory in Lean 4 development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1LocalizedBall.lean

import Definitions.hex_94.hex_49.Def_SLT_LeastSquares_L1Regression_L1DesignMatrix
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
namespace LeastSquares
variable {n d : ℕ}
def l1LocalizedBall (d : ℕ) (R δ : ℝ) (θ_star : EuclideanSpace ℝ (Fin d))
    (x : Fin n → EuclideanSpace ℝ (Fin d)) : Set ((EuclideanSpace ℝ (Fin d)) → ℝ) :=
  {h | h ∈ l1ShiftedClass d R θ_star ∧
       empiricalNorm n (fun i => h (x i)) ≤ δ}
def l1EmpiricalImage (x : Fin n → EuclideanSpace ℝ (Fin d))
    (h : (EuclideanSpace ℝ (Fin d)) → ℝ) : EmpiricalSpace n :=
  fun i => h (x i)
end LeastSquares


