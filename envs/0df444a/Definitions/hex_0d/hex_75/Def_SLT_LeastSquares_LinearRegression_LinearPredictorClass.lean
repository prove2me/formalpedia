-- Prove2me | Definitions.hex_0d.hex_75.Def_SLT_LeastSquares_LinearRegression_LinearPredictorClass
-- name    : SLT_LeastSquares_LinearRegression_LinearPredictorClass
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T12:42:26.856136+00:00
-- url     : https://prove2.me/theorems/0d752569-10aa-5ce7-847b-a1d696d2ced4
-- title:
--   Linear Predictor Class
-- statement:
--   Definitions and structural lemmas for Linear Predictor Class, from Yuanhe Zhang, Jason D. Lee, Fanghui Liu and contributors (YuanheZ/lean-stat-learning-theory; see pinned Apache-2.0 LICENSE and source headers)'s pinned Statistical learning theory in Lean 4 development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/LinearPredictorClass.lean

import Mathlib
import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
namespace LeastSquares
variable {n d : ℕ}
def linearPredictorClass (d : ℕ) : Set ((EuclideanSpace ℝ (Fin d)) → ℝ) :=
  {f | ∃ θ : EuclideanSpace ℝ (Fin d), f = fun x => @inner ℝ _ _ θ x}
end LeastSquares


