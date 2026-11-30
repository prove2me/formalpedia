-- Prove2me | Definitions.hex_98.hex_4a.Def_SLT_LeastSquares_LinearRegression_EntropyIntegral
-- name    : SLT_LeastSquares_LinearRegression_EntropyIntegral
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T13:02:48.325395+00:00
-- url     : https://prove2.me/theorems/984a607f-21c8-551b-b935-1db409057fc9
-- title:
--   Entropy Integral
-- statement:
--   Definitions and structural lemmas for Entropy Integral, from Yuanhe Zhang, Jason D. Lee, Fanghui Liu and contributors (YuanheZ/lean-stat-learning-theory; see pinned Apache-2.0 LICENSE and source headers)'s pinned Statistical learning theory in Lean 4 development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/EntropyIntegral.lean

import Definitions.hex_6a.hex_4e.Def_SLT_LeastSquares_LinearRegression_EuclideanReduction
import Definitions.hex_5b.hex_56.Def_SLT_LeastSquares_LinearRegression_IntegralBounds
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
namespace LeastSquares
variable {n d : ℕ}
noncomputable def linearEntropyIntegral (n d : ℕ) (δ D : ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) : ℝ :=
  entropyIntegral (linearLocalizedBallImage n d δ x) D
end LeastSquares


