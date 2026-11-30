-- Prove2me | Definitions.hex_fa.hex_44.Def_SLT_LeastSquares_LinearRegression_GaussianComplexity
-- name    : SLT_LeastSquares_LinearRegression_GaussianComplexity
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T13:04:31.519417+00:00
-- url     : https://prove2.me/theorems/fa442e1f-c072-58e5-89a5-4fc53cc963fd
-- title:
--   Gaussian Complexity
-- statement:
--   Definitions and structural lemmas for Gaussian Complexity, from Yuanhe Zhang, Jason D. Lee, Fanghui Liu and contributors (YuanheZ/lean-stat-learning-theory; see pinned Apache-2.0 LICENSE and source headers)'s pinned Statistical learning theory in Lean 4 development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/GaussianComplexity.lean

import Definitions.hex_98.hex_4a.Def_SLT_LeastSquares_LinearRegression_EntropyIntegral
import Definitions.hex_73.hex_fa.Def_SLT_LeastSquares_LinearRegression_EmpiricalProcess
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
namespace LeastSquares
variable {n d : ℕ}
end LeastSquares


