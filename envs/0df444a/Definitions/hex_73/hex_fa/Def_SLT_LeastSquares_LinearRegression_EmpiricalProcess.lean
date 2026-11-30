-- Prove2me | Definitions.hex_73.hex_fa.Def_SLT_LeastSquares_LinearRegression_EmpiricalProcess
-- name    : SLT_LeastSquares_LinearRegression_EmpiricalProcess
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T12:49:56.070255+00:00
-- url     : https://prove2.me/theorems/73fa734a-da44-515f-afe3-423989199d30
-- title:
--   Empirical Process
-- statement:
--   Definitions and structural lemmas for Empirical Process, from Yuanhe Zhang, Jason D. Lee, Fanghui Liu and contributors (YuanheZ/lean-stat-learning-theory; see pinned Apache-2.0 LICENSE and source headers)'s pinned Statistical learning theory in Lean 4 development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/EmpiricalProcess.lean

import Definitions.hex_22.hex_be.Def_SLT_LeastSquares_LinearRegression_LocalizedBall
import Definitions.hex_6a.hex_79.Def_SLT_LeastSquares_DudleyApplication
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set GaussianMeasure
open scoped NNReal ENNReal
namespace LeastSquares
variable {n d : ℕ}
end LeastSquares


