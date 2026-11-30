-- Prove2me | Definitions.hex_5b.hex_56.Def_SLT_LeastSquares_LinearRegression_IntegralBounds
-- name    : SLT_LeastSquares_LinearRegression_IntegralBounds
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T12:59:19.135667+00:00
-- url     : https://prove2.me/theorems/5b567bfe-00b4-599c-932c-ae5c2a3f063a
-- title:
--   Integral Bounds
-- statement:
--   Definitions and structural lemmas for Integral Bounds, from Yuanhe Zhang, Jason D. Lee, Fanghui Liu and contributors (YuanheZ/lean-stat-learning-theory; see pinned Apache-2.0 LICENSE and source headers)'s pinned Statistical learning theory in Lean 4 development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/IntegralBounds.lean

import Mathlib
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal


