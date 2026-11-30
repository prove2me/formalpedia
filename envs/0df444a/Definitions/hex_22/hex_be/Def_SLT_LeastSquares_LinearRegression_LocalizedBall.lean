-- Prove2me | Definitions.hex_22.hex_be.Def_SLT_LeastSquares_LinearRegression_LocalizedBall
-- name    : SLT_LeastSquares_LinearRegression_LocalizedBall
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T12:49:29.534104+00:00
-- url     : https://prove2.me/theorems/22be8f5c-abb0-5623-ba45-19fa777b81d0
-- title:
--   Localized Ball
-- statement:
--   Definitions and structural lemmas for Localized Ball, from Yuanhe Zhang, Jason D. Lee, Fanghui Liu and contributors (YuanheZ/lean-stat-learning-theory; see pinned Apache-2.0 LICENSE and source headers)'s pinned Statistical learning theory in Lean 4 development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/LocalizedBall.lean

import Definitions.hex_9b.hex_d8.Def_SLT_LeastSquares_LinearRegression_DesignMatrix
import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
namespace LeastSquares
variable {n d : ℕ}
def linearLocalizedBall (n d : ℕ) (δ : ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    Set ((EuclideanSpace ℝ (Fin d)) → ℝ) :=
  localizedBall (linearPredictorClass d) δ x
def linearLocalizedBallImage (n d : ℕ) (δ : ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    Set (EmpiricalSpace n) :=
  empiricalMetricImage n x '' linearLocalizedBall n d δ x
noncomputable def linearCoveringNumber (n d : ℕ) (s δ : ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    WithTop ℕ :=
  coveringNumber s (linearLocalizedBallImage n d δ x)
end LeastSquares


