-- Prove2me | Definitions.hex_ee.hex_2e.Def_SLT_LeastSquares_LinearRegression_MinimaxRate
-- name    : SLT_LeastSquares_LinearRegression_MinimaxRate
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T13:08:41.342643+00:00
-- url     : https://prove2.me/theorems/ee2ecab9-281b-5488-8966-1480df6137ee
-- title:
--   Minimax Rate
-- statement:
--   Definitions and structural lemmas for Minimax Rate, from Yuanhe Zhang, Jason D. Lee, Fanghui Liu and contributors (YuanheZ/lean-stat-learning-theory; see pinned Apache-2.0 LICENSE and source headers)'s pinned Statistical learning theory in Lean 4 development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/LinearRegression/MinimaxRate.lean

import Definitions.hex_8f.hex_60.Def_SLT_LeastSquares_MasterErrorBound
import Definitions.hex_fa.hex_44.Def_SLT_LeastSquares_LinearRegression_GaussianComplexity
import Definitions.hex_6a.hex_79.Def_SLT_LeastSquares_DudleyApplication
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory GaussianMeasure
namespace LeastSquares
variable {n d : ℕ}
noncomputable def linear_C1 : ℝ := 96 * Real.sqrt 2
noncomputable def linear_δ_star (σ : ℝ) (d n : ℕ) : ℝ :=
  2 * σ * linear_C1 * Real.sqrt d / Real.sqrt n
noncomputable def linear_C₁ : ℝ := 16 * (192 * Real.sqrt 2)^2
noncomputable def linear_C₂ : ℝ := (192 * Real.sqrt 2)^2 / 2
noncomputable def linear_δ_star_rank (σ : ℝ) (r n : ℕ) : ℝ :=
  2 * σ * linear_C1 * Real.sqrt r / Real.sqrt n
noncomputable def linear_C₁_rank : ℝ := 16 * (192 * Real.sqrt 2)^2
noncomputable def linear_C₂_rank : ℝ := (192 * Real.sqrt 2)^2 / 2
end LeastSquares


