-- Prove2me | Definitions.hex_b1.hex_36.Def_SLT_LeastSquares_SubGaussianity
-- name    : SLT_LeastSquares_SubGaussianity
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T12:34:59.894899+00:00
-- url     : https://prove2.me/theorems/b1360d08-e8b8-587f-be6b-9b3740ed449c
-- title:
--   Sub Gaussianity
-- statement:
--   Definitions and structural lemmas for Sub Gaussianity, from Yuanhe Zhang, Jason D. Lee, Fanghui Liu and contributors (YuanheZ/lean-stat-learning-theory; see pinned Apache-2.0 LICENSE and source headers)'s pinned Statistical learning theory in Lean 4 development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/SubGaussianity.lean

import Mathlib
import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory GaussianMeasure
namespace LeastSquares
variable {X : Type*}
noncomputable def empiricalProcess (n : ℕ) (x : Fin n → X) (g : X → ℝ) (w : Fin n → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i, w i * g (x i)
def diffValues (n : ℕ) (x : Fin n → X) (g₁ g₂ : X → ℝ) : Fin n → ℝ :=
  fun i => g₁ (x i) - g₂ (x i)
noncomputable def subGaussianParam (n : ℕ) : ℝ := 1 / Real.sqrt n
end LeastSquares


