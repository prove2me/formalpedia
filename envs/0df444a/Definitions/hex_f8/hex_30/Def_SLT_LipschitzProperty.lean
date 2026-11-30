-- Prove2me | Definitions.hex_f8.hex_30.Def_SLT_LipschitzProperty
-- name    : SLT_LipschitzProperty
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T12:18:16.880321+00:00
-- url     : https://prove2.me/theorems/f830e431-d65f-54eb-9389-38d20a6d772b
-- title:
--   Lipschitz Property
-- statement:
--   Definitions and structural lemmas for Lipschitz Property, from Yuanhe Zhang, Jason D. Lee, Fanghui Liu and contributors (YuanheZ/lean-stat-learning-theory; see pinned Apache-2.0 LICENSE and source headers)'s pinned Statistical learning theory in Lean 4 development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LipschitzProperty.lean

import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Finset BigOperators Function
namespace LipschitzConcentration
variable {n : ℕ}
noncomputable def centeredLipschitz (f : (Fin n → ℝ) → ℝ) : (Fin n → ℝ) → ℝ :=
  fun w => f w - ∫ w', f w' ∂(GaussianMeasure.stdGaussianPi n)
end LipschitzConcentration


