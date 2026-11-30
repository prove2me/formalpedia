-- Prove2me | Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
-- name    : SLT_GaussianSobolevDense_Mollification
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T12:14:07.086413+00:00
-- url     : https://prove2.me/theorems/76d03b23-4411-5770-b4b6-9f1e42b097b5
-- title:
--   Mollification
-- statement:
--   Definitions and structural lemmas for Mollification, from Yuanhe Zhang, Jason D. Lee, Fanghui Liu and contributors (YuanheZ/lean-stat-learning-theory; see pinned Apache-2.0 LICENSE and source headers)'s pinned Statistical learning theory in Lean 4 development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Mollification.lean

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology Convolution Pointwise
namespace GaussianSobolev
variable {n : ℕ}
noncomputable abbrev mulLR : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
end GaussianSobolev


