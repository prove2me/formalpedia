-- Prove2me | Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
-- name    : SLT_GaussianMeasure
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T12:04:07.928541+00:00
-- url     : https://prove2.me/theorems/9304cf61-3226-51f6-ae5b-5b0a76cb8d1e
-- title:
--   Gaussian Measure
-- statement:
--   Definitions and structural lemmas for Gaussian Measure, from Yuanhe Zhang, Jason D. Lee, Fanghui Liu and contributors (YuanheZ/lean-stat-learning-theory; see pinned Apache-2.0 LICENSE and source headers)'s pinned Statistical learning theory in Lean 4 development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianMeasure.lean

import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Finset BigOperators
namespace GaussianMeasure
variable {n : ℕ}
noncomputable def stdGaussianPi (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n => gaussianReal 0 1
instance stdGaussianPi_isProbabilityMeasure : IsProbabilityMeasure (stdGaussianPi n) := by
  unfold stdGaussianPi
  infer_instance
instance stdGaussianPi_isFiniteMeasure : IsFiniteMeasure (stdGaussianPi n) :=
  inferInstance
instance stdGaussianPi_isSigmaFinite : SigmaFinite (stdGaussianPi n) := by
  unfold stdGaussianPi
  infer_instance
noncomputable def stdGaussianE (n : ℕ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  Measure.map (EuclideanSpace.equiv (Fin n) ℝ).symm (stdGaussianPi n)
instance stdGaussianE_isProbabilityMeasure : IsProbabilityMeasure (stdGaussianE n) := by
  unfold stdGaussianE
  apply MeasureTheory.Measure.isProbabilityMeasure_map
  exact (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.measurable.aemeasurable
end GaussianMeasure


