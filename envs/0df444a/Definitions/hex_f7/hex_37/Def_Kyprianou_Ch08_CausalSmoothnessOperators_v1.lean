-- Prove2me | Definitions.hex_f7.hex_37.Def_Kyprianou_Ch08_CausalSmoothnessOperators_v1
-- name    : Kyprianou_Ch08_CausalSmoothnessOperators_v1
-- status  : Definition
-- author  : @WillR
-- created : 2026-12-05T12:31:08.97373+00:00
-- url     : https://prove2.me/theorems/f7370e43-cf54-5861-8150-857a18d0b2c0
-- title:
--   Causal convolution, smooth cutoff commutator and localization geometry
-- statement:
--   Define the causal translated convolution operator, its commutator with multiplication by a smooth cutoff, and the compact cutoff geometry around a positive level. These objects support the local regularity argument for renewal densities.
-- source:
--   Kyprianou (2006), Exercise 8.4, supporting regularity lemmas.

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
open MeasureTheory Set Filter Function Metric
open scoped Topology ContDiff
set_option autoImplicit false

namespace Kyprianou.Ch08.StageB

noncomputable def boundedTranslateIntegralV1 (H f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t : ℝ, H t * f (x-t)

noncomputable def shiftCommutatorV1 (H χ u : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t : ℝ, H t * (χ x - χ (x-t)) * u (x-t)

structure PositiveRegularityCutoffsV1 (x₀ : ℝ) where
  χ : ℝ → ℝ
  η : ℝ → ℝ
  β : ℝ → ℝ
  χsmooth : ContDiff ℝ ∞ χ
  ηsmooth : ContDiff ℝ ∞ η
  βsmooth : ContDiff ℝ ∞ β
  χcompact : HasCompactSupport χ
  ηcompact : HasCompactSupport η
  βcompact : HasCompactSupport β
  χone : χ =ᶠ[𝓝 x₀] 1
  χsupport : ∀ x, χ x ≠ 0 → x₀/2 < x ∧ x < 3*x₀/2
  ηsupport : ∀ x, η x ≠ 0 → x₀/8 < x
  ηone : ∀ x, x₀/4 ≤ x → x ≤ 3*x₀/2 → η x = 1
  βone : ∀ x, 0 ≤ x → x ≤ 3*x₀/2 → β x = 1
  βsupport : ∀ x ≥ 3*x₀, β x = 0
  ηrange : ∀ x, 0 ≤ η x ∧ η x ≤ 1
  βrange : ∀ x, 0 ≤ β x ∧ β x ≤ 1


end Kyprianou.Ch08.StageB


