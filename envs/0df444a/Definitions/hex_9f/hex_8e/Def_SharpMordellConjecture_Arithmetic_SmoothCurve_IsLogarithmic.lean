-- Prove2me | Definitions.hex_9f.hex_8e.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_IsLogarithmic
-- name    : SharpMordellConjecture_Arithmetic_SmoothCurve_IsLogarithmic
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:40:56.988895+00:00
-- url     : https://prove2.me/theorems/9f8e20c9-1d22-5d06-9c23-f1dcc5e6ffbb
-- title:
--   Logarithmic differential form
-- statement:
--   A predicate that a tensor of Kahler differentials is, at each valuation ring compatible with an absolute value, a multiple of a power of a logarithmic derivative.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:412

import Mathlib
import Definitions.hex_55.hex_3b.Def_Common_Arithmetic_SmoothCurve_power

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SharpMordellConjecture
noncomputable section
namespace Arithmetic.SmoothCurve
open CategoryTheory AlgebraicGeometry Module NumberField MeasureTheory PiTensorProduct KaehlerDifferential
open scoped LaurentSeries TensorProduct ENNReal
section
variable (k : Type) {K : Type} [Field k] [Field K] [Algebra k K] (m : ℕ)

variable {k m} in
def IsLogarithmic (ω : ⨂[K]^m Ω[K⁄k]) (v : AbsoluteValue k ℝ) : Prop := ∀ W : ValuationSubring K,
  (∀ a, algebraMap k K a ∈ W ↔ v a ≤ 1) → ∃ c ∈ W, ∃ u : K, ω = c • Common.Arithmetic.SmoothCurve.power k m (u⁻¹ • D k K u)


