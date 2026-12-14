-- Prove2me | Definitions.hex_e2.hex_e9.Def_HyperbolicImmersion_Defs
-- name    : HyperbolicImmersion_Defs
-- status  : Definition
-- author  : @LG
-- created : 2026-12-14T16:32:35.431548+00:00
-- url     : https://prove2.me/theorems/e2e9deb4-2425-50d2-8e2f-32dbb58074f6
-- title:
--   Hyperbolic plane isometric immersion (source verbatim)
-- statement:
--   Transplanted verbatim from the source: upperHalfPlane (the Poincare model U = {p : R x R | 0 < p.2}) and IsSmoothIsometricImmersion f (ContDiffOn R infinity f U, plus the pointwise metric-preservation identity ||fderiv R f p v||^2 = (v.1^2 + v.2^2)/p.2^2 for every p in U and tangent v). The derivative condition forces an immersion; global injectivity (embedding) is not required.
-- source:
--   https://github.com/lefttosolve2/open-math-agents/blob/main/statements/isometric-immersion-hyperbolic-plane-r4.lean

import Mathlib

namespace HyperbolicImmersion

open scoped ContDiff

/-- The upper half-plane, the underlying set of the Poincaré model of the hyperbolic plane. -/
def upperHalfPlane : Set (ℝ × ℝ) := {p | 0 < p.2}

/-- `f` is a smooth (C^∞) isometric immersion of the Poincaré upper half-plane, with metric
`(dx² + dy²) / y²`, into Euclidean `R⁴`. -/
def IsSmoothIsometricImmersion (f : ℝ × ℝ → EuclideanSpace ℝ (Fin 4)) : Prop :=
  ContDiffOn ℝ ∞ f upperHalfPlane ∧
    ∀ p ∈ upperHalfPlane, ∀ v : ℝ × ℝ,
      ‖fderiv ℝ f p v‖ ^ 2 = (v.1 ^ 2 + v.2 ^ 2) / p.2 ^ 2

end HyperbolicImmersion


