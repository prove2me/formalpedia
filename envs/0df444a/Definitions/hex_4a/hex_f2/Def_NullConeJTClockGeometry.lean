-- Prove2me | Definitions.hex_4a.hex_f2.Def_NullConeJTClockGeometry
-- name    : NullConeJTClockGeometry
-- status  : Definition
-- author  : @scuba8684
-- created : 2026-11-30T05:13:55.331102+00:00
-- url     : https://prove2.me/theorems/4af29f62-a9f3-5855-b222-c66bf62b0633
-- title:
--   JT gravity §2.1 — Proper distance and affine clock in the AdS₂ chart
-- statement:
--   Starting from the AdS₂ coframe of Eq. (2.3), the constant-time slice speed is the square root of the spatial metric on its coordinate tangent. Its oriented integral from the center defines the signed proper distance. The file defines the proposed tip affine coordinate and its inverse, the coordinate connection acceleration, and the cap-clock reading obtained by subtracting the cap origin and multiplying by the distance derivative in the affine parameter at the cap.
-- source:
--   Chandrasekaran, arXiv:2611.34924v1, Eqs. (2.4a–c). https://arxiv.org/html/2611.34924v1#S2.E4.1

import Definitions.hex_f5.hex_a5.Def_NullConeJTCoordinateAction
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

namespace NullConeJT

/-- The metric in the explicit AdS₂ coframe of Eq. (2.3). -/
noncomputable def adsClockMetric (L : ℝ) : Point → (ℝ × ℝ) → (ℝ × ℝ) → ℝ :=
  metric (fun p => (L / Real.cos p.2, 0)) (fun p => (0, L / Real.cos p.2))

/-- Speed of the coordinate curve along a constant-time slice. -/
noncomputable def sliceSpeed (L τ σ : ℝ) : ℝ :=
  Real.sqrt (adsClockMetric L (τ, σ) (0, 1) (0, 1))

/-- The signed proper distance from the center on a constant-time slice. -/
noncomputable def properDistance (L τ σ : ℝ) : ℝ :=
  ∫ s in 0..σ, sliceSpeed L τ s

/-- The length from the left to the right corner on the centered slice. -/
noncomputable def diamondWidth (L σS : ℝ) : ℝ :=
  ∫ s in -σS..σS, sliceSpeed L 0 s

/-- Proposed affine coordinate, with the tip at its origin. -/
noncomputable def tipAffine (L σ : ℝ) : ℝ := L * Real.tan σ

noncomputable def sigmaOfAffine (L u : ℝ) : ℝ := Real.arctan (u / L)

/-- The same spatial distance expressed as a function of the affine coordinate. -/
noncomputable def distanceInAffine (L τ u : ℝ) : ℝ :=
  properDistance L τ (sigmaOfAffine L u)

/-- Contract the coordinate Christoffel coefficients with the velocity twice. -/
noncomputable def adsClockConnectionAcceleration (L σ : ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  let basis : Fin 2 → ℝ × ℝ := ![(1, 0), (0, 1)]
  let g := fun (s : ℝ) (a b : Fin 2) => adsClockMetric L (0, s) (basis a) (basis b)
  let inverse := fun (s : ℝ) (a b : Fin 2) => if a = b then (g s a a)⁻¹ else 0
  let partialMetric := fun (s : ℝ) (a b c : Fin 2) => if a = 0 then 0 else deriv (fun t => g t b c) s
  let gamma := fun (s : ℝ) (a b c : Fin 2) =>
    (1 / 2) * (∑ d : Fin 2, inverse s a d *
      (partialMetric s b d c + partialMetric s c d b - partialMetric s d b c))
  let vel : Fin 2 → ℝ := ![v.1, v.2]
  let accel := fun a => ∑ b : Fin 2, ∑ c : Fin 2, gamma σ a b c * vel b * vel c
  (accel 0, accel 1)

/-- Clock value at the corner, subtracting its cap origin and normalizing its tangent there. -/
noncomputable def capClock (L σc σS : ℝ) : ℝ :=
  deriv (distanceInAffine L (σc - σS)) (tipAffine L σc) *
    (tipAffine L σS - tipAffine L σc)

end NullConeJT


