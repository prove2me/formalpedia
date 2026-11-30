-- Prove2me | Definitions.hex_c7.hex_7c.Def_NullConeJTDilatonHessian
-- name    : NullConeJTDilatonHessian
-- status  : Definition
-- author  : @scuba8684
-- created : 2026-11-30T07:05:13.619127+00:00
-- url     : https://prove2.me/theorems/c77c39a4-f652-558a-a243-4d4b24f53d33
-- title:
--   JT gravity §2.1 — Covariant dilaton Hessian and Lorentzian coframe trace
-- statement:
--   Define the pointwise first-order JT solution condition, the Hessian in the common coframe, and its contraction in the dual Lorentz orthonormal frame.
-- source:
--   Venkatesa Chandrasekaran, arXiv:2611.34924v1, §2.1, Eq. (2.8) from the JT action Eq. (2.2). https://arxiv.org/html/2611.34924v1#S2.E8

import Definitions.hex_6b.hex_56.Def_NullConeJTCornerMatching

open Set

namespace NullConeJT

/-- The pointwise bulk equations furnished by the first variation of the JT action. -/
def jtBulkStationaryOn (L : ℝ) (D : Set Point) (f : JTChartFields) : Prop :=
  ∀ p ∈ D, ∀ v, jtEulerVariation L f v p = 0

noncomputable def jtTimeCoeff (a b q : Point) : ℝ := wedge q b / wedge a b

noncomputable def jtSpaceCoeff (a b q : Point) : ℝ := wedge a q / wedge a b

/-- The time vector of the frame dual to the coframe `(a, b)`. -/
noncomputable def jtTimeVector (a b : Point) : Point := (wedge a b)⁻¹ • (b.2, -b.1)

/-- The space vector of the frame dual to the coframe `(a, b)`. -/
noncomputable def jtSpaceVector (a b : Point) : Point := (wedge a b)⁻¹ • (-a.2, a.1)

/-- The Hessian `∇dΦ` computed in a coframe with the JT spin convention
`∇e⁰ = -ω ⊗ e¹` and `∇e¹ = -ω ⊗ e⁰`. -/
noncomputable def jtCovariantHessian (e0 e1 ω : OneForm) (Φ : Point → ℝ)
    (p v w : Point) : ℝ :=
  let A := fun x => jtTimeCoeff (e0 x) (e1 x) (jtDifferential Φ x)
  let B := fun x => jtSpaceCoeff (e0 x) (e1 x) (jtDifferential Φ x)
  (jtCovectorValue (jtDifferential A p) v - B p * jtCovectorValue (ω p) v) * jtCovectorValue (e0 p) w +
    (jtCovectorValue (jtDifferential B p) v - A p * jtCovectorValue (ω p) v) * jtCovectorValue (e1 p) w

/-- In the dual orthonormal frame, the Lorentzian trace is `-H₀₀ + H₁₁`. -/
noncomputable def jtCoframeTrace (a b : Point) (H : Point → Point → ℝ) : ℝ :=
  -H (jtTimeVector a b) (jtTimeVector a b) + H (jtSpaceVector a b) (jtSpaceVector a b)

end NullConeJT


