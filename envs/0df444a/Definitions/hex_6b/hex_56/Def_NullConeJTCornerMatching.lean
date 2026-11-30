-- Prove2me | Definitions.hex_6b.hex_56.Def_NullConeJTCornerMatching
-- name    : NullConeJTCornerMatching
-- status  : Definition
-- author  : @scuba8684
-- created : 2026-11-30T06:48:34.150719+00:00
-- url     : https://prove2.me/theorems/6b5644b7-e383-50a8-a296-43b56d00db66
-- title:
--   JT gravity §2.1 — Null rays, cap, and corner traces
-- statement:
--   Define the oriented pullbacks of the published JT potential, the clock and Lorentz variations, the regularity of a null ray or cap, and the trace matching at their shared endpoint.
-- source:
--   Venkatesa Chandrasekaran, arXiv:2611.34924v1, §2.1 Eq. (2.7) and §2.2 Figure 5b. https://arxiv.org/html/2611.34924v1#S2.E7

import Definitions.hex_36.hex_cc.Def_NullConeJTSymplecticPotential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open MeasureTheory Set

namespace NullConeJT

/-- Evaluate a chart covector on a chart tangent. -/
def jtCovectorValue (α k : Point) : ℝ := α.1 * k.1 + α.2 * k.2

noncomputable def jtAlong (α : OneForm) (curve : ℝ → Point) (t : ℝ) : ℝ :=
  jtCovectorValue (α (curve t)) (deriv curve t)

/-- Restrict the independent bulk Euler variation to a spin-connection test. -/
def jtSpinTest (q : Point) : JTChartFields where
  e0 _ := 0
  e1 _ := 0
  spin _ := q
  multipliers _ _ := 0
  scalar _ := 0

/-- First-order variation of a pulled-back one-form under `p ↦ p + t • χ p`.
The basis tangents are pushed forward by `1 + t Dχ`. -/
noncomputable def jtClockCovector (χ : Point → Point) (α : OneForm) (p : Point) : Point :=
  let along := fun (k : Point) (t : ℝ) =>
    jtCovectorValue (α (p + t • χ p)) (k + t • fderiv ℝ χ p k)
  (deriv (along (1, 0)) 0, deriv (along (0, 1)) 0)

noncomputable def jtUnitClockVariation (χ : Point → Point) (f : JTChartFields) : JTChartFields where
  e0 := jtClockCovector χ f.e0
  e1 := jtClockCovector χ f.e1
  spin := jtClockCovector χ f.spin
  multipliers _ _ := 0
  scalar _ := 0

/-- One ray or cap, with its scalar variation at fixed pulled-back coordinate and
its infinitesimal Lorentz rapidity in a common chart orientation. -/
structure JTCornerPiece where
  path : ℝ → Point
  fields : JTChartFields
  boost : Point → ℝ
  matterVariation : Point → ℝ

/-- With the rapidity convention `δω = dβ`, the coframe boost is
`δe0 = -β e1` and `δe1 = -β e0`. -/
noncomputable def jtCornerVariation (χ : Point → Point) (du : ℝ) (s : JTCornerPiece) : JTChartFields where
  e0 p := du • jtClockCovector χ s.fields.e0 p - s.boost p • s.fields.e1 p
  e1 p := du • jtClockCovector χ s.fields.e1 p - s.boost p • s.fields.e0 p
  spin p := du • jtClockCovector χ s.fields.spin p + jtDifferential s.boost p
  multipliers _ _ := 0
  scalar := s.matterVariation

def jtCornerCharge (s : JTCornerPiece) (t : ℝ) : ℝ := s.fields.multipliers 2 (s.path t)

def jtBoostBoundary (s : JTCornerPiece) (t : ℝ) : ℝ :=
  jtCornerCharge s t * s.boost (s.path t)

def jtCornerTrace (s : JTCornerPiece) (t : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (jtCornerCharge s t, s.boost (s.path t), s.fields.scalar (s.path t), s.matterVariation (s.path t))

/-- Match the point, coframe, dilaton, infinitesimal frame and both scalar traces. -/
def jtCapJoint (s : JTCornerPiece) (t : ℝ) (s' : JTCornerPiece) (t' : ℝ) : Prop :=
  s.path t = s'.path t' ∧ s.fields.e0 (s.path t) = s'.fields.e0 (s'.path t') ∧
  s.fields.e1 (s.path t) = s'.fields.e1 (s'.path t') ∧ jtCornerTrace s t = jtCornerTrace s' t'

noncomputable def jtPieceClock (χ : Point → Point) (s : JTCornerPiece) : ℝ → ℝ :=
  jtAlong (jtSymplecticPotential s.fields (jtUnitClockVariation χ s.fields)) s.path

noncomputable def jtPieceMatter (s : JTCornerPiece) (t : ℝ) : ℝ :=
  -(s.matterVariation (s.path t) * jtAlong (jtScalarCurrent s.fields) s.path t)

noncomputable def jtRayMatter (s : JTCornerPiece) (t : ℝ) : ℝ :=
  deriv (s.fields.scalar ∘ s.path) t * s.matterVariation (s.path t)

noncomputable def jtCapMomentum (s : JTCornerPiece) (t : ℝ) : ℝ :=
  (jtDifferential s.fields.scalar (s.path t)).1 * (deriv s.path t).2

/-- Analytic regularity on a single compact parameter interval in the chart. -/
structure JTCornerRegular (L : ℝ) (χ : Point → Point) (s : JTCornerPiece) (a b : ℝ) : Prop where
  conformal : ∀ t ∈ uIcc a b, ∃ k : ℝ, k ≠ 0 ∧
    s.fields.e0 (s.path t) = (k, 0) ∧ s.fields.e1 (s.path t) = (0, k)
  differentiablePath : ∀ t ∈ uIcc a b, DifferentiableAt ℝ s.path t
  differentiableDilaton : ∀ t ∈ uIcc a b, DifferentiableAt ℝ (s.fields.multipliers 2) (s.path t)
  differentiableBoost : ∀ t ∈ uIcc a b, DifferentiableAt ℝ s.boost (s.path t)
  differentiableScalar : ∀ t ∈ uIcc a b, DifferentiableAt ℝ s.fields.scalar (s.path t)
  spinStationary : ∀ t ∈ uIcc a b, ∀ q : Point,
    jtEulerVariation L s.fields (jtSpinTest q) (s.path t) = 0
  clockIntegrable : IntervalIntegrable (jtPieceClock χ s) volume a b
  boostIntegrable : IntervalIntegrable (deriv (jtBoostBoundary s)) volume a b
  matterIntegrable : IntervalIntegrable (jtPieceMatter s) volume a b

/-- Traverse the left ray toward the cap, then the cap and the right ray. -/
noncomputable def jtSliceIntegral (ε a b : ℝ) (l c r : ℝ → ℝ) : ℝ :=
  (∫ v in 1..ε, l v) + (∫ x in a..b, c x) + (∫ v in ε..1, r v)

noncomputable def jtClockMomentum (χ : Point → Point) (ε a b : ℝ) (l c r : JTCornerPiece) : ℝ :=
  jtSliceIntegral ε a b (jtPieceClock χ l) (jtPieceClock χ c) (jtPieceClock χ r)

noncomputable def jtIntegratedPotential (χ : Point → Point) (du ε a b : ℝ) (l c r : JTCornerPiece) : ℝ :=
  let potential := fun s : JTCornerPiece =>
    jtAlong (jtSymplecticPotential s.fields (jtCornerVariation χ du s)) s.path
  jtSliceIntegral ε a b (potential l) (potential c) (potential r)

end NullConeJT


