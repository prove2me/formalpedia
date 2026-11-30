-- Prove2me | Definitions.hex_36.hex_cc.Def_NullConeJTSymplecticPotential
-- name    : NullConeJTSymplecticPotential
-- status  : Definition
-- author  : @scuba8684
-- created : 2026-11-30T06:29:08.016412+00:00
-- url     : https://prove2.me/theorems/36ccc7c0-19de-5e69-b779-b0c584097e9a
-- title:
--   JT gravity §2.1 — Field variations and the bulk symplectic potential
-- statement:
--   The chart fields and their variations use the coframe, spin connection, multipliers, and scalar in the published JT action. The definitions specify the Hodge star in the oriented Lorentzian coframe, the bulk first variation, and its one-form potential. The variation theorem verifies the pairing and the splitting into the bulk Euler terms and the exterior derivative of the potential.
-- source:
--   Chandrasekaran, arXiv:2611.34924v1, Eqs. (2.2) and (2.6). https://arxiv.org/html/2611.34924v1#S2.E6

import Definitions.hex_f5.hex_a5.Def_NullConeJTCoordinateAction

open scoped BigOperators

namespace NullConeJT

/-- The fields of the coordinate JT action. The same structure represents a field variation. -/
structure JTChartFields where
  e0 : OneForm
  e1 : OneForm
  spin : OneForm
  multipliers : Fin 3 → Point → ℝ
  scalar : Point → ℝ

def shiftJTFields (f variation : JTChartFields) (t : ℝ) : JTChartFields where
  e0 p := f.e0 p + t • variation.e0 p
  e1 p := f.e1 p + t • variation.e1 p
  spin p := f.spin p + t • variation.spin p
  multipliers i p := f.multipliers i p + t * variation.multipliers i p
  scalar p := f.scalar p + t * variation.scalar p

noncomputable def jtDifferential (f : Point → ℝ) (p : Point) : Point :=
  (deriv (fun t => f (t, p.2)) p.1, deriv (fun s => f (p.1, s)) p.2)

/-- In the oriented coframe with signature `(-,+)`, the Hodge star sends
`e0` to `-e1` and `e1` to `-e0`. -/
noncomputable def jtHodgeCovector (a b q : Point) : Point :=
  -((wedge q b / wedge a b) • b + (wedge a q / wedge a b) • a)

noncomputable def jtScalarCurrent (f : JTChartFields) : OneForm :=
  fun p => jtHodgeCovector (f.e0 p) (f.e1 p) (jtDifferential f.scalar p)

/-- The three one-form terms of Eq. (2.6). -/
noncomputable def jtSymplecticPotential (f v : JTChartFields) : OneForm :=
  fun p => f.multipliers 0 p • v.e0 p + f.multipliers 1 p • v.e1 p +
    f.multipliers 2 p • v.spin p - v.scalar p • jtScalarCurrent f p

/-- The bulk density of Eq. (2.2), evaluated on the indicated coordinate fields. -/
noncomputable def jtBulkDensity (L : ℝ) (f : JTChartFields) (p : Point) : ℝ :=
  density f.e0 f.e1 f.spin L f.multipliers f.scalar p

/-- Variation of the matter density when only the coframe is varied. -/
noncomputable def jtMatterCoframeVariation (a b q da db : Point) : ℝ :=
  let J := wedge a b
  let c0 := wedge q b / J
  let c1 := wedge a q / J
  c0 * wedge q db - c1 * wedge da q -
    (1 / 2) * (c0 ^ 2 - c1 ^ 2) * (wedge da b + wedge a db)

/-- The variation terms that are algebraic in the variations, prior to
integrating the spacetime derivative terms by parts. -/
noncomputable def jtAlgebraicVariation (L : ℝ) (f v : JTChartFields) (p : Point) : ℝ :=
  (∑ i, v.multipliers i p * constraints f.e0 f.e1 f.spin L p i) +
  f.multipliers 0 p * (wedge (v.spin p) (f.e1 p) + wedge (f.spin p) (v.e1 p)) +
  f.multipliers 1 p * (wedge (v.spin p) (f.e0 p) + wedge (f.spin p) (v.e0 p)) +
  f.multipliers 2 p * ((L ^ 2)⁻¹ * (wedge (v.e0 p) (f.e1 p) + wedge (f.e0 p) (v.e1 p))) +
  jtMatterCoframeVariation (f.e0 p) (f.e1 p) (jtDifferential f.scalar p) (v.e0 p) (v.e1 p)

/-- The remaining bulk field-equation terms after the exterior derivative has been extracted. -/
noncomputable def jtEulerVariation (L : ℝ) (f v : JTChartFields) (p : Point) : ℝ :=
  jtAlgebraicVariation L f v p -
    wedge (jtDifferential (f.multipliers 0) p) (v.e0 p) -
    wedge (jtDifferential (f.multipliers 1) p) (v.e1 p) -
    wedge (jtDifferential (f.multipliers 2) p) (v.spin p) +
    v.scalar p * exterior (jtScalarCurrent f) p

end NullConeJT


