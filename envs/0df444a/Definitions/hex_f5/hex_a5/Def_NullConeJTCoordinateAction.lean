-- Prove2me | Definitions.hex_f5.hex_a5.Def_NullConeJTCoordinateAction
-- name    : NullConeJTCoordinateAction
-- status  : Definition
-- author  : @scuba8684
-- created : 2026-11-30T04:53:45.949082+00:00
-- url     : https://prove2.me/theorems/f5a5bd64-46be-4e92-a5ff-a278855a5d17
-- title:
--   JT gravity §2.1 — Oriented coordinate action and curvature
-- statement:
--   In coordinates ordered as time and space, a one-form is represented by its two coefficients. The determinant of the coframe gives the coefficient of the oriented area form. This file defines the coefficients of the torsion and curvature forms and the coframe contraction used for the minimally coupled scalar term. It represents the action by integrating the coordinate density and adding a supplied boundary contribution. Interior multiplier variations can keep this contribution fixed.
-- source:
--   Chandrasekaran, arXiv:2611.34924v1, Eq. (2.2). https://arxiv.org/html/2611.34924v1#S2.E2

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory
open scoped BigOperators

namespace NullConeJT

/-- Coordinates in an oriented two-dimensional chart, ordered as time and space. -/
abbrev Point := ℝ × ℝ
abbrev OneForm := Point → ℝ × ℝ

/-- Coefficient relative to the oriented coordinate area form. -/
def wedge (a b : ℝ × ℝ) : ℝ := a.1 * b.2 - a.2 * b.1

noncomputable def exterior (a : OneForm) (p : Point) : ℝ :=
  deriv (fun t => (a (t, p.2)).2) p.1 - deriv (fun s => (a (p.1, s)).1) p.2

/-- The two torsion coefficients and the dilaton curvature constraint in Eq. (2.2). -/
noncomputable def constraints (e0 e1 ω : OneForm) (L : ℝ) (p : Point) : Fin 3 → ℝ :=
  ![exterior e0 p + wedge (ω p) (e1 p), exterior e1 p + wedge (ω p) (e0 p),
    exterior ω p + (L ^ 2)⁻¹ * wedge (e0 p) (e1 p)]

/-- The scalar curvature obtained by contracting the spin curvature in two dimensions. -/
noncomputable def scalarCurvature (e0 e1 ω : OneForm) (p : Point) : ℝ :=
  2 * exterior ω p / wedge (e0 p) (e1 p)

/-- Evaluate the metric from the coframe and the signature `(-,+)`. -/
def metric (e0 e1 : OneForm) (p : Point) (v w : ℝ × ℝ) : ℝ :=
  let applyForm := fun (a u : ℝ × ℝ) => a.1 * u.1 + a.2 * u.2
  show ℝ from -(applyForm (e0 p) v * applyForm (e0 p) w) + applyForm (e1 p) v * applyForm (e1 p) w

/-- The coefficient of the minimally coupled scalar Lagrangian in a nondegenerate coframe. -/
noncomputable def scalarDensity (e0 e1 : OneForm) (φ : Point → ℝ) (p : Point) : ℝ :=
  let dφ : ℝ × ℝ := (deriv (fun t => φ (t, p.2)) p.1, deriv (fun s => φ (p.1, s)) p.2)
  let volume := wedge (e0 p) (e1 p)
  let timeComponent := wedge dφ (e1 p) / volume
  let spaceComponent := wedge (e0 p) dφ / volume
  show ℝ from -(1 / 2) * (-(timeComponent ^ 2) + spaceComponent ^ 2) * volume

/-- The multipliers in order are `Y₀`, `Y₁`, and `Φ`. -/
noncomputable def density (e0 e1 ω : OneForm) (L : ℝ) (multipliers : Fin 3 → Point → ℝ)
    (φ : Point → ℝ) (p : Point) : ℝ :=
  (∑ i, multipliers i p * constraints e0 e1 ω L p i) + scalarDensity e0 e1 φ p

/-- Eq. (2.2) in an oriented chart, with the boundary contribution supplied separately. -/
noncomputable def action (D : Set Point) (e0 e1 ω : OneForm) (L : ℝ)
    (multipliers : Fin 3 → Point → ℝ) (φ : Point → ℝ) (boundary : ℝ) : ℝ :=
  (∫ p in D, density e0 e1 ω L multipliers φ p) + boundary

end NullConeJT


