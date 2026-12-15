-- Prove2me | Definitions.hex_ff.hex_be.Def_P06MomentResult
-- name    : P06MomentResult
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-15T01:13:51.065112+00:00
-- url     : https://prove2.me/theorems/ffbe7791-2fc4-5761-b96d-1e22fbe3e174
-- title:
--   Box-constrained moments and attained optima
-- statement:
--   Mass is the integral of the absolute density. The objective is the absolute cubic moment. The density cap is pointwise on the interval; all constraints and the maximum are integral statements, not a discretization.
-- source:
--   P06, continuous moment model, 12 December 2026, cubic saturation bands, 17:48 and 19:38 UTC.

module
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Data.Real.Basic

@[expose] public section
set_option Elab.async false
namespace CubicBox
/-- The signed power moment of a density on the normalized interval `[-1,1]`. -/
noncomputable def densityMoment (f : ℝ → ℝ) (k : ℕ) : ℝ :=
  ∫ x in (-1 : ℝ)..1, x ^ k * f x

/-- The total variation mass of a density on the normalized interval `[-1,1]`. -/
noncomputable def densityMass (f : ℝ → ℝ) : ℝ :=
  ∫ x in (-1 : ℝ)..1, |f x|

/-- The objective is the absolute value of the first moment not constrained to vanish. -/
noncomputable def densityObjective (m : ℕ) (f : ℝ → ℝ) : ℝ :=
  |densityMoment f m|

/-- Feasible normalized bounded densities of prescribed total variation. -/
def FeasibleDensity (m : ℕ) (T : ℝ) (f : ℝ → ℝ) : Prop :=
  (∀ x ∈ Set.Icc (-1 : ℝ) 1, |f x| ≤ 1) ∧
  densityMass f = T ∧
  (∀ k < m, densityMoment f k = 0) ∧
  MeasureTheory.IntegrableOn f (Set.uIoc (-1 : ℝ) 1)

/-- Original units: half-width H, density cap M and absolute mass T. -/
def Physical (m : ℕ) (H M T : ℝ) (f : ℝ → ℝ) :=
  (∀ x ∈ Set.Icc (-H) H, |f x| ≤ M) ∧
  (∫ x in -H..H, |f x|) = T ∧
  (∀ k < m, (∫ x in -H..H, x^k * f x) = 0) ∧
  IntervalIntegrable f MeasureTheory.volume (-H) H

def Sharp (H M T : ℝ) := IsGreatest
    {y : ℝ | ∃ f, Physical 3 H M T f ∧ |∫ x in -H..H, x^3 * f x| = y}
    (H^3*T/4 - H^2*T^2/(16*M))
end CubicBox


