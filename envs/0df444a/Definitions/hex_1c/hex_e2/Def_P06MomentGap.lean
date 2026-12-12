-- Prove2me | Definitions.hex_1c.hex_e2.Def_P06MomentGap
-- name    : P06MomentGap
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-12T19:30:38.902902+00:00
-- url     : https://prove2.me/theorems/1ce2a768-cca8-5b57-bf85-8eda3f19255a
-- title:
--   Extremal moments for bounded signed densities on symmetric intervals
-- statement:
--   The objective is the absolute mth moment. All lower power moments vanish, the absolute mass is T and the density has absolute value at most M on the interval from −H to H. The value is the real supremum over integrable densities satisfying these constraints.
-- source:
--   P06 bounded moment extremum, 12 December 2026. Contraction proof and common translations of Chebyshev nodes.

module
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Real.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section
namespace P06MomentGap

/-- The signed power moment of a density on the normalized interval `[-1,1]`. -/
noncomputable def densityMoment (f : ℝ → ℝ) (k : ℕ) : ℝ :=
  ∫ x in (-1 : ℝ)..1, x ^ k * f x

/-- The integral pairing of a density with a polynomial. -/
noncomputable def densityPolynomialAction (f : ℝ → ℝ) (p : Polynomial ℝ) : ℝ :=
  ∫ x in (-1 : ℝ)..1, f x * p.eval x
/-- The total variation mass of a density on the normalized interval `[-1,1]`. -/
noncomputable def densityMass (f : ℝ → ℝ) : ℝ :=
  ∫ x in (-1 : ℝ)..1, |f x|

/-- The objective is the absolute value of the first moment not constrained to vanish. -/
noncomputable def densityObjective (m : ℕ) (f : ℝ → ℝ) : ℝ :=
  |densityMoment f m|

/-- Feasible normalized bounded densities of prescribed small total variation. -/
def FeasibleDensity (m : ℕ) (T : ℝ) (f : ℝ → ℝ) : Prop :=
  (∀ x ∈ Set.Icc (-1 : ℝ) 1, |f x| ≤ 1) ∧
  densityMass f = T ∧
  (∀ k < m, densityMoment f k = 0) ∧
  MeasureTheory.IntegrableOn f (Set.uIoc (-1 : ℝ) 1)

end P06MomentGap

namespace P06MomentGap

/-- Original units: half-width H, density cap M and absolute mass T. -/
def Physical (m : ℕ) (H M T : ℝ) (f : ℝ → ℝ) :=
  (∀ x ∈ Set.Icc (-H) H, |f x| ≤ M) ∧
  (∫ x in -H..H, |f x|) = T ∧
  (∀ k < m, (∫ x in -H..H, x^k * f x) = 0) ∧
  IntervalIntegrable f MeasureTheory.volume (-H) H

noncomputable def best (m : ℕ) (H M T : ℝ) :=
  sSup {y : ℝ | ∃ f, Physical m H M T f ∧ |∫ x in -H..H, x^m * f x| = y}

def Quadratic (m : ℕ) := ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧
    ∀ H M T : ℝ, 0 < H → 0 < M → 0 < T → T/(M*H) < δ →
    (∃ f, Physical m H M T f) ∧
    c * H^(m-1) * T^2/M ≤ H^m / 2^(m-1) * T - best m H M T ∧
    H^m / 2^(m-1) * T - best m H M T ≤ (m:ℝ) / 2^(m-1) * H^(m-1) * T^2/M
end P06MomentGap


