-- Prove2me | Definitions.hex_91.hex_21.Def_Sublemma_Rem_mo_206131
-- name    : Sublemma_Rem_mo_206131
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:23:45.855646+00:00
-- url     : https://prove2.me/theorems/9121fba8-14c6-57a7-bc36-0890f8ca8a6e
-- title:
--   Helpers for mo:206131
-- statement:
--   Lean definitions for A two-ended refinement of the local Günther inequality.
--
--   Source: https://mathoverflow.net/questions/206131
-- source:
--   https://mathoverflow.net/questions/206131

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option autoImplicit false

open scoped BigOperators Interval
open Set

namespace Problem

abbrev Index (k : ℕ) := Fin (k + 1)
abbrev Point (k : ℕ) := Index k → ℝ
abbrev MetricField (k : ℕ) := Point k → Matrix (Index k) (Index k) ℝ
abbrev JacobiField (k : ℕ) := ℝ → ℝ → Matrix (Fin k) (Fin k) ℝ

noncomputable def coordinateDeriv {k : ℕ} (i : Index k) (f : Point k → ℝ) (x : Point k) : ℝ :=
  fderiv ℝ f x (Pi.single i 1)

noncomputable def axis {k : ℕ} (t : ℝ) : Point k := Pi.single 0 t

noncomputable def inner {k : ℕ} (g : MetricField k) (x u v : Point k) : ℝ :=
  ∑ i, ∑ j, u i * g x i j * v j

noncomputable def christoffel {k : ℕ} (g : MetricField k) (l i j : Index k)
    (x : Point k) : ℝ :=
  (∑ m, (g x)⁻¹ l m *
    (coordinateDeriv i (fun y => g y j m) x +
      coordinateDeriv j (fun y => g y i m) x -
      coordinateDeriv m (fun y => g y i j) x)) / 2

/-- The l-th coordinate of R(e_i,e_j)e_h, with the convention
positive on round spheres. -/
noncomputable def curvature {k : ℕ} (g : MetricField k)
    (l h i j : Index k) (x : Point k) : ℝ :=
  coordinateDeriv i (christoffel g l j h) x - coordinateDeriv j (christoffel g l i h) x +
    ∑ m, (christoffel g l i m x * christoffel g m j h x -
      christoffel g l j m x * christoffel g m i h x)

noncomputable def curvatureVector {k : ℕ} (g : MetricField k)
    (x u v w : Point k) : Point k :=
  fun l => ∑ i, ∑ j, ∑ h, u i * v j * w h * curvature g l h i j x

/-- The cross-multiplied bound sectional curvature ≤ -1.
For linearly dependent vectors both sides vanish. -/
def SecAtMostNegOne {k : ℕ} (g : MetricField k) (U : Set (Point k)) : Prop :=
  ∀ x ∈ U, ∀ u v : Point k,
    inner g x (curvatureVector g x u v v) u ≤
      - (inner g x u u * inner g x v v - inner g x u v ^ 2)

/-- Local metric and Fermi axis conditions on an open coordinate domain. -/
def FermiMetric {k : ℕ} (g : MetricField k) (U : Set (Point k)) (I : Set ℝ) : Prop :=
  IsOpen U ∧
  (∀ i j, ContDiffOn ℝ ⊤ (fun x => g x i j) U) ∧
  (∀ x ∈ U, (∀ i j, g x i j = g x j i) ∧
    ∀ u : Point k, u ≠ 0 → 0 < inner g x u u) ∧
  (∀ t ∈ I, axis (k := k) t ∈ U ∧
    g (axis t) = 1 ∧
    ∀ i j l, coordinateDeriv i (fun x => g x j l) (axis t) = 0) ∧
  SecAtMostNegOne g U

noncomputable def radialCurvature {k : ℕ} (g : MetricField k) (t : ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  fun i j => curvature g i.succ 0 j.succ 0 (axis t)

/-- In the parallel orthonormal normal frame, J_tt + R J = 0 with
J(r,r)=0 and J_t(r,r)=1. -/
def IsNormalJacobi {k : ℕ} (g : MetricField k) (I : Set ℝ) (J : JacobiField k) : Prop :=
  (∀ i j, ContDiffOn ℝ 2 (fun p : ℝ × ℝ => J p.1 p.2 i j) (I ×ˢ I)) ∧
  ∀ r ∈ I, J r r = 0 ∧
    (∀ i j, deriv (fun t => J r t i j) r = (1 : Matrix (Fin k) (Fin k) ℝ) i j) ∧
    ∀ t ∈ I, ∀ i j,
      deriv (fun s => deriv (fun u => J r u i j) s) t +
        (radialCurvature g t * J r t) i j = 0

noncomputable def candle {k : ℕ} (J : JacobiField k) (r t : ℝ) : ℝ :=
  (J r t).det

noncomputable def hyperbolic (k : ℕ) (r t : ℝ) : ℝ :=
  (Real.sinh (t - r)) ^ k

noncomputable def integralExpression (k : ℕ) (j : ℝ → ℝ → ℝ) (L : ℝ) : ℝ :=
  j 0 L - k * (∫ t in (0 : ℝ)..L, j 0 t) - k * (∫ r in (0 : ℝ)..L, j r L) +
    (k : ℝ)^2 * (∫ t in (0 : ℝ)..L, ∫ r in (0 : ℝ)..t, j r t)

noncomputable def differentialExpression (k : ℕ) (j : ℝ → ℝ → ℝ) (r t : ℝ) : ℝ :=
  - deriv (fun p => deriv (j p) t) r - k * deriv (j r) t +
    k * deriv (fun p => j p t) r + (k : ℝ)^2 * j r t

/-- Include the integrated question and the stronger differential
question, on a geodesic segment with no conjugate pair. -/
def LocalGuntherComparison : Prop :=
  ∀ (k : ℕ), 0 < k → ∀ (L a b : ℝ), 0 < L → a < 0 → L < b →
    ∀ (U : Set (Point k)) (g : MetricField k) (J : JacobiField k),
      FermiMetric g U (Ioo a b) →
      IsNormalJacobi g (Ioo a b) J →
      (∀ r ∈ Icc 0 L, ∀ t ∈ Icc 0 L, r < t → candle J r t ≠ 0) →
      integralExpression k (hyperbolic k) L ≤ integralExpression k (candle J) L ∧
      ∀ r ∈ Icc 0 L, ∀ t ∈ Icc 0 L, r < t →
        differentialExpression k (hyperbolic k) r t ≤
          differentialExpression k (candle J) r t

end Problem


