-- Prove2me | solution 1 for GeneralRelativity.ReissnerNordstrom.ReissnerNordstromSpacetime.einsteinTensor_eq_maxwell
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-28T03:09:17.326336+00:00
-- url     : https://prove2.me/submissions/e7efe90d-361a-416b-8748-9a91f0a79803

import Definitions.hex_79.hex_31.Def_PhyslibCoordinateCurvatureExtensions
import Definitions.hex_cd.hex_e8.Def_PhyslibCoordinateGeometry
import Definitions.hex_f2.hex_98.Def_PhyslibCoordinateMaxwellStressEnergy
import Definitions.hex_7a.hex_12.Def_PhyslibReissnerNordstromCoordinates
import Definitions.hex_70.hex_16.Def_PhyslibStaticSphericalCoordinates
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Lie.Classical
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

section

/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/


/-!

# Coordinate partial derivatives

Coordinate-axis partial derivatives `coordDeriv μ f x` on `Fin n → ℝ`, with algebraic and
regularity API and Schwarz mixed-derivative symmetry.

## i. Overview

On a coordinate chart `Fin n → ℝ`, `CoordinateCurvature.coordDeriv μ f x` differentiates the
single-variable slice `s ↦ f (Function.update x μ s)` at `x μ`. This module supplies linearity,
quotient rule, neighborhood congruence, `C²` differentiability, and Schwarz symmetry.

## ii. Key results

- `CoordinateCurvature.coordDeriv` : coordinate partial derivative `∂_μ f(x)`.
- `CoordinateCurvature.coordDeriv_eq_fderiv` : directional Fréchet-derivative form.
- `CoordinateCurvature.coordDeriv_comm` : Schwarz mixed-derivative symmetry.
- `CoordinateCurvature.contDiffAt_coordDeriv`, `CoordinateCurvature.coordDeriv_differentiableAt` :
  regularity of coordinate derivatives.

## iii. Table of contents

- A. Coordinate partial derivatives and derivative API

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 3 (Sec. 3.1). [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 8 & Ch. 13.
  [ref: mtw_1973_gravitation]
* S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 3 (Sec. 3.1)
  (https://arxiv.org/pdf/gr-qc/9712019#page=57). [ref: Carroll1997]
-/


namespace GeneralRelativity

namespace CoordinateCurvature

/-!

## A. Coordinate partial derivatives and derivative API

Coordinate partial derivatives along basis axes `μ : Fin n` evaluate directional derivatives
`∂_μ f(x)` and preserve `C²` regularity and mixed-derivative symmetry.

-/



/-- If the coordinate slice `s ↦ f (Function.update x μ s)` has derivative `d` at `x μ`, then
`coordDeriv μ f x = d`. -/
private lemma coordDeriv_of_hasDerivAt {n : ℕ} (μ : Fin n) {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} {d : ℝ}
    (h : HasDerivAt (fun s => f (Function.update x μ s)) d (x μ)) :
    coordDeriv μ f x = d :=
  h.deriv

/-- If the coordinate slice `s ↦ f (Function.update x μ s)` is constant, then `coordDeriv μ f x`
vanishes. -/
private lemma coordDeriv_const_slice {n : ℕ} (μ : Fin n) {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} (c : ℝ)
    (h : ∀ s, f (Function.update x μ s) = c) :
    coordDeriv μ f x = 0 := by
  simp [coordDeriv, funext h]





/-- Agreement of partial derivatives for locally equal functions on a neighborhood of `x`. -/
private lemma coordDeriv_congr_nhds {n : ℕ} (μ : Fin n) {f g : (Fin n → ℝ) → ℝ} (x : Fin n → ℝ)
    (hfg : f =ᶠ[nhds x] g) : coordDeriv μ f x = coordDeriv μ g x := by
  have hcont : Continuous (fun s : ℝ => Function.update x μ s) := by
    rw [continuous_pi_iff]
    intro k
    by_cases hk : k = μ
    · subst hk; simp only [Function.update_self]; exact continuous_id
    · simp only [Function.update, hk, ↓reduceDIte]; exact continuous_const
  have htend : Filter.Tendsto (fun s : ℝ => Function.update x μ s) (nhds (x μ)) (nhds x) := by
    convert hcont.continuousAt.tendsto using 1
    simp [Function.update_eq_self]
  exact (hfg.comp_tendsto htend).deriv_eq























end CoordinateCurvature

end GeneralRelativity

end

section

/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/


/-!

# Coordinate Christoffel symbols

Levi-Civita Christoffel symbols computed from a coordinate metric and its inverse.

## i. Overview

For a coordinate metric field `C : CoordinateMetric n`, the Levi-Civita connection
`Γ^k_{ij} = (1/2) g^{kl} (∂_i g_{jl} + ∂_j g_{il} - ∂_l g_{ij})` is evaluated from the metric
components and their coordinate partial derivatives. The component-level function
`CoordinateCurvature.christoffel` takes the metric and inverse as bare functions and is used by
coordinate-chart proofs; the chart-level wrapper `CoordinateMetric.christoffel` lives in
`Metrics/CoordinateMetric.lean`.

## ii. Key results

- `CoordinateCurvature.christoffel` : component-level Christoffel symbols.
- `CoordinateCurvature.christoffel_diag` : diagonal-inverse collapse of the contraction.
- `CoordinateCurvature.christoffel_const` : vanishing symbols for a constant metric.

## iii. Table of contents

- A. Christoffel symbols from a coordinate metric

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 3 (Sec. 3.1). [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 8.
  [ref: mtw_1973_gravitation]
* B. O'Neill, *Semi-Riemannian Geometry With Applications to Relativity* (1983), Ch. 3.
  [ref: oneill_1983_semi_riemannian]
* S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 3 (Sec. 3.3)
  (https://arxiv.org/pdf/gr-qc/9712019#page=63). [ref: Carroll1997]
-/


namespace GeneralRelativity

namespace CoordinateCurvature

/-!

## A. Christoffel symbols from a coordinate metric

The coordinate partial derivatives `coordDeriv` and the inverse metric components contract to the
Levi-Civita connection of any nondegenerate coordinate metric field.

-/



/-- For a metric whose inverse is diagonal at a point, the Christoffel contraction collapses to
the single index `l = k`. -/
private lemma christoffel_diag {n : ℕ} (g ginv : (Fin n → ℝ) → Tensor2 n) (x : Fin n → ℝ)
    (k i j : Fin n) (hdiag : ∀ l : Fin n, l ≠ k → ginv x k l = 0) :
    christoffel g ginv x k i j =
      (1 / 2) * (ginv x k k *
        (coordDeriv i (fun y => g y j k) x + coordDeriv j (fun y => g y i k) x
          - coordDeriv k (fun y => g y i j) x)) := by
  simp only [christoffel]
  rw [Finset.sum_eq_single k (fun l _ hl => by simp [hdiag l hl]) (by simp)]



end CoordinateCurvature


end GeneralRelativity

end

section

/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/


/-!

# Coordinate Riemann curvature

Riemann curvature computed from a coordinate metric, its Christoffel symbols, and their
derivatives.

## i. Overview

The coordinate Riemann tensor
`R^ρ_{σμν} = ∂_μ Γ^ρ_{νσ} - ∂_ν Γ^ρ_{μσ} + Γ^ρ_{μλ} Γ^λ_{νσ} - Γ^ρ_{νλ} Γ^λ_{μσ}`
is assembled from `christoffel` and `coordDeriv`. It agrees with `riemannFromData` when the
latter is fed the metric's actual Christoffel derivatives; the chart-level wrapper
`CoordinateMetric.riemann` lives in `Metrics/CoordinateMetric.lean`.

## ii. Key results

- `CoordinateCurvature.riemann` : component-level Riemann curvature.
- `CoordinateCurvature.riemann_eq_riemannFromData`,
  `CoordinateCurvature.riemann_eq_riemannFromData_of_eventuallyEq` : identification with
  `riemannFromData`.
- `CoordinateCurvature.riemann_const` : vanishing curvature for a constant metric.

## iii. Table of contents

- A. Riemann curvature from a coordinate metric

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 3 (Sec. 3.2). [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 8 & Ch. 13.
  [ref: mtw_1973_gravitation]
* S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 3
  (https://arxiv.org/pdf/gr-qc/9712019#page=72). [ref: Carroll1997]
-/


namespace GeneralRelativity

namespace CoordinateCurvature

/-!

## A. Riemann curvature from a coordinate metric

The antisymmetrized derivative of the Christoffel symbols plus the quadratic connection terms gives
the Riemann tensor of the coordinate metric.

-/



/-- Feeding `riemannFromData` the metric's actual partial derivatives of `christoffel` reproduces
`riemann`. -/
private lemma riemann_eq_riemannFromData {n : ℕ} (g ginv : (Fin n → ℝ) → Tensor2 n)
    (x : Fin n → ℝ) (ρ σ μ ν : Fin n) :
    riemann g ginv x ρ σ μ ν =
      riemannFromData (christoffel g ginv)
        (fun μ y a b c => coordDeriv μ (fun z => christoffel g ginv z a b c) y)
        x ρ σ μ ν :=
  rfl





end CoordinateCurvature


end GeneralRelativity

end

section

/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/


/-!

# Coordinate metrics

Coordinate-chart metric fields, their pointwise `MetricTensor` restrictions, and the chart-level
connection and curvature operators.

## i. Overview

A `CoordinateMetric n` collects a coordinate-dependent symmetric metric field `g_{ij}(x)`, its
inverse `g^{ij}(x)`, and the regular chart domain on which the two are two-sided inverses. At a
point of that domain `CoordinateMetric.metricTensor` restricts the field to a pointwise
`MetricTensor n`. On the chart, `CoordinateMetric.christoffel` assembles the Levi-Civita symbols
from the field and its inverse, `CoordinateMetric.geodesicAccel` gives the geodesic acceleration,
and `CoordinateMetric.riemann`, `CoordinateMetric.ricciTensor`, `CoordinateMetric.ricciScalar`,
and `CoordinateMetric.einsteinTensor` evaluate the curvature componentwise.

## ii. Key results

- `CoordinateMetric`, `CoordinateMetric.metricTensor` : coordinate metric field with its regular
  domain and pointwise `MetricTensor` restriction.
- `CoordinateMetric.christoffel`, `CoordinateMetric.geodesicAccel`, `CoordinateMetric.IsGeodesic`,
  `CoordinateMetric.isGeodesic_iff` : chart connection and geodesic motion.
- `CoordinateMetric.riemann`, `CoordinateMetric.ricciTensor`, `CoordinateMetric.ricciScalar`,
  `CoordinateMetric.einsteinTensor` : Levi-Civita curvature of a coordinate metric.

## iii. Table of contents

- A. Coordinate metrics and pointwise restrictions
- B. Connection, geodesics, and curvature

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 3 (Sec. 3.1). [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 8 & Ch. 13.
  [ref: mtw_1973_gravitation]
* B. O'Neill, *Semi-Riemannian Geometry With Applications to Relativity* (1983), Ch. 3.
  [ref: oneill_1983_semi_riemannian]
* S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 3 (Sec. 3.1)
  (https://arxiv.org/pdf/gr-qc/9712019#page=58). [ref: Carroll1997]
-/


namespace GeneralRelativity

/-!

## A. Coordinate metrics and pointwise restrictions

A coordinate metric field carries its own regularity domain, so pointwise `MetricTensor`s — and
with them the inverse-metric contractions — exist exactly at the chart points where `g` and
`ginv` are two-sided inverses.

-/









/-!

## B. Connection, geodesics, and curvature

The Levi-Civita connection is assembled from the metric field and its explicit inverse;
contracting the derivatives of the symbols gives the Riemann, Ricci, scalar, and Einstein tensors
componentwise, and the same symbols give the affine geodesic equation of the chart.

-/



/-- The Christoffel symbol of a coordinate metric is the Christoffel symbol of its metric field
and its inverse. -/
@[simp] private lemma CoordinateMetric.christoffel_apply {n : ℕ} (C : CoordinateMetric n)
    (x : Fin n → ℝ) (k i j : Fin n) :
    C.christoffel x k i j = CoordinateCurvature.christoffel C.g C.ginv x k i j := rfl





















/-- The Einstein tensor of a coordinate metric is the Einstein tensor of its metric field and its
inverse. -/
@[simp] private lemma CoordinateMetric.einsteinTensor_apply {n : ℕ} (C : CoordinateMetric n)
    (x : Fin n → ℝ) (i j : Fin n) :
    C.einsteinTensor x i j = CoordinateCurvature.einsteinTensor C.g C.ginv x i j := rfl

end GeneralRelativity

end

section

/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/


/-!

# Static spherically symmetric metrics

Static spherically symmetric metric `StaticSphericalMetric`, its diagonal coordinate metric and
inverse in `(t, r, θ, φ)` coordinates, symmetry, two-sided invertibility, and `CoordinateMetric 4`
instance.

## i. Overview

A general static spherically symmetric four-dimensional metric in coordinates `(t, r, θ, φ)` is
parameterized by a single radial metric function `f(r) = S.metricFn r`:

`ds² = -f(r) dt² + f(r)⁻¹ dr² + r² dθ² + r² sin²θ dφ²`.

This module defines `StaticSphericalMetric` in terms of `f` and establishes the nondegeneracy of the
metric on the regular chart `{x | x 1 ≠ 0 ∧ S.metricFn (x 1) ≠ 0 ∧ Real.sin (x 2) ≠ 0}`,
yielding both pointwise `MetricTensor 4` instances and a `CoordinateMetric 4`.

## ii. Key results

- `StaticSphericalMetric` : a static spherically symmetric metric parameterized by its radial metric
  function `metricFn`.
- `StaticSphericalMetric.metric`, `StaticSphericalMetric.metricInv`,
  `StaticSphericalMetric.metric_symm`, `StaticSphericalMetric.metric_mul_inv`,
  `StaticSphericalMetric.metricInv_mul` : coordinate metric, inverse, symmetry, and invertibility.
- `StaticSphericalMetric.metricTensor`, `StaticSphericalMetric.toCoordinateMetric` : certified
  `MetricTensor 4` and `CoordinateMetric 4` instances.

## iii. Table of contents

- A. Metric, inverse, and MetricTensor

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 6 (Sec. 6.1). [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 23 (Sec. 23.2).
  [ref: mtw_1973_gravitation]
* B. O'Neill, *Semi-Riemannian Geometry With Applications to Relativity* (1983), Ch. 13.
  [ref: oneill_1983_semi_riemannian]
* S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 7
  (https://arxiv.org/pdf/gr-qc/9712019#page=168). [ref: Carroll1997]
-/


namespace GeneralRelativity

namespace StaticSpherical

/-!

## A. Metric, inverse, and MetricTensor

On a static spherically symmetric spacetime parameterized by a single radial metric function
`f(r)`, the diagonal metric `diag(-f, f⁻¹, r², r² sin²θ)` is nondegenerate everywhere away from the
origin (`r = 0`), Killing horizons (`f = 0`), and polar coordinate axis (`sin θ = 0`).

-/



namespace StaticSphericalMetric







/-- Off-diagonal entries of the static spherically symmetric inverse metric vanish. -/
@[simp] private lemma metricInv_offdiag (S : StaticSphericalMetric) (x : Fin 4 → ℝ) {i j : Fin 4} (hij : i ≠ j) :
    S.metricInv x i j = 0 := by
  simp [metricInv, hij]

















/-- The covariant field of `S.toCoordinateMetric` is `S.metric`. -/
@[simp] private lemma toCoordinateMetric_g (S : StaticSphericalMetric) :
    S.toCoordinateMetric.g = S.metric := rfl

/-- The inverse field of `S.toCoordinateMetric` is `S.metricInv`. -/
@[simp] private lemma toCoordinateMetric_ginv (S : StaticSphericalMetric) :
    S.toCoordinateMetric.ginv = S.metricInv := rfl

end StaticSphericalMetric

end StaticSpherical

end GeneralRelativity

end

section

/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/


/-!

# Static spherically symmetric connection and curvature

Closed-form Levi-Civita connection coefficients `StaticSphericalMetric.christoffel`, their partial
derivatives `StaticSphericalMetric.christoffelDeriv`, and the resulting Riemann, Ricci, scalar,
and Einstein tensors, verified against the coordinate metric.

## i. Overview

Differentiating `ds² = -f(r) dt² + f(r)⁻¹ dr² + r² dθ² + r² sin²θ dφ²` produces only radial and
polar coordinate derivatives of the metric components, since the metric is static (`∂_t g = 0`)
and axisymmetric (`∂_φ g = 0`). Combining these derivatives with `S.metricInv` identifies all 64
coordinate Christoffel symbols with the closed-form table `S.christoffel` and identifies all
256 coordinate partial derivatives `∂_μ Γ^k_{ij}` with `S.christoffelDeriv`.

## ii. Key results

- `christoffelPhiPhiTheta_from_metric` : angular
  Levi-Civita connection coefficients of 2-spheres of radius `r`.
- `StaticSphericalMetric.christoffel`, `StaticSphericalMetric.christoffelDeriv` : closed-form
  Christoffel and partial-derivative tables.
- `Metric.christoffel_eq`, `Metric.eventually_christoffel_eq`,
  `StaticSphericalMetric.pd_christoffel_eq`, `StaticSphericalMetric.pd_christoffel_eq_deriv` :
  agreement with `CoordinateMetric.christoffel` and its partial derivatives.
- `StaticSphericalMetric.riemann_eq_data`, `StaticSphericalMetric.ricciTensor`,
  `StaticSphericalMetric.ricciScalar`, `StaticSphericalMetric.einsteinTensor` : closed-form
  curvature for an arbitrary twice-differentiable radial metric function.

## iii. Table of contents

- A. Angular Christoffel symbols and metric partial derivatives
- B. Second-order Christoffel derivative table
- C. Riemann, Ricci, scalar, and Einstein tensors

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 6 (Sec. 6.1). [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 23 (Sec. 23.2).
  [ref: mtw_1973_gravitation]
* S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 7
  (https://arxiv.org/pdf/gr-qc/9712019#page=168). [ref: Carroll1997]
-/


namespace GeneralRelativity

namespace StaticSpherical

namespace StaticSphericalMetric

open GeneralRelativity.CoordinateCurvature

/-!

## A. Angular Christoffel symbols and metric partial derivatives

Because a static spherically symmetric metric is invariant under time translations and rotations,
only radial (`∂_r`) and polar (`∂_θ`) derivatives contribute to the Levi-Civita connection.

-/





@[simp]
private lemma metricDeriv_t_eq_zero (S : StaticSphericalMetric) (x : Fin 4 → ℝ) (a b : Fin 4) :
    coordDeriv 0 (fun y => S.metric y a b) x = 0 :=
  coordDeriv_const_slice 0 (S.metric x a b) fun _ => by simp [metric]

@[simp]
private lemma metricDeriv_phi_eq_zero (S : StaticSphericalMetric) (x : Fin 4 → ℝ) (a b : Fin 4) :
    coordDeriv 3 (fun y => S.metric y a b) x = 0 :=
  coordDeriv_const_slice 3 (S.metric x a b) fun _ => by simp [metric]

private lemma metricDeriv_theta_33 (S : StaticSphericalMetric) (x : Fin 4 → ℝ) :
    coordDeriv 2 (fun y => S.metric y 3 3) x
      = 2 * (x 1) ^ 2 * Real.sin (x 2) * Real.cos (x 2) := by
  have hfun : (fun s : ℝ => S.metric (Function.update x 2 s) 3 3)
      = fun s : ℝ => (x 1) ^ 2 * Real.sin s ^ 2 := by
    funext s
    simp [metric]
  have hsinSq : HasDerivAt (fun s : ℝ => Real.sin s ^ 2)
      (2 * Real.sin (x 2) * Real.cos (x 2)) (x 2) :=
    ((hasDerivAt_pow 2 (Real.sin (x 2))).comp (x 2)
      (Real.hasDerivAt_sin (x 2))).congr_deriv (by ring)
  rw [coordDeriv_of_hasDerivAt _ (hfun ▸ (hsinSq.const_mul ((x 1) ^ 2)))]
  ring

private lemma metricDeriv_theta (S : StaticSphericalMetric) (x : Fin 4 → ℝ) (a b : Fin 4) :
    coordDeriv 2 (fun y => S.metric y a b) x
      = if a = 3 ∧ b = 3 then 2 * (x 1) ^ 2 * Real.sin (x 2) * Real.cos (x 2) else 0 := by
  fin_cases a <;> fin_cases b <;>
    first
    | exact metricDeriv_theta_33 S x
    | simp [coordDeriv, metric]

private lemma metricDeriv_r_00 (S : StaticSphericalMetric) (x : Fin 4 → ℝ)
    (hf_diff : DifferentiableAt ℝ S.metricFn (x 1)) :
    coordDeriv 1 (fun y => S.metric y 0 0) x = -(deriv S.metricFn (x 1)) := by
  have hfun : (fun s : ℝ => S.metric (Function.update x 1 s) 0 0)
      = fun s : ℝ => -S.metricFn s := by
    funext s
    simp [metric]
  have hd : HasDerivAt (fun s : ℝ => -S.metricFn s) (-deriv S.metricFn (x 1)) (x 1) :=
    hf_diff.hasDerivAt.neg
  rw [coordDeriv_of_hasDerivAt _ (hfun ▸ hd)]

private lemma metricDeriv_r_11 (S : StaticSphericalMetric) (x : Fin 4 → ℝ)
    (hf_diff : DifferentiableAt ℝ S.metricFn (x 1)) (hf : S.metricFn (x 1) ≠ 0) :
    coordDeriv 1 (fun y => S.metric y 1 1) x
      = -(deriv S.metricFn (x 1)) / (S.metricFn (x 1)) ^ 2 := by
  have hfun : (fun s : ℝ => S.metric (Function.update x 1 s) 1 1)
      = fun s : ℝ => (S.metricFn s)⁻¹ := by
    funext s
    simp [metric]
  have hd : HasDerivAt (fun s : ℝ => (S.metricFn s)⁻¹)
      (-deriv S.metricFn (x 1) / (S.metricFn (x 1)) ^ 2) (x 1) := by
    exact (hf_diff.hasDerivAt.inv hf).congr_deriv (by rw [neg_div])
  rw [coordDeriv_of_hasDerivAt _ (hfun ▸ hd)]

private lemma metricDeriv_r_22 (S : StaticSphericalMetric) (x : Fin 4 → ℝ) :
    coordDeriv 1 (fun y => S.metric y 2 2) x = 2 * (x 1) := by
  have hfun : (fun s : ℝ => S.metric (Function.update x 1 s) 2 2)
      = fun s : ℝ => s ^ 2 := by
    funext s
    simp [metric]
  rw [coordDeriv, hfun]
  simp

private lemma metricDeriv_r_33 (S : StaticSphericalMetric) (x : Fin 4 → ℝ) :
    coordDeriv 1 (fun y => S.metric y 3 3) x = 2 * (x 1) * Real.sin (x 2) ^ 2 := by
  have hfun : (fun s : ℝ => S.metric (Function.update x 1 s) 3 3)
      = fun s : ℝ => s ^ 2 * Real.sin (x 2) ^ 2 := by
    funext s
    simp [metric]
  have hd : HasDerivAt (fun s : ℝ => s ^ 2 * Real.sin (x 2) ^ 2)
      (2 * (x 1) * Real.sin (x 2) ^ 2) (x 1) := by
    exact ((hasDerivAt_pow 2 (x 1)).mul_const (Real.sin (x 2) ^ 2)).congr_deriv (by ring)
  rw [coordDeriv_of_hasDerivAt _ (hfun ▸ hd)]

private lemma metricDeriv_r (S : StaticSphericalMetric) (x : Fin 4 → ℝ)
    (hf_diff : DifferentiableAt ℝ S.metricFn (x 1)) (hf : S.metricFn (x 1) ≠ 0)
    (a b : Fin 4) :
    coordDeriv 1 (fun y => S.metric y a b) x
      = if a = 0 ∧ b = 0 then -(deriv S.metricFn (x 1))
        else if a = 1 ∧ b = 1 then -(deriv S.metricFn (x 1)) / (S.metricFn (x 1)) ^ 2
        else if a = 2 ∧ b = 2 then 2 * (x 1)
        else if a = 3 ∧ b = 3 then 2 * (x 1) * Real.sin (x 2) ^ 2
        else 0 := by
  fin_cases a <;> fin_cases b <;>
    first
    | exact metricDeriv_r_00 S x hf_diff
    | exact metricDeriv_r_11 S x hf_diff hf
    | exact metricDeriv_r_22 S x
    | exact metricDeriv_r_33 S x
    | simp [coordDeriv, metric]

/-- All 64 coordinate Christoffel symbols agree with the closed-form connection table at every
regular point where the radial metric function is differentiable. -/
private lemma christoffel_eq (S : StaticSphericalMetric) (x : Fin 4 → ℝ) (hr : x 1 ≠ 0)
    (hf : S.metricFn (x 1) ≠ 0) (hsin : Real.sin (x 2) ≠ 0)
    (hf_diff : DifferentiableAt ℝ S.metricFn (x 1)) :
    ∀ k i j, S.toCoordinateMetric.christoffel x k i j =
      S.christoffel x k i j := by
  intro k i j
  have hdiag : ∀ l : Fin 4, l ≠ k → S.metricInv x k l = 0 :=
    fun l hl => S.metricInv_offdiag x (Ne.symm hl)
  simp only [CoordinateMetric.christoffel_apply, StaticSphericalMetric.toCoordinateMetric_g,
    StaticSphericalMetric.toCoordinateMetric_ginv]
  rw [christoffel_diag S.metric S.metricInv x k i j hdiag]
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [christoffel, metricInv, metricDeriv_theta, metricDeriv_r S x hf_diff hf] <;>
    field_simp [hr, hf, hsin]

/-- Neighbourhood equality between `CoordinateMetric.christoffel` and the closed-form static
spherical Christoffel table around any regular point. -/
private lemma eventually_christoffel_eq (S : StaticSphericalMetric) (x : Fin 4 → ℝ) (hr : x 1 ≠ 0)
    (hf : S.metricFn (x 1) ≠ 0) (hsin : Real.sin (x 2) ≠ 0)
    (hf_diff : ∀ᶠ s in nhds (x 1), DifferentiableAt ℝ S.metricFn s) (a b c : Fin 4) :
    (fun y => S.toCoordinateMetric.christoffel y a b c)
      =ᶠ[nhds x] fun y => S.christoffel y a b c := by
  have hc1 : Continuous (fun y : Fin 4 → ℝ => y 1) := continuous_apply 1
  have hc2 : Continuous (fun y : Fin 4 → ℝ => y 2) := continuous_apply 2
  have hcont : ContinuousAt S.metricFn (x 1) := hf_diff.self_of_nhds.continuousAt
  have hr' : ∀ᶠ y in nhds x, y 1 ≠ 0 := hc1.continuousAt.eventually_ne hr
  have hf' : ∀ᶠ y in nhds x, S.metricFn (y 1) ≠ 0 :=
    (hc1.continuousAt (x := x)).tendsto.eventually (hcont.eventually_ne hf)
  have hsin' : ∀ᶠ y in nhds x, Real.sin (y 2) ≠ 0 :=
    (hc2.continuousAt (x := x)).tendsto.eventually
      (Real.continuous_sin.continuousAt.eventually_ne hsin)
  have hdiff' : ∀ᶠ y in nhds x, DifferentiableAt ℝ S.metricFn (y 1) :=
    hc1.continuousAt.tendsto.eventually hf_diff
  filter_upwards [hr', hf', hsin', hdiff'] with y hyr hyf hysin hydiff
  exact S.christoffel_eq y hyr hyf hysin hydiff a b c

/-- Equality of coordinate partial derivatives of the coordinate Christoffel symbols and the
closed-form static spherical Christoffel table along every coordinate axis. -/
private lemma pd_christoffel_eq (S : StaticSphericalMetric) (x : Fin 4 → ℝ) (hr : x 1 ≠ 0)
    (hf : S.metricFn (x 1) ≠ 0) (hsin : Real.sin (x 2) ≠ 0)
    (hf_diff : ∀ᶠ s in nhds (x 1), DifferentiableAt ℝ S.metricFn s) (μ a b c : Fin 4) :
    coordDeriv μ (fun y => S.toCoordinateMetric.christoffel y a b c) x
      = coordDeriv μ (fun y => S.christoffel y a b c) x :=
  coordDeriv_congr_nhds μ x (S.eventually_christoffel_eq x hr hf hsin hf_diff a b c)

/-!

## B. Second-order Christoffel derivative table

Differentiating each closed-form Christoffel symbol with respect to `(t, r, θ, φ)` isolates the
second radial derivative `f''(r)` that enters the Riemann and Ricci curvature components.

-/



private lemma christoffelDeriv_r_001 (S : StaticSphericalMetric) (x : Fin 4 → ℝ)
    (hf : S.metricFn (x 1) ≠ 0) (hf1 : DifferentiableAt ℝ S.metricFn (x 1))
    (hf2 : DifferentiableAt ℝ (deriv S.metricFn) (x 1)) :
    coordDeriv 1 (fun y => S.christoffel y 0 0 1) x = S.christoffelDeriv 1 x 0 0 1 := by
  have hfun : (fun s : ℝ => S.christoffel (Function.update x 1 s) 0 0 1)
      = fun s : ℝ => deriv S.metricFn s / (2 * S.metricFn s) := by
    funext s
    simp [christoffel]
  have h2f : 2 * S.metricFn (x 1) ≠ 0 := mul_ne_zero (by norm_num) hf
  have hd : HasDerivAt (fun s : ℝ => deriv S.metricFn s / (2 * S.metricFn s))
      ((deriv (deriv S.metricFn) (x 1) * (2 * S.metricFn (x 1))
        - deriv S.metricFn (x 1) * (2 * deriv S.metricFn (x 1))) /
        (2 * S.metricFn (x 1)) ^ 2) (x 1) := by
    exact hf2.hasDerivAt.div (hf1.hasDerivAt.const_mul 2) h2f
  rw [coordDeriv_of_hasDerivAt _ (hfun ▸ hd)]
  simp [christoffelDeriv]
  field_simp [hf]

private lemma christoffelDeriv_r_100 (S : StaticSphericalMetric) (x : Fin 4 → ℝ)
    (hf1 : DifferentiableAt ℝ S.metricFn (x 1))
    (hf2 : DifferentiableAt ℝ (deriv S.metricFn) (x 1)) :
    coordDeriv 1 (fun y => S.christoffel y 1 0 0) x = S.christoffelDeriv 1 x 1 0 0 := by
  have hfun : (fun s : ℝ => S.christoffel (Function.update x 1 s) 1 0 0)
      = fun s : ℝ => S.metricFn s * deriv S.metricFn s / 2 := by
    funext s
    simp [christoffel]
  have hd : HasDerivAt (fun s : ℝ => S.metricFn s * deriv S.metricFn s / 2)
      ((deriv S.metricFn (x 1) * deriv S.metricFn (x 1)
        + S.metricFn (x 1) * deriv (deriv S.metricFn) (x 1)) / 2) (x 1) := by
    exact (hf1.hasDerivAt.mul hf2.hasDerivAt).div_const 2
  rw [coordDeriv_of_hasDerivAt _ (hfun ▸ hd)]
  simp [christoffelDeriv]
  ring

private lemma christoffelDeriv_r_111 (S : StaticSphericalMetric) (x : Fin 4 → ℝ)
    (hf : S.metricFn (x 1) ≠ 0) (hf1 : DifferentiableAt ℝ S.metricFn (x 1))
    (hf2 : DifferentiableAt ℝ (deriv S.metricFn) (x 1)) :
    coordDeriv 1 (fun y => S.christoffel y 1 1 1) x = S.christoffelDeriv 1 x 1 1 1 := by
  have hfun : (fun s : ℝ => S.christoffel (Function.update x 1 s) 1 1 1)
      = fun s : ℝ => -(deriv S.metricFn s / (2 * S.metricFn s)) := by
    funext s
    simp [christoffel]
  have h2f : 2 * S.metricFn (x 1) ≠ 0 := mul_ne_zero (by norm_num) hf
  have hd : HasDerivAt (fun s : ℝ => -(deriv S.metricFn s / (2 * S.metricFn s)))
      (-((deriv (deriv S.metricFn) (x 1) * (2 * S.metricFn (x 1))
        - deriv S.metricFn (x 1) * (2 * deriv S.metricFn (x 1))) /
        (2 * S.metricFn (x 1)) ^ 2)) (x 1) := by
    exact (hf2.hasDerivAt.div (hf1.hasDerivAt.const_mul 2) h2f).neg
  rw [coordDeriv_of_hasDerivAt _ (hfun ▸ hd)]
  simp [christoffelDeriv]
  field_simp [hf]

private lemma christoffelDeriv_r_122 (S : StaticSphericalMetric) (x : Fin 4 → ℝ)
    (hf1 : DifferentiableAt ℝ S.metricFn (x 1)) :
    coordDeriv 1 (fun y => S.christoffel y 1 2 2) x = S.christoffelDeriv 1 x 1 2 2 := by
  have hfun : (fun s : ℝ => S.christoffel (Function.update x 1 s) 1 2 2)
      = fun s : ℝ => -(s * S.metricFn s) := by
    funext s
    simp [christoffel]
  have hd : HasDerivAt (fun s : ℝ => -(s * S.metricFn s))
      (-(1 * S.metricFn (x 1) + x 1 * deriv S.metricFn (x 1))) (x 1) := by
    exact ((hasDerivAt_id (x 1)).mul hf1.hasDerivAt).neg
  rw [coordDeriv_of_hasDerivAt _ (hfun ▸ hd)]
  simp [christoffelDeriv]
  ring

private lemma christoffelDeriv_r_133 (S : StaticSphericalMetric) (x : Fin 4 → ℝ)
    (hf1 : DifferentiableAt ℝ S.metricFn (x 1)) :
    coordDeriv 1 (fun y => S.christoffel y 1 3 3) x = S.christoffelDeriv 1 x 1 3 3 := by
  have hfun : (fun s : ℝ => S.christoffel (Function.update x 1 s) 1 3 3)
      = fun s : ℝ => -(s * (Real.sin (x 2) ^ 2 * S.metricFn s)) := by
    funext s
    simp [christoffel]
    ring
  have hd : HasDerivAt (fun s : ℝ => -(s * (Real.sin (x 2) ^ 2 * S.metricFn s)))
      (-(1 * (Real.sin (x 2) ^ 2 * S.metricFn (x 1))
        + x 1 * (Real.sin (x 2) ^ 2 * deriv S.metricFn (x 1)))) (x 1) := by
    exact ((hasDerivAt_id (x 1)).mul (hf1.hasDerivAt.const_mul (Real.sin (x 2) ^ 2))).neg
  rw [coordDeriv_of_hasDerivAt _ (hfun ▸ hd)]
  simp [christoffelDeriv]
  ring

private lemma christoffelDeriv_r_inv (S : StaticSphericalMetric) (x : Fin 4 → ℝ) (hr : x 1 ≠ 0)
    (k i j : Fin 4)
    (hmatch : (k = 2 ∧ ((i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)))
      ∨ (k = 3 ∧ ((i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1)))) :
    coordDeriv 1 (fun y => S.christoffel y k i j) x = S.christoffelDeriv 1 x k i j := by
  have hderiv : deriv (fun s : ℝ => 1 / s) (x 1) = -1 / (x 1) ^ 2 := by
    have hfun : (fun s : ℝ => 1 / s) = fun s : ℝ => s⁻¹ := by funext s; simp [one_div]
    rw [hfun, (hasDerivAt_inv hr).deriv]
    ring
  rcases hmatch with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · have hfun : (fun s : ℝ => S.christoffel (Function.update x 1 s) 2 1 2)
        = fun s : ℝ => 1 / s := by funext s; simp [christoffel]
    rw [coordDeriv, hfun, hderiv]; simp [christoffelDeriv]
  · have hfun : (fun s : ℝ => S.christoffel (Function.update x 1 s) 2 2 1)
        = fun s : ℝ => 1 / s := by funext s; simp [christoffel]
    rw [coordDeriv, hfun, hderiv]; simp [christoffelDeriv]
  · have hfun : (fun s : ℝ => S.christoffel (Function.update x 1 s) 3 1 3)
        = fun s : ℝ => 1 / s := by funext s; simp [christoffel]
    rw [coordDeriv, hfun, hderiv]; simp [christoffelDeriv]
  · have hfun : (fun s : ℝ => S.christoffel (Function.update x 1 s) 3 3 1)
        = fun s : ℝ => 1 / s := by funext s; simp [christoffel]
    rw [coordDeriv, hfun, hderiv]; simp [christoffelDeriv]

private lemma christoffelDeriv_theta_133 (S : StaticSphericalMetric) (x : Fin 4 → ℝ) :
    coordDeriv 2 (fun y => S.christoffel y 1 3 3) x = S.christoffelDeriv 2 x 1 3 3 := by
  have hfun : (fun s : ℝ => S.christoffel (Function.update x 2 s) 1 3 3)
      = fun s : ℝ => -(x 1 * Real.sin s ^ 2 * S.metricFn (x 1)) := by
    funext s
    simp [christoffel]
  have hsinSq : HasDerivAt (fun s : ℝ => Real.sin s ^ 2)
      (2 * Real.sin (x 2) * Real.cos (x 2)) (x 2) :=
    ((hasDerivAt_pow 2 (Real.sin (x 2))).comp (x 2)
      (Real.hasDerivAt_sin (x 2))).congr_deriv (by ring)
  have hd := ((hsinSq.const_mul (x 1)).mul_const (S.metricFn (x 1))).neg
  have hderiv : deriv (fun s : ℝ => -(x 1 * Real.sin s ^ 2 * S.metricFn (x 1))) (x 2)
      = -(x 1 * (2 * Real.sin (x 2) * Real.cos (x 2)) * S.metricFn (x 1)) := hd.deriv
  rw [coordDeriv, hfun, hderiv]
  simp [christoffelDeriv]

private lemma christoffelDeriv_theta_233 (S : StaticSphericalMetric) (x : Fin 4 → ℝ) :
    coordDeriv 2 (fun y => S.christoffel y 2 3 3) x = S.christoffelDeriv 2 x 2 3 3 := by
  have hfun : (fun s : ℝ => S.christoffel (Function.update x 2 s) 2 3 3)
      = fun s : ℝ => -(Real.sin s * Real.cos s) := by
    funext s
    simp [christoffel]
  have hd : HasDerivAt (fun s : ℝ => -(Real.sin s * Real.cos s))
      (Real.sin (x 2) ^ 2 - Real.cos (x 2) ^ 2) (x 2) := by
    exact (((Real.hasDerivAt_sin (x 2)).mul (Real.hasDerivAt_cos (x 2))).neg).congr_deriv (by ring)
  rw [coordDeriv_of_hasDerivAt _ (hfun ▸ hd)]
  simp [christoffelDeriv]

private lemma christoffelDeriv_theta_323 (S : StaticSphericalMetric) (x : Fin 4 → ℝ)
    (hsin : Real.sin (x 2) ≠ 0) :
    coordDeriv 2 (fun y => S.christoffel y 3 2 3) x = S.christoffelDeriv 2 x 3 2 3 := by
  have hfun : (fun s : ℝ => S.christoffel (Function.update x 2 s) 3 2 3)
      = fun s : ℝ => Real.cos s / Real.sin s := by
    funext s
    simp [christoffel]
  have hsc : Real.sin (x 2) ^ 2 + Real.cos (x 2) ^ 2 = 1 := Real.sin_sq_add_cos_sq (x 2)
  have hd : HasDerivAt (fun s : ℝ => Real.cos s / Real.sin s)
      (-1 / Real.sin (x 2) ^ 2) (x 2) := by
    have h := (Real.hasDerivAt_cos (x 2)).div (Real.hasDerivAt_sin (x 2)) hsin
    have h1 : -Real.sin (x 2) * Real.sin (x 2) - Real.cos (x 2) * Real.cos (x 2) = -1 := by
      linear_combination -hsc
    exact h.congr_deriv (by rw [h1])
  rw [coordDeriv_of_hasDerivAt _ (hfun ▸ hd)]
  simp [christoffelDeriv]

private lemma christoffelDeriv_t_phi_eq (S : StaticSphericalMetric) (x : Fin 4 → ℝ)
    (μ k i j : Fin 4) (hμ : μ = 0 ∨ μ = 3) :
    coordDeriv μ (fun y => S.christoffel y k i j) x = S.christoffelDeriv μ x k i j := by
  rcases hμ with rfl | rfl
  · have hc : coordDeriv 0 (fun y => S.christoffel y k i j) x = 0 :=
      coordDeriv_const_slice 0 (S.christoffel x k i j) fun _ => by simp [christoffel]
    simp [hc, christoffelDeriv]
  · have hc : coordDeriv 3 (fun y => S.christoffel y k i j) x = 0 :=
      coordDeriv_const_slice 3 (S.christoffel x k i j) fun _ => by simp [christoffel]
    simp [hc, christoffelDeriv]

private lemma christoffelDeriv_theta_eq (S : StaticSphericalMetric) (x : Fin 4 → ℝ)
    (hsin : Real.sin (x 2) ≠ 0) (k i j : Fin 4) :
    coordDeriv 2 (fun y => S.christoffel y k i j) x = S.christoffelDeriv 2 x k i j := by
  fin_cases k <;>
    (fin_cases i <;> fin_cases j <;>
      first
      | exact christoffelDeriv_theta_133 S x
      | exact christoffelDeriv_theta_233 S x
      | exact christoffelDeriv_theta_323 S x hsin
      | simp [coordDeriv, christoffel, christoffelDeriv])

private lemma christoffelDeriv_r_eq (S : StaticSphericalMetric) (x : Fin 4 → ℝ) (hr : x 1 ≠ 0)
    (hf : S.metricFn (x 1) ≠ 0) (hf1 : DifferentiableAt ℝ S.metricFn (x 1))
    (hf2 : DifferentiableAt ℝ (deriv S.metricFn) (x 1)) (k i j : Fin 4) :
    coordDeriv 1 (fun y => S.christoffel y k i j) x = S.christoffelDeriv 1 x k i j := by
  fin_cases k <;>
    (fin_cases i <;> fin_cases j <;>
      first
      | exact christoffelDeriv_r_001 S x hf hf1 hf2
      | exact christoffelDeriv_r_100 S x hf1 hf2
      | exact christoffelDeriv_r_111 S x hf hf1 hf2
      | exact christoffelDeriv_r_122 S x hf1
      | exact christoffelDeriv_r_133 S x hf1
      | exact christoffelDeriv_r_inv S x hr _ _ _ (by decide)
      | simp [coordDeriv, christoffel, christoffelDeriv])

/-- Complete identification of all 256 partial derivatives of the static spherical Christoffel
symbols with `StaticSphericalMetric.christoffelDeriv`. -/
private lemma pd_christoffel_eq_deriv (S : StaticSphericalMetric) (x : Fin 4 → ℝ) (hr : x 1 ≠ 0)
    (hf : S.metricFn (x 1) ≠ 0) (hsin : Real.sin (x 2) ≠ 0)
    (hf1 : DifferentiableAt ℝ S.metricFn (x 1))
    (hf2 : DifferentiableAt ℝ (deriv S.metricFn) (x 1)) (μ k i j : Fin 4) :
    coordDeriv μ (fun y => S.christoffel y k i j) x = S.christoffelDeriv μ x k i j := by
  fin_cases μ
  · exact christoffelDeriv_t_phi_eq S x 0 k i j (Or.inl rfl)
  · exact christoffelDeriv_r_eq S x hr hf hf1 hf2 k i j
  · exact christoffelDeriv_theta_eq S x hsin k i j
  · exact christoffelDeriv_t_phi_eq S x 3 k i j (Or.inr rfl)

/-!

## C. Riemann, Ricci, scalar, and Einstein tensors

Contracting the closed-form Riemann tensor gives a diagonal Ricci tensor, the spherical scalar
curvature `R = -f'' - 4 f'/r + 2 (1 - f) / r²`, and the Einstein tensor governing static
spherically symmetric spacetimes such as Schwarzschild, Kottler, and Reissner–Nordström.

-/

/-- The coordinate Riemann tensor of a static spherical metric agrees with
`riemannFromData S.christoffel S.christoffelDeriv` across all 256 components. -/
private lemma riemann_eq_data (S : StaticSphericalMetric) (p : S.RegularPoint)
    (hf_diff : ∀ᶠ s in nhds (p.x 1), DifferentiableAt ℝ S.metricFn s)
    (hf2 : DifferentiableAt ℝ (deriv S.metricFn) (p.x 1)) (ρ σ μ ν : Fin 4) :
    CoordinateCurvature.riemann S.metric S.metricInv p.x ρ σ μ ν
      = riemannFromData S.christoffel S.christoffelDeriv p.x ρ σ μ ν := by
  rw [riemann_eq_riemannFromData]
  have hf1 : DifferentiableAt ℝ S.metricFn (p.x 1) := hf_diff.self_of_nhds
  have hconv : ∀ y k i j, CoordinateCurvature.christoffel S.metric S.metricInv y k i j
      = S.toCoordinateMetric.christoffel y k i j := fun _ _ _ _ => rfl
  have h1 : coordDeriv μ (fun y =>
      CoordinateCurvature.christoffel S.metric S.metricInv y ρ ν σ) p.x
      = S.christoffelDeriv μ p.x ρ ν σ := by
    simp only [hconv]
    exact (S.pd_christoffel_eq p.x p.hr p.hf p.hsin hf_diff μ ρ ν σ).trans
      (S.pd_christoffel_eq_deriv p.x p.hr p.hf p.hsin hf1 hf2 μ ρ ν σ)
  have h2 : coordDeriv ν (fun y =>
      CoordinateCurvature.christoffel S.metric S.metricInv y ρ μ σ) p.x
      = S.christoffelDeriv ν p.x ρ μ σ := by
    simp only [hconv]
    exact (S.pd_christoffel_eq p.x p.hr p.hf p.hsin hf_diff ν ρ μ σ).trans
      (S.pd_christoffel_eq_deriv p.x p.hr p.hf p.hsin hf1 hf2 ν ρ μ σ)
  have hquad : ∀ k i j, CoordinateCurvature.christoffel S.metric S.metricInv p.x k i j
      = S.christoffel p.x k i j :=
    fun k i j => (hconv p.x k i j).trans (S.christoffel_eq p.x p.hr p.hf p.hsin hf1 k i j)
  simp only [riemannFromData, h1, h2, hquad]

private lemma ricciComponent_tt (S : StaticSphericalMetric) (x : Fin 4 → ℝ) (hr : x 1 ≠ 0)
    (hf : S.metricFn (x 1) ≠ 0) (hsin : Real.sin (x 2) ≠ 0)
    (hf_diff : ∀ᶠ s in nhds (x 1), DifferentiableAt ℝ S.metricFn s)
    (hf2 : DifferentiableAt ℝ (deriv S.metricFn) (x 1)) :
    CoordinateCurvature.ricciTensor S.metric S.metricInv x 0 0
      = S.metricFn (x 1) * (deriv (deriv S.metricFn) (x 1) / 2
          + deriv S.metricFn (x 1) / x 1) := by
  simp [CoordinateCurvature.ricciTensor, Fin.sum_univ_four,
    S.riemann_eq_data ⟨x, hr, hf, hsin⟩ hf_diff hf2,
    riemannFromData, christoffel, christoffelDeriv]
  field_simp [hr, hf]
  ring

private lemma ricciComponent_rr (S : StaticSphericalMetric) (x : Fin 4 → ℝ) (hr : x 1 ≠ 0)
    (hf : S.metricFn (x 1) ≠ 0) (hsin : Real.sin (x 2) ≠ 0)
    (hf_diff : ∀ᶠ s in nhds (x 1), DifferentiableAt ℝ S.metricFn s)
    (hf2 : DifferentiableAt ℝ (deriv S.metricFn) (x 1)) :
    CoordinateCurvature.ricciTensor S.metric S.metricInv x 1 1
      = -(deriv (deriv S.metricFn) (x 1) / 2
          + deriv S.metricFn (x 1) / x 1) / S.metricFn (x 1) := by
  simp [CoordinateCurvature.ricciTensor, Fin.sum_univ_four,
    S.riemann_eq_data ⟨x, hr, hf, hsin⟩ hf_diff hf2,
    riemannFromData, christoffel, christoffelDeriv]
  field_simp [hr, hf]
  ring

private lemma ricciComponent_thetatheta (S : StaticSphericalMetric) (x : Fin 4 → ℝ)
    (hr : x 1 ≠ 0) (hf : S.metricFn (x 1) ≠ 0) (hsin : Real.sin (x 2) ≠ 0)
    (hf_diff : ∀ᶠ s in nhds (x 1), DifferentiableAt ℝ S.metricFn s)
    (hf2 : DifferentiableAt ℝ (deriv S.metricFn) (x 1)) :
    CoordinateCurvature.ricciTensor S.metric S.metricInv x 2 2
      = 1 - S.metricFn (x 1) - x 1 * deriv S.metricFn (x 1) := by
  simp [CoordinateCurvature.ricciTensor, Fin.sum_univ_four,
    S.riemann_eq_data ⟨x, hr, hf, hsin⟩ hf_diff hf2,
    riemannFromData, christoffel, christoffelDeriv]
  field_simp [hr, hf, hsin]
  rw [Real.sin_sq (x 2)]
  ring

private lemma ricciComponent_phiphi (S : StaticSphericalMetric) (x : Fin 4 → ℝ)
    (hr : x 1 ≠ 0) (hf : S.metricFn (x 1) ≠ 0) (hsin : Real.sin (x 2) ≠ 0)
    (hf_diff : ∀ᶠ s in nhds (x 1), DifferentiableAt ℝ S.metricFn s)
    (hf2 : DifferentiableAt ℝ (deriv S.metricFn) (x 1)) :
    CoordinateCurvature.ricciTensor S.metric S.metricInv x 3 3
      = (1 - S.metricFn (x 1) - x 1 * deriv S.metricFn (x 1)) * Real.sin (x 2) ^ 2 := by
  simp [CoordinateCurvature.ricciTensor, Fin.sum_univ_four,
    S.riemann_eq_data ⟨x, hr, hf, hsin⟩ hf_diff hf2,
    riemannFromData, christoffel, christoffelDeriv]
  field_simp [hr, hf, hsin]
  ring

private lemma ricciComponent_offdiag (S : StaticSphericalMetric) (x : Fin 4 → ℝ)
    (hr : x 1 ≠ 0) (hf : S.metricFn (x 1) ≠ 0) (hsin : Real.sin (x 2) ≠ 0)
    (hf_diff : ∀ᶠ s in nhds (x 1), DifferentiableAt ℝ S.metricFn s)
    (hf2 : DifferentiableAt ℝ (deriv S.metricFn) (x 1)) {σ ν : Fin 4} (h : σ ≠ ν) :
    CoordinateCurvature.ricciTensor S.metric S.metricInv x σ ν = 0 := by
  fin_cases σ <;> fin_cases ν <;> try exact absurd rfl h
  all_goals
    simp [CoordinateCurvature.ricciTensor, Fin.sum_univ_four,
      S.riemann_eq_data ⟨x, hr, hf, hsin⟩ hf_diff hf2,
      riemannFromData, christoffel, christoffelDeriv]
  ring

/-- Complete coordinate Ricci tensor for any static spherically symmetric metric
`ds² = -f(r) dt² + f(r)⁻¹ dr² + r² dΩ²`. -/
private lemma ricciTensor (S : StaticSphericalMetric) (p : S.RegularPoint)
    (hf_diff : ∀ᶠ s in nhds (p.x 1), DifferentiableAt ℝ S.metricFn s)
    (hf2 : DifferentiableAt ℝ (deriv S.metricFn) (p.x 1)) (σ ν : Fin 4) :
    CoordinateCurvature.ricciTensor S.metric S.metricInv p.x σ ν
      = if σ = ν then
          if σ = 0 then S.metricFn (p.x 1) * (deriv (deriv S.metricFn) (p.x 1) / 2
            + deriv S.metricFn (p.x 1) / p.x 1)
          else if σ = 1 then -(deriv (deriv S.metricFn) (p.x 1) / 2
            + deriv S.metricFn (p.x 1) / p.x 1) / S.metricFn (p.x 1)
          else if σ = 2 then 1 - S.metricFn (p.x 1) - p.x 1 * deriv S.metricFn (p.x 1)
          else (1 - S.metricFn (p.x 1) - p.x 1 * deriv S.metricFn (p.x 1)) * Real.sin (p.x 2) ^ 2
        else 0 := by
  by_cases h : σ = ν
  · subst h
    fin_cases σ
    · simpa using ricciComponent_tt S p.x p.hr p.hf p.hsin hf_diff hf2
    · simpa using ricciComponent_rr S p.x p.hr p.hf p.hsin hf_diff hf2
    · simpa using ricciComponent_thetatheta S p.x p.hr p.hf p.hsin hf_diff hf2
    · simpa using ricciComponent_phiphi S p.x p.hr p.hf p.hsin hf_diff hf2
  · simp [h, ricciComponent_offdiag S p.x p.hr p.hf p.hsin hf_diff hf2 h]

/-- Scalar curvature of a static spherical metric computed from the coordinate metric:
`R = -f'' - 4 f'/r + 2 (1 - f) / r²`. -/
private lemma ricciScalar (S : StaticSphericalMetric) (p : S.RegularPoint)
    (hf_diff : ∀ᶠ s in nhds (p.x 1), DifferentiableAt ℝ S.metricFn s)
    (hf2 : DifferentiableAt ℝ (deriv S.metricFn) (p.x 1)) :
    CoordinateCurvature.ricciScalar S.metric S.metricInv p.x
      = -deriv (deriv S.metricFn) (p.x 1) - 4 * deriv S.metricFn (p.x 1) / p.x 1
          + 2 * (1 - S.metricFn (p.x 1)) / (p.x 1) ^ 2 := by
  simp only [CoordinateCurvature.ricciScalar,
    S.ricciTensor ⟨p.x, p.hr, p.hf, p.hsin⟩ hf_diff hf2]
  simp only [Fin.sum_univ_four, metricInv, Fin.reduceEq, ↓reduceIte,
    Fin.isValue, mul_zero, add_zero, zero_add, Matrix.of_apply]
  field_simp [p.hr, p.hf, p.hsin]
  ring



end StaticSphericalMetric

end StaticSpherical

end GeneralRelativity

end

section

/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/


/-!

# The Reissner–Nordström electrovacuum black hole

Coordinate metric, electrovacuum Maxwell stress-energy tensor, Einstein–Maxwell equations
`G_{ij} = 8 π T_{ij}`, vanishing scalar curvature, and inner/outer horizon structure for
`ReissnerNordstromSpacetime`.

## i. Overview

A static spherically symmetric charged black hole of mass `M` and electric charge `Q` has line
element `ds² = -f(r) dt² + f(r)⁻¹ dr² + r² dΩ²` with radial metric function
`f(r) = 1 - 2 M / r + Q² / r²`, sourced by a radial Coulomb electric field `F_{01} = -Q / r²`,
`F_{10} = Q / r²`.

Using the static spherically symmetric curvature formulas in `GeneralRelativity.StaticSpherical`,
this module proves:

- `ReissnerNordstromSpacetime.ricciScalar_eq_zero` : vanishing Ricci scalar `R = 0`, matching
  `ReissnerNordstromSpacetime.maxwellStressEnergy_trace_zero` (`g^{ij} T^{EM}_{ij} = 0` in 4D);
- `ReissnerNordstromSpacetime.einsteinTensor_eq_maxwell` : the full 4D electrovacuum
  Einstein–Maxwell field equations `G_{ij} = 8 π T^{EM}_{ij}` at every index pair `(i, j)`;
- horizon theorems (`ReissnerNordstromSpacetime.metricFn_horizonPlus`,
  `ReissnerNordstromSpacetime.metricFn_horizonMinus`, extremal double root when `Q² = M²`, and
  positivity `0 < f(r)` in the overcharged naked-singularity regime `M² < Q²`).

## ii. Key results

- `ReissnerNordstromSpacetime`, `ReissnerNordstromSpacetime.metricFn`,
  `ReissnerNordstromSpacetime.toCoordinateMetric`, `ReissnerNordstromSpacetime.metric`,
  `ReissnerNordstromSpacetime.metricInv` : Reissner–Nordström spacetime structure, metric function,
  and coordinate metric.
- `ReissnerNordstromSpacetime.coulombFieldStrength` : radial electric field strength, which feeds
  the Gaussian-unit Maxwell stress-energy `maxwellStressEnergyGaussian` of
  `Tensors/MaxwellStressEnergy.lean`.
- `ReissnerNordstromSpacetime.ricciTensor_eq`, `ReissnerNordstromSpacetime.ricciScalar_eq_zero`,
  `ReissnerNordstromSpacetime.maxwellStressEnergy_trace_zero`,
  `ReissnerNordstromSpacetime.einsteinTensor_eq_maxwell` : coordinate-metric verification of the
  Einstein–Maxwell solution.
- `ReissnerNordstromSpacetime.horizonPlus`, `ReissnerNordstromSpacetime.horizonMinus`,
  `ReissnerNordstromSpacetime.metricFn_horizonPlus`,
  `ReissnerNordstromSpacetime.metricFn_horizonMinus`,
  `ReissnerNordstromSpacetime.metricFn_extremal`,
  `ReissnerNordstromSpacetime.metricFn_pos_of_overcharged` : Cauchy/event horizons, extremal
  coalescence, and overcharged regime.

## iii. Table of contents

- A. Metric, Maxwell field, and horizon radii
- B. Electrovacuum Einstein equations from the coordinate metric
- C. Horizons, extremal limit, and overcharged regime

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 6 & Ch. 12 (Sec. 12.3).
  [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 33 (Box 33.2).
  [ref: mtw_1973_gravitation]
* S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 7
  (https://arxiv.org/pdf/gr-qc/9712019#page=184). [ref: Carroll1997]
-/


namespace GeneralRelativity

namespace ReissnerNordstrom

open GeneralRelativity.CoordinateCurvature GeneralRelativity.StaticSpherical

/-!

## A. Metric, Maxwell field, and horizon radii

The charged static spherically symmetric line element is fixed by `f(r) = 1 - 2M/r + Q²/r²`
together with the antisymmetric radial Coulomb field tensor `F_{01} = -Q/r² = -F_{10}`.

-/



namespace ReissnerNordstromSpacetime











/-- The underlying radial metric function of `S.toStaticSpherical` is `S.metricFn`. -/
@[simp]
private lemma toStaticSpherical_metricFn (S : ReissnerNordstromSpacetime) :
    S.toStaticSpherical.metricFn = S.metricFn := rfl

/-- The covariant field of `S.toCoordinateMetric` is `S.metric`. -/
@[simp] private lemma toCoordinateMetric_g (S : ReissnerNordstromSpacetime) :
    S.toCoordinateMetric.g = S.metric := rfl

/-- The inverse field of `S.toCoordinateMetric` is `S.metricInv`. -/
@[simp] private lemma toCoordinateMetric_ginv (S : ReissnerNordstromSpacetime) :
    S.toCoordinateMetric.ginv = S.metricInv := rfl

/-- `S.metric` is the metric of `S.toStaticSpherical`. -/
private lemma metric_eq_staticSpherical (S : ReissnerNordstromSpacetime) :
    S.metric = S.toStaticSpherical.metric := rfl

/-- `S.metricInv` is the inverse metric of `S.toStaticSpherical`. -/
private lemma metricInv_eq_staticSpherical (S : ReissnerNordstromSpacetime) :
    S.metricInv = S.toStaticSpherical.metricInv := rfl











/-- First radial derivative of `S.metricFn`: `f'(r) = 2 M / r² - 2 Q² / r³`. -/
private lemma hasDerivAt_metricFn (S : ReissnerNordstromSpacetime) (r : ℝ) (hr : r ≠ 0) :
    HasDerivAt S.metricFn (2 * S.M / r ^ 2 - 2 * S.Q ^ 2 / r ^ 3) r := by
  have h1 : HasDerivAt (fun s : ℝ => (1 : ℝ)) 0 r := hasDerivAt_const r 1
  have hinv : HasDerivAt (fun s : ℝ => s⁻¹) (-1 / r ^ 2) r := by
    exact (hasDerivAt_inv hr).congr_deriv (by ring)
  have h2M : HasDerivAt (fun s : ℝ => 2 * S.M * s⁻¹) (-2 * S.M / r ^ 2) r := by
    exact (hinv.const_mul (2 * S.M)).congr_deriv (by ring)
  have hsqInv : HasDerivAt (fun s : ℝ => (s ^ 2)⁻¹) (-2 / r ^ 3) r := by
    have hpow : HasDerivAt (fun s : ℝ => s ^ 2) (2 * r) r := by
      exact (hasDerivAt_pow 2 r).congr_deriv (by ring)
    have hdiv := hpow.inv (pow_ne_zero 2 hr)
    exact hdiv.congr_deriv (by field_simp [hr] <;> ring)
  have hQ : HasDerivAt (fun s : ℝ => S.Q ^ 2 * (s ^ 2)⁻¹) (-2 * S.Q ^ 2 / r ^ 3) r := by
    exact (hsqInv.const_mul (S.Q ^ 2)).congr_deriv (by ring)
  have hsum := (h1.sub h2M).add hQ
  unfold metricFn
  simp only [div_eq_mul_inv]
  exact hsum.congr_deriv (by ring)

/-- Neighbourhood differentiability of `S.metricFn` away from `r = 0`. -/
private lemma eventually_differentiableAt_metricFn (S : ReissnerNordstromSpacetime) (r : ℝ) (hr : r ≠ 0) :
    ∀ᶠ s in nhds r, DifferentiableAt ℝ S.metricFn s := by
  filter_upwards [eventually_ne_nhds hr] with s hs
  exact (S.hasDerivAt_metricFn s hs).differentiableAt

/-- Second radial derivative of `S.metricFn`: `f''(r) = -4 M / r³ + 6 Q² / r⁴`. -/
private lemma hasDerivAt_deriv_metricFn (S : ReissnerNordstromSpacetime) (r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (deriv S.metricFn) (-4 * S.M / r ^ 3 + 6 * S.Q ^ 2 / r ^ 4) r := by
  have heq : deriv S.metricFn =ᶠ[nhds r] fun s => 2 * S.M / s ^ 2 - 2 * S.Q ^ 2 / s ^ 3 := by
    filter_upwards [eventually_ne_nhds hr] with s hs
    exact (S.hasDerivAt_metricFn s hs).deriv
  have hinv2 : HasDerivAt (fun s : ℝ => (s ^ 2)⁻¹) (-2 / r ^ 3) r := by
    have h := (hasDerivAt_pow 2 r).inv (pow_ne_zero 2 hr)
    exact h.congr_deriv (by simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; field_simp [hr] <;> ring)
  have hinv3 : HasDerivAt (fun s : ℝ => (s ^ 3)⁻¹) (-3 / r ^ 4) r := by
    have h := (hasDerivAt_pow 3 r).inv (pow_ne_zero 3 hr)
    exact h.congr_deriv (by simp only [Nat.cast_ofNat, Nat.add_one_sub_one]; field_simp [hr] <;> ring)
  have hd : HasDerivAt (fun s : ℝ => 2 * S.M / s ^ 2 - 2 * S.Q ^ 2 / s ^ 3)
      (-4 * S.M / r ^ 3 + 6 * S.Q ^ 2 / r ^ 4) r := by
    have hA : HasDerivAt (fun s : ℝ => 2 * S.M * (s ^ 2)⁻¹) (-4 * S.M / r ^ 3) r := by
      exact (hinv2.const_mul (2 * S.M)).congr_deriv (by ring)
    have hB : HasDerivAt (fun s : ℝ => 2 * S.Q ^ 2 * (s ^ 3)⁻¹) (-6 * S.Q ^ 2 / r ^ 4) r := by
      exact (hinv3.const_mul (2 * S.Q ^ 2)).congr_deriv (by ring)
    simp only [div_eq_mul_inv]
    exact (hA.sub hB).congr_deriv (by ring)
  exact hd.congr_of_eventuallyEq heq

/-- Pointwise formula for the first derivative `deriv S.metricFn r`. -/
private lemma deriv_metricFn (S : ReissnerNordstromSpacetime) (r : ℝ) (hr : r ≠ 0) :
    deriv S.metricFn r = 2 * S.M / r ^ 2 - 2 * S.Q ^ 2 / r ^ 3 :=
  (S.hasDerivAt_metricFn r hr).deriv

/-- Pointwise formula for the second derivative `deriv (deriv S.metricFn) r`. -/
private lemma deriv_deriv_metricFn (S : ReissnerNordstromSpacetime) (r : ℝ) (hr : r ≠ 0) :
    deriv (deriv S.metricFn) r = -4 * S.M / r ^ 3 + 6 * S.Q ^ 2 / r ^ 4 :=
  (S.hasDerivAt_deriv_metricFn r hr).deriv

/-!

## B. Electrovacuum Einstein equations from the coordinate metric

Reducing the general static spherical curvature formulas to `f(r) = 1 - 2M/r + Q²/r²` shows that
the scalar curvature vanishes identically (`R = 0`) and the Einstein tensor satisfies the coupled
Einstein–Maxwell equation `G_{ij} = 8 π T^{EM}_{ij}`.

-/

/-- Coordinate Ricci tensor of a Reissner–Nordström spacetime. -/
private lemma ricciTensor_raw (S : ReissnerNordstromSpacetime) (x : Fin 4 → ℝ) (hr : x 1 ≠ 0)
    (hf : S.metricFn (x 1) ≠ 0) (hsin : Real.sin (x 2) ≠ 0) (σ ν : Fin 4) :
    CoordinateCurvature.ricciTensor S.metric S.metricInv x σ ν
      = if σ = ν then
          if σ = 0 then S.metricFn (x 1) * S.Q ^ 2 / (x 1) ^ 4
          else if σ = 1 then -(S.Q ^ 2 / ((x 1) ^ 4 * S.metricFn (x 1)))
          else if σ = 2 then S.Q ^ 2 / (x 1) ^ 2
          else S.Q ^ 2 * Real.sin (x 2) ^ 2 / (x 1) ^ 2
        else 0 := by
  have hfdiff := S.eventually_differentiableAt_metricFn (x 1) hr
  have hf2diff := (S.hasDerivAt_deriv_metricFn (x 1) hr).differentiableAt
  rw [S.metric_eq_staticSpherical, S.metricInv_eq_staticSpherical,
    S.toStaticSpherical.ricciTensor ⟨x, hr, hf, hsin⟩ hfdiff hf2diff σ ν]
  simp only [toStaticSpherical_metricFn]
  rw [S.deriv_metricFn (x 1) hr, S.deriv_deriv_metricFn (x 1) hr]
  fin_cases σ <;> fin_cases ν <;> simp
  · field_simp [hr]; ring
  · field_simp [hr, hf]; ring
  · simp only [metricFn]; field_simp [hr]; ring
  · simp only [metricFn]; field_simp [hr]; ring

/-- The Reissner–Nordström spacetime has identically vanishing scalar curvature (`R = 0`),
reflecting conformal invariance of 4D Maxwell electromagnetism. -/
private lemma ricciScalar_raw (S : ReissnerNordstromSpacetime) (x : Fin 4 → ℝ) (hr : x 1 ≠ 0)
    (hf : S.metricFn (x 1) ≠ 0) (hsin : Real.sin (x 2) ≠ 0) :
    CoordinateCurvature.ricciScalar S.metric S.metricInv x = 0 := by
  have hfdiff := S.eventually_differentiableAt_metricFn (x 1) hr
  have hf2diff := (S.hasDerivAt_deriv_metricFn (x 1) hr).differentiableAt
  rw [S.metric_eq_staticSpherical, S.metricInv_eq_staticSpherical,
    S.toStaticSpherical.ricciScalar ⟨x, hr, hf, hsin⟩ hfdiff hf2diff]
  simp only [toStaticSpherical_metricFn]
  rw [S.deriv_metricFn (x 1) hr, S.deriv_deriv_metricFn (x 1) hr, metricFn]
  field_simp [hr]
  ring



set_option maxHeartbeats 1000000 in
/-- The Maxwell field-strength invariant of the Coulomb field: `F_{ab} F^{ab} = -2 Q² / r⁴`. -/
private lemma maxwellFieldInvariant_coulomb (S : ReissnerNordstromSpacetime) (x : Fin 4 → ℝ)
    (hr : x 1 ≠ 0) (hf : S.metricFn (x 1) ≠ 0) (hsin : Real.sin (x 2) ≠ 0) :
    GeneralRelativity.maxwellFieldInvariant (S.toStaticSpherical.metricTensor x hr hf hsin)
      (S.coulombFieldStrength (x 1)) = -2 * S.Q ^ 2 / (x 1) ^ 4 := by
  simp only [GeneralRelativity.maxwellFieldInvariant, StaticSpherical.StaticSphericalMetric.metricTensor, StaticSpherical.StaticSphericalMetric.metric,
    StaticSpherical.StaticSphericalMetric.metricInv, toStaticSpherical, coulombFieldStrength, Matrix.of_apply, Fin.sum_univ_four]
  simp [Fin.ext_iff]
  field_simp [hr, hf, hsin] <;> ring

/-- Component form of the Maxwell stress-energy tensor of the Reissner–Nordström Coulomb field at a
regular chart point. -/
private lemma maxwellStressEnergy_apply (S : ReissnerNordstromSpacetime) (x : Fin 4 → ℝ)
    (hr : x 1 ≠ 0) (hf : S.metricFn (x 1) ≠ 0) (hsin : Real.sin (x 2) ≠ 0) (i j : Fin 4) :
    GeneralRelativity.maxwellStressEnergy (S.toStaticSpherical.metricTensor x hr hf hsin)
      (S.coulombFieldStrength (x 1)) i j =
      if i = j then
        if i = 0 then (1 / 2 : ℝ) * S.metricFn (x 1) * S.Q ^ 2 / (x 1) ^ 4
        else if i = 1 then -S.Q ^ 2 / (2 * S.metricFn (x 1) * (x 1) ^ 4)
        else if i = 2 then (1 / 2 : ℝ) * S.Q ^ 2 / (x 1) ^ 2
        else (1 / 2 : ℝ) * S.Q ^ 2 * Real.sin (x 2) ^ 2 / (x 1) ^ 2
      else 0 := by
  simp only [GeneralRelativity.maxwellStressEnergy]
  rw [maxwellFieldInvariant_coulomb S x hr hf hsin]
  simp only [StaticSpherical.StaticSphericalMetric.metricTensor, StaticSpherical.StaticSphericalMetric.metric, StaticSpherical.StaticSphericalMetric.metricInv, toStaticSpherical,
    coulombFieldStrength, Matrix.of_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp
  all_goals field_simp [hr, hf, hsin]
  all_goals ring

/-- Component form of the Gaussian-unit Maxwell stress-energy of the Coulomb field. -/
private lemma maxwellStressEnergyGaussian_apply (S : ReissnerNordstromSpacetime) (x : Fin 4 → ℝ)
    (hr : x 1 ≠ 0) (hf : S.metricFn (x 1) ≠ 0) (hsin : Real.sin (x 2) ≠ 0) (i j : Fin 4) :
    maxwellStressEnergyGaussian (S.toStaticSpherical.metricTensor x hr hf hsin)
        (S.coulombFieldStrength (x 1)) i j =
      (1 / (4 * Real.pi)) *
        (if i = j then
          if i = 0 then (1 / 2 : ℝ) * S.metricFn (x 1) * S.Q ^ 2 / (x 1) ^ 4
          else if i = 1 then -S.Q ^ 2 / (2 * S.metricFn (x 1) * (x 1) ^ 4)
          else if i = 2 then (1 / 2 : ℝ) * S.Q ^ 2 / (x 1) ^ 2
          else (1 / 2 : ℝ) * S.Q ^ 2 * Real.sin (x 2) ^ 2 / (x 1) ^ 2
        else 0) := by
  simp only [maxwellStressEnergyGaussian]
  rw [S.maxwellStressEnergy_apply x hr hf hsin i j]

/-- Field equations of the electrovacuum Reissner–Nordström solution, obtained from the coordinate
curvature of `S.metric`: `G_{ij} = 8 π T^{EM}_{ij}` at every coordinate index `(i, j)`. -/
private lemma einsteinTensor_eq_maxwell_raw (S : ReissnerNordstromSpacetime) (x : Fin 4 → ℝ)
    (hr : x 1 ≠ 0) (hf : S.metricFn (x 1) ≠ 0) (hsin : Real.sin (x 2) ≠ 0) (i j : Fin 4) :
    CoordinateCurvature.einsteinTensor S.metric S.metricInv x i j
      = 8 * Real.pi
          * maxwellStressEnergyGaussian (S.toStaticSpherical.metricTensor x hr hf hsin)
              (S.coulombFieldStrength (x 1)) i j := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  simp only [CoordinateCurvature.einsteinTensor, S.ricciTensor_raw x hr hf hsin,
    S.ricciScalar_raw x hr hf hsin]
  rw [S.maxwellStressEnergyGaussian_apply x hr hf hsin i j]
  fin_cases i <;> fin_cases j <;> simp
  · field_simp [hr, hf, hpi]; ring
  · field_simp [hr, hf, hpi]; ring
  · field_simp [hr, hf, hpi]; ring
  · field_simp [hr, hf, hpi]; ring







/-!

## C. Horizons, extremal limit, and overcharged regime

The radii themselves are the chart operations `S.horizonPlus` and `S.horizonMinus` of Section A,
where `S.metricFn` is assembled. Depending on the charge-to-mass ratio `|Q|/M`, a
Reissner–Nordström spacetime exhibits two distinct horizons (`|Q| < M`), a single degenerate
extremal horizon (`|Q| = M`), or a naked singularity (`|Q| > M`).

-/











end ReissnerNordstromSpacetime

end ReissnerNordstrom

end GeneralRelativity

end

open GeneralRelativity
open GeneralRelativity.ReissnerNordstrom
open GeneralRelativity.ReissnerNordstrom.ReissnerNordstromSpacetime

theorem solution (S : ReissnerNordstromSpacetime)
    (p : S.toStaticSpherical.RegularPoint) (i j : Fin 4) :
    S.toCoordinateMetric.einsteinTensor p.x i j
      = 8 * Real.pi
          * maxwellStressEnergyGaussian (S.toStaticSpherical.metricTensor p.x p.hr p.hf p.hsin)
              (S.coulombFieldStrength (p.x 1)) i j := by
  simp only [CoordinateMetric.einsteinTensor_apply, S.toCoordinateMetric_g,
    S.toCoordinateMetric_ginv]
  exact S.einsteinTensor_eq_maxwell_raw p.x p.hr p.hf p.hsin i j
