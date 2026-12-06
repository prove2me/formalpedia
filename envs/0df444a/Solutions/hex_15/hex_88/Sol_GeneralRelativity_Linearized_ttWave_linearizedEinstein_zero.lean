-- Prove2me | solution 1 for GeneralRelativity.Linearized.ttWave_linearizedEinstein_zero
-- status  : ACCEPTED   (prove)
-- author  : @BishopWolf
-- created : 2026-12-05T22:22:38.896376+00:00
-- url     : https://prove2.me/submissions/6e516db7-40b0-4f4b-ac6d-42536478e35c

/-
Copyright (c) 2026 Alex Vergara Gil.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/

import Mathlib
import Definitions.hex_eb.hex_9b.Def_LinearizedPerturbation

open GeneralRelativity.CoordinateCurvature

-- from Gravitation.Mathematics.Calculus.CoordDeriv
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

On a coordinate chart `Fin n → ℝ`, `CoordinateCurvature.coordDeriv μ f x` is Mathlib's line
derivative `lineDeriv ℝ f x (Pi.single μ 1)`: the derivative of the single-variable slice
`s ↦ f (Function.update x μ s)` at `x μ`. This module supplies the slice form of that derivative,
linearity, the quotient rule, neighbourhood congruence, `C³ → C²` regularity of coordinate
derivatives and Schwarz symmetry.

## ii. Key results

- `CoordinateCurvature.coordDeriv` : coordinate partial derivative `∂_μ f(x)`, Mathlib's line
  derivative along the coordinate direction `Pi.single μ 1`.
- `CoordinateCurvature.coordDeriv_eq_deriv_update` : the coordinate derivative as the derivative
  of the single-variable slice.
- `CoordinateCurvature.coordDeriv_eq_fderiv` : directional Fréchet-derivative form.
- `CoordinateCurvature.coordDeriv_congr_nhds` : agreement on a neighbourhood.
- `CoordinateCurvature.coordDeriv_comm` : Schwarz mixed-derivative symmetry.
- `CoordinateCurvature.contDiffAt_coordDeriv` : a `C³` field has `C²` coordinate derivatives.
- `CoordinateCurvature.coordDeriv_differentiableAt` : a `C²` field has differentiable coordinate
  derivatives.
- `CoordinateCurvature.hasDerivAt_sin_sq` : the derivative of the trigonometric slice
  `t ↦ sin² t`.
- `CoordinateCurvature.coordDeriv_add`, `CoordinateCurvature.coordDeriv_mul`,
  `CoordinateCurvature.coordDeriv_div`, `CoordinateCurvature.coordDeriv_neg` : the
  algebraic rules.

## iii. Table of contents

- A. Coordinate partial derivatives and derivative API

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 3 (Sec. 3.1). [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 8 & Ch. 13.
  [ref: mtw_1973_gravitation]
* S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 3 (Sec. 3.1)
  (https://arxiv.org/pdf/gr-qc/9712019#page=57). [ref: Carroll1997]
-/

@[expose] public section

namespace GeneralRelativity.CoordinateCurvature

/-!

## A. Coordinate partial derivatives and derivative API

Coordinate partial derivatives along basis axes `μ : Fin n` evaluate directional derivatives
`∂_μ f(x)` and preserve `C³ → C²` regularity and mixed-derivative symmetry.

-/

end GeneralRelativity.CoordinateCurvature
-- from Gravitation.Relativity.General.GeodesicSystem
/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/


/-!

# The geodesic Cauchy problem

Local existence and uniqueness for the geodesic equation via Picard–Lindelöf.

## i. Overview

On a local coordinate chart `E` modeling spacetime positions and tangent velocities, a geodesic
connection `Γ` governs the free-fall equation of motion `γ'' = -Γ(γ)(γ', γ')`, encoded in
`GeodesicSystem E`. Rewriting this second-order trajectory law as a first-order autonomous flow
`G.field z = (z.2, G.accel z.1 z.2)` on `(position, velocity)` phase space shows that smooth (`C¹`)
Christoffel symbols generate unique local particle trajectories from any initial position and
velocity `(x₀, v₀)` via the Picard–Lindelöf theorem, reducing to unaccelerated straight-line motion
`t ↦ x₀ + t • v₀` when the connection vanishes (`GeodesicSystem.flat`).

## ii. Key results

- `Christoffel`, `GeodesicSystem`, `GeodesicSystem.accel`, `GeodesicSystem.field`, `IsGeodesic` :
  coordinate connection field, geodesic system, phase-space flow, and free-fall predicate.
- `contDiffAt_geodesicField`, `geodesic_ivp_exists` : local existence of a trajectory on some
  proper-time interval `(-ε, ε)` for smooth (`C¹`) Christoffel symbols.
- `geodesic_ivp_exists_curve` : `IsGeodesic` position-and-velocity form of local existence.
- `geodesic_ivp_unique`, `geodesic_ivp_unique_curve` : uniqueness of free-fall trajectories on
  `[a, b]` within a bounded region of phase space where `G.field` is Lipschitz, in phase-space and
  `IsGeodesic` form.
- `GeodesicSystem.flat`, `geodesicField_zero`, `flat_geodesic` : flat geodesic system and inertial
  straight-line trajectories.

## iii. Table of contents

- A. The geodesic system and vector field
- B. Local existence and uniqueness
- C. Flat-space straight lines

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 3 (Sec. 3.3). [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 13.
  [ref: mtw_1973_gravitation]
* B. O'Neill, *Semi-Riemannian Geometry With Applications to Relativity* (1983), Ch. 3.
  [ref: oneill_1983_semi_riemannian]
* S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 3
  (https://arxiv.org/pdf/gr-qc/9712019#page=69). [ref: Carroll1997]
-/

@[expose] public section

namespace GeneralRelativity

open Set Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-!

## A. The geodesic system and vector field

On a local coordinate patch `E`, the Christoffel symbols stored in a `GeodesicSystem E` act
quadratically on the tangent velocity `v` to determine the gravitational acceleration `-Γ(x)(v, v)`,
casting the second-order geodesic equation as a first-order flow on position–velocity phase space.

-/

private lemma geodesicField_eq_fun (G : GeodesicSystem E) :
    G.field = fun z => (z.2, -G.christoffel z.1 z.2 z.2) := rfl

private lemma contDiffAt_geodesicField_of_fun (Γ : E → E →L[ℝ] E →L[ℝ] E) {x₀ v₀ : E}
    (hΓ : ContDiffAt ℝ 1 Γ x₀) :
    ContDiffAt ℝ 1 (fun z : E × E => (z.2, -Γ z.1 z.2 z.2)) (x₀, v₀) := by
  fun_prop

end GeneralRelativity
-- from Gravitation.Relativity.Tensors.Tensor2
/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/


/-!

# Rank-2 component tensors and symmetry

Rank-2 covariant tensor components in a fixed frame or coordinate chart and symmetry predicates.

## i. Overview

A rank-2 covariant tensor in an `n`-dimensional coordinate chart or frame is represented as a real
`n × n` matrix of components (`Tensor2 n`). This module defines `Tensor2` and aliases `IsSymm` to
Mathlib's `Matrix.IsSymm` for use across `Gravitation.Relativity.Metrics` and
`Gravitation.Relativity.General`.

## ii. Key results

- `Tensor2` : rank-2 covariant tensor components in `n` dimensions.
- `IsSymm` : component symmetry of a rank-2 tensor (reusing `Matrix.IsSymm`).

## iii. Table of contents

- A. Rank-2 tensors and symmetry

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 2 (Sec. 2.3). [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 3.
  [ref: mtw_1973_gravitation]
* B. O'Neill, *Semi-Riemannian Geometry With Applications to Relativity* (1983), Ch. 2.
  [ref: oneill_1983_semi_riemannian]
* S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 1
  (https://arxiv.org/pdf/gr-qc/9712019#page=21). [ref: Carroll1997]
-/

@[expose] public section

namespace GeneralRelativity.Tensors

/-!

## A. Rank-2 tensors and symmetry

Symmetric rank-2 tensors include the spacetime metric, Ricci, Einstein, and stress-energy tensors.

-/

end GeneralRelativity.Tensors
-- from Gravitation.Relativity.Metrics.Basic
/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/


/-!

# Nondegenerate metric tensors with explicit inverses

Pseudo-Riemannian metric components paired with a certified two-sided inverse matrix.

## i. Overview

A nondegenerate metric (`MetricTensor n`) consists of covariant metric components `g : Tensor2 n`
together with an explicit two-sided inverse matrix `ginv : Tensor2 n` and component symmetry,
so contractions and trace operations use an inverse certified for that metric.

## ii. Key results

- `MetricTensor` : nondegenerate metric with its explicit two-sided inverse.
- `MetricTensor.ginv_symm` : the inverse of a symmetric metric is symmetric.
- `MetricTensor.sum_ginv_mul_g_left`, `MetricTensor.sum_ginv_mul_g_right`,
  `MetricTensor.sum_ginv_mul_g_apply`, `MetricTensor.sum_mul_ginv_g_apply` :
  componentwise inverse-metric contraction identities.

## iii. Table of contents

- A. Metric tensors with explicit inverses

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 2 (Sec. 2.3). [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 13.
  [ref: mtw_1973_gravitation]
* B. O'Neill, *Semi-Riemannian Geometry With Applications to Relativity* (1983), Ch. 2.
  [ref: oneill_1983_semi_riemannian]
* S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 2
  (https://arxiv.org/pdf/gr-qc/9712019#page=48). [ref: Carroll1997]
-/

@[expose] public section

open GeneralRelativity.Tensors

namespace GeneralRelativity.Metrics

/-!

## A. Metric tensors with explicit inverses

Packaging the covariant metric and its two-sided inverse in `MetricTensor` supplies symmetric
index-contraction lemmas used throughout curvature calculations.

-/

end GeneralRelativity.Metrics
-- from Gravitation.Relativity.Metrics.Christoffel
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
`christoffel` takes the metric and inverse as bare functions and is used by
coordinate-chart proofs; the chart-level wrapper `CoordinateMetric.christoffel` lives in
`Metrics/CoordinateMetric.lean`.

## ii. Key results

- `christoffel` : component-level Christoffel symbols.
- `christoffel_diag` : diagonal-inverse collapse of the contraction.
- `christoffel_const` : vanishing symbols for a constant metric.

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

@[expose] public section

open GeneralRelativity.Tensors

namespace GeneralRelativity.Metrics

/-!

## A. Christoffel symbols from a coordinate metric

The coordinate partial derivatives `CoordinateCurvature.coordDeriv` and the inverse metric
components contract to the Levi-Civita connection of any nondegenerate coordinate metric field.

-/

end GeneralRelativity.Metrics
-- from Gravitation.Relativity.Metrics.CoordinateMetric
/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/


/-!

# Coordinate metrics

Coordinate-chart metric fields, their pointwise `MetricTensor` restrictions, and the chart-level
connection and geodesic operators.

## i. Overview

A `CoordinateMetric n` collects a coordinate-dependent symmetric metric field `g_{ij}(x)`, its
inverse `g^{ij}(x)`, and the regular chart domain on which the two are two-sided inverses. At a
point of that domain `CoordinateMetric.metricTensor` restricts the field to a pointwise
`MetricTensor n`. On the chart, `CoordinateMetric.christoffel` assembles the Levi-Civita symbols
from the field and its inverse and `CoordinateMetric.geodesicAccel` gives the geodesic
acceleration. The curvature operators of a coordinate metric live with the curvature they
compute: `CoordinateMetric.riemann` in `Tensors/Riemann/RiemannMetric.lean`,
`CoordinateMetric.ricciTensor` in `Tensors/Ricci/RicciMetric.lean`,
`CoordinateMetric.ricciScalar` in `Tensors/Ricci/RicciScalar.lean`, and
`CoordinateMetric.einsteinTensor` in `Tensors/Einstein/EinsteinMetric.lean`.

## ii. Key results

- `CoordinateMetric`, `CoordinateMetric.metricTensor` : coordinate metric field with its regular
  domain and pointwise `MetricTensor` restriction.
- `CoordinateMetric.christoffel`, `CoordinateMetric.geodesicAccel`, `CoordinateMetric.IsGeodesic`,
  `CoordinateMetric.isGeodesic_iff` : chart connection and geodesic motion.

## iii. Table of contents

- A. Coordinate metrics and pointwise restrictions
- B. Connection and geodesics

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 3 (Sec. 3.1). [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 8 & Ch. 13.
  [ref: mtw_1973_gravitation]
* B. O'Neill, *Semi-Riemannian Geometry With Applications to Relativity* (1983), Ch. 3.
  [ref: oneill_1983_semi_riemannian]
* S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 3 (Sec. 3.1)
  (https://arxiv.org/pdf/gr-qc/9712019#page=58). [ref: Carroll1997]
-/

@[expose] public section

open GeneralRelativity.Tensors

namespace GeneralRelativity.Metrics

/-!

## A. Coordinate metrics and pointwise restrictions

A coordinate metric field carries its own regularity domain, so pointwise `MetricTensor`s — and
with them the inverse-metric contractions — exist exactly at the chart points where `g` and
`ginv` are two-sided inverses.

-/

end GeneralRelativity.Metrics
-- from Gravitation.Relativity.Metrics.MetricTrace
/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/


/-!

# Metric trace of rank-2 tensors

Full contraction `g^{ij} T_{ij}` of a rank-2 tensor against a nondegenerate inverse metric.

## i. Overview

Given a nondegenerate metric `M : MetricTensor n`, the metric trace `metricTrace M T` contracts the
inverse metric `M.ginv` with the tensor `T`. This module establishes its linearity under pointwise
sums, differences, and scalar multiples, as well as the dimension identity `g^{ij} g_{ij} = n`.

## ii. Key results

- `metricTrace`, `metricTrace_zero`, `metricTrace_diag` : full contraction `g^{ij} T_{ij}`,
  vanishing on the zero tensor, and diagonal reduction.
- `metricTrace_add_fun`, `metricTrace_sub_fun`, `metricTrace_smul` : linearity of the trace.
- `sum_ginv_mul_g`, `metricTrace_mul_g` : `g^{ij} g_{ij} = n`.

## iii. Table of contents

- A. Metric trace and linearity

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 2 (Sec. 2.3). [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 3 & Ch. 13.
  [ref: mtw_1973_gravitation]
* S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 2
  (https://arxiv.org/pdf/gr-qc/9712019#page=48). [ref: Carroll1997]
-/

@[expose] public section

open GeneralRelativity.Tensors

namespace GeneralRelativity.Metrics

variable {n : ℕ}

/-!

## A. Metric trace and linearity

Contracting a rank-2 tensor `T` against the inverse metric `M.ginv` defines `metricTrace`, which is
linear in the tensor argument and evaluates to the spacetime dimension `n` on the metric itself.

-/

end GeneralRelativity.Metrics
-- from Gravitation.Relativity.General.Linearized.Basic
/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/


/-!

# Linearized metric perturbations

Linearized symmetric metric perturbations `h_{ij}(x)` around Minkowski spacetime `η_{ij}` with
pointwise symmetry and `C²` coordinate regularity predicates.

## i. Overview

In linearized general relativity, the spacetime metric is expanded around flat Minkowski
spacetime as `g_{ij}(x) = η_{ij} + h_{ij}(x)` with `|h_{ij}| ≪ 1`. The structure
`MetricPerturbation` pairs a symmetric `(0, 2)` tensor field `h : (Fin 4 → ℝ) → Tensor2 4`
with its pointwise symmetry proof, providing the shared geometric object across trace reversal,
linearized curvature, diffeomorphism gauge transformations, Lorenz gauge reduction, gravitational
waves, and the Newtonian limit.

## ii. Key results

- `MetricPerturbation` : symmetric spacetime metric perturbation `h_{ij}(x)`.
- `MetricPerturbation.symm_apply` : component symmetry `h_{ij}(x) = h_{ji}(x)`.
- `MetricPerturbation.IsC2At` : `C²` regularity of all metric perturbation components at `x`.
- `MetricPerturbation.add` : pointwise sum of two metric perturbations.

## iii. Table of contents

- A. The `MetricPerturbation` structure

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 4 (Sec. 4.4). [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 18.
  [ref: mtw_1973_gravitation]
* S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 6
  (https://arxiv.org/pdf/gr-qc/9712019#page=144). [ref: Carroll1997]
-/

@[expose] public section

open GeneralRelativity.Tensors GeneralRelativity.Metrics

namespace GeneralRelativity.Linearized

open CoordinateCurvature

/-!

## A. The `MetricPerturbation` structure

A small perturbation `h_{ij}(x)` of flat Minkowski spacetime carries pointwise index symmetry and
inherits addition and coordinate-wise `C²` differentiability.

-/

end GeneralRelativity.Linearized
-- from Gravitation.Relativity.Metrics.Minkowski
/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/


/-!

# The Minkowski metric

The constant reference metric of signature `(-, +, +, +)` in inertial coordinates, its
symmetry, and the Minkowski trace of a metric perturbation. The matrix is written as an
explicit literal rather than obtained from the tensor-species library, so that this module
needs nothing beyond `Mathlib` and `Tensor2`.

## A. The Minkowski matrix `η`

`minkowskiMetric4` is `diag(-1, 1, 1, 1)` and `minkowskiTrace` is its contraction
`η^{ij}T_{ij} = -T_{00} + T_{11} + T_{22} + T_{33}`.

-/

@[expose] public section

open GeneralRelativity.Tensors

namespace GeneralRelativity.Metrics

end GeneralRelativity.Metrics
-- from Gravitation.Relativity.General.Linearized.TraceReversed
/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/


/-!

# Trace-reversed metric perturbations

Minkowski trace `h = η^{ab} h_{ab}` and trace reversal `h̄_{ij} = h_{ij} - ½ η_{ij} h` for
linearized gravity.

## i. Overview

Around four-dimensional Minkowski spacetime `minkowski`, a weak-field metric perturbation `h` has
Minkowski trace `perturbationTrace h = η^{ab} h_{ab}` (equal to `metricTrace minkowski h`) and
trace-reversed perturbation `traceReversed h = h - ½ η perturbationTrace h`. Trace reversal is an
involution (`traceReversed_involutive`) that flips the sign of the trace (`traceReversed_trace`),
preserves symmetry (`traceReversed_symm`), lifts to `MetricPerturbation.traceReversed`, and
preserves `C²` regularity.

## ii. Key results

- `perturbationTrace`, `perturbationTrace_eq_metricTrace`, `traceReversed`, `traceReversed_trace`,
  `traceReversed_involutive`, `traceReversed_symm` : Minkowski trace, bridge to `metricTrace`,
  and trace-reversal involution.
- `MetricPerturbation.traceReversed`, `MetricPerturbation.IsC2At.traceReversed` : trace reversal
  on metric perturbations and `C²` regularity preservation.

## iii. Table of contents

- A. Trace reversal on symmetric tensors and perturbations

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 4 (Sec. 4.4). [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 18.
  [ref: mtw_1973_gravitation]
* S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 6
  (https://arxiv.org/pdf/gr-qc/9712019#page=144). [ref: Carroll1997]
-/

@[expose] public section

open GeneralRelativity.Tensors GeneralRelativity.Metrics

namespace GeneralRelativity.Linearized

/-!

## A. Trace reversal on symmetric tensors and perturbations

Trace-reversing a metric perturbation (`h̄_{ij} = h_{ij} - ½ η_{ij} h`) diagonalizes the principal
part of the linearized Einstein equations into the flat d'Alembertian `□_η`.

-/

end GeneralRelativity.Linearized
-- from Gravitation.Relativity.General.Linearized.LinearizedChristoffel
/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/


/-!

# Linearized Christoffel symbols

First-order linearized Christoffel symbols for a `MetricPerturbation` around Minkowski spacetime.

## i. Overview

Perturbing flat Minkowski spacetime by `g = η + h` gives first-order Christoffel symbols
`linearizedChristoffel P x k i j = ½ η^{kk} (∂_j h_{ki} + ∂_i h_{kj} - ∂_k h_{ij})`. This module
establishes their lower-index symmetry (`linearizedChristoffel_symm`), pointwise differentiability
for `C²` perturbations, and local additivity around Minkowski spacetime.

## ii. Key results

- `linearizedChristoffel`, `linearizedChristoffel_symm` : linearized Christoffel symbols and lower
  index symmetry.
- `differentiableAt_linearizedChristoffel`, `linearizedChristoffel_add_eventuallyEq` : `C²`
  differentiability and local additivity helpers.

## iii. Table of contents

- A. Linearized Christoffel symbols and regularity

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 4 (Sec. 4.4). [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 18.
  [ref: mtw_1973_gravitation]
* S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 6
  (https://arxiv.org/pdf/gr-qc/9712019#page=144). [ref: Carroll1997]
-/

@[expose] public section

open GeneralRelativity.Metrics

namespace GeneralRelativity.Linearized

open CoordinateCurvature

/-!

## A. Linearized Christoffel symbols and regularity

First-order connection coefficients `Γ^k_{ij}` depend linearly on first partial derivatives of the
symmetric metric perturbation `P.h`.

-/

end GeneralRelativity.Linearized
-- from Gravitation.Relativity.General.Linearized.LinearizedRiemann
/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/


/-!

# Linearized Riemann curvature tensor

First-order linearized Riemann curvature tensor for a `MetricPerturbation` around Minkowski
spacetime.

## i. Overview

Differentiating `linearizedChristoffel` yields the linearized Riemann curvature tensor
`linearizedRiemann P x r s m n = ∂_m Γ^r_{n s} - ∂_n Γ^r_{m s}`. This module defines
`linearizedRiemann` and proves antisymmetry in its last two indices together with additivity for
`C²` perturbations.

## ii. Key results

- `linearizedRiemann`, `linearizedRiemann_antisymm`, `linearizedRiemann_add` : linearized Riemann
  tensor, antisymmetry, and additivity.

## iii. Table of contents

- A. Linearized Riemann curvature tensor

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 4 (Sec. 4.4). [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 18.
  [ref: mtw_1973_gravitation]
* S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 6
  (https://arxiv.org/pdf/gr-qc/9712019#page=144). [ref: Carroll1997]
-/

@[expose] public section

namespace GeneralRelativity.Linearized

open CoordinateCurvature

/-!

## A. Linearized Riemann curvature tensor

To first order in the metric perturbation `h`, quadratic Christoffel products vanish, leaving the
linearized Riemann curvature `∂_m Γ^r_{ns} - ∂_n Γ^r_{ms}`.

-/

end GeneralRelativity.Linearized
-- from Gravitation.Relativity.General.Linearized.LinearizedRicci
/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/


/-!

# Linearized Ricci tensor and scalar curvature

First-order linearized Ricci tensor and scalar curvature for a `MetricPerturbation` around
Minkowski spacetime.

## i. Overview

Contracting the first and third indices of the linearized Riemann tensor yields the first-order
Ricci tensor `R^{(1)}_{ij}`, and taking its Minkowski trace yields the linearized Ricci scalar
`R^{(1)} = η^{ij} R^{(1)}_{ij}`.

## ii. Key results

- `linearizedRicci`, `linearizedRicciScalar` : linearized Ricci tensor and Ricci scalar.

## iii. Table of contents

- A. Linearized Ricci tensor and scalar curvature

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 4 (Sec. 4.4). [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 18.
  [ref: mtw_1973_gravitation]
* S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 6
  (https://arxiv.org/pdf/gr-qc/9712019#page=144). [ref: Carroll1997]
-/

@[expose] public section

open GeneralRelativity.Metrics

namespace GeneralRelativity.Linearized

/-!

## A. Linearized Ricci tensor and scalar curvature

These contractions assemble the weak-field Ricci curvature entering the linearized Einstein tensor.

-/

end GeneralRelativity.Linearized
-- from Gravitation.Relativity.General.Linearized.LinearizedEinstein
/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/


/-!

# Linearized Einstein tensor

First-order linearized Einstein tensor for a `MetricPerturbation` around Minkowski spacetime.

## i. Overview

Forming the trace-reversed combination `G^{(1)}_{ij} = R^{(1)}_{ij} - ½ η_{ij} R^{(1)}` defines
the first-order Einstein tensor around Minkowski spacetime, supplying the gravitational field
operator for linearized gauge invariance, Lorenz-gauge wave equations, gravitational radiation, and
the Newtonian Poisson limit.

## ii. Key results

- `linearizedEinstein` : linearized Einstein tensor `G^{(1)}_{ij}`.

## iii. Table of contents

- A. Linearized Einstein tensor

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 4 (Sec. 4.4). [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 18.
  [ref: mtw_1973_gravitation]
* S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 6
  (https://arxiv.org/pdf/gr-qc/9712019#page=144). [ref: Carroll1997]
-/

@[expose] public section

open GeneralRelativity.Metrics

namespace GeneralRelativity.Linearized

/-!

## A. Linearized Einstein tensor

The weak-field Einstein tensor is the trace-reversed linearized Ricci tensor on Minkowski
background.

-/

end GeneralRelativity.Linearized
-- from Gravitation.Relativity.General.Linearized.GaugeTransform
/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/


/-!

# Linearized diffeomorphism gauge transformations

Pure-gauge shifts `δh_{ij} = ∂_i ξ_j + ∂_j ξ_i` and gauge invariance of the linearized Riemann,
Ricci, and Einstein tensors under infinitesimal coordinate transformations.

## i. Overview

An infinitesimal coordinate transformation `x^μ ↦ x^μ - ξ^μ(x)` generated by a `C³` covector
field `ξ` induces the pure-gauge metric perturbation `pureGauge ξ` and transforms `P` to
`gaugeTransform P ξ = P.add (pureGauge ξ)`. By symmetry of second partial derivatives
`∂_μ ∂_ν = ∂_ν ∂_μ`, `linearizedRiemann (pureGauge ξ)` vanishes identically, so `linearizedRiemann`,
`linearizedRicci`, and `linearizedEinstein` are gauge invariant.

## ii. Key results

- `pureGauge`, `gaugeTransform` : pure-gauge perturbation and linearized gauge transformation.
- `linearizedRiemann_pureGauge` : pure-gauge perturbations have zero linearized Riemann curvature.
- `linearizedRiemann_gauge_invariant`, `linearizedRicci_gauge_invariant`,
  `linearizedEinstein_gauge_invariant` : gauge invariance of linearized curvature tensors.

## iii. Table of contents

- A. Gauge transformations and linearized curvature invariance

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 4 (Sec. 4.4). [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 18.
  [ref: mtw_1973_gravitation]
* S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 6
  (https://arxiv.org/pdf/gr-qc/9712019#page=144). [ref: Carroll1997]
-/

@[expose] public section

open GeneralRelativity.Metrics

namespace GeneralRelativity.Linearized

open CoordinateCurvature

/-!

## A. Gauge transformations and linearized curvature invariance

Commutativity of partial derivatives causes infinitesimal coordinate gauge transformations
`δh_{ij} = ∂_i ξ_j + ∂_j ξ_i` to drop out of all linearized curvature tensors.

-/

private lemma linearizedChristoffel_pureGauge (ξ : (Fin 4 → ℝ) → (Fin 4 → ℝ)) (x : Fin 4 → ℝ)
    (hξ : ∀ a, ContDiffAt ℝ 2 (fun z => ξ z a) x) (k i j : Fin 4) :
    linearizedChristoffel (pureGauge ξ) x k i j
      = minkowskiMetric4 k k * CoordinateCurvature.coordDeriv j (CoordinateCurvature.coordDeriv i
          fun z => ξ z k) x := by
  have d_ki : DifferentiableAt ℝ (CoordinateCurvature.coordDeriv k fun z => ξ z i) x :=
    CoordinateCurvature.coordDeriv_differentiableAt k (hξ i)
  have d_ik : DifferentiableAt ℝ (CoordinateCurvature.coordDeriv i fun z => ξ z k) x :=
    CoordinateCurvature.coordDeriv_differentiableAt i (hξ k)
  have d_kj : DifferentiableAt ℝ (CoordinateCurvature.coordDeriv k fun z => ξ z j) x :=
    CoordinateCurvature.coordDeriv_differentiableAt k (hξ j)
  have d_jk : DifferentiableAt ℝ (CoordinateCurvature.coordDeriv j fun z => ξ z k) x :=
    CoordinateCurvature.coordDeriv_differentiableAt j (hξ k)
  have d_ij : DifferentiableAt ℝ (CoordinateCurvature.coordDeriv i fun z => ξ z j) x :=
    CoordinateCurvature.coordDeriv_differentiableAt i (hξ j)
  have d_ji : DifferentiableAt ℝ (CoordinateCurvature.coordDeriv j fun z => ξ z i) x :=
    CoordinateCurvature.coordDeriv_differentiableAt j (hξ i)
  simp only [linearizedChristoffel, pureGauge]
  rw [CoordinateCurvature.coordDeriv_add j x (slice_differentiableAt j d_ki)
      (slice_differentiableAt j d_ik),
    CoordinateCurvature.coordDeriv_add i x (slice_differentiableAt i d_kj) (slice_differentiableAt
        i d_jk),
    CoordinateCurvature.coordDeriv_add k x (slice_differentiableAt k d_ij) (slice_differentiableAt
        k d_ji),
    CoordinateCurvature.coordDeriv_comm k i (hξ j), CoordinateCurvature.coordDeriv_comm k j (hξ i),
        CoordinateCurvature.coordDeriv_comm i j (hξ k)]
  ring

end GeneralRelativity.Linearized
-- from Gravitation.Relativity.General.Linearized.Laplacian3
/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/


/-!

# Three-dimensional spatial Laplacian on spacetime coordinates

The spatial Laplacian `∇² Φ = ∂₁² Φ + ∂₂² Φ + ∂₃² Φ` and its bridge to `Space.laplacian`.

## i. Overview

For static weak-field sources on four-dimensional spacetime coordinates `(x₀, x₁, x₂, x₃)`, the
flat spatial Laplacian `laplacian3 Φ x` sums the second partial derivatives along the spatial
coordinates `1, 2, 3`. This module introduces the constant-time slice embedding
`spatialSliceEmbedding t s = ![t, s 0, s 1, s 2]`, proves the first-derivative chain rule
`spaceDeriv_comp_spatialSliceEmbedding`, and deduces `laplacian3_eq_space_laplacian`, equating
`laplacian3` to `Space.laplacian` on the constant-time slice `x 0` for every `C²` potential `Φ`.

## ii. Key results

- `laplacian3` : spatial Laplacian `∂₁² Φ + ∂₂² Φ + ∂₃² Φ` on `Fin 4 → ℝ`.
- `spatialSliceEmbedding`, `spaceDeriv_comp_spatialSliceEmbedding` : constant-time spatial slice
  embedding and first-derivative bridge to `Space.deriv`.
- `laplacian3_eq_space_laplacian` : identification with `Space.laplacian` on spatial slices.

## iii. Table of contents

- A. Spatial Laplacian and `Space.laplacian` bridge

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 4 (Sec. 4.4). [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 18.
  [ref: mtw_1973_gravitation]
* S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 6
  (https://arxiv.org/pdf/gr-qc/9712019#page=144). [ref: Carroll1997]
-/

@[expose] public section

open GeneralRelativity.Metrics

namespace GeneralRelativity.Linearized

open CoordinateCurvature

/-!

## A. Spatial Laplacian and `Space.laplacian` bridge

The spatial part `∂₁² + ∂₂² + ∂₃²` of the Minkowski d'Alembertian restricts on each constant-time
slice to the Euclidean Laplacian `Space.laplacian` in `Physlib`.

-/

end GeneralRelativity.Linearized
-- from Gravitation.Relativity.General.Linearized.MinkowskiDalembertian
/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/


/-!

# Minkowski d'Alembertian wave operator

The flat-space d'Alembertian `□_η f = η^{μν} ∂_μ ∂_ν f` on four-dimensional Minkowski spacetime.

## i. Overview

In `(-, +, +, +)` signature, the flat-space wave operator is defined by
`minkowskiDalembertian f x = ∑ μ, η_{μμ} ∂_μ ∂_μ f(x) = -∂_0² f + ∂_1² f + ∂_2² f + ∂_3² f`.
It governs both gravitational radiation in Lorenz gauge and scalar wave equations on Minkowski
spacetime (such as Nordström gravity), and reduces on static fields (`∂_0 Φ = 0`) to `laplacian3`.

## ii. Key results

- `minkowskiDalembertian` : Minkowski d'Alembertian wave operator `□_η`.
- `minkowskiDalembertian_zero`, `minkowskiDalembertian_const_mul`, `minkowskiDalembertian_neg`,
  `minkowskiDalembertian_add` : vanishing on zero and linearity under scalar multiplication,
  negation, and addition.
- `minkowskiDalembertian_eq_laplacian3_of_static` : static reduction `□_η Φ = ∇² Φ`.

## iii. Table of contents

- A. The Minkowski d'Alembertian `□_η`

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 4 (Sec. 4.4). [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 18 & Ch. 35.
  [ref: mtw_1973_gravitation]
* S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 6
  (https://arxiv.org/pdf/gr-qc/9712019#page=150). [ref: Carroll1997]
-/

@[expose] public section

open GeneralRelativity.Metrics

namespace GeneralRelativity.Linearized

open CoordinateCurvature

/-!

## A. The Minkowski d'Alembertian `□_η`

The flat-space hyperbolic wave operator `-∂_t² + ∇²` obtained by contracting second coordinate
derivatives with the Minkowski metric `η^{μν}`.

-/

end GeneralRelativity.Linearized
-- from Gravitation.Relativity.General.Linearized.LorenzGauge
/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/


/-!

# Lorenz gauge and linearized wave equation

The Lorenz (harmonic/de Donder) gauge condition `∂^k h̄_{kj} = 0` and reduction of the linearized
Einstein tensor to `-(1/2) □_η h̄_{ij}`.

## i. Overview

Expressing the linearized Ricci tensor and Ricci scalar in terms of the trace-reversed
perturbation `P.traceReversed` and the Lorenz gauge divergence `lorenzDivergence P`, the scalar
wave term cancels in the linearized Einstein tensor `linearizedEinstein P`. Consequently, whenever
`IsLorenzGauge P` holds on a neighborhood of `x`, `linearizedEinstein P` reduces to the flat-space
wave operator `-(1/2) □_η h̄_{ij}`.

## ii. Key results

- `lorenzDivergence`, `IsLorenzGauge` : Lorenz gauge divergence vector and vanishing condition.
- `linearizedRicci_in_traceReversed`, `linearizedEinstein_in_traceReversed` : expansion in
  `P.traceReversed` and `lorenzDivergence`.
- `linearizedEinstein_lorenz_gauge` : Lorenz-gauge wave equation
  `linearizedEinstein = -(1/2) □_η h̄`.

## iii. Table of contents

- A. Lorenz gauge and wave equation reduction

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 4 (Sec. 4.4). [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 18 & Ch. 35.
  [ref: mtw_1973_gravitation]
* S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 6
  (https://arxiv.org/pdf/gr-qc/9712019#page=150). [ref: Carroll1997]
-/

@[expose] public section

open GeneralRelativity.Metrics

namespace GeneralRelativity.Linearized

open CoordinateCurvature

/-!

## A. Lorenz gauge and wave equation reduction

Using Schwarz symmetry `∂_μ ∂_ν = ∂_ν ∂_μ` on the second derivatives of `h̄` cancels the mixed
cross terms and scalar trace, reducing `linearizedEinstein` in Lorenz gauge `∂^k h̄_{kj} = 0` to
the flat-space gravitational wave operator `-(1/2) □_η h̄_{ij}`.

-/

private lemma linearizedChristoffel_trace (P : MetricPerturbation) (y : Fin 4 → ℝ)
    (hP : ∀ a b, DifferentiableAt ℝ (fun z => P.h z a b) y) (i : Fin 4) :
    (∑ r : Fin 4, linearizedChristoffel P y r r i) =
      (1 / 2) * CoordinateCurvature.coordDeriv i (fun z => perturbationTrace (P.h z)) y := by
  have heq : ∀ r, (fun z => P.h z r i) = fun z => P.h z i r :=
    fun r => funext fun z => P.symm_apply z r i
  simp only [linearizedChristoffel, heq, add_sub_cancel_right]
  have hsum : (∑ r : Fin 4, (1 / 2) * minkowskiMetric4 r r * CoordinateCurvature.coordDeriv i (fun
      z => P.h z r r) y)
      = (1 / 2) * CoordinateCurvature.coordDeriv i (fun z => ∑ r : Fin 4, minkowskiMetric4 r r *
          P.h z r r) y := by
    rw [CoordinateCurvature.coordDeriv_sum i (fun r z => minkowskiMetric4 r r * P.h z r r) y
      (fun r => (slice_differentiableAt i (hP r r)).const_mul _), Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [CoordinateCurvature.coordDeriv_const_mul, mul_assoc]
  simpa [perturbationTrace, metricTrace_minkowski] using hsum

private lemma pd_linearizedChristoffel_diag (P : MetricPerturbation) (x : Fin 4 → ℝ)
    (hP : P.IsC2At x) (i j : Fin 4) :
    (∑ r : Fin 4, CoordinateCurvature.coordDeriv j (fun y => linearizedChristoffel P y r r i) x)
      = -(1 / 2) *
        CoordinateCurvature.coordDeriv j (CoordinateCurvature.coordDeriv i (fun z =>
            perturbationTrace (P.traceReversed.h z))) x := by
  rw [← CoordinateCurvature.coordDeriv_sum j (fun r y => linearizedChristoffel P y r r i) x
    fun r => slice_differentiableAt j (differentiableAt_linearizedChristoffel hP r r i)]
  have hcongr : (fun y => ∑ r : Fin 4, linearizedChristoffel P y r r i) =ᶠ[nhds x]
      fun y => -(1 / 2) * CoordinateCurvature.coordDeriv i (fun z => perturbationTrace
          (P.traceReversed.h z)) y := by
    filter_upwards [hP.eventually] with y hy
    rw [linearizedChristoffel_trace P y
      (fun a b => (hy a b).differentiableAt (by norm_num)) i]
    have hT : (fun z => perturbationTrace (P.h z)) =
        fun z => -perturbationTrace (P.traceReversed.h z) := by
      funext z; simp [MetricPerturbation.traceReversed, traceReversed_trace]
    rw [hT]
    have hdneg : CoordinateCurvature.coordDeriv i (fun z => -perturbationTrace (P.traceReversed.h
        z)) y
        = -CoordinateCurvature.coordDeriv i
            (fun z => perturbationTrace (P.traceReversed.h z)) y := by
      have : (fun z => -perturbationTrace (P.traceReversed.h z))
          = fun z => (-1 : ℝ) * perturbationTrace (P.traceReversed.h z) := by funext z; ring
      rw [this, CoordinateCurvature.coordDeriv_const_mul]; ring
    rw [hdneg]
    ring
  rw [CoordinateCurvature.coordDeriv_congr_nhds j x hcongr,
      CoordinateCurvature.coordDeriv_const_mul]

private lemma linearizedChristoffel_eventuallyEq_traceReversed (P : MetricPerturbation)
    (x : Fin 4 → ℝ) (hP : P.IsC2At x) (i j r : Fin 4) :
    (fun y => linearizedChristoffel P y r j i) =ᶠ[nhds x] fun y =>
      (1 / 2) * minkowskiMetric4 r r * (CoordinateCurvature.coordDeriv i (fun z =>
          P.traceReversed.h z r j) y
        + CoordinateCurvature.coordDeriv j (fun z => P.traceReversed.h z r i) y
        - CoordinateCurvature.coordDeriv r (fun z => P.traceReversed.h z j i) y)
        - (1 / 4) * minkowskiMetric4 r r * (minkowskiMetric4 r j *
            CoordinateCurvature.coordDeriv i (fun z => perturbationTrace (P.traceReversed.h z)) y
          + minkowskiMetric4 r i *
            CoordinateCurvature.coordDeriv j (fun z => perturbationTrace (P.traceReversed.h z)) y
          - minkowskiMetric4 j i *
            CoordinateCurvature.coordDeriv r
              (fun z => perturbationTrace (P.traceReversed.h z)) y) := by
  filter_upwards [hP.eventually] with y hy
  have hb_c2 : P.traceReversed.IsC2At y := hy.traceReversed
  have hT_c2 : ContDiffAt ℝ 2 (fun z => perturbationTrace (P.traceReversed.h z)) y :=
    contDiffAt_perturbationTrace hb_c2
  have hcd : ∀ p q, (fun z => P.h z p q) = fun z =>
      P.traceReversed.h z p q
        - (1 / 2) * minkowskiMetric4 p q * perturbationTrace (P.traceReversed.h z) := by
    intro p q; funext z
    have hi := congrArg (fun M => M p q) (traceReversed_involutive (P.h z))
    simpa [MetricPerturbation.traceReversed, traceReversed, Matrix.of_apply] using hi.symm
  have d_b : ∀ p q, DifferentiableAt ℝ (fun z => P.traceReversed.h z p q) y :=
    fun p q => (hb_c2 p q).differentiableAt (by norm_num)
  have d_T : DifferentiableAt ℝ (fun z => perturbationTrace (P.traceReversed.h z)) y :=
    hT_c2.differentiableAt (by norm_num)
  simp only [linearizedChristoffel, hcd]
  rw [CoordinateCurvature.coordDeriv_sub i y (slice_differentiableAt i (d_b r j))
      ((slice_differentiableAt i d_T).const_mul _),
    CoordinateCurvature.coordDeriv_sub j y (slice_differentiableAt j (d_b r i))
      ((slice_differentiableAt j d_T).const_mul _),
    CoordinateCurvature.coordDeriv_sub r y (slice_differentiableAt r (d_b j i))
      ((slice_differentiableAt r d_T).const_mul _),
    CoordinateCurvature.coordDeriv_const_mul, CoordinateCurvature.coordDeriv_const_mul,
        CoordinateCurvature.coordDeriv_const_mul]
  ring

private lemma CoordinateCurvature.coordDeriv_traceReversed_differentiableAt (P : MetricPerturbation)
    (x : Fin 4 → ℝ) (hP : P.IsC2At x) (p q μ : Fin 4) :
    DifferentiableAt ℝ (CoordinateCurvature.coordDeriv μ fun z => P.traceReversed.h z p q) x :=
  CoordinateCurvature.coordDeriv_differentiableAt μ (hP.traceReversed p q)

private lemma CoordinateCurvature.coordDeriv_perturbationTrace_traceReversed_differentiableAt
    (P : MetricPerturbation) (x : Fin 4 → ℝ) (hP : P.IsC2At x) (μ : Fin 4) :
    DifferentiableAt ℝ (CoordinateCurvature.coordDeriv μ fun z => perturbationTrace
        (P.traceReversed.h z)) x :=
  CoordinateCurvature.coordDeriv_differentiableAt μ (contDiffAt_perturbationTrace hP.traceReversed)

private lemma sum_eta_diag_mul_coordDeriv_perturbationTrace (P : MetricPerturbation)
    (x : Fin 4 → ℝ) (k l : Fin 4) :
    (∑ r : Fin 4, (1 / 4 : ℝ) * (minkowskiMetric4 r r * minkowskiMetric4 r k) *
      CoordinateCurvature.coordDeriv l (CoordinateCurvature.coordDeriv r fun z => perturbationTrace
          (P.traceReversed.h z)) x)
      = (1 / 4) *
        CoordinateCurvature.coordDeriv l (CoordinateCurvature.coordDeriv k fun z =>
            perturbationTrace (P.traceReversed.h z)) x := by
  fin_cases k <;> simp [Fin.sum_univ_four]

private lemma pd_linearizedChristoffel_traceReversed (P : MetricPerturbation) (x : Fin 4 → ℝ)
    (hP : P.IsC2At x) (i j r : Fin 4) :
    CoordinateCurvature.coordDeriv r (fun y => linearizedChristoffel P y r j i) x =
      (1 / 2) * minkowskiMetric4 r r *
        CoordinateCurvature.coordDeriv i (CoordinateCurvature.coordDeriv r fun z =>
            P.traceReversed.h z r j) x
      + (1 / 2) * minkowskiMetric4 r r *
        CoordinateCurvature.coordDeriv j (CoordinateCurvature.coordDeriv r fun z =>
            P.traceReversed.h z r i) x
      - (1 / 2) * minkowskiMetric4 r r *
        CoordinateCurvature.coordDeriv r (CoordinateCurvature.coordDeriv r fun z =>
            P.traceReversed.h z j i) x
      - (1 / 4) * (minkowskiMetric4 r r * minkowskiMetric4 r j) *
          CoordinateCurvature.coordDeriv i (CoordinateCurvature.coordDeriv r fun z =>
              perturbationTrace (P.traceReversed.h z)) x
      - (1 / 4) * (minkowskiMetric4 r r * minkowskiMetric4 r i) *
          CoordinateCurvature.coordDeriv j (CoordinateCurvature.coordDeriv r fun z =>
              perturbationTrace (P.traceReversed.h z)) x
      + (1 / 4) * minkowskiMetric4 j i *
          (minkowskiMetric4 r r *
            CoordinateCurvature.coordDeriv r (CoordinateCurvature.coordDeriv r fun z =>
                perturbationTrace (P.traceReversed.h z)) x) := by
  have hb := hP.traceReversed
  have hT := contDiffAt_perturbationTrace hb
  have db := CoordinateCurvature.coordDeriv_traceReversed_differentiableAt P x hP
  have dT := CoordinateCurvature.coordDeriv_perturbationTrace_traceReversed_differentiableAt P x hP
  have h1 : DifferentiableAt ℝ (fun y => (1 / 2 : ℝ) * minkowskiMetric4 r r *
      (CoordinateCurvature.coordDeriv i (fun z => P.traceReversed.h z r j) y
        + CoordinateCurvature.coordDeriv j (fun z => P.traceReversed.h z r i) y
        - CoordinateCurvature.coordDeriv r (fun z => P.traceReversed.h z j i) y)) x :=
    (((db r j i).add (db r i j)).sub (db j i r)).const_mul _
  have h2 : DifferentiableAt ℝ (fun y => (1 / 4 : ℝ) * minkowskiMetric4 r r *
      (minkowskiMetric4 r j *
          CoordinateCurvature.coordDeriv i (fun z => perturbationTrace (P.traceReversed.h z)) y
        + minkowskiMetric4 r i *
          CoordinateCurvature.coordDeriv j (fun z => perturbationTrace (P.traceReversed.h z)) y
        - minkowskiMetric4 j i *
          CoordinateCurvature.coordDeriv r
            (fun z => perturbationTrace (P.traceReversed.h z)) y)) x :=
    ((((dT i).const_mul _).add ((dT j).const_mul _)).sub ((dT r).const_mul _)).const_mul _
  rw [CoordinateCurvature.coordDeriv_congr_nhds r x
      (linearizedChristoffel_eventuallyEq_traceReversed P x hP i j r),
    CoordinateCurvature.coordDeriv_sub r x (slice_differentiableAt r h1) (slice_differentiableAt r
        h2),
    CoordinateCurvature.coordDeriv_const_mul, CoordinateCurvature.coordDeriv_const_mul,
    CoordinateCurvature.coordDeriv_sub r x ((slice_differentiableAt r (db r j i)).add
      (slice_differentiableAt r (db r i j))) (slice_differentiableAt r (db j i r)),
    CoordinateCurvature.coordDeriv_add r x (slice_differentiableAt r (db r j i))
        (slice_differentiableAt r (db r i j)),
    CoordinateCurvature.coordDeriv_sub r x (((slice_differentiableAt r (dT i)).const_mul _).add
      ((slice_differentiableAt r (dT j)).const_mul _))
      ((slice_differentiableAt r (dT r)).const_mul _),
    CoordinateCurvature.coordDeriv_add r x ((slice_differentiableAt r (dT i)).const_mul _)
      ((slice_differentiableAt r (dT j)).const_mul _),
    CoordinateCurvature.coordDeriv_const_mul, CoordinateCurvature.coordDeriv_const_mul,
        CoordinateCurvature.coordDeriv_const_mul,
    CoordinateCurvature.coordDeriv_comm r i (hb r j), CoordinateCurvature.coordDeriv_comm r j (hb r
        i),
    CoordinateCurvature.coordDeriv_comm r i hT, CoordinateCurvature.coordDeriv_comm r j hT]
  ring

private lemma pd_lorenzDivergence (P : MetricPerturbation) (x : Fin 4 → ℝ)
    (hP : P.IsC2At x) (i j : Fin 4) :
    CoordinateCurvature.coordDeriv i (fun y => lorenzDivergence P y j) x = ∑ r : Fin 4,
      minkowskiMetric4 r r * CoordinateCurvature.coordDeriv i (CoordinateCurvature.coordDeriv r fun
          z => P.traceReversed.h z r j) x := by
  simp only [lorenzDivergence]
  rw [CoordinateCurvature.coordDeriv_sum i _ x fun r =>
    slice_differentiableAt i
      ((CoordinateCurvature.coordDeriv_differentiableAt r (hP.traceReversed r j)).const_mul _)]
  refine Finset.sum_congr rfl fun r _ => CoordinateCurvature.coordDeriv_const_mul i
      (minkowskiMetric4 r r) x

private lemma minkowskiDalembertian_perturbationTrace (Q : MetricPerturbation) (x : Fin 4 → ℝ)
    (hQ : Q.IsC2At x) :
    (∑ i : Fin 4, minkowskiMetric4 i i * minkowskiDalembertian (fun y => Q.h y i i) x) =
      minkowskiDalembertian (fun y => perturbationTrace (Q.h y)) x := by
  simp only [minkowskiDalembertian, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ _ => ?_
  have hdμ : ∀ i, DifferentiableAt ℝ (CoordinateCurvature.coordDeriv μ fun y => Q.h y i i) x :=
    fun i => CoordinateCurvature.coordDeriv_differentiableAt μ (hQ i i)
  have hcongr :
      (fun y => ∑ i : Fin 4, minkowskiMetric4 i i * Q.h y i i) =
        fun y => perturbationTrace (Q.h y) :=
    funext fun y => (metricTrace_minkowski (Q.h y)).symm
  have hpd1 : ∀ y, (∀ i, DifferentiableAt ℝ (fun z => Q.h z i i) y) →
      CoordinateCurvature.coordDeriv μ (fun z => perturbationTrace (Q.h z)) y =
        ∑ i : Fin 4, minkowskiMetric4 i i *
          CoordinateCurvature.coordDeriv μ (fun z => Q.h z i i) y := by
    intro y hy
    rw [← hcongr, CoordinateCurvature.coordDeriv_sum μ _ y fun i => (slice_differentiableAt μ (hy
        i)).const_mul _]
    refine Finset.sum_congr rfl fun i _ => CoordinateCurvature.coordDeriv_const_mul μ
        (minkowskiMetric4 i i) y
  have hev : CoordinateCurvature.coordDeriv μ (fun z => perturbationTrace (Q.h z)) =ᶠ[nhds x] fun y
      =>
      ∑ i : Fin 4, minkowskiMetric4 i i *
        CoordinateCurvature.coordDeriv μ (fun z => Q.h z i i) y := by
    filter_upwards [hQ.eventually] with y hy
    exact hpd1 y fun i => (hy i i).differentiableAt (by norm_num)
  rw [CoordinateCurvature.coordDeriv_congr_nhds μ x hev,
    CoordinateCurvature.coordDeriv_sum μ _ x fun i => slice_differentiableAt μ ((hdμ i).const_mul
        _),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [CoordinateCurvature.coordDeriv_const_mul, mul_left_comm]

private lemma linearizedRicciScalar_in_traceReversed (P : MetricPerturbation) (x : Fin 4 → ℝ)
    (hP : P.IsC2At x) :
    linearizedRicciScalar P x =
      (1 / 2) * minkowskiDalembertian (fun y => perturbationTrace (P.traceReversed.h y)) x
        + ∑ a : Fin 4, minkowskiMetric4 a a * CoordinateCurvature.coordDeriv a (fun y =>
            lorenzDivergence P y a) x := by
  have hbox_trace := minkowskiDalembertian_perturbationTrace P.traceReversed x hP.traceReversed
  have heta_sq : (∑ i : Fin 4, minkowskiMetric4 i i * minkowskiMetric4 i i) = 4 := by
    simp [Fin.sum_univ_four]
    norm_num
  simp only [linearizedRicciScalar, linearizedRicci_in_traceReversed P x hP, mul_add,
    Finset.sum_add_distrib]
  have h1 : (∑ i : Fin 4, minkowskiMetric4 i i *
      (-(1 / 2) * minkowskiDalembertian (fun y => P.traceReversed.h y i i) x))
      = -(1 / 2) * minkowskiDalembertian (fun y => perturbationTrace (P.traceReversed.h y)) x := by
    calc (∑ i : Fin 4, minkowskiMetric4 i i *
          (-(1 / 2) * minkowskiDalembertian (fun y => P.traceReversed.h y i i) x))
        = -(1 / 2) * ∑ i : Fin 4, minkowskiMetric4 i i *
            minkowskiDalembertian (fun y => P.traceReversed.h y i i) x := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ = -(1 / 2) *
            minkowskiDalembertian (fun y => perturbationTrace (P.traceReversed.h y)) x := by
          rw [hbox_trace]
  have h4 : (∑ i : Fin 4, minkowskiMetric4 i i * ((1 / 4) * minkowskiMetric4 i i *
      minkowskiDalembertian (fun y => perturbationTrace (P.traceReversed.h y)) x))
      = minkowskiDalembertian (fun y => perturbationTrace (P.traceReversed.h y)) x := by
    calc (∑ i : Fin 4, minkowskiMetric4 i i * ((1 / 4) * minkowskiMetric4 i i *
          minkowskiDalembertian (fun y => perturbationTrace (P.traceReversed.h y)) x))
        = (1 / 4) * (∑ i : Fin 4, minkowskiMetric4 i i * minkowskiMetric4 i i) *
            minkowskiDalembertian (fun y => perturbationTrace (P.traceReversed.h y)) x := by
          rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ = minkowskiDalembertian (fun y => perturbationTrace (P.traceReversed.h y)) x := by
          rw [heta_sq]; ring
  rw [h1, h4]
  have h2 : (∑ i : Fin 4, minkowskiMetric4 i i *
      ((1 / 2) * CoordinateCurvature.coordDeriv i (fun y => lorenzDivergence P y i) x))
      = (1 / 2) * ∑ a : Fin 4,
          minkowskiMetric4 a a * CoordinateCurvature.coordDeriv a (fun y => lorenzDivergence P y a)
              x := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
  rw [h2]
  ring

end GeneralRelativity.Linearized
-- from Gravitation.Relativity.General.Linearized.TTWave
/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/


/-!

# Transverse-traceless gravitational waves

Plane gravitational waves in the transverse-traceless (`TT`) gauge with `+` and `×` polarizations
and verification that they satisfy the linearized vacuum Einstein equations.

## i. Overview

A plane gravitational wave propagating along the `+z` direction with profile `f(t - z)` and
polarization amplitudes `hPlus`, `hCross` is packaged as the `MetricPerturbation`
`ttWave hPlus hCross f`. This module proves that `ttWave` is trace free, fixed by trace reversal,
automatically in Lorenz gauge for any profile `f`, and solves `linearizedEinstein = 0` for every
`C²` wave profile.

## ii. Key results

- `ttWave`, `ttWave_trace_zero`, `traceReversed_ttWave` : transverse-traceless plane gravitational
  wave and its algebraic properties.
- `ttWave_lorenz_gauge` : automatic Lorenz gauge for `ttWave`.
- `ttWave_linearizedEinstein_zero` : `TT` waves with `C²` profile solve `G^{(1)}_{ij} = 0`.

## iii. Table of contents

- A. Transverse-traceless gravitational waves

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 4 (Sec. 4.4). [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 35.
  [ref: mtw_1973_gravitation]
* S. M. Carroll, *Lecture Notes on General Relativity* (1997), Ch. 6
  (https://arxiv.org/pdf/gr-qc/9712019#page=155). [ref: Carroll1997]
-/

@[expose] public section

open GeneralRelativity.Metrics

namespace GeneralRelativity.Linearized

open _root_.GeneralRelativity.CoordinateCurvature

/-!

## A. Transverse-traceless gravitational waves

A plane wave polarized orthogonally to its propagation direction (`+z`) automatically satisfies
both tracelessness and the Lorenz gauge condition, solving the linearized vacuum Einstein
equations.

-/

private lemma pd_1_wave (c : ℝ) (f : ℝ → ℝ) (x : Fin 4 → ℝ) :
    CoordinateCurvature.coordDeriv 1 (fun y => c * f (y 0 - y 3)) x = 0 :=
  CoordinateCurvature.coordDeriv_const_slice 1 (c * f (x 0 - x 3)) (fun _ => by simp)

private lemma pd_2_wave (c : ℝ) (f : ℝ → ℝ) (x : Fin 4 → ℝ) :
    CoordinateCurvature.coordDeriv 2 (fun y => c * f (y 0 - y 3)) x = 0 :=
  CoordinateCurvature.coordDeriv_const_slice 2 (c * f (x 0 - x 3)) (fun _ => by simp)

private lemma pd_0_wave (c : ℝ) (f : ℝ → ℝ) (hf : Differentiable ℝ f) (x : Fin 4 → ℝ) :
    CoordinateCurvature.coordDeriv 0 (fun y => c * f (y 0 - y 3)) x = c * deriv f (x 0 - x 3) := by
  have hfun : (fun s => c * f (Function.update x 0 s 0 - Function.update x 0 s 3))
      = fun s => c * f (s - x 3) := by funext s; simp
  have hsub : HasDerivAt (fun s => s - x 3) 1 (x 0) := by
    simpa using (hasDerivAt_id (x 0)).sub_const (x 3)
  have hd : HasDerivAt (fun s => c * f (s - x 3)) (c * deriv f (x 0 - x 3)) (x 0) := by
    simpa using ((hf (x 0 - x 3)).hasDerivAt.comp (x 0) hsub).const_mul c
  exact CoordinateCurvature.coordDeriv_of_hasDerivAt 0 (hfun ▸ hd)

private lemma pd_3_wave (c : ℝ) (f : ℝ → ℝ) (hf : Differentiable ℝ f) (x : Fin 4 → ℝ) :
    CoordinateCurvature.coordDeriv 3 (fun y => c * f (y 0 - y 3)) x =
      -(c * deriv f (x 0 - x 3)) := by
  have hfun : (fun s => c * f (Function.update x 3 s 0 - Function.update x 3 s 3))
      = fun s => c * f (x 0 - s) := by funext s; simp
  have hsub : HasDerivAt (fun s => x 0 - s) (-1) (x 3) :=
    ((hasDerivAt_const (x 3) (x 0)).sub (hasDerivAt_id (x 3))).congr_deriv (by ring)
  have hd0 : HasDerivAt (fun s => f (x 0 - s)) (deriv f (x 0 - x 3) * (-1)) (x 3) :=
    (hf (x 0 - x 3)).hasDerivAt.comp (x 3) hsub
  have hd : HasDerivAt (fun s => c * f (x 0 - s)) (-(c * deriv f (x 0 - x 3))) (x 3) :=
    (hd0.const_mul c).congr_deriv (by ring)
  exact CoordinateCurvature.coordDeriv_of_hasDerivAt 3 (hfun ▸ hd)

private lemma minkowskiDalembertian_wave (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (x : Fin 4 → ℝ) :
    minkowskiDalembertian (fun y => f (y 0 - y 3)) x = 0 := by
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hf2 : Differentiable ℝ (deriv f) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hf).2.2.differentiable (by norm_num)
  have h0eq : CoordinateCurvature.coordDeriv (0 : Fin 4) (fun y : Fin 4 → ℝ => f (y 0 - y 3))
      = fun y => deriv f (y 0 - y 3) := by
    funext y
    simpa using pd_0_wave 1 f hf1 y
  have h3eq : CoordinateCurvature.coordDeriv (3 : Fin 4) (fun y : Fin 4 → ℝ => f (y 0 - y 3))
      = fun y => (-1 : ℝ) * deriv f (y 0 - y 3) := by
    funext y
    simpa using pd_3_wave 1 f hf1 y
  have hc1 : CoordinateCurvature.coordDeriv (1 : Fin 4) (fun y : Fin 4 → ℝ => f (y 0 - y 3)) = fun
      _ => 0 := by
    funext y; simpa using pd_1_wave 1 f y
  have hc2 : CoordinateCurvature.coordDeriv (2 : Fin 4) (fun y : Fin 4 → ℝ => f (y 0 - y 3)) = fun
      _ => 0 := by
    funext y; simpa using pd_2_wave 1 f y
  simp only [minkowskiDalembertian, Fin.sum_univ_four,  h0eq, hc1, hc2, h3eq]
  have hp0 := pd_0_wave 1 (deriv f) hf2 x
  have hp3 := pd_3_wave (-1) (deriv f) hf2 x
  simp only [one_mul] at hp0
  rw [hp0, hp3, CoordinateCurvature.coordDeriv_const, CoordinateCurvature.coordDeriv_const]
  norm_num

private lemma contDiffAt_wave (c : ℝ) (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (x : Fin 4 → ℝ) :
    ContDiffAt ℝ 2 (fun y => c * f (y 0 - y 3)) x := by
  have hlin : ContDiff ℝ 2 (fun y : Fin 4 → ℝ => y 0 - y 3) :=
    (contDiff_pi.mp (contDiff_id (𝕜 := ℝ) (E := Fin 4 → ℝ)) 0).sub
      (contDiff_pi.mp (contDiff_id (𝕜 := ℝ) (E := Fin 4 → ℝ)) 3)
  exact contDiffAt_const.mul (hf.comp hlin).contDiffAt

/-- Every transverse-traceless gravitational wave with `C²` profile `f` satisfies the linearized
vacuum Einstein equations `G^{(1)}_{ij} = 0`. -/
lemma ttWave_linearizedEinstein_zero (hPlus hCross : ℝ) (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f)
    (x : Fin 4 → ℝ) (i j : Fin 4) :
    linearizedEinstein (ttWave hPlus hCross f) x i j = 0 := by
  have hc : (ttWave hPlus hCross f).IsC2At x := fun a b => by
    fin_cases a <;> fin_cases b <;> simp only [ttWave] <;> norm_num
    all_goals first
      | exact contDiffAt_const
      | exact contDiffAt_wave hPlus f hf x
      | exact (contDiffAt_wave hPlus f hf x).neg
      | exact contDiffAt_wave hCross f hf x
  have hlz : ∀ᶠ y in nhds x, ∀ k, IsLorenzGauge (ttWave hPlus hCross f) y k :=
    Filter.Eventually.of_forall fun y k => ttWave_lorenz_gauge hPlus hCross f y k
  rw [linearizedEinstein_lorenz_gauge (ttWave hPlus hCross f) x hc hlz i j]
  have htr : (fun y => (ttWave hPlus hCross f).traceReversed.h y i j)
      = fun y => (ttWave hPlus hCross f).h y i j := by
    funext y; simp [traceReversed_ttWave]
  rw [htr]
  fin_cases i <;> fin_cases j <;> simp [ttWave]
  all_goals first
    | exact minkowskiDalembertian_zero x
    | (rw [minkowskiDalembertian_const_mul, minkowskiDalembertian_wave f hf x, mul_zero])
    | (rw [minkowskiDalembertian_neg, minkowskiDalembertian_const_mul,
        minkowskiDalembertian_wave f hf x, mul_zero, neg_zero])

end GeneralRelativity.Linearized


open GeneralRelativity.Linearized GeneralRelativity in
theorem _root_.solution (hPlus hCross : ℝ) (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f)
    (x : Fin 4 → ℝ) (i j : Fin 4) :
    linearizedEinstein (ttWave hPlus hCross f) x i j = 0 := by

  have hc : (ttWave hPlus hCross f).IsC2At x := fun a b => by
    fin_cases a <;> fin_cases b <;> simp only [ttWave] <;> norm_num
    all_goals first
      | exact contDiffAt_const
      | exact contDiffAt_wave hPlus f hf x
      | exact (contDiffAt_wave hPlus f hf x).neg
      | exact contDiffAt_wave hCross f hf x
  have hlz : ∀ᶠ y in nhds x, ∀ k, IsLorenzGauge (ttWave hPlus hCross f) y k :=
    Filter.Eventually.of_forall fun y k => ttWave_lorenz_gauge hPlus hCross f y k
  rw [linearizedEinstein_lorenz_gauge (ttWave hPlus hCross f) x hc hlz i j]
  have htr : (fun y => (ttWave hPlus hCross f).traceReversed.h y i j)
      = fun y => (ttWave hPlus hCross f).h y i j := by
    funext y; simp [traceReversed_ttWave]
  rw [htr]
  fin_cases i <;> fin_cases j <;> simp [ttWave]
  all_goals first
    | exact minkowskiDalembertian_zero x
    | (rw [minkowskiDalembertian_const_mul, minkowskiDalembertian_wave f hf x, mul_zero])
    | (rw [minkowskiDalembertian_neg, minkowskiDalembertian_const_mul,
        minkowskiDalembertian_wave f hf x, mul_zero, neg_zero])
