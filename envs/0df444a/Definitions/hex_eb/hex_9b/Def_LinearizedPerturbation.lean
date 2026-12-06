-- Prove2me | Definitions.hex_eb.hex_9b.Def_LinearizedPerturbation
-- name    : LinearizedPerturbation
-- status  : Definition
-- author  : @BishopWolf
-- created : 2026-12-05T22:07:06.982927+00:00
-- url     : https://prove2.me/theorems/eb9bb790-e534-57b6-b508-b2ac3a582be8
-- title:
--   Linearized metric perturbations, their connection, curvature and gauge shifts
-- statement:
--   The linearized theory of general relativity around Minkowski space. A metric perturbation is a symmetric matrix field $h_{\mu\nu}(x)$ on $\mathbb{R}^4$, with its Christoffel symbols $\Gamma^{\rho}{}_{\mu\nu} = \tfrac12\eta^{\rho\sigma}(\partial_\mu h_{\sigma\nu} + \partial_\nu h_{\sigma\mu} - \partial_\sigma h_{\mu\nu})$ to first order, and from them the linearized Riemann, Ricci and Einstein tensors, the Minkowski trace $\eta^{\mu\nu}h_{\mu\nu}$, the trace-reversed perturbation $\bar h_{\mu\nu} = h_{\mu\nu} - \tfrac12\eta_{\mu\nu}h$, the Lorenz-gauge divergence $\partial^\mu \bar h_{\mu\nu}$, the d'Alembertian $\Box_\eta = -\partial_0^2 + \partial_1^2 + \partial_2^2 + \partial_3^2$, and the transverse-traceless plane wave with $+$ and $\times$ polarizations. An infinitesimal coordinate change $x^\mu \mapsto x^\mu - \xi^\mu(x)$ acts by the pure gauge shift $\delta h_{\mu\nu} = \partial_\mu \xi_\nu + \partial_\nu \xi_\mu$. Every derivative is the coordinate derivative, so no differentiability of the perturbation is assumed beyond the hypotheses of each statement.
-- source:
--   Wald, General Relativity (1984), §4.4 (linearized theory, gauge transformations); source tree gravitation/vendor/Gravitation/Relativity/General/Linearized of the Physlib gravity branch

/-
Copyright (c) 2026 Alex Vergara Gil.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/

import Mathlib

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

/-- The partial derivative of a scalar field along a coordinate axis: Mathlib's line derivative
along the coordinate direction `Pi.single μ 1`, i.e. the derivative of the single-variable slice
`s ↦ f (Function.update x μ s)` at `x μ`. -/
noncomputable def coordDeriv {n : ℕ} (μ : Fin n) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  lineDeriv ℝ f x (Pi.single μ 1)

/-- The coordinate derivative is the derivative of the single-variable slice
`s ↦ f (Function.update x μ s)` at `x μ`. -/
lemma coordDeriv_eq_deriv_update {n : ℕ} (μ : Fin n) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    coordDeriv μ f x = deriv (fun s : ℝ => f (Function.update x μ s)) (x μ) := by
  have hupd : ∀ s : ℝ,
      Function.update x μ s = x + (s - x μ) • (Pi.single μ (1 : ℝ) : Fin n → ℝ) := by
    intro s
    ext k
    by_cases hk : k = μ <;> simp [Function.update, hk]
  rw [coordDeriv, lineDeriv]
  simp only [hupd]
  simpa using (deriv_comp_sub_const
    (fun t : ℝ => f (x + t • (Pi.single μ (1 : ℝ) : Fin n → ℝ))) (x μ) (x μ)).symm

/-- If the coordinate slice `s ↦ f (Function.update x μ s)` has derivative `d` at `x μ`, then
`coordDeriv μ f x = d`. -/
lemma coordDeriv_of_hasDerivAt {n : ℕ} (μ : Fin n) {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} {d : ℝ}
    (h : HasDerivAt (fun s => f (Function.update x μ s)) d (x μ)) :
    coordDeriv μ f x = d := by
  rw [coordDeriv_eq_deriv_update, h.deriv]

/-- If the coordinate slice `s ↦ f (Function.update x μ s)` is constant, then `coordDeriv μ f x`
vanishes. -/
lemma coordDeriv_const_slice {n : ℕ} (μ : Fin n) {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} (c : ℝ)
    (h : ∀ s, f (Function.update x μ s) = c) :
    coordDeriv μ f x = 0 := by
  rw [coordDeriv_eq_deriv_update, funext h]
  simp

/-- The coordinate partial derivative of a constant field vanishes. -/
lemma coordDeriv_const {n : ℕ} (μ : Fin n) (c : ℝ) (x : Fin n → ℝ) :
    coordDeriv μ (fun _ => c) x = 0 := by
  rw [coordDeriv_eq_deriv_update]
  simp

/-- `coordDeriv` depends only on the pointwise values of the field. -/
lemma coordDeriv_congr {n : ℕ} (μ : Fin n) {f g : (Fin n → ℝ) → ℝ} (x : Fin n → ℝ)
    (h : ∀ y, f y = g y) : coordDeriv μ f x = coordDeriv μ g x := by
  rw [coordDeriv_eq_deriv_update, coordDeriv_eq_deriv_update]
  exact congrArg (fun F => deriv F (x μ)) (funext fun s => h _)

/-- `coordDeriv` along `μ` equals the ordinary derivative of the slice, once the
slice is rewritten to a single-variable function `g`. -/
lemma coordDeriv_eq_of_slice_eq {n : ℕ} {μ : Fin n} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    {g : ℝ → ℝ} (h : (fun s => f (Function.update x μ s)) = g) :
    coordDeriv μ f x = deriv g (x μ) := by
  rw [coordDeriv_eq_deriv_update, h]

/-- Agreement of partial derivatives for locally equal functions on a neighborhood of `x`. -/
lemma coordDeriv_congr_nhds {n : ℕ} (μ : Fin n) {f g : (Fin n → ℝ) → ℝ} (x : Fin n → ℝ)
    (hfg : f =ᶠ[nhds x] g) : coordDeriv μ f x = coordDeriv μ g x :=
  hfg.lineDeriv_eq

/-- Partial derivative along axis `μ` equals directional Fréchet derivative along
`Pi.single μ 1`. -/
lemma coordDeriv_eq_fderiv {n : ℕ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} {μ : Fin n}
    (hf : DifferentiableAt ℝ f x) :
    coordDeriv μ f x = fderiv ℝ f x (Pi.single μ 1) :=
  hf.lineDeriv_eq_fderiv

/-- Schwarz symmetry of mixed second coordinate partial derivatives for `ContDiffAt ℝ 2`
fields. -/
lemma coordDeriv_comm {n : ℕ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} (μ ν : Fin n)
    (hf : ContDiffAt ℝ 2 f x) :
    coordDeriv μ (coordDeriv ν f) x = coordDeriv ν (coordDeriv μ f) x := by
  have hf_nhds : ∀ᶠ y in nhds x, ContDiffAt ℝ 2 f y := hf.eventually (by simp)
  have hcongr1 : coordDeriv ν f =ᶠ[nhds x] fun y => fderiv ℝ f y (Pi.single ν 1) :=
    hf_nhds.mono fun y hy => (hy.differentiableAt (by norm_num)).lineDeriv_eq_fderiv
  have hcongr2 : coordDeriv μ f =ᶠ[nhds x] fun y => fderiv ℝ f y (Pi.single μ 1) :=
    hf_nhds.mono fun y hy => (hy.differentiableAt (by norm_num)).lineDeriv_eq_fderiv
  have hdf' : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hdiff1 : DifferentiableAt ℝ (fun y => fderiv ℝ f y (Pi.single ν 1)) x :=
    hdf'.clm_apply (differentiableAt_const _)
  have hdiff2 : DifferentiableAt ℝ (fun y => fderiv ℝ f y (Pi.single μ 1)) x :=
    hdf'.clm_apply (differentiableAt_const _)
  change lineDeriv ℝ (coordDeriv ν f) x (Pi.single μ 1) =
    lineDeriv ℝ (coordDeriv μ f) x (Pi.single ν 1)
  rw [hcongr1.lineDeriv_eq, hcongr2.lineDeriv_eq,
    hdiff1.lineDeriv_eq_fderiv, hdiff2.lineDeriv_eq_fderiv]
  have hcl1 : fderiv ℝ (fun y => fderiv ℝ f y (Pi.single ν 1)) x (Pi.single μ 1)
      = fderiv ℝ (fderiv ℝ f) x (Pi.single μ 1) (Pi.single ν 1) := by
    rw [(hdf'.hasFDerivAt.clm_apply (hasFDerivAt_const _ x)).fderiv]
    simp
  have hcl2 : fderiv ℝ (fun y => fderiv ℝ f y (Pi.single μ 1)) x (Pi.single ν 1)
      = fderiv ℝ (fderiv ℝ f) x (Pi.single ν 1) (Pi.single μ 1) := by
    rw [(hdf'.hasFDerivAt.clm_apply (hasFDerivAt_const _ x)).fderiv]
    simp
  rw [hcl1, hcl2]
  exact (hf.isSymmSndFDerivAt (by norm_num)).eq _ _

/-- Linearity of `coordDeriv` under pointwise addition of differentiable coordinate slices. -/
lemma coordDeriv_add {n : ℕ} (μ : Fin n) {f g : (Fin n → ℝ) → ℝ} (x : Fin n → ℝ)
    (hf : DifferentiableAt ℝ (fun s => f (Function.update x μ s)) (x μ))
    (hg : DifferentiableAt ℝ (fun s => g (Function.update x μ s)) (x μ)) :
    coordDeriv μ (fun y => f y + g y) x = coordDeriv μ f x + coordDeriv μ g x := by
  simp only [coordDeriv_eq_deriv_update]
  exact deriv_add hf hg

/-- Linearity of `coordDeriv` under pointwise subtraction of differentiable coordinate slices. -/
lemma coordDeriv_sub {n : ℕ} (μ : Fin n) {f g : (Fin n → ℝ) → ℝ} (x : Fin n → ℝ)
    (hf : DifferentiableAt ℝ (fun s => f (Function.update x μ s)) (x μ))
    (hg : DifferentiableAt ℝ (fun s => g (Function.update x μ s)) (x μ)) :
    coordDeriv μ (fun y => f y - g y) x = coordDeriv μ f x - coordDeriv μ g x := by
  simp only [coordDeriv_eq_deriv_update]
  exact deriv_sub hf hg

/-- Linearity of `coordDeriv` under constant scalar multiplication. -/
lemma coordDeriv_const_mul {n : ℕ} (μ : Fin n) (c : ℝ) {f : (Fin n → ℝ) → ℝ} (x : Fin n → ℝ) :
    coordDeriv μ (fun y => c * f y) x = c * coordDeriv μ f x := by
  simp only [coordDeriv_eq_deriv_update]
  exact deriv_const_mul_field c

/-- Linearity of `coordDeriv` over finite `Fin m` sums of differentiable slices. -/
lemma coordDeriv_sum {n m : ℕ} (μ : Fin n) (F : Fin m → (Fin n → ℝ) → ℝ) (x : Fin n → ℝ)
    (hF : ∀ k, DifferentiableAt ℝ (fun s => F k (Function.update x μ s)) (x μ)) :
    coordDeriv μ (fun y => ∑ k : Fin m, F k y) x = ∑ k : Fin m, coordDeriv μ (F k) x := by
  have hs : (fun s => ∑ k : Fin m, F k (Function.update x μ s))
      = ∑ k : Fin m, fun s => F k (Function.update x μ s) := by
    funext s; simp only [Finset.sum_apply]
  simp only [coordDeriv_eq_deriv_update, hs]
  exact deriv_sum fun k _ => hF k

/-- A `C³` scalar field has `C²` coordinate partial derivatives. -/
lemma contDiffAt_coordDeriv {n : ℕ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} (μ : Fin n)
    (hf : ContDiffAt ℝ 3 f x) : ContDiffAt ℝ 2 (coordDeriv μ f) x := by
  have hf_nhds : ∀ᶠ y in nhds x, ContDiffAt ℝ 2 f y :=
    (hf.of_le (by norm_num)).eventually (by simp)
  have hcongr : coordDeriv μ f =ᶠ[nhds x] fun y => fderiv ℝ f y (Pi.single μ 1) :=
    hf_nhds.mono fun y hy => (hy.differentiableAt (by norm_num)).lineDeriv_eq_fderiv
  have hdf' : ContDiffAt ℝ 2 (fderiv ℝ f) x := hf.fderiv_right (m := 2) (by norm_num)
  have hclm : ContDiffAt ℝ 2 (fun y => fderiv ℝ f y (Pi.single μ 1)) x :=
    hdf'.clm_apply contDiffAt_const
  exact hclm.congr_of_eventuallyEq hcongr

/-- A `C²` scalar field has differentiable coordinate partial derivatives. -/
lemma coordDeriv_differentiableAt {n : ℕ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} (μ : Fin n)
    (hf : ContDiffAt ℝ 2 f x) :
    DifferentiableAt ℝ (fun y => coordDeriv μ f y) x := by
  have hf_nhds : ∀ᶠ y in nhds x, ContDiffAt ℝ 2 f y := hf.eventually (by simp)
  have hcongr : coordDeriv μ f =ᶠ[nhds x] fun y => fderiv ℝ f y (Pi.single μ 1) :=
    hf_nhds.mono fun y hy => (hy.differentiableAt (by norm_num)).lineDeriv_eq_fderiv
  have hdf' : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  exact (hdf'.clm_apply (differentiableAt_const _)).congr_of_eventuallyEq hcongr

/-- The coordinate derivative of a negated field is the negation of its coordinate
derivative. -/
lemma coordDeriv_neg {n : ℕ} (μ : Fin n) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    coordDeriv μ (fun y => -f y) x = -coordDeriv μ f x := by
  rw [coordDeriv_eq_deriv_update, coordDeriv_eq_deriv_update]
  simp

/-- Leibniz rule for `coordDeriv` under pointwise multiplication of differentiable
slices. -/
lemma coordDeriv_mul {n : ℕ} (μ : Fin n) {f g : (Fin n → ℝ) → ℝ} (x : Fin n → ℝ)
    (hf : DifferentiableAt ℝ (fun s => f (Function.update x μ s)) (x μ))
    (hg : DifferentiableAt ℝ (fun s => g (Function.update x μ s)) (x μ)) :
    coordDeriv μ (fun y => f y * g y) x =
      coordDeriv μ f x * g x + f x * coordDeriv μ g x := by
  have hm := hf.hasDerivAt.fun_mul hg.hasDerivAt
  simpa [coordDeriv_eq_deriv_update, Function.update_eq_self] using hm.deriv

/-- Quotient rule for `coordDeriv` under pointwise division of differentiable slices. -/
lemma coordDeriv_div {n : ℕ} (μ : Fin n) {f g : (Fin n → ℝ) → ℝ} (x : Fin n → ℝ)
    (hf : DifferentiableAt ℝ (fun s => f (Function.update x μ s)) (x μ))
    (hg : DifferentiableAt ℝ (fun s => g (Function.update x μ s)) (x μ)) (hg0 : g x ≠ 0) :
    coordDeriv μ (fun y => f y / g y) x =
      (coordDeriv μ f x * g x - f x * coordDeriv μ g x) / g x ^ 2 := by
  have hg' : g (Function.update x μ (x μ)) ≠ 0 := by
    simpa [Function.update_eq_self] using hg0
  simp only [coordDeriv_eq_deriv_update]
  simpa [Function.update_eq_self] using (hf.hasDerivAt.fun_div hg.hasDerivAt hg').deriv

/-- A differentiable field on `ℝⁿ` admits `HasDerivAt` along each coordinate slice, with
derivative `coordDeriv`. -/
lemma hasDerivAt_update_slice {n : ℕ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} (μ : Fin n)
    (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun s => f (Function.update x μ s)) (coordDeriv μ f x) (x μ) := by
  rw [coordDeriv_eq_deriv_update]
  have hf' : HasFDerivAt f (fderiv ℝ f x) (Function.update x μ (x μ)) := by
    simpa [Function.update_eq_self] using hf.hasFDerivAt
  exact (hf'.comp_hasDerivAt (x μ) (hasDerivAt_update x μ (x μ))).differentiableAt.hasDerivAt

/-- The derivative of the trigonometric slice `t ↦ sin² t`: `(sin² t)' = 2 sin t cos t`.
This is the identity a coordinate derivative needs when it runs along an angular
direction. -/
lemma hasDerivAt_sin_sq (θ : ℝ) :
    HasDerivAt (fun t : ℝ => Real.sin t ^ 2) (2 * Real.sin θ * Real.cos θ) θ :=
  ((hasDerivAt_pow 2 (Real.sin θ)).comp θ (Real.hasDerivAt_sin θ)).congr_deriv (by ring)

/-- A differentiable field on `ℝⁿ` has differentiable coordinate slices. -/
lemma slice_differentiableAt {n : ℕ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} (μ : Fin n)
    (hf : DifferentiableAt ℝ f x) :
    DifferentiableAt ℝ (fun s => f (Function.update x μ s)) (x μ) :=
  (hasDerivAt_update_slice μ hf).differentiableAt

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

/-- Christoffel symbols on a local coordinate chart `E`, coupling pairs of tangent-velocity vectors
quadratically into gravitational acceleration. -/
abbrev Christoffel (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E → E →L[ℝ] E →L[ℝ] E

/-- A geodesic system on a local coordinate chart `E`, carrying its Christoffel connection field. -/
structure GeodesicSystem (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- Christoffel symbols determining the geodesic acceleration `-Γ(x)(v, v)`. -/
  christoffel : Christoffel E

/-- Geodesic acceleration `-G.christoffel x v v` of a `GeodesicSystem`. -/
noncomputable def GeodesicSystem.accel (G : GeodesicSystem E) (x v : E) : E :=
  -G.christoffel x v v

/-- First-order phase-space vector field `z ↦ (z.2, G.accel z.1 z.2)` of a `GeodesicSystem`. -/
noncomputable def GeodesicSystem.field (G : GeodesicSystem E) : E × E → E × E :=
  fun z => (z.2, G.accel z.1 z.2)

/-- Predicate asserting that `(γ, w)` solves the geodesic equation of `G` on a parameter set `s`. -/
def IsGeodesic (G : GeodesicSystem E) (s : Set ℝ) (γ w : ℝ → E) : Prop :=
  ∀ t ∈ s, HasDerivAt γ (w t) t ∧ HasDerivAt w (G.accel (γ t) (w t)) t

/-- Evaluation of `G.field` on a phase-space point `(x, v)`. -/
@[simp]
lemma geodesicField_apply (G : GeodesicSystem E) (x v : E) :
    G.field (x, v) = (v, G.accel x v) := rfl

private lemma geodesicField_eq_fun (G : GeodesicSystem E) :
    G.field = fun z => (z.2, -G.christoffel z.1 z.2 z.2) := rfl

private lemma contDiffAt_geodesicField_of_fun (Γ : E → E →L[ℝ] E →L[ℝ] E) {x₀ v₀ : E}
    (hΓ : ContDiffAt ℝ 1 Γ x₀) :
    ContDiffAt ℝ 1 (fun z : E × E => (z.2, -Γ z.1 z.2 z.2)) (x₀, v₀) := by
  fun_prop

/-- Smooth (`C¹`) variation of `G.christoffel` ensures the phase-space geodesic flow `G.field` is
`C¹` and thus locally well-posed for particle trajectories. -/
lemma contDiffAt_geodesicField (G : GeodesicSystem E) {x₀ v₀ : E}
    (hG : ContDiffAt ℝ 1 G.christoffel x₀) :
    ContDiffAt ℝ 1 G.field (x₀, v₀) := by
  rw [geodesicField_eq_fun]
  exact contDiffAt_geodesicField_of_fun G.christoffel hG

/-!

## B. Local existence and uniqueness

Because smooth Christoffel symbols give a locally Lipschitz phase-space flow `G.field`, initial
position and velocity uniquely fix the freely falling particle trajectory over short
affine-parameter intervals.

-/

/-- Local existence for the geodesic Cauchy problem: given `C¹` Christoffel symbols on `G`, every
pair of initial position and velocity `(x₀, v₀)` generates a geodesic on an open interval
`(-ε, ε)`. -/
lemma geodesic_ivp_exists [CompleteSpace E] (G : GeodesicSystem E)
    (hG : ContDiff ℝ 1 G.christoffel) (x₀ v₀ : E) :
    ∃ ε > 0, ∃ z : ℝ → E × E, z 0 = (x₀, v₀) ∧
      ∀ t ∈ Ioo (-ε) ε,
        HasDerivAt (fun s => (z s).1) (z t).2 t ∧
        HasDerivAt (fun s => (z s).2) (G.accel (z t).1 (z t).2) t := by
  have hf : ContDiffAt ℝ 1 G.field (x₀, v₀) :=
    contDiffAt_geodesicField G hG.contDiffAt
  obtain ⟨r, hr, ε, hε, H⟩ :=
    hf.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt 0
  obtain ⟨z, hz0, hz⟩ := H (x₀, v₀) (mem_closedBall_self (le_of_lt hr))
  refine ⟨ε, hε, z, hz0, fun t ht => ?_⟩
  have h := hz t (by simpa using ht)
  exact ⟨(ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt t h,
    (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt t h⟩

/-- Curve-and-velocity form of local existence for the geodesic Cauchy problem in `IsGeodesic`
form. -/
lemma geodesic_ivp_exists_curve [CompleteSpace E] (G : GeodesicSystem E)
    (hG : ContDiff ℝ 1 G.christoffel) (x₀ v₀ : E) :
    ∃ ε > 0, ∃ γ w : ℝ → E, γ 0 = x₀ ∧ w 0 = v₀ ∧ IsGeodesic G (Ioo (-ε) ε) γ w := by
  obtain ⟨ε, hε, z, hz0, hz⟩ := geodesic_ivp_exists G hG x₀ v₀
  refine ⟨ε, hε, fun t => (z t).1, fun t => (z t).2, ?_, ?_, fun t ht => hz t ht⟩
  · simpa using congrArg Prod.fst hz0
  · simpa using congrArg Prod.snd hz0

/-- Uniqueness for the geodesic Cauchy problem: two free-fall trajectories of `G` passing through
the same event and velocity at affine parameter `t₀ ∈ (a, b)` coincide across `[a, b]` as long as
they remain in a phase-space neighborhood where `G.field` is `K`-Lipschitz. -/
lemma geodesic_ivp_unique (G : GeodesicSystem E) {K : NNReal} {a b t₀ : ℝ}
    {c : E × E} {R : ℝ}
    (hLip : ∀ t ∈ Ioo a b, LipschitzOnWith K G.field (closedBall c R))
    (ht : t₀ ∈ Ioo a b) {z₁ z₂ : ℝ → E × E}
    (h₁ : ContinuousOn z₁ (Icc a b))
    (h₁' : ∀ t ∈ Ioo a b, HasDerivAt z₁ (G.field (z₁ t)) t)
    (h₁s : ∀ t ∈ Ioo a b, z₁ t ∈ closedBall c R)
    (h₂ : ContinuousOn z₂ (Icc a b))
    (h₂' : ∀ t ∈ Ioo a b, HasDerivAt z₂ (G.field (z₂ t)) t)
    (h₂s : ∀ t ∈ Ioo a b, z₂ t ∈ closedBall c R)
    (h₀ : z₁ t₀ = z₂ t₀) : EqOn z₁ z₂ (Icc a b) :=
  ODE_solution_unique_of_mem_Icc (v := fun _ => G.field)
    (s := fun _ => closedBall c R) hLip ht h₁ h₁' h₁s h₂ h₂' h₂s h₀

/-- Uniqueness of the geodesic Cauchy problem stated directly with `IsGeodesic`: two free-fall
trajectories `(γ, w)` with the same event and velocity at `t₀` coincide on `[a, b]` whenever their
phase-space paths stay in a region where `G.field` is `K`-Lipschitz. -/
lemma geodesic_ivp_unique_curve (G : GeodesicSystem E) {K : NNReal} {a b t₀ : ℝ}
    {c : E × E} {R : ℝ}
    (hLip : ∀ t ∈ Ioo a b, LipschitzOnWith K G.field (closedBall c R))
    (ht : t₀ ∈ Ioo a b) {γ₁ w₁ γ₂ w₂ : ℝ → E}
    (h₁c : ContinuousOn (fun t => (γ₁ t, w₁ t)) (Icc a b))
    (h₁ : IsGeodesic G (Ioo a b) γ₁ w₁)
    (h₁s : ∀ t ∈ Ioo a b, (γ₁ t, w₁ t) ∈ closedBall c R)
    (h₂c : ContinuousOn (fun t => (γ₂ t, w₂ t)) (Icc a b))
    (h₂ : IsGeodesic G (Ioo a b) γ₂ w₂)
    (h₂s : ∀ t ∈ Ioo a b, (γ₂ t, w₂ t) ∈ closedBall c R)
    (h₀ : (γ₁ t₀, w₁ t₀) = (γ₂ t₀, w₂ t₀)) : EqOn γ₁ γ₂ (Icc a b) := by
  have hpair : EqOn (fun t => (γ₁ t, w₁ t)) (fun t => (γ₂ t, w₂ t)) (Icc a b) :=
    geodesic_ivp_unique G hLip ht h₁c
      (fun t ht => by
        simpa [GeodesicSystem.field] using
          HasDerivAt.prodMk (h₁ t ht).1 (h₁ t ht).2)
      h₁s h₂c
      (fun t ht => by
        simpa [GeodesicSystem.field] using
          HasDerivAt.prodMk (h₂ t ht).1 (h₂ t ht).2)
      h₂s h₀
  exact fun t ht => congrArg Prod.fst (hpair ht)

/-!

## C. Flat-space straight lines

In Minkowski spacetime or any inertial chart (`Γ = 0`, expressed as `GeodesicSystem.flat`), free
particles experience no gravitational acceleration and follow unaccelerated straight worldlines
`x₀ + t • v₀`.

-/

/-- Flat inertial geodesic system with identically vanishing Christoffel symbols. -/
noncomputable def GeodesicSystem.flat : GeodesicSystem E where
  christoffel := fun _ => 0

/-- In flat space (`GeodesicSystem.flat`), the geodesic vector field reduces to `(v, 0)`. -/
lemma geodesicField_zero (x v : E) :
    (GeodesicSystem.flat (E := E)).field (x, v) = (v, 0) := by
  simp [GeodesicSystem.field, GeodesicSystem.accel, GeodesicSystem.flat]

/-- In flat space, `t ↦ x₀ + t • v₀` with constant velocity `v₀` is a global geodesic for
`GeodesicSystem.flat`. -/
lemma flat_geodesic (x₀ v₀ : E) :
    IsGeodesic (GeodesicSystem.flat (E := E)) Set.univ
      (fun s : ℝ => x₀ + s • v₀) (fun _ => v₀) := by
  intro t _
  refine ⟨?_, ?_⟩
  · have hid : HasDerivAt (fun s : ℝ => s) (1 : ℝ) t := hasDerivAt_id t
    simpa using (hid.smul_const v₀).const_add x₀
  · simp [GeodesicSystem.accel, GeodesicSystem.flat, hasDerivAt_const]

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

/-- A rank-2 covariant tensor in a fixed frame or coordinate basis: a real matrix of
components. -/
abbrev Tensor2 (n : ℕ) : Type := Matrix (Fin n) (Fin n) ℝ

/-- Symmetry of a rank-2 tensor: `Tᵀ = T` (equivalently `T j i = T i j` for all indices `i`
and `j`). -/
abbrev IsSymm {n : ℕ} (T : Tensor2 n) : Prop := Matrix.IsSymm T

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

/-- A nondegenerate metric in components, carried together with an explicit two-sided
inverse. -/
structure MetricTensor (n : ℕ) where
  /-- The covariant metric components `g_{ij}`. -/
  g : Tensor2 n
  /-- The contravariant inverse metric components `g^{ij}`. -/
  ginv : Tensor2 n
  /-- Symmetry of the covariant metric components. -/
  symm : IsSymm g
  /-- Left-to-right inverse relation `g * ginv = 1`. -/
  inv_left : g * ginv = 1
  /-- Right-to-left inverse relation `ginv * g = 1`. -/
  inv_right : ginv * g = 1

/-- The inverse of a symmetric metric is itself symmetric. -/
lemma MetricTensor.ginv_symm {n : ℕ} (M : MetricTensor n) : IsSymm M.ginv := by
  have htrans : Matrix.transpose M.ginv * M.g = 1 := by
    have h := congrArg Matrix.transpose M.inv_left
    rwa [Matrix.transpose_mul, Matrix.transpose_one, M.symm.eq] at h
  have hsq : Matrix.transpose M.ginv * M.g = M.ginv * M.g := by
    rw [htrans, M.inv_right]
  have hEq := congrArg (fun X : Tensor2 n => X * M.ginv) hsq
  simpa [IsSymm, Matrix.IsSymm, Matrix.mul_assoc, M.inv_left, M.inv_right] using hEq

/-- Left inverse contraction componentwise: `∑ k, g^{ik} g_{kj} = δ^i_j`. -/
lemma MetricTensor.sum_ginv_mul_g_left {n : ℕ} (M : MetricTensor n) (i j : Fin n) :
    (∑ k : Fin n, M.ginv i k * M.g k j) = if i = j then 1 else 0 := by
  simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun M.inv_right i) j

/-- Right inverse contraction componentwise: `∑ k, g_{ik} g^{kj} = δ_i^j`. -/
lemma MetricTensor.sum_ginv_mul_g_right {n : ℕ} (M : MetricTensor n) (i j : Fin n) :
    (∑ k : Fin n, M.g i k * M.ginv k j) = if i = j then 1 else 0 := by
  simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun M.inv_left i) j

/-- Vector-valued inverse-metric contraction `∑ k, g^{pk} ∑ m, g_{km} f(m) = f(p)`. -/
lemma MetricTensor.sum_ginv_mul_g_apply {n : ℕ} (M : MetricTensor n) (p : Fin n) (f : Fin n → ℝ) :
    (∑ k : Fin n, M.ginv p k * (∑ m : Fin n, M.g k m * f m)) = f p := by
  calc (∑ k : Fin n, M.ginv p k * (∑ m : Fin n, M.g k m * f m))
      = ∑ m : Fin n, f m * ∑ k : Fin n, M.ginv p k * M.g k m := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun m _ =>
          Finset.sum_congr rfl fun k _ => by ring
    _ = f p := by
        simp [M.sum_ginv_mul_g_left p]

/-- Lowering a raised vector via left-multiplication by `g`:
`∑ k, (∑ m, g^{km} f(m)) g_{kj} = f(j)`. -/
lemma MetricTensor.sum_mul_ginv_g_apply {n : ℕ} (M : MetricTensor n) (j : Fin n) (f : Fin n → ℝ) :
    (∑ k : Fin n, (∑ m : Fin n, M.ginv k m * f m) * M.g k j) = f j := by
  calc (∑ k : Fin n, (∑ m : Fin n, M.ginv k m * f m) * M.g k j)
      = ∑ k : Fin n, ∑ m : Fin n, f m * (M.g j k * M.ginv k m) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ => by rw [M.symm.apply j k]; ring
    _ = ∑ m : Fin n, f m * ∑ k : Fin n, M.g j k * M.ginv k m := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => by rw [Finset.mul_sum]
    _ = f j := by
        simp [M.sum_ginv_mul_g_right j]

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

/-- Christoffel symbols of the second kind,
`Γ^k_{ij} = (1/2) g^{kl} (∂_i g_{jl} + ∂_j g_{il} - ∂_l g_{ij})`. -/
noncomputable def christoffel {n : ℕ} (g ginv : (Fin n → ℝ) → Tensor2 n)
    (x : Fin n → ℝ) (k i j : Fin n) : ℝ :=
  (1 / 2) * ∑ l, ginv x k l *
    (CoordinateCurvature.coordDeriv i (fun y => g y j l) x +
      CoordinateCurvature.coordDeriv j (fun y => g y i l) x -
      CoordinateCurvature.coordDeriv l (fun y => g y i j) x)

/-- For a metric whose inverse is diagonal at a point, the Christoffel contraction collapses to
the single index `l = k`. -/
lemma christoffel_diag {n : ℕ} (g ginv : (Fin n → ℝ) → Tensor2 n) (x : Fin n → ℝ)
    (k i j : Fin n) (hdiag : ∀ l : Fin n, l ≠ k → ginv x k l = 0) :
    GeneralRelativity.Metrics.christoffel g ginv x k i j =
      (1 / 2) * (ginv x k k *
        (CoordinateCurvature.coordDeriv i (fun y => g y j k) x +
          CoordinateCurvature.coordDeriv j (fun y => g y i k) x -
          CoordinateCurvature.coordDeriv k (fun y => g y i j) x)) := by
  simp only [christoffel]
  rw [Finset.sum_eq_single k (fun l _ hl => by simp [hdiag l hl]) (by simp)]

/-- A constant metric has vanishing Christoffel symbols at every point. -/
lemma christoffel_const {n : ℕ} (g ginv : (Fin n → ℝ) → Tensor2 n) (G : Tensor2 n)
    (hg : ∀ x, g x = G) (x : Fin n → ℝ) (k i j : Fin n) :
    GeneralRelativity.Metrics.christoffel g ginv x k i j = 0 := by
  have hpd : ∀ (μ a b : Fin n), CoordinateCurvature.coordDeriv μ (fun y => g y a b) x = 0 := by
    intro μ a b
    rw [CoordinateCurvature.coordDeriv_congr μ x (fun y => by rw [hg y])]
    exact CoordinateCurvature.coordDeriv_const μ (G a b) x
  simp only [christoffel]
  rw [Finset.sum_eq_zero (fun l _ => by rw [hpd i j l, hpd j i l, hpd l i j]; ring)]
  ring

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

/-- A coordinate-chart metric field `g` paired with its inverse `ginv` and regularity domain. -/
structure CoordinateMetric (n : ℕ) where
  /-- The covariant metric component field `g_{ij}(x)`. -/
  g : (Fin n → ℝ) → Tensor2 n
  /-- The contravariant inverse metric component field `g^{ij}(x)`. -/
  ginv : (Fin n → ℝ) → Tensor2 n
  /-- Regular coordinate domain where `g` is nondegenerate. -/
  domain : Set (Fin n → ℝ)
  /-- Symmetry of the covariant metric at every point. -/
  symm : ∀ x, IsSymm (g x)
  /-- Left-to-right inverse relation `g(x) * ginv(x) = 1` on `domain`. -/
  inv_left : ∀ x ∈ domain, g x * ginv x = 1
  /-- Right-to-left inverse relation `ginv(x) * g(x) = 1` on `domain`. -/
  inv_right : ∀ x ∈ domain, ginv x * g x = 1

/-- Restrict a coordinate metric to a pointwise `MetricTensor` at a regular point in its
domain. -/
def CoordinateMetric.metricTensor {n : ℕ} (C : CoordinateMetric n) (x : Fin n → ℝ)
    (hx : x ∈ C.domain) : MetricTensor n where
  g := C.g x
  ginv := C.ginv x
  symm := C.symm x
  inv_left := C.inv_left x hx
  inv_right := C.inv_right x hx

/-- The covariant field of the pointwise metric is `C.g x`. -/
@[simp] lemma CoordinateMetric.metricTensor_g {n : ℕ} (C : CoordinateMetric n)
    (x : Fin n → ℝ) (hx : x ∈ C.domain) : (C.metricTensor x hx).g = C.g x := rfl

/-- The inverse field of the pointwise metric is `C.ginv x`. -/
@[simp] lemma CoordinateMetric.metricTensor_ginv {n : ℕ} (C : CoordinateMetric n)
    (x : Fin n → ℝ) (hx : x ∈ C.domain) : (C.metricTensor x hx).ginv = C.ginv x := rfl

/-!

## B. Connection and geodesics

The Levi-Civita connection is assembled from the metric field and its explicit inverse, and the
symbols give the affine geodesic equation of the chart.

-/

/-- Christoffel symbols of a `CoordinateMetric`. -/
noncomputable def CoordinateMetric.christoffel {n : ℕ} (C : CoordinateMetric n)
    (x : Fin n → ℝ) (k i j : Fin n) : ℝ :=
  Metrics.christoffel C.g C.ginv x k i j

/-- The Christoffel symbol of a coordinate metric is the Christoffel symbol of its metric field
and its inverse. -/
@[simp] lemma CoordinateMetric.christoffel_apply {n : ℕ} (C : CoordinateMetric n)
    (x : Fin n → ℝ) (k i j : Fin n) :
    C.christoffel x k i j = Metrics.christoffel C.g C.ginv x k i j := rfl

/-- Chart geodesic acceleration `-Γ^k_{ij}(x) v^i v^j` of a coordinate metric at position `x` for
velocity `v`. -/
noncomputable def CoordinateMetric.geodesicAccel {n : ℕ} (C : CoordinateMetric n)
    (x v : Fin n → ℝ) : Fin n → ℝ :=
  fun k => -∑ i, ∑ j, C.christoffel x k i j * v i * v j

/-- Predicate asserting that `(γ, w)` solves the coordinate geodesic equation of `C` on a
parameter set `s`, with acceleration supplied by `C.geodesicAccel`. -/
def CoordinateMetric.IsGeodesic {n : ℕ} (C : CoordinateMetric n) (s : Set ℝ)
    (γ w : ℝ → Fin n → ℝ) : Prop :=
  ∀ t ∈ s, HasDerivAt γ (w t) t ∧ HasDerivAt w (C.geodesicAccel (γ t) (w t)) t

/-- A `GeodesicSystem` whose acceleration agrees with the chart Christoffel acceleration of `C`
has exactly the same free-fall trajectories as `C`. -/
lemma CoordinateMetric.isGeodesic_iff {n : ℕ} (C : CoordinateMetric n)
    (G : GeodesicSystem (Fin n → ℝ))
    (hΓ : ∀ x v, G.accel x v = C.geodesicAccel x v) (s : Set ℝ) (γ w : ℝ → Fin n → ℝ) :
    C.IsGeodesic s γ w ↔ GeneralRelativity.IsGeodesic G s γ w := by
  constructor <;> intro h t ht
  · simpa [CoordinateMetric.IsGeodesic, GeneralRelativity.IsGeodesic, hΓ] using h t ht
  · simpa [CoordinateMetric.IsGeodesic, GeneralRelativity.IsGeodesic, hΓ] using h t ht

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

/-- Full contraction of the inverse metric with a rank-2 tensor, `g^{ij} T_{ij}`. -/
def metricTrace (M : MetricTensor n) (T : Tensor2 n) : ℝ := ∑ i, ∑ j, M.ginv i j * T i j

/-- The metric trace of the zero tensor vanishes identically. -/
@[simp]
lemma metricTrace_zero {n : ℕ} (M : MetricTensor n) : metricTrace M 0 = 0 := by
  simp [metricTrace]

/-- `metricTrace` is additive over pointwise sums. -/
lemma metricTrace_add_fun {n : ℕ} (M : MetricTensor n) (A B : Tensor2 n) :
    metricTrace M (fun i j => A i j + B i j) = metricTrace M A + metricTrace M B := by
  simp only [metricTrace]
  have h : ∀ i, (∑ j, M.ginv i j * (A i j + B i j))
      = (∑ j, M.ginv i j * A i j) + (∑ j, M.ginv i j * B i j) := by
    intro i
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [Finset.sum_congr rfl (fun i _ => h i), Finset.sum_add_distrib]

/-- `metricTrace` preserves pointwise differences. -/
lemma metricTrace_sub_fun {n : ℕ} (M : MetricTensor n) (A B : Tensor2 n) :
    metricTrace M (fun i j => A i j - B i j) = metricTrace M A - metricTrace M B := by
  simp only [metricTrace]
  have h : ∀ i, (∑ j, M.ginv i j * (A i j - B i j))
      = (∑ j, M.ginv i j * A i j) - (∑ j, M.ginv i j * B i j) := by
    intro i
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [Finset.sum_congr rfl (fun i _ => h i), Finset.sum_sub_distrib]

/-- `metricTrace` pulls out a scalar factor. -/
lemma metricTrace_smul_fun {n : ℕ} (M : MetricTensor n) (c : ℝ) (A : Tensor2 n) :
    metricTrace M (fun i j => c * A i j) = c * metricTrace M A := by
  simp only [metricTrace]
  have h : ∀ i, (∑ j, M.ginv i j * (c * A i j)) = c * (∑ j, M.ginv i j * A i j) := by
    intro i
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [Finset.sum_congr rfl (fun i _ => h i), ← Finset.mul_sum]

/-- Scalar-multiple form of `metricTrace_smul_fun`. -/
lemma metricTrace_smul {n : ℕ} (M : MetricTensor n) (c : ℝ) (A : Tensor2 n) :
    metricTrace M (c • A) = c * metricTrace M A := by
  simp only [metricTrace]
  have h : ∀ i, (∑ j, M.ginv i j * (c • A) i j) = c * (∑ j, M.ginv i j * A i j) := by
    intro i
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by simp [smul_eq_mul]; ring
  rw [Finset.sum_congr rfl (fun i _ => h i), ← Finset.mul_sum]

/-- `∑ i j, g^{ij} g_{ij} = n`, i.e. the trace of `g^{-1} g` is the dimension. -/
lemma sum_ginv_mul_g (M : MetricTensor n) :
    (∑ i, ∑ j, M.ginv i j * M.g i j) = (n : ℝ) := by
  have h1 : ∀ i, (∑ j, M.ginv i j * M.g i j) = (M.ginv * M.g) i i := by
    intro i
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl (fun j _ => by rw [M.symm.apply j i])
  calc (∑ i, ∑ j, M.ginv i j * M.g i j)
      = ∑ i, (M.ginv * M.g) i i := Finset.sum_congr rfl (fun i _ => h1 i)
    _ = ∑ i, (1 : Tensor2 n) i i := by rw [M.inv_right]
    _ = (n : ℝ) := by simp

/-- Tracing a scalar multiple of the metric against itself yields `c * n`. -/
lemma metricTrace_mul_g {n : ℕ} (M : MetricTensor n) (c : ℝ) :
    metricTrace M (fun i j => c * M.g i j) = c * (n : ℝ) := by
  rw [metricTrace_smul_fun]
  simp only [metricTrace]
  rw [sum_ginv_mul_g]

/-- For an inverse metric whose off-diagonal entries vanish, `metricTrace` collapses to the
diagonal sum `∑ i, M.ginv i i * T i i`. -/
lemma metricTrace_diag {n : ℕ} (M : MetricTensor n) (T : Tensor2 n)
    (hdiag : ∀ i j : Fin n, i ≠ j → M.ginv i j = 0) :
    metricTrace M T = ∑ i : Fin n, M.ginv i i * T i i := by
  refine Finset.sum_congr rfl fun i _ => ?_
  exact Finset.sum_eq_single i (fun j _ hj => by simp [hdiag i j hj.symm]) (by simp)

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

/-- A small symmetric `(0, 2)` metric perturbation `h_{ij}(x)` around Minkowski spacetime. -/
structure MetricPerturbation where
  /-- Covariant components `h_{ij}(x)` of the metric perturbation. -/
  h : (Fin 4 → ℝ) → Tensor2 4
  /-- Pointwise symmetry `h_{ij}(x) = h_{ji}(x)`. -/
  symm : ∀ x, IsSymm (h x)

/-- A metric perturbation is symmetric in its two indices: `h_{ij} = h_{ji}` at every chart
point. -/
lemma MetricPerturbation.symm_apply (P : MetricPerturbation) (x : Fin 4 → ℝ) (i j : Fin 4) :
    P.h x i j = P.h x j i :=
  (P.symm x).apply j i

/-- Every component of a metric perturbation is `C²` at the chart point. -/
def MetricPerturbation.IsC2At (P : MetricPerturbation) (x : Fin 4 → ℝ) : Prop :=
  ∀ a b, ContDiffAt ℝ 2 (fun z => P.h z a b) x

/-- Pointwise `C²` regularity of a metric perturbation extends to an open neighborhood. -/
lemma MetricPerturbation.IsC2At.eventually {P : MetricPerturbation} {x : Fin 4 → ℝ}
    (hP : P.IsC2At x) : ∀ᶠ y in nhds x, P.IsC2At y := by
  dsimp only [IsC2At]
  rw [Filter.eventually_all]; intro a; rw [Filter.eventually_all]; intro b
  exact (hP a b).eventually (by simp)

/-- Pointwise sum `(P + Q)_{ij}(x) = P_{ij}(x) + Q_{ij}(x)` of two metric perturbations. -/
def MetricPerturbation.add (P Q : MetricPerturbation) : MetricPerturbation where
  h x := P.h x + Q.h x
  symm x := Matrix.IsSymm.ext fun i j => by
    dsimp
    rw [P.symm_apply x j i, Q.symm_apply x j i]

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

/-- The Minkowski metric of signature `(-, +, +, +)` in inertial coordinates. -/
def minkowskiMetric4 : Tensor2 4 :=
  !![(-1 : ℝ), 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]

/-- Off-diagonal entries of `minkowskiMetric4` vanish. -/
@[simp] lemma minkowskiMetric4_of_ne {i j : Fin 4} (h : i ≠ j) : minkowskiMetric4 i j = 0 := by
  fin_cases i <;> fin_cases j <;> simp_all [minkowskiMetric4]

@[simp] lemma minkowskiMetric4_zero_zero : minkowskiMetric4 0 0 = -1 := by simp [minkowskiMetric4]
@[simp] lemma minkowskiMetric4_one_one : minkowskiMetric4 1 1 = 1 := by simp [minkowskiMetric4]
@[simp] lemma minkowskiMetric4_two_two : minkowskiMetric4 2 2 = 1 := by simp [minkowskiMetric4]
@[simp] lemma minkowskiMetric4_three_three : minkowskiMetric4 3 3 = 1 := by simp [minkowskiMetric4]

/-- The Minkowski metric is symmetric. -/
lemma minkowskiMetric4_symm : IsSymm minkowskiMetric4 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [minkowskiMetric4]

/-- The Minkowski trace `η^{ij} T_{ij} = -T_{00} + T_{11} + T_{22} + T_{33}` of a `(0, 2)` tensor. -/
noncomputable def minkowskiTrace (T : Tensor2 4) : ℝ :=
  -T 0 0 + T 1 1 + T 2 2 + T 3 3

/-- The Minkowski trace as the contraction of `minkowskiMetric4` with `T`. -/
lemma metricTrace_minkowski (T : Tensor2 4) :
    minkowskiTrace T = ∑ i, minkowskiMetric4 i i * T i i := by
  simp [minkowskiTrace, minkowskiMetric4, Fin.sum_univ_four]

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

/-- Minkowski trace `h = η^{ij} h_{ij}` of a symmetric `(0, 2)` metric perturbation. -/
noncomputable def perturbationTrace (h : Tensor2 4) : ℝ := minkowskiTrace h

/-- Minkowski trace `perturbationTrace` coincides with `metricTrace minkowski`. -/
lemma perturbationTrace_eq_metricTrace (h : Tensor2 4) :
    perturbationTrace h = minkowskiTrace h := rfl

/-- Trace-reversed perturbation `h̄_{ij} = h_{ij} - (1 / 2) η_{ij} h`. -/
noncomputable def traceReversed (h : Tensor2 4) : Tensor2 4 :=
  Matrix.of fun i j => h i j - (1 / 2) * minkowskiMetric4 i j * perturbationTrace h

/-- Entrywise evaluation of `traceReversed`. -/
lemma traceReversed_apply (h : Tensor2 4) (i j : Fin 4) :
    traceReversed h i j = h i j - (1 / 2) * minkowskiMetric4 i j * perturbationTrace h := rfl

/-- Trace of the trace-reversed perturbation is `-perturbationTrace h`. -/
lemma traceReversed_trace (h : Tensor2 4) :
    perturbationTrace (traceReversed h) = -perturbationTrace h := by
  simp [perturbationTrace, minkowskiTrace, traceReversed, Fin.sum_univ_four,
    minkowskiMetric4_zero_zero, minkowskiMetric4_one_one, minkowskiMetric4_two_two,
    minkowskiMetric4_three_three]
  ring

/-- Trace reversal is an involution: `(h̄)̄ = h`. -/
lemma traceReversed_involutive (h : Tensor2 4) : traceReversed (traceReversed h) = h := by
  ext i j
  rw [traceReversed_apply, traceReversed_trace, traceReversed_apply]
  ring

/-- Symmetry is preserved by trace reversal. -/
lemma traceReversed_symm {h : Tensor2 4} (hs : IsSymm h) : IsSymm (traceReversed h) := by
  ext i j
  simp only [Matrix.transpose_apply, traceReversed, Matrix.of_apply]
  rw [hs.apply i j, minkowskiMetric4_symm.apply i j]

/-- Trace reversal of a metric perturbation. -/
noncomputable def MetricPerturbation.traceReversed (P : MetricPerturbation) :
    MetricPerturbation where
  h x := Linearized.traceReversed (P.h x)
  symm x := traceReversed_symm (P.symm x)

/-- A `C²` metric perturbation has a `C²` Minkowski trace. -/
lemma contDiffAt_perturbationTrace {h : (Fin 4 → ℝ) → Tensor2 4} {x : Fin 4 → ℝ}
    (hh : ∀ a b, ContDiffAt ℝ 2 (fun z => h z a b) x) :
    ContDiffAt ℝ 2 (fun y => perturbationTrace (h y)) x := by
  simp only [perturbationTrace, metricTrace_minkowski, Fin.sum_univ_four]
  have hterm : ∀ k : Fin 4, ContDiffAt ℝ 2 (fun y => minkowskiMetric4 k k * h y k k) x :=
    fun k => (contDiffAt_const (c := minkowskiMetric4 k k)).mul (hh k k)
  exact (((hterm 0).add (hterm 1)).add (hterm 2)).add (hterm 3)

/-- A `C²` metric perturbation has a `C²` trace-reversed perturbation. -/
lemma contDiffAt_traceReversed {h : (Fin 4 → ℝ) → Tensor2 4} {x : Fin 4 → ℝ}
    (hh : ∀ a b, ContDiffAt ℝ 2 (fun z => h z a b) x) (i j : Fin 4) :
    ContDiffAt ℝ 2 (fun y => traceReversed (h y) i j) x := by
  simp only [traceReversed, Matrix.of_apply]
  exact (hh i j).sub ((contDiffAt_const (c := (1 / 2 : ℝ) * minkowskiMetric4 i j)).mul
    (contDiffAt_perturbationTrace hh))

/-- Trace reversal preserves pointwise `C²` regularity of a `MetricPerturbation`. -/
lemma MetricPerturbation.IsC2At.traceReversed {P : MetricPerturbation} {x : Fin 4 → ℝ}
    (hP : P.IsC2At x) : P.traceReversed.IsC2At x :=
  fun i j => contDiffAt_traceReversed hP i j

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

/-- Linearized Christoffel symbols `Γ^k_{ij} = ½ η^{km} (∂_j h_{mi} + ∂_i h_{mj} - ∂_m h_{ij})`. -/
noncomputable def linearizedChristoffel (P : MetricPerturbation) (x : Fin 4 → ℝ)
    (k i j : Fin 4) : ℝ :=
  (1 / 2) * minkowskiMetric4 k k
    * (CoordinateCurvature.coordDeriv j (fun y => P.h y k i) x + CoordinateCurvature.coordDeriv i
        (fun y => P.h y k j) x
      - CoordinateCurvature.coordDeriv k (fun y => P.h y i j) x)

/-- Lower-index symmetry of linearized Christoffel symbols for a `MetricPerturbation`. -/
lemma linearizedChristoffel_symm (P : MetricPerturbation) (x : Fin 4 → ℝ) (k i j : Fin 4) :
    linearizedChristoffel P x k i j = linearizedChristoffel P x k j i := by
  have hij : (fun y => P.h y i j) = fun y => P.h y j i := funext fun y => P.symm_apply y i j
  simp only [linearizedChristoffel, hij]
  ring

/-- A `C²` metric perturbation `P` at `x` has differentiable linearized Christoffel symbols at
`x`. -/
lemma differentiableAt_linearizedChristoffel {P : MetricPerturbation} {x : Fin 4 → ℝ}
    (hP : P.IsC2At x) (k i j : Fin 4) :
    DifferentiableAt ℝ (fun y => linearizedChristoffel P y k i j) x := by
  simp only [linearizedChristoffel]
  exact (((CoordinateCurvature.coordDeriv_differentiableAt j (hP k i)).add
    (CoordinateCurvature.coordDeriv_differentiableAt i (hP k j))).sub
    (CoordinateCurvature.coordDeriv_differentiableAt k (hP i j))).const_mul _

/-- Local additivity of `linearizedChristoffel` on a neighborhood of `x` for `C²` perturbations. -/
lemma linearizedChristoffel_add_eventuallyEq {P Q : MetricPerturbation} {x : Fin 4 → ℝ}
    (hP : P.IsC2At x) (hQ : Q.IsC2At x) (k i j : Fin 4) :
    (fun y => linearizedChristoffel (P.add Q) y k i j) =ᶠ[nhds x]
      fun y => linearizedChristoffel P y k i j + linearizedChristoffel Q y k i j := by
  filter_upwards [hP.eventually, hQ.eventually] with y hy1 hy2
  have d1 : ∀ a b, DifferentiableAt ℝ (fun z => P.h z a b) y :=
    fun a b => (hy1 a b).differentiableAt (by norm_num)
  have d2 : ∀ a b, DifferentiableAt ℝ (fun z => Q.h z a b) y :=
    fun a b => (hy2 a b).differentiableAt (by norm_num)
  simp only [linearizedChristoffel, MetricPerturbation.add, Matrix.add_apply]
  rw [CoordinateCurvature.coordDeriv_add j y (slice_differentiableAt j (d1 k i))
      (slice_differentiableAt j (d2 k i)),
    CoordinateCurvature.coordDeriv_add i y (slice_differentiableAt i (d1 k j))
        (slice_differentiableAt i (d2 k j)),
    CoordinateCurvature.coordDeriv_add k y (slice_differentiableAt k (d1 i j))
        (slice_differentiableAt k (d2 i j))]
  ring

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

/-- Linearized Riemann curvature tensor `R^r_{s m n} = ∂_m Γ^r_{n s} - ∂_n Γ^r_{m s}`. -/
noncomputable def linearizedRiemann (P : MetricPerturbation) (x : Fin 4 → ℝ)
    (r s m n : Fin 4) : ℝ :=
  CoordinateCurvature.coordDeriv m (fun y => linearizedChristoffel P y r n s) x
    - CoordinateCurvature.coordDeriv n (fun y => linearizedChristoffel P y r m s) x

/-- Antisymmetry of `linearizedRiemann` in its last two indices. -/
lemma linearizedRiemann_antisymm (P : MetricPerturbation) (x : Fin 4 → ℝ) (r s m n : Fin 4) :
    linearizedRiemann P x r s m n = -linearizedRiemann P x r s n m := by
  simp only [linearizedRiemann]
  ring

/-- Additivity of `linearizedRiemann` for `C²` perturbations. -/
lemma linearizedRiemann_add (P Q : MetricPerturbation) (x : Fin 4 → ℝ)
    (hP : P.IsC2At x) (hQ : Q.IsC2At x) (r s m n : Fin 4) :
    linearizedRiemann (P.add Q) x r s m n =
      linearizedRiemann P x r s m n + linearizedRiemann Q x r s m n := by
  simp only [linearizedRiemann]
  rw [CoordinateCurvature.coordDeriv_congr_nhds m x (linearizedChristoffel_add_eventuallyEq hP hQ r
      n s),
    CoordinateCurvature.coordDeriv_congr_nhds n x (linearizedChristoffel_add_eventuallyEq hP hQ r m
        s),
    CoordinateCurvature.coordDeriv_add m x (slice_differentiableAt m
        (differentiableAt_linearizedChristoffel hP r n s))
      (slice_differentiableAt m (differentiableAt_linearizedChristoffel hQ r n s)),
    CoordinateCurvature.coordDeriv_add n x (slice_differentiableAt n
        (differentiableAt_linearizedChristoffel hP r m s))
      (slice_differentiableAt n (differentiableAt_linearizedChristoffel hQ r m s))]
  ring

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

/-- Linearized Ricci tensor `R^{(1)}_{ij} = ∑ r, R^r_{i r j}`. -/
noncomputable def linearizedRicci (P : MetricPerturbation) (x : Fin 4 → ℝ) (i j : Fin 4) : ℝ :=
  ∑ r : Fin 4, linearizedRiemann P x r i r j

/-- Linearized Ricci scalar `R^{(1)} = η^{ij} R^{(1)}_{ij}`. -/
noncomputable def linearizedRicciScalar (P : MetricPerturbation) (x : Fin 4 → ℝ) : ℝ :=
  ∑ i : Fin 4, minkowskiMetric4 i i * linearizedRicci P x i i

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

/-- Linearized Einstein tensor `G^{(1)}_{ij} = R^{(1)}_{ij} - ½ η_{ij} R^{(1)}`. -/
noncomputable def linearizedEinstein (P : MetricPerturbation) (x : Fin 4 → ℝ)
    (i j : Fin 4) : ℝ :=
  linearizedRicci P x i j - (1 / 2) * minkowskiMetric4 i j * linearizedRicciScalar P x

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

/-- Pure-gauge metric perturbation `δh_{ij} = ∂_i ξ_j + ∂_j ξ_i`. -/
noncomputable def pureGauge (ξ : (Fin 4 → ℝ) → (Fin 4 → ℝ)) : MetricPerturbation where
  h x i j := CoordinateCurvature.coordDeriv i (fun y => ξ y j) x + CoordinateCurvature.coordDeriv j
      (fun y => ξ y i) x
  symm _ := Matrix.IsSymm.ext fun _ _ => add_comm _ _

/-- Infinitesimal coordinate gauge transformation `h'_{ij} = h_{ij} + ∂_i ξ_j + ∂_j ξ_i`. -/
noncomputable def gaugeTransform (P : MetricPerturbation)
    (ξ : (Fin 4 → ℝ) → (Fin 4 → ℝ)) : MetricPerturbation :=
  P.add (pureGauge ξ)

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

/-- Vanishing of the linearized Riemann tensor on any `C³` pure-gauge perturbation
`δh_{ij} = ∂_i ξ_j + ∂_j ξ_i`. -/
lemma linearizedRiemann_pureGauge (ξ : (Fin 4 → ℝ) → (Fin 4 → ℝ)) (x : Fin 4 → ℝ)
    (hξ : ∀ a, ContDiffAt ℝ 3 (fun z => ξ z a) x) (r s m n : Fin 4) :
    linearizedRiemann (pureGauge ξ) x r s m n = 0 := by
  have nh : ∀ᶠ y in nhds x, ∀ a, ContDiffAt ℝ 2 (fun z => ξ z a) y := by
    rw [Filter.eventually_all]; intro a
    exact ((hξ a).of_le (by norm_num)).eventually (by simp)
  have hcongr : ∀ a b,
      (fun y => linearizedChristoffel (pureGauge ξ) y r a b) =ᶠ[nhds x]
        fun y => minkowskiMetric4 r r * CoordinateCurvature.coordDeriv b
            (CoordinateCurvature.coordDeriv a fun z => ξ z r) y := by
    intro a b
    filter_upwards [nh] with y hy
    exact linearizedChristoffel_pureGauge ξ y hy r a b
  rw [linearizedRiemann, CoordinateCurvature.coordDeriv_congr_nhds m x (hcongr n s),
    CoordinateCurvature.coordDeriv_congr_nhds n x (hcongr m s),
        CoordinateCurvature.coordDeriv_const_mul, CoordinateCurvature.coordDeriv_const_mul]
  have hcomm1 : (fun y => CoordinateCurvature.coordDeriv s (CoordinateCurvature.coordDeriv n fun z
      => ξ z r) y)
      =ᶠ[nhds x] fun y => CoordinateCurvature.coordDeriv n (CoordinateCurvature.coordDeriv s fun z
          => ξ z r) y := by
    filter_upwards [nh] with y hy; exact CoordinateCurvature.coordDeriv_comm s n (hy r)
  have hcomm2 : (fun y => CoordinateCurvature.coordDeriv s (CoordinateCurvature.coordDeriv m fun z
      => ξ z r) y)
      =ᶠ[nhds x] fun y => CoordinateCurvature.coordDeriv m (CoordinateCurvature.coordDeriv s fun z
          => ξ z r) y := by
    filter_upwards [nh] with y hy; exact CoordinateCurvature.coordDeriv_comm s m (hy r)
  rw [CoordinateCurvature.coordDeriv_congr_nhds m x hcomm1,
      CoordinateCurvature.coordDeriv_congr_nhds n x hcomm2]
  have hpds : ContDiffAt ℝ 2 (CoordinateCurvature.coordDeriv s fun z => ξ z r) x :=
      CoordinateCurvature.contDiffAt_coordDeriv s (hξ r)
  rw [CoordinateCurvature.coordDeriv_comm m n hpds]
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

/-- Three-dimensional spatial Laplacian `∇² Φ = ∂₁² Φ + ∂₂² Φ + ∂₃² Φ`. -/
noncomputable def laplacian3 (Φ : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) : ℝ :=
  CoordinateCurvature.coordDeriv 1 (CoordinateCurvature.coordDeriv 1 Φ) x +
      CoordinateCurvature.coordDeriv 2 (CoordinateCurvature.coordDeriv 2 Φ) x +
    CoordinateCurvature.coordDeriv 3 (CoordinateCurvature.coordDeriv 3 Φ) x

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

/-- Minkowski d'Alembertian (wave operator) `□f = η^{μν} ∂_μ ∂_ν f = -∂_t² f + ∇² f`. -/
noncomputable def minkowskiDalembertian (f : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) : ℝ :=
  ∑ μ : Fin 4, minkowskiMetric4 μ μ * CoordinateCurvature.coordDeriv μ
      (CoordinateCurvature.coordDeriv μ f) x

/-- Applying `minkowskiDalembertian` to the identically zero scalar function yields `0`. -/
lemma minkowskiDalembertian_zero (x : Fin 4 → ℝ) :
    minkowskiDalembertian (fun _ : Fin 4 → ℝ => (0 : ℝ)) x = 0 := by
  have hpd : ∀ μ : Fin 4, CoordinateCurvature.coordDeriv μ (fun _ : Fin 4 → ℝ => (0 : ℝ)) = fun _
      => 0 :=
    fun μ => funext fun y => CoordinateCurvature.coordDeriv_const μ 0 y
  simp only [minkowskiDalembertian, hpd, CoordinateCurvature.coordDeriv_const, mul_zero,
      Finset.sum_const_zero]

/-- Scaling linearity of the Minkowski d'Alembertian: `□_η (c f) = c □_η f`. -/
lemma minkowskiDalembertian_const_mul (c : ℝ) (f : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) :
    minkowskiDalembertian (fun y => c * f y) x = c * minkowskiDalembertian f x := by
  have hev : ∀ μ : Fin 4,
      CoordinateCurvature.coordDeriv μ (fun y => c * f y) = fun y => c *
          CoordinateCurvature.coordDeriv μ f y :=
    fun μ => funext fun y => CoordinateCurvature.coordDeriv_const_mul μ c y
  simp only [minkowskiDalembertian, hev, CoordinateCurvature.coordDeriv_const_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => by ring

/-- Sign linearity of the Minkowski d'Alembertian: `□_η (-f) = -□_η f`. -/
lemma minkowskiDalembertian_neg (f : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) :
    minkowskiDalembertian (fun y => -f y) x = -minkowskiDalembertian f x := by
  have hfun : (fun y => -f y) = fun y => (-1 : ℝ) * f y := funext fun y => by ring
  rw [hfun, minkowskiDalembertian_const_mul]
  ring

/-- Additivity of the Minkowski d'Alembertian on `C²` scalar fields `f` and `g` at `x`. -/
lemma minkowskiDalembertian_add (f g : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ)
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    minkowskiDalembertian (fun y => f y + g y) x =
      minkowskiDalembertian f x + minkowskiDalembertian g x := by
  have hf_nhds : ∀ᶠ y in nhds x, ContDiffAt ℝ 2 f y := hf.eventually (by simp)
  have hg_nhds : ∀ᶠ y in nhds x, ContDiffAt ℝ 2 g y := hg.eventually (by simp)
  have hterm : ∀ μ : Fin 4,
      CoordinateCurvature.coordDeriv μ (CoordinateCurvature.coordDeriv μ fun y => f y + g y) x =
        CoordinateCurvature.coordDeriv μ (CoordinateCurvature.coordDeriv μ f) x +
            CoordinateCurvature.coordDeriv μ (CoordinateCurvature.coordDeriv μ g) x := by
    intro μ
    have hcongr : CoordinateCurvature.coordDeriv μ (fun y => f y + g y) =ᶠ[nhds x]
        fun y => CoordinateCurvature.coordDeriv μ f y + CoordinateCurvature.coordDeriv μ g y := by
      filter_upwards [hf_nhds, hg_nhds] with y hyf hyg
      exact CoordinateCurvature.coordDeriv_add μ y (slice_differentiableAt μ (hyf.differentiableAt
          (by norm_num)))
        (slice_differentiableAt μ (hyg.differentiableAt (by norm_num)))
    rw [CoordinateCurvature.coordDeriv_congr_nhds μ x hcongr,
      CoordinateCurvature.coordDeriv_add μ x (slice_differentiableAt μ
          (CoordinateCurvature.coordDeriv_differentiableAt μ hf))
        (slice_differentiableAt μ (CoordinateCurvature.coordDeriv_differentiableAt μ hg))]
  simp only [minkowskiDalembertian, hterm, mul_add, Finset.sum_add_distrib]

/-- For a static scalar field (`∂_0 Φ = 0`), the Minkowski d'Alembertian reduces to `laplacian3`. -/
lemma minkowskiDalembertian_eq_laplacian3_of_static (Φ : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ)
    (hstat : ∀ y, CoordinateCurvature.coordDeriv 0 Φ y = 0) :
    minkowskiDalembertian Φ x = laplacian3 Φ x := by
  have h0fun : CoordinateCurvature.coordDeriv 0 Φ = fun _ => 0 := funext hstat
  simp only [minkowskiDalembertian, laplacian3, Fin.sum_univ_four, 
    h0fun, CoordinateCurvature.coordDeriv_const]
  norm_num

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

/-- Lorenz (harmonic/de Donder) gauge divergence vector `∂^k h̄_{kj} = η^{kk} ∂_k h̄_{kj}`. -/
noncomputable def lorenzDivergence (P : MetricPerturbation) (x : Fin 4 → ℝ) (j : Fin 4) : ℝ :=
  ∑ k : Fin 4, minkowskiMetric4 k k * CoordinateCurvature.coordDeriv k (fun y => P.traceReversed.h
      y k j) x

/-- Lorenz gauge condition `lorenzDivergence P x j = 0`. -/
def IsLorenzGauge (P : MetricPerturbation) (x : Fin 4 → ℝ) (j : Fin 4) : Prop :=
  lorenzDivergence P x j = 0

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

/-- Expansion of `linearizedRicci P x i j` in terms of `P.traceReversed` and
`lorenzDivergence P`. -/
lemma linearizedRicci_in_traceReversed (P : MetricPerturbation) (x : Fin 4 → ℝ)
    (hP : P.IsC2At x) (i j : Fin 4) :
    linearizedRicci P x i j =
      -(1 / 2) * minkowskiDalembertian (fun y => P.traceReversed.h y i j) x
        + (1 / 2) * CoordinateCurvature.coordDeriv i (fun y => lorenzDivergence P y j) x
        + (1 / 2) * CoordinateCurvature.coordDeriv j (fun y => lorenzDivergence P y i) x
        + (1 / 4) * minkowskiMetric4 i j *
          minkowskiDalembertian (fun y => perturbationTrace (P.traceReversed.h y)) x := by
  have hT := contDiffAt_perturbationTrace hP.traceReversed
  have hbox_sym : minkowskiDalembertian (fun y => P.traceReversed.h y j i) x =
      minkowskiDalembertian (fun y => P.traceReversed.h y i j) x := by
    have hbs : (fun y => P.traceReversed.h y j i) = fun y => P.traceReversed.h y i j :=
      funext fun y => P.traceReversed.symm_apply y j i
    simp [hbs]
  simp only [linearizedRicci, linearizedRiemann, Finset.sum_sub_distrib,
    pd_linearizedChristoffel_traceReversed P x hP,
    pd_linearizedChristoffel_diag P x hP i j, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [pd_lorenzDivergence P x hP i j, pd_lorenzDivergence P x hP j i, ← hbox_sym,
    minkowskiMetric4_symm.apply i j,
    sum_eta_diag_mul_coordDeriv_perturbationTrace P x j i,
    sum_eta_diag_mul_coordDeriv_perturbationTrace P x i j,
    CoordinateCurvature.coordDeriv_comm j i hT]
  have hs1 : (∑ r : Fin 4, (1 / 2 : ℝ) * minkowskiMetric4 r r *
      CoordinateCurvature.coordDeriv i (CoordinateCurvature.coordDeriv r fun z => P.traceReversed.h
          z r j) x)
      = (1 / 2) * ∑ r : Fin 4, minkowskiMetric4 r r *
        CoordinateCurvature.coordDeriv i (CoordinateCurvature.coordDeriv r fun z =>
            P.traceReversed.h z r j) x := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
  have hs2 : (∑ r : Fin 4, (1 / 2 : ℝ) * minkowskiMetric4 r r *
      CoordinateCurvature.coordDeriv j (CoordinateCurvature.coordDeriv r fun z => P.traceReversed.h
          z r i) x)
      = (1 / 2) * ∑ r : Fin 4, minkowskiMetric4 r r *
        CoordinateCurvature.coordDeriv j (CoordinateCurvature.coordDeriv r fun z =>
            P.traceReversed.h z r i) x := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
  have hs3 : (∑ r : Fin 4, (1 / 2 : ℝ) * minkowskiMetric4 r r *
      CoordinateCurvature.coordDeriv r (CoordinateCurvature.coordDeriv r fun z => P.traceReversed.h
          z j i) x)
      = (1 / 2) * minkowskiDalembertian (fun y => P.traceReversed.h y j i) x := by
    simp only [minkowskiDalembertian, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => by ring
  rw [hs1, hs2, hs3]
  simp only [minkowskiDalembertian]
  ring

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

/-- Expansion of the linearized Einstein tensor in terms of `□ h̄` and `lorenzDivergence P`:
the trace scalar curvature term cancels identically. -/
lemma linearizedEinstein_in_traceReversed (P : MetricPerturbation) (x : Fin 4 → ℝ)
    (hP : P.IsC2At x) (i j : Fin 4) :
    linearizedEinstein P x i j =
      -(1 / 2) * minkowskiDalembertian (fun y => P.traceReversed.h y i j) x
        + (1 / 2) * CoordinateCurvature.coordDeriv i (fun y => lorenzDivergence P y j) x
        + (1 / 2) * CoordinateCurvature.coordDeriv j (fun y => lorenzDivergence P y i) x
        - (1 / 2) * minkowskiMetric4 i j * ∑ a : Fin 4,
          minkowskiMetric4 a a * CoordinateCurvature.coordDeriv a (fun y => lorenzDivergence P y a)
              x := by
  simp only [linearizedEinstein, linearizedRicci_in_traceReversed P x hP i j,
    linearizedRicciScalar_in_traceReversed P x hP]
  ring

/-- In Lorenz gauge on a neighborhood of `x`, the linearized Einstein tensor reduces to the wave
equation `G^{(1)}_{ij} = -(1/2) □ h̄_{ij}`. -/
lemma linearizedEinstein_lorenz_gauge (P : MetricPerturbation) (x : Fin 4 → ℝ)
    (hP : P.IsC2At x) (hlz : ∀ᶠ y in nhds x, ∀ k : Fin 4, IsLorenzGauge P y k)
    (i j : Fin 4) :
    linearizedEinstein P x i j =
      -(1 / 2) * minkowskiDalembertian (fun y => P.traceReversed.h y i j) x := by
  have hdiv0 : ∀ μ k, CoordinateCurvature.coordDeriv μ (fun y => lorenzDivergence P y k) x = 0 := by
    intro μ k
    have hev : (fun y => lorenzDivergence P y k) =ᶠ[nhds x] fun _ => 0 :=
      hlz.mono fun y hy => hy k
    rw [CoordinateCurvature.coordDeriv_congr_nhds μ x hev]
    exact CoordinateCurvature.coordDeriv_const μ 0 x
  rw [linearizedEinstein_in_traceReversed P x hP i j]
  simp [hdiv0]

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

/-- Transverse-traceless (`TT`) plane gravitational wave propagating along the `+z` direction
with wave profile `f(t - z)` and `+`, `×` polarization amplitudes `hPlus`, `hCross`. -/
noncomputable def ttWave (hPlus hCross : ℝ) (f : ℝ → ℝ) : MetricPerturbation where
  h x i j :=
    let w := f (x 0 - x 3)
    if i = 1 ∧ j = 1 then hPlus * w
    else if i = 2 ∧ j = 2 then -(hPlus * w)
    else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then hCross * w
    else 0
  symm _ := Matrix.IsSymm.ext fun i j => by fin_cases i <;> fin_cases j <;> simp

/-- A `TT` gravitational wave is trace-free: `η^{ij} h^{TT}_{ij} = 0`. -/
lemma ttWave_trace_zero (hPlus hCross : ℝ) (f : ℝ → ℝ) (x : Fin 4 → ℝ) :
    perturbationTrace ((ttWave hPlus hCross f).h x) = 0 := by
  simp [perturbationTrace, minkowskiTrace, ttWave, Fin.sum_univ_four]

/-- Trace reversal acts trivially on `ttWave`. -/
lemma traceReversed_ttWave (hPlus hCross : ℝ) (f : ℝ → ℝ) (x : Fin 4 → ℝ) :
    (ttWave hPlus hCross f).traceReversed.h x = (ttWave hPlus hCross f).h x := by
  ext i j
  simp [MetricPerturbation.traceReversed, traceReversed, Matrix.of_apply, ttWave_trace_zero]

private lemma pd_1_wave (c : ℝ) (f : ℝ → ℝ) (x : Fin 4 → ℝ) :
    CoordinateCurvature.coordDeriv 1 (fun y => c * f (y 0 - y 3)) x = 0 :=
  CoordinateCurvature.coordDeriv_const_slice 1 (c * f (x 0 - x 3)) (fun _ => by simp)

private lemma pd_2_wave (c : ℝ) (f : ℝ → ℝ) (x : Fin 4 → ℝ) :
    CoordinateCurvature.coordDeriv 2 (fun y => c * f (y 0 - y 3)) x = 0 :=
  CoordinateCurvature.coordDeriv_const_slice 2 (c * f (x 0 - x 3)) (fun _ => by simp)

/-- A `TT` wave automatically satisfies the Lorenz gauge condition `∂^k h^{TT}_{kj} = 0`
for any wave profile `f`. -/
lemma ttWave_lorenz_gauge (hPlus hCross : ℝ) (f : ℝ → ℝ) (x : Fin 4 → ℝ) (j : Fin 4) :
    IsLorenzGauge (ttWave hPlus hCross f) x j := by
  have htr : ∀ y, (ttWave hPlus hCross f).traceReversed.h y = (ttWave hPlus hCross f).h y :=
    traceReversed_ttWave hPlus hCross f
  have hc0 : ∀ μ, CoordinateCurvature.coordDeriv μ (fun _ : Fin 4 → ℝ => (0 : ℝ)) x = 0 :=
    fun μ => CoordinateCurvature.coordDeriv_const μ 0 x
  have h1neg : CoordinateCurvature.coordDeriv 2 (fun y => -(hPlus * f (y 0 - y 3))) x = 0 := by
    have hfun : (fun y : Fin 4 → ℝ => -(hPlus * f (y 0 - y 3)))
        = fun y => (-hPlus) * f (y 0 - y 3) := funext fun y => by ring
    rw [hfun, pd_2_wave]
  simp only [IsLorenzGauge, lorenzDivergence, htr, Fin.sum_univ_four, ]
  fin_cases j <;>
    simp only [ttWave] <;> norm_num
  · simp [hc0]
  · simp [hc0, pd_1_wave, pd_2_wave]
  · simp [hc0, pd_1_wave, h1neg]
  · simp [hc0]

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

end GeneralRelativity.Linearized


