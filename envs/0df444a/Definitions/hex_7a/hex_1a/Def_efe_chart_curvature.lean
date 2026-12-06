-- Prove2me | Definitions.hex_7a.hex_1a.Def_efe_chart_curvature
-- name    : efe_chart_curvature
-- status  : Definition
-- author  : @BishopWolf
-- created : 2026-12-05T17:17:06.141315+00:00
-- url     : https://prove2.me/theorems/7a1a45d1-095d-5b00-a986-b747b500225f
-- title:
--   Chart-level Einstein field equations
-- statement:
--   In a single coordinate chart of a Lorentzian manifold, carrying the metric, its prescribed inverse, the Christoffel symbols, the Riemann, Ricci and Einstein tensors, the covariant derivative and divergence of symmetric 2-tensors, and the field equations G + Lambda*g = kappa*T, together with the conservation law div T = 0 for solutions.

/-
Copyright (c) 2026 Alex Vergara Gil.
Released under Apache 2.0 license as described in the file LICENSE.

# Chart-level Einstein field equations

The target `EinsteinFieldEquations.stress_energy_divergence_free` asks for the
conservation of the stress-energy tensor of a chart-level solution of the field
equations.  Its preamble imports a definition bundle that the platform refuses to
hand over, so this module supplies the same interface from scratch and under a
fresh name.

## i. Overview

Everything is expressed in a single coordinate chart: a spacetime point is a
point of `Fin n → ℝ`, a metric is a matrix-valued field on it, and the inverse
metric is carried as data.  Carrying the inverse as data is what makes the
classical coordinate formulas statable without first proving that the inverse
matrix is differentiable.  `IsChartGeometry` records that the chart is open, that
the metric is symmetric, that the prescribed inverse really inverts it, and that
both are smooth enough for the curvature to exist.

The curvature, the covariant derivative of a `(0, 2)` tensor and the field
equations follow the classical formulas, so the module is a coordinate
re-implementation of the standard interface rather than a new theory.

## ii. Key results

- `coordDeriv` : the coordinate partial derivative, as a directional line
  derivative along a basis vector.
- `christoffel`, `riemann`, `ricciTensor`, `ricciScalar`, `einsteinTensor` : the
  coordinate curvature.
- `covDeriv2`, `covDiv2` : the covariant derivative of a `(0, 2)` tensor and its
  divergence, `(∇·T)_j = ∑ μ ν, g^{μν} ∇_μ T_{νj}`.
- `IsChartGeometry`, `FieldEquations` : the chart data and `G + Λg = κT`.
- `StressEnergyDivergenceFree` : the conclusion of the target.

## iii. Table of contents

- A. Coordinates and rank-two tensors
- B. Coordinate curvature
- C. Covariant derivatives and the field equations

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 3 and Ch. 4.
* S. M. Carroll, *Lecture Notes on General Relativity*, arXiv:gr-qc/9712019, §3.2.
-/

import Mathlib

open scoped Matrix

namespace EinsteinFieldEquations

/-! ## A. Coordinates and rank-two tensors -/

/-- A rank-two covariant tensor in the coordinate basis: a real matrix of
components. -/
abbrev Tensor2 (n : ℕ) : Type := Matrix (Fin n) (Fin n) ℝ

/-- The coordinate partial derivative of a scalar field along the axis `μ`, as the
line derivative in the direction of the basis vector. -/
noncomputable def coordDeriv {n : ℕ} (μ : Fin n) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  lineDeriv ℝ f x (Pi.single μ 1)

/-- A chart geometry: an open set carrying a symmetric metric together with a
prescribed inverse of it, both smooth enough for the curvature to exist. -/
structure IsChartGeometry {n : ℕ} (U : Set (Fin n → ℝ))
    (g ginv : (Fin n → ℝ) → Tensor2 n) : Prop where
  /-- The chart is open. -/
  isOpen : IsOpen U
  /-- The metric components are `C⁴`. -/
  smooth : ∀ a b : Fin n, ContDiffOn ℝ 4 (fun x => g x a b) U
  /-- The inverse metric components are `C⁴`. -/
  smooth_inv : ∀ a b : Fin n, ContDiffOn ℝ 4 (fun x => ginv x a b) U
  /-- The metric is symmetric. -/
  symm : ∀ x ∈ U, ∀ a b : Fin n, g x a b = g x b a
  /-- The metric is invertible. -/
  isUnit_det : ∀ x ∈ U, IsUnit (g x).det
  /-- The prescribed inverse is the matrix inverse of the metric. -/
  inverse : ∀ x ∈ U, ginv x = (g x)⁻¹

/-! ## B. Coordinate curvature -/

/-- Christoffel symbols of the second kind,
`Γ^k_{ij} = ½ g^{kl} (∂_i g_{jl} + ∂_j g_{il} - ∂_l g_{ij})`. -/
noncomputable def christoffel {n : ℕ} (g ginv : (Fin n → ℝ) → Tensor2 n)
    (x : Fin n → ℝ) (k i j : Fin n) : ℝ :=
  (1 / 2) * ∑ l, ginv x k l *
    (coordDeriv i (fun y => g y j l) x + coordDeriv j (fun y => g y i l) x
      - coordDeriv l (fun y => g y i j) x)

/-- The Riemann curvature tensor
`R^ρ_{σμν} = ∂_μ Γ^ρ_{νσ} - ∂_ν Γ^ρ_{μσ} + Γ^ρ_{μλ} Γ^λ_{νσ} - Γ^ρ_{νλ} Γ^λ_{μσ}`. -/
noncomputable def riemann {n : ℕ} (g ginv : (Fin n → ℝ) → Tensor2 n)
    (x : Fin n → ℝ) (ρ σ μ ν : Fin n) : ℝ :=
  coordDeriv μ (fun y => christoffel g ginv y ρ ν σ) x
    - coordDeriv ν (fun y => christoffel g ginv y ρ μ σ) x
    + ∑ l, (christoffel g ginv x ρ μ l * christoffel g ginv x l ν σ
        - christoffel g ginv x ρ ν l * christoffel g ginv x l μ σ)

/-- The Ricci tensor `Ric_{σν} = ∑ ρ, R^ρ_{σρν}`. -/
noncomputable def ricciTensor {n : ℕ} (g ginv : (Fin n → ℝ) → Tensor2 n)
    (x : Fin n → ℝ) (σ ν : Fin n) : ℝ :=
  ∑ ρ, riemann g ginv x ρ σ ρ ν

/-- The scalar curvature `R = ∑ σ ν, g^{σν} Ric_{σν}`. -/
noncomputable def ricciScalar {n : ℕ} (g ginv : (Fin n → ℝ) → Tensor2 n)
    (x : Fin n → ℝ) : ℝ :=
  ∑ σ, ∑ ν, ginv x σ ν * ricciTensor g ginv x σ ν

/-- The Einstein tensor `G_{ij} = Ric_{ij} - ½ R g_{ij}`. -/
noncomputable def einsteinTensor {n : ℕ} (g ginv : (Fin n → ℝ) → Tensor2 n)
    (x : Fin n → ℝ) (i j : Fin n) : ℝ :=
  ricciTensor g ginv x i j - (1 / 2) * ricciScalar g ginv x * g x i j

/-! ## C. Covariant derivatives and the field equations -/

/-- The covariant derivative of a `(0, 2)` tensor field,
`∇_l T_{ij} = ∂_l T_{ij} - Γ^a_{li} T_{aj} - Γ^a_{lj} T_{ia}`. -/
noncomputable def covDeriv2 {n : ℕ} (g ginv T : (Fin n → ℝ) → Tensor2 n)
    (x : Fin n → ℝ) (l i j : Fin n) : ℝ :=
  coordDeriv l (fun y => T y i j) x
    - ∑ a, christoffel g ginv x a l i * T x a j
    - ∑ a, christoffel g ginv x a l j * T x i a

/-- The covariant derivative of a `(2, 0)` tensor field,
`∇_l T^{ij} = ∂_l T^{ij} + Γ^i_{la} T^{aj} + Γ^j_{la} T^{ia}`. -/
noncomputable def covDeriv2Up {n : ℕ} (g ginv T : (Fin n → ℝ) → Tensor2 n)
    (x : Fin n → ℝ) (l i j : Fin n) : ℝ :=
  coordDeriv l (fun y => T y i j) x
    + ∑ a, christoffel g ginv x i l a * T x a j
    + ∑ a, christoffel g ginv x j l a * T x i a

/-- The covariant derivative of the `(1, 3)` Riemann tensor,
`∇_l R^ρ_{σμν} = ∂_l R^ρ_{σμν} + Γ^ρ_{la} R^a_{σμν} - Γ^a_{lσ} R^ρ_{aμν}
- Γ^a_{lμ} R^ρ_{σaν} - Γ^a_{lν} R^ρ_{σμa}`. -/
noncomputable def covDerivRiemann {n : ℕ} (g ginv : (Fin n → ℝ) → Tensor2 n)
    (x : Fin n → ℝ) (l ρ σ μ ν : Fin n) : ℝ :=
  coordDeriv l (fun y => riemann g ginv y ρ σ μ ν) x
    + ∑ a, christoffel g ginv x ρ l a * riemann g ginv x a σ μ ν
    - ∑ a, christoffel g ginv x a l σ * riemann g ginv x ρ a μ ν
    - ∑ a, christoffel g ginv x a l μ * riemann g ginv x ρ σ a ν
    - ∑ a, christoffel g ginv x a l ν * riemann g ginv x ρ σ μ a

/-- The covariant divergence of a `(0, 2)` tensor field,
`(∇·T)_j = ∑ μ ν, g^{μν} ∇_μ T_{νj}`. -/
noncomputable def covDiv2 {n : ℕ} (g ginv T : (Fin n → ℝ) → Tensor2 n)
    (x : Fin n → ℝ) (j : Fin n) : ℝ :=
  ∑ μ, ∑ ν, ginv x μ ν * covDeriv2 g ginv T x μ ν j

/-- The Einstein field equations with cosmological constant: `G_{ab} + Λ g_{ab} = κ T_{ab}`
at every point of the chart. -/
def FieldEquations {n : ℕ} (g ginv T : (Fin n → ℝ) → Tensor2 n) (Λ κ : ℝ)
    (U : Set (Fin n → ℝ)) : Prop :=
  ∀ x ∈ U, ∀ a b : Fin n, einsteinTensor g ginv x a b + Λ * g x a b = κ * T x a b

/-- The conclusion of the target: the covariant divergence of the stress-energy
tensor vanishes at every point of the chart. -/
def StressEnergyDivergenceFree {n : ℕ} (g ginv T : (Fin n → ℝ) → Tensor2 n)
    (U : Set (Fin n → ℝ)) : Prop :=
  ∀ x ∈ U, ∀ j : Fin n, covDiv2 g ginv T x j = 0

end EinsteinFieldEquations


