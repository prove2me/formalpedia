-- Prove2me | Definitions.hex_5c.hex_4b.Def_PhyslibSphericalKretschmann
-- name    : PhyslibSphericalKretschmann
-- status  : Definition
-- author  : @BishopWolf
-- created : 2026-12-10T17:31:47.951479+00:00
-- url     : https://prove2.me/theorems/5c4b5d23-e29f-54b6-83d7-99b6b8ed5e6f
-- title:
--   PhysLib static spherical chart and its Kretschmann scalar
-- statement:
--   The coordinate chart of a static spherically symmetric metric, `ds² = -f(r) dt² + f(r)⁻¹ dr² + r² dθ² + r² sin²θ dφ²`, and its coordinate curvature up to the Kretschmann scalar. A chart point carries `1 + d` coordinate functions with the time coordinate in the single slot `Sum.inl` and the spatial coordinates in `Sum.inr`; the coordinate partial derivative `∂_ μ` is the directional derivative along the corresponding coordinate direction. The file defines the profile `f(r)`, the radius and polar coordinates, the covariant and contravariant components of the chart, the regular chart where `r ≠ 0`, `f(r) ≠ 0` and `sin θ ≠ 0`, the metric packaged as a coordinate metric, the Levi-Civita symbols, the mixed and covariant Riemann components, the Ricci components and scalar, and the Kretschmann scalar `K = R_{ρσμν} R^{ρσμν}`.
-- source:
--   Wald, General Relativity (1984), Ch. 3 (Sec. 3.2); Misner, Thorne and Wheeler, Gravitation (1973), Ch. 13 (Sec. 13.5); source files `Relativity/General/Metrics/Spherical/{Basic,Kretschmann}.lean` of the `spherical-metric-final` branch of Physlib (commit 2753016b)

/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/

import Mathlib

/-!

# The static spherical chart and its coordinate curvature

The chart data of a static spherically symmetric line element, the coordinate metric interface it is
packaged into, and the coordinate curvature operators up to the Kretschmann scalar.

## i. Overview

A static spherically symmetric metric in the chart `(t, r, θ, φ)` is determined by a single radial
profile `f(r)`:

`ds² = -f(r) dt² + f(r)⁻¹ dr² + r² dθ² + r² sin²θ dφ²`.

A chart point carries `1 + d` coordinate functions, so the four coordinates of this chart are the
point `x` evaluated at `Sum.inl 0` (time), `Sum.inr 0` (radius `r`), `Sum.inr 1` (polar angle `θ`)
and `Sum.inr 2` (azimuth `φ`). The covariant components `g_{μν}` and the contravariant components
`g^{μν}` are diagonal, and they are mutual inverses on the regular chart, where the radius, the
profile and the sine of the polar angle are all nonzero.

The coordinate calculus that the curvature needs is the partial derivative `∂_ μ` along a coordinate
direction, the Levi-Civita symbols `Γ^k_{ij}` built from it, the mixed Riemann components
`R^ρ_{σμν}`, their covariant lowering `R_{ρσμν}`, the Ricci components and scalar, and the fully
contracted square `K = R_{ρσμν} R^{ρσμν}`.

## ii. Key results

- `GeneralRelativity.SpaceTime` : the chart point type, `1 + d` coordinate functions.
- `GeneralRelativity.SpaceTime.deriv` (`∂_ μ`) : the coordinate partial derivative.
- `GeneralRelativity.Metrics.Spherical.StaticSphericalMetric` : the chart data `f(r)`.
- `GeneralRelativity.Metrics.Spherical.gComp`, `ginvComp`, `regular` : the components and the
  regular chart.
- `GeneralRelativity.CoordinateMetric` : the metric interface and its `christoffel`, `riemannComp`,
  `covariantRiemannComp`, `ricciComp`, `ricciScalar` and `kretschmann` operators.

## iii. Table of contents

- A. Chart points and coordinate derivatives
- B. The static spherical chart
- C. The coordinate metric and its curvature

## iv. References

* R. M. Wald, *General Relativity* (1984), Ch. 2 and Ch. 3 (Sec. 3.2). [ref: wald_1984_general_relativity]
* C. W. Misner, K. S. Thorne, and J. A. Wheeler, *Gravitation* (1973), Ch. 13 (Sec. 13.5).
  [ref: mtw_1973_gravitation]

-/

open scoped Matrix

namespace GeneralRelativity

/-! ## A. Chart points and coordinate derivatives -/

/-- A point of a chart of a `(1 + d)`-dimensional spacetime: its `1 + d` coordinate functions,
with the time coordinate in the single slot `Sum.inl` and the spatial coordinates in `Sum.inr`. -/
abbrev SpaceTime (d : ℕ := 3) := (Fin 1 ⊕ Fin d) → ℝ

namespace SpaceTime

/-- The coordinate partial derivative along the `μ`-th coordinate direction: the directional
derivative of a scalar field along the corresponding coordinate basis vector. -/
noncomputable def deriv {d : ℕ} (μ : Fin 1 ⊕ Fin d) (f : SpaceTime d → ℝ) : SpaceTime d → ℝ :=
  fun y => fderiv ℝ f y (Pi.single μ 1)

@[inherit_doc deriv]
scoped notation "∂_" => deriv

/-- Two scalar fields that agree in a neighborhood of a chart point have equal coordinate partial
derivatives there. -/
lemma deriv_congr_nhds {d : ℕ} (μ : Fin 1 ⊕ Fin d) {f g : SpaceTime d → ℝ}
    {x : SpaceTime d} (hfg : f =ᶠ[nhds x] g) : ∂_ μ f x = ∂_ μ g x := by
  rw [deriv, deriv, hfg.fderiv_eq]

/-- The coordinate partial derivative of a constant scalar field vanishes. -/
@[simp]
lemma deriv_const_at {d : ℕ} (μ : Fin 1 ⊕ Fin d) (c : ℝ) (x : SpaceTime d) :
    ∂_ μ (fun _ : SpaceTime d => c) x = 0 := by
  simp [deriv]

/-- Pointwise additivity of the coordinate partial derivative on differentiable scalar fields. -/
lemma deriv_add_at {d : ℕ} (μ : Fin 1 ⊕ Fin d) {f g : SpaceTime d → ℝ} {x : SpaceTime d}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    ∂_ μ (fun y => f y + g y) x = ∂_ μ f x + ∂_ μ g x := by
  simp only [deriv, fderiv_fun_add hf hg, add_apply]

/-- Pointwise Leibniz rule for the coordinate partial derivative on differentiable scalar
fields. -/
lemma deriv_mul_at {d : ℕ} (μ : Fin 1 ⊕ Fin d) {f g : SpaceTime d → ℝ} {x : SpaceTime d}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    ∂_ μ (fun y => f y * g y) x = ∂_ μ f x * g x + f x * ∂_ μ g x := by
  simp only [deriv, fderiv_fun_mul hf hg, add_apply, smul_apply, smul_eq_mul]
  ring

/-- Pointwise difference rule for the coordinate partial derivative on differentiable scalar
fields. -/
lemma deriv_sub_at {d : ℕ} (μ : Fin 1 ⊕ Fin d) {f g : SpaceTime d → ℝ} {x : SpaceTime d}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    ∂_ μ (fun y => f y - g y) x = ∂_ μ f x - ∂_ μ g x := by
  simp only [deriv, fderiv_fun_sub hf hg, sub_apply]

/-- Pointwise negation rule for the coordinate partial derivative of a scalar field. -/
lemma deriv_neg_at {d : ℕ} (μ : Fin 1 ⊕ Fin d) (f : SpaceTime d → ℝ) (x : SpaceTime d) :
    ∂_ μ (fun y => -f y) x = -∂_ μ f x := by
  simp only [deriv, fderiv_fun_neg, neg_apply]

/-- Pointwise linearity of the coordinate partial derivative over finite sums of differentiable
scalar fields. -/
lemma deriv_sum_at {d : ℕ} {ι : Type*} [Fintype ι] (μ : Fin 1 ⊕ Fin d)
    (F : ι → SpaceTime d → ℝ) {x : SpaceTime d}
    (hF : ∀ i, DifferentiableAt ℝ (F i) x) :
    ∂_ μ (fun y => ∑ i, F i y) x = ∑ i, ∂_ μ (F i) x := by
  simp only [deriv, fderiv_fun_sum (fun i _ => hF i), sum_apply]

/-- Pointwise scaling by a constant of the coordinate partial derivative. -/
lemma deriv_const_mul_at {d : ℕ} (μ : Fin 1 ⊕ Fin d) (c : ℝ) {f : SpaceTime d → ℝ}
    {x : SpaceTime d} (hf : DifferentiableAt ℝ f x) :
    ∂_ μ (fun y => c * f y) x = c * ∂_ μ f x := by
  simp only [deriv, fderiv_const_mul hf]
  rfl

/-- A coordinate function differentiates to the Kronecker delta in its own slot. -/
lemma deriv_apply_self {d : ℕ} (ν μ : Fin 1 ⊕ Fin d) (x : SpaceTime d) :
    ∂_ μ (fun y : SpaceTime d => y ν) x = if μ = ν then 1 else 0 := by
  have h : HasFDerivAt (fun y : SpaceTime d => y ν) (ContinuousLinearMap.proj ν) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) ν).hasFDerivAt
  have hval : (Pi.single μ (1 : ℝ) : SpaceTime d) ν = if μ = ν then 1 else 0 := by
    by_cases hμν : μ = ν
    · subst hμν
      simp
    · simp [hμν, Ne.symm hμν]
  rw [deriv, h.fderiv]
  exact hval

/-- Chain rule along a single coordinate: if `φ` has derivative `φ'` at `x ν`, then the coordinate
partial derivative of `φ ∘ x_ν` is `φ'` in the slot `ν` and vanishes elsewhere. -/
lemma deriv_comp_coord {d : ℕ} (φ : ℝ → ℝ) (φ' : ℝ) (ν : Fin 1 ⊕ Fin d) (x : SpaceTime d)
    (hφ : HasDerivAt φ φ' (x ν)) (μ : Fin 1 ⊕ Fin d) :
    ∂_ μ (fun y : SpaceTime d => φ (y ν)) x = φ' * (if μ = ν then 1 else 0) := by
  have hcoord : HasFDerivAt (fun y : SpaceTime d => y ν) (ContinuousLinearMap.proj ν) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) ν).hasFDerivAt
  have h : HasFDerivAt (fun y : SpaceTime d => φ (y ν))
      ((ContinuousLinearMap.toSpanSingleton ℝ φ').comp (ContinuousLinearMap.proj ν)) x :=
    hφ.hasFDerivAt.comp x hcoord
  have hval : (Pi.single μ (1 : ℝ) : SpaceTime d) ν = if μ = ν then 1 else 0 := by
    by_cases hμν : μ = ν
    · subst hμν
      simp
    · simp [hμν, Ne.symm hμν]
  rw [deriv, h.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    ContinuousLinearMap.proj_apply, hval, smul_eq_mul]
  ring

end SpaceTime

/-! ## B. The static spherical chart -/

namespace Metrics.Spherical

open SpaceTime

/-- A static spherically symmetric four-dimensional metric determined by a single radial profile
`f(r)`: the ansatz `g_tt = -f(r)`, `g_rr = f(r)⁻¹`, `g_{θθ} = r²`, `g_{φφ} = r² sin²θ`. -/
structure StaticSphericalMetric where
  /-- The radial profile `f(r)` entering `g_tt = -f(r)` and `g_rr = f(r)⁻¹`. -/
  metricFn : ℝ → ℝ

/-- The radial coordinate `r` of a chart point. -/
noncomputable def radius (x : SpaceTime 3) : ℝ := x (Sum.inr 0)

/-- The polar angle `θ` of a chart point. -/
noncomputable def polar (x : SpaceTime 3) : ℝ := x (Sum.inr 1)

/-- The spatial diagonal entries `(f(r)⁻¹, r², r² sin²θ)` of the covariant metric. -/
noncomputable def spatialDiag (S : StaticSphericalMetric) (x : SpaceTime 3) : Fin 3 → ℝ :=
  ![(S.metricFn (radius x))⁻¹, (radius x) ^ 2, (radius x) ^ 2 * Real.sin (polar x) ^ 2]

/-- The spatial diagonal entries `(f(r), r⁻², (r sin θ)⁻²)` of the inverse metric. -/
noncomputable def spatialDiagInv (S : StaticSphericalMetric) (x : SpaceTime 3) : Fin 3 → ℝ :=
  ![S.metricFn (radius x), ((radius x) ^ 2)⁻¹, ((radius x) ^ 2 * Real.sin (polar x) ^ 2)⁻¹]

/-- The covariant metric component `g_{μν}` of the ansatz `diag(-f(r), f(r)⁻¹, r², r² sin²θ)`. -/
noncomputable def gComp (S : StaticSphericalMetric) (x : SpaceTime 3)
    (μ ν : Fin 1 ⊕ Fin 3) : ℝ :=
  if μ = ν then Sum.elim (fun _ => -(S.metricFn (radius x))) (fun i => spatialDiag S x i) μ
  else 0

/-- The contravariant metric component `g^{μν}` of the inverse ansatz
`diag(-f(r)⁻¹, f(r), r⁻², r⁻² sin⁻²θ)`. -/
noncomputable def ginvComp (S : StaticSphericalMetric) (x : SpaceTime 3)
    (μ ν : Fin 1 ⊕ Fin 3) : ℝ :=
  if μ = ν then
    Sum.elim (fun _ => -(S.metricFn (radius x))⁻¹) (fun i => spatialDiagInv S x i) μ
  else 0

/-- The regular chart of a static spherically symmetric metric: `r ≠ 0`, `f(r) ≠ 0` and
`sin θ ≠ 0`, where both the metric and its inverse are defined and nondegenerate. -/
def regular (S : StaticSphericalMetric) : Set (SpaceTime 3) :=
  {x | radius x ≠ 0 ∧ S.metricFn (radius x) ≠ 0 ∧ Real.sin (polar x) ≠ 0}

/-- The chart of regular points is open: regularity persists on a neighborhood. -/
lemma eventually_regular (S : StaticSphericalMetric) {x : SpaceTime 3} (hx : x ∈ regular S)
    (hcont : ContinuousAt S.metricFn (radius x)) :
    ∀ᶠ y in nhds x, y ∈ regular S := by
  have hr : ContinuousAt (fun y : SpaceTime 3 => radius y) x :=
    (continuous_apply (Sum.inr 0)).continuousAt
  have hp : ContinuousAt (fun y : SpaceTime 3 => polar y) x :=
    (continuous_apply (Sum.inr 1)).continuousAt
  filter_upwards [hr.eventually_ne hx.1, (hcont.comp hr).eventually_ne hx.2.1,
    (Real.continuous_sin.continuousAt.comp hp).eventually_ne hx.2.2] with y h1 h2 h3
  exact ⟨h1, h2, h3⟩

@[simp]
lemma gComp_tt (S : StaticSphericalMetric) (x : SpaceTime 3) (i : Fin 1) :
    gComp S x (Sum.inl i) (Sum.inl i) = -(S.metricFn (radius x)) := by
  simp [gComp]

@[simp]
lemma gComp_rr (S : StaticSphericalMetric) (x : SpaceTime 3) :
    gComp S x (Sum.inr 0) (Sum.inr 0) = (S.metricFn (radius x))⁻¹ := by
  simp [gComp, spatialDiag]

@[simp]
lemma gComp_thetatheta (S : StaticSphericalMetric) (x : SpaceTime 3) :
    gComp S x (Sum.inr 1) (Sum.inr 1) = (radius x) ^ 2 := by
  simp [gComp, spatialDiag]

@[simp]
lemma gComp_phiphi (S : StaticSphericalMetric) (x : SpaceTime 3) :
    gComp S x (Sum.inr 2) (Sum.inr 2) =
      (radius x) ^ 2 * Real.sin (polar x) ^ 2 := by
  simp [gComp, spatialDiag]

@[simp]
lemma ginvComp_tt (S : StaticSphericalMetric) (x : SpaceTime 3) (i : Fin 1) :
    ginvComp S x (Sum.inl i) (Sum.inl i) = -(S.metricFn (radius x))⁻¹ := by
  simp [ginvComp]

@[simp]
lemma ginvComp_rr (S : StaticSphericalMetric) (x : SpaceTime 3) :
    ginvComp S x (Sum.inr 0) (Sum.inr 0) = S.metricFn (radius x) := by
  simp [ginvComp, spatialDiagInv]

@[simp]
lemma ginvComp_thetatheta (S : StaticSphericalMetric) (x : SpaceTime 3) :
    ginvComp S x (Sum.inr 1) (Sum.inr 1) = ((radius x) ^ 2)⁻¹ := by
  simp [ginvComp, spatialDiagInv]

@[simp]
lemma ginvComp_phiphi (S : StaticSphericalMetric) (x : SpaceTime 3) :
    ginvComp S x (Sum.inr 2) (Sum.inr 2) =
      ((radius x) ^ 2 * Real.sin (polar x) ^ 2)⁻¹ := by
  simp [ginvComp, spatialDiagInv]

/-- The off-diagonal metric components vanish, so the metric is diagonal. -/
@[simp]
lemma gComp_off (S : StaticSphericalMetric) (x : SpaceTime 3) {μ ν : Fin 1 ⊕ Fin 3}
    (h : μ ≠ ν) : gComp S x μ ν = 0 := by
  simp [gComp, h]

/-- The off-diagonal inverse metric components vanish, so the inverse metric is diagonal. -/
@[simp]
lemma ginvComp_off (S : StaticSphericalMetric) (x : SpaceTime 3) {μ ν : Fin 1 ⊕ Fin 3}
    (h : μ ≠ ν) : ginvComp S x μ ν = 0 := by
  simp [ginvComp, h]

/-- The covariant metric components are symmetric, `g_{μν} = g_{νμ}`. -/
lemma gComp_symm (S : StaticSphericalMetric) (x : SpaceTime 3) (μ ν : Fin 1 ⊕ Fin 3) :
    gComp S x μ ν = gComp S x ν μ := by
  by_cases h : μ = ν
  · rw [h]
  · rw [gComp_off S x h, gComp_off S x (Ne.symm h)]

end Metrics.Spherical

/-! ## C. The coordinate metric and its curvature -/

open SpaceTime

/-- A coordinate metric on a chart: the covariant components `g_{μν}`, the contravariant
components `g^{μν}` of the inverse, the regular coordinate domain, and the symmetry of the
covariant components. -/
structure CoordinateMetric (d : ℕ) where
  /-- The covariant metric components `g_{μν}` at a chart point. -/
  gComp : SpaceTime d → (Fin 1 ⊕ Fin d) → (Fin 1 ⊕ Fin d) → ℝ
  /-- The contravariant inverse metric components `g^{μν}` at a chart point. -/
  ginvComp : SpaceTime d → (Fin 1 ⊕ Fin d) → (Fin 1 ⊕ Fin d) → ℝ
  /-- The regular coordinate domain on which the metric is nondegenerate. -/
  domain : Set (SpaceTime d)
  /-- Symmetry of the covariant components, `g_{μν} = g_{νμ}`. -/
  gComp_symm : ∀ x μ ν, gComp x μ ν = gComp x ν μ

namespace CoordinateMetric

/-- The Levi-Civita symbols of a coordinate metric,
`Γ^k_{ij} = (1/2) g^{kl} (∂_i g_{jl} + ∂_j g_{il} - ∂_l g_{ij})`. -/
noncomputable def christoffel {d : ℕ} (C : CoordinateMetric d)
    (x : SpaceTime d) (k i j : Fin 1 ⊕ Fin d) : ℝ :=
  (1 / 2) * ∑ l, C.ginvComp x k l *
    (∂_ i (fun y => C.gComp y j l) x + ∂_ j (fun y => C.gComp y i l) x
      - ∂_ l (fun y => C.gComp y i j) x)

/-- The Levi-Civita symbols written out:
`Γ^k_{ij} = (1/2) g^{kl} (∂_i g_{jl} + ∂_j g_{il} - ∂_l g_{ij})`. -/
lemma christoffel_formula {d : ℕ} (C : CoordinateMetric d)
    (x : SpaceTime d) (k i j : Fin 1 ⊕ Fin d) :
    C.christoffel x k i j =
      (1 / 2) * ∑ l, C.ginvComp x k l *
        (∂_ i (fun y => C.gComp y j l) x + ∂_ j (fun y => C.gComp y i l) x
          - ∂_ l (fun y => C.gComp y i j) x) :=
  rfl

/-- When the `k`-th row of the inverse metric has only its diagonal entry, the contraction in the
symbols keeps the single term `l = k`. -/
lemma christoffel_diag {d : ℕ} (C : CoordinateMetric d) (x : SpaceTime d)
    (k i j : Fin 1 ⊕ Fin d) (hdiag : ∀ l : Fin 1 ⊕ Fin d, l ≠ k → C.ginvComp x k l = 0) :
    C.christoffel x k i j =
      (1 / 2) * (C.ginvComp x k k *
        (∂_ i (fun y => C.gComp y j k) x + ∂_ j (fun y => C.gComp y i k) x
          - ∂_ k (fun y => C.gComp y i j) x)) := by
  rw [christoffel_formula]
  rw [Finset.sum_eq_single k (fun l _ hl => by simp [hdiag l hl]) (by simp)]

/-- The mixed Riemann components of a coordinate metric,
`R^ρ_{σμν} = ∂_μ Γ^ρ_{νσ} - ∂_ν Γ^ρ_{μσ} + Γ^ρ_{μλ} Γ^λ_{νσ} - Γ^ρ_{νλ} Γ^λ_{μσ}`. -/
noncomputable def riemannComp {d : ℕ} (C : CoordinateMetric d)
    (x : SpaceTime d) (ρ σ μ ν : Fin 1 ⊕ Fin d) : ℝ :=
  ∂_ μ (fun y => C.christoffel y ρ ν σ) x
    - ∂_ ν (fun y => C.christoffel y ρ μ σ) x
    + ∑ l, (C.christoffel x ρ μ l * C.christoffel x l ν σ
          - C.christoffel x ρ ν l * C.christoffel x l μ σ)

/-- The Riemann components written out in the symbols and their derivatives. -/
lemma riemannComp_formula {d : ℕ} (C : CoordinateMetric d)
    (x : SpaceTime d) (ρ σ μ ν : Fin 1 ⊕ Fin d) :
    C.riemannComp x ρ σ μ ν =
      ∂_ μ (fun y => C.christoffel y ρ ν σ) x
        - ∂_ ν (fun y => C.christoffel y ρ μ σ) x
        + ∑ l, (C.christoffel x ρ μ l * C.christoffel x l ν σ
              - C.christoffel x ρ ν l * C.christoffel x l μ σ) :=
  rfl

/-- Antisymmetry of the Riemann components in their last pair of indices,
`R^ρ_{σμν} = -R^ρ_{σνμ}`. -/
lemma riemannComp_skew_last {d : ℕ} (C : CoordinateMetric d) (x : SpaceTime d)
    (ρ σ μ ν : Fin 1 ⊕ Fin d) :
    C.riemannComp x ρ σ μ ν = -C.riemannComp x ρ σ ν μ := by
  rw [riemannComp_formula, riemannComp_formula]
  have hsum : (∑ l, (C.christoffel x ρ ν l * C.christoffel x l μ σ
        - C.christoffel x ρ μ l * C.christoffel x l ν σ))
      = -∑ l, (C.christoffel x ρ μ l * C.christoffel x l ν σ
        - C.christoffel x ρ ν l * C.christoffel x l μ σ) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [hsum]
  ring

/-- The covariant Riemann components obtained by lowering the first index,
`R_{ρσμν} = ∑ a, g_{ρa} R^a_{σμν}`. -/
noncomputable def covariantRiemannComp {d : ℕ} (C : CoordinateMetric d)
    (x : SpaceTime d) (ρ σ μ ν : Fin 1 ⊕ Fin d) : ℝ :=
  ∑ a, C.gComp x ρ a * C.riemannComp x a σ μ ν

/-- The covariant Riemann components written out as the lowering sum. -/
lemma covariantRiemannComp_formula {d : ℕ} (C : CoordinateMetric d)
    (x : SpaceTime d) (ρ σ μ ν : Fin 1 ⊕ Fin d) :
    C.covariantRiemannComp x ρ σ μ ν = ∑ a, C.gComp x ρ a * C.riemannComp x a σ μ ν :=
  rfl

/-- The mixed Ricci components of a coordinate metric, `Ric_{σν} = ∑ ρ, R^ρ_{σρν}`. -/
noncomputable def ricciComp {d : ℕ} (C : CoordinateMetric d)
    (x : SpaceTime d) (σ ν : Fin 1 ⊕ Fin d) : ℝ :=
  ∑ ρ, C.riemannComp x ρ σ ρ ν

/-- The mixed Ricci components written out in the symbols and their derivatives. -/
lemma ricciComp_formula {d : ℕ} (C : CoordinateMetric d) (x : SpaceTime d)
    (σ ν : Fin 1 ⊕ Fin d) :
    C.ricciComp x σ ν =
      ∑ ρ, (∂_ ρ (fun y => C.christoffel y ρ ν σ) x
        - ∂_ ν (fun y => C.christoffel y ρ ρ σ) x
        + ∑ l, (C.christoffel x ρ ρ l * C.christoffel x l ν σ
              - C.christoffel x ρ ν l * C.christoffel x l ρ σ)) := by
  simp [ricciComp, riemannComp]

/-- The Ricci scalar, `R = ∑ σ ν, g^{σν} Ric_{σν}`. -/
noncomputable def ricciScalar {d : ℕ} (C : CoordinateMetric d) (x : SpaceTime d) : ℝ :=
  ∑ σ, ∑ ν, C.ginvComp x σ ν * C.ricciComp x σ ν

/-- The Ricci scalar as the trace of the Ricci components against the inverse metric. -/
lemma ricciScalar_def {d : ℕ} (C : CoordinateMetric d) (x : SpaceTime d) :
    C.ricciScalar x = ∑ σ, ∑ ν, C.ginvComp x σ ν * C.ricciComp x σ ν :=
  rfl

/-- For a diagonal inverse metric the Ricci scalar keeps only the diagonal terms,
`R = ∑ σ, g^{σσ} Ric_{σσ}`. -/
lemma ricciScalar_eq_diag {d : ℕ} (C : CoordinateMetric d) (x : SpaceTime d)
    (hdiag : ∀ k l, k ≠ l → C.ginvComp x k l = 0) :
    C.ricciScalar x = ∑ σ, C.ginvComp x σ σ * C.ricciComp x σ σ := by
  simp only [ricciScalar_def]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_eq_single σ]
  · intro ν _ hνσ
    rw [hdiag σ ν hνσ.symm, zero_mul]
  · intro hσ
    exact absurd (Finset.mem_univ _) hσ

/-- The Kretschmann scalar of a coordinate metric, `K = ∑ ρ σ μ ν, R_{ρσμν} R^{ρσμν}`, the fully
contracted square of the covariant Riemann components against the inverse metric. -/
noncomputable def kretschmann {d : ℕ} (C : CoordinateMetric d) (x : SpaceTime d) : ℝ :=
  ∑ ρ : Fin 1 ⊕ Fin d, ∑ σ : Fin 1 ⊕ Fin d, ∑ μ : Fin 1 ⊕ Fin d, ∑ ν : Fin 1 ⊕ Fin d,
    C.covariantRiemannComp x ρ σ μ ν *
      ∑ α : Fin 1 ⊕ Fin d, ∑ β : Fin 1 ⊕ Fin d, ∑ γ : Fin 1 ⊕ Fin d, ∑ δ : Fin 1 ⊕ Fin d,
        C.ginvComp x ρ α * C.ginvComp x σ β * C.ginvComp x μ γ * C.ginvComp x ν δ *
          C.covariantRiemannComp x α β γ δ

/-- The Kretschmann scalar written out as the contraction of the covariant Riemann components with
the inverse metric. -/
lemma kretschmann_def {d : ℕ} (C : CoordinateMetric d) (x : SpaceTime d) :
    C.kretschmann x =
      ∑ ρ : Fin 1 ⊕ Fin d, ∑ σ : Fin 1 ⊕ Fin d, ∑ μ : Fin 1 ⊕ Fin d, ∑ ν : Fin 1 ⊕ Fin d,
        C.covariantRiemannComp x ρ σ μ ν *
          ∑ α : Fin 1 ⊕ Fin d, ∑ β : Fin 1 ⊕ Fin d, ∑ γ : Fin 1 ⊕ Fin d, ∑ δ : Fin 1 ⊕ Fin d,
            C.ginvComp x ρ α * C.ginvComp x σ β * C.ginvComp x μ γ * C.ginvComp x ν δ *
              C.covariantRiemannComp x α β γ δ :=
  rfl

/-- A coordinate metric built from component functions on a chart: the symmetry of the covariant
components and their contraction against the prescribed inverse on the domain are the data; the
contraction hypothesis is carried for compatibility with the metric interface and is not used by
the components. -/
noncomputable def ofComponents {d : ℕ}
    (g ginv : SpaceTime d → (Fin 1 ⊕ Fin d) → (Fin 1 ⊕ Fin d) → ℝ) (domain : Set (SpaceTime d))
    (hg : ∀ x μ ν, g x μ ν = g x ν μ)
    (_hinv : ∀ x ∈ domain, ∀ μ ν, ∑ ρ : Fin 1 ⊕ Fin d, g x μ ρ * ginv x ρ ν =
      if μ = ν then 1 else 0) :
    CoordinateMetric d where
  gComp := g
  ginvComp := ginv
  domain := domain
  gComp_symm := hg

/-- The covariant components of `ofComponents` are the prescribed `g_{μν}`. -/
lemma ofComponents_gComp {d : ℕ}
    {g ginv : SpaceTime d → (Fin 1 ⊕ Fin d) → (Fin 1 ⊕ Fin d) → ℝ} {domain : Set (SpaceTime d)}
    {hg : ∀ x μ ν, g x μ ν = g x ν μ}
    {hinv : ∀ x ∈ domain, ∀ μ ν, ∑ ρ : Fin 1 ⊕ Fin d, g x μ ρ * ginv x ρ ν =
      if μ = ν then 1 else 0}
    (x : SpaceTime d) (μ ν : Fin 1 ⊕ Fin d) :
    (ofComponents g ginv domain hg hinv).gComp x μ ν = g x μ ν :=
  rfl

/-- The contravariant components of `ofComponents` are the prescribed `g^{μν}`. -/
lemma ofComponents_ginvComp {d : ℕ}
    {g ginv : SpaceTime d → (Fin 1 ⊕ Fin d) → (Fin 1 ⊕ Fin d) → ℝ} {domain : Set (SpaceTime d)}
    {hg : ∀ x μ ν, g x μ ν = g x ν μ}
    {hinv : ∀ x ∈ domain, ∀ μ ν, ∑ ρ : Fin 1 ⊕ Fin d, g x μ ρ * ginv x ρ ν =
      if μ = ν then 1 else 0}
    (x : SpaceTime d) (μ ν : Fin 1 ⊕ Fin d) :
    (ofComponents g ginv domain hg hinv).ginvComp x μ ν = ginv x μ ν :=
  rfl

end CoordinateMetric

/-! ## D. The chart as a coordinate metric, and its Kretschmann scalar -/

namespace Metrics.Spherical

open SpaceTime

/-- On the regular chart the metric and its inverse contract to the Kronecker delta,
`∑ ρ, g_{μρ} g^{ρν} = δ_μ^ν`. -/
lemma sum_gComp_mul_ginvComp (S : StaticSphericalMetric) (x : SpaceTime 3)
    (hx : x ∈ regular S) (μ ν : Fin 1 ⊕ Fin 3) :
    (∑ ρ : Fin 1 ⊕ Fin 3, gComp S x μ ρ * ginvComp S x ρ ν) =
      if μ = ν then 1 else 0 := by
  by_cases h : μ = ν
  · subst h
    have hif : (if μ = μ then (1 : ℝ) else 0) = 1 := by simp
    rw [hif, Finset.sum_eq_single μ]
    · rcases μ with i | i
      · simp only [gComp_tt, ginvComp_tt]
        field_simp [hx.2.1]
      · fin_cases i
        · show gComp S x (Sum.inr 0) (Sum.inr 0) * ginvComp S x (Sum.inr 0) (Sum.inr 0) = 1
          rw [gComp_rr, ginvComp_rr]
          field_simp [hx.2.1]
        · show gComp S x (Sum.inr 1) (Sum.inr 1) * ginvComp S x (Sum.inr 1) (Sum.inr 1) = 1
          rw [gComp_thetatheta, ginvComp_thetatheta]
          field_simp [hx.1]
        · show gComp S x (Sum.inr 2) (Sum.inr 2) * ginvComp S x (Sum.inr 2) (Sum.inr 2) = 1
          rw [gComp_phiphi, ginvComp_phiphi]
          field_simp [hx.1, hx.2.2]
    · intro b _ hb
      rw [gComp_off S x (fun hh => hb hh.symm), zero_mul]
    · intro hmem
      simp at hmem
  · have hif : (if μ = ν then (1 : ℝ) else 0) = 0 := by simp [h]
    rw [hif, Finset.sum_eq_zero]
    intro ρ _
    by_cases h1 : μ = ρ
    · subst h1
      rw [ginvComp_off S x h, mul_zero]
    · rw [gComp_off S x h1, zero_mul]

/-- The static spherically symmetric metric as a coordinate metric on its regular chart. -/
noncomputable def toCoordinateMetric (S : StaticSphericalMetric) : CoordinateMetric 3 :=
  CoordinateMetric.ofComponents (gComp S) (ginvComp S) (regular S)
    (fun x μ ν => gComp_symm S x μ ν) (fun x hx μ ν => sum_gComp_mul_ginvComp S x hx μ ν)

/-- The regular chart of the packaged coordinate metric is `regular S`. -/
@[simp]
lemma toCoordinateMetric_domain (S : StaticSphericalMetric) :
    (toCoordinateMetric S).domain = regular S := rfl

/-- The covariant components of the packaged coordinate metric are `gComp S`. -/
@[simp]
lemma toCoordinateMetric_gComp (S : StaticSphericalMetric) (x : SpaceTime 3)
    (μ ν : Fin 1 ⊕ Fin 3) : (toCoordinateMetric S).gComp x μ ν = gComp S x μ ν :=
  CoordinateMetric.ofComponents_gComp x μ ν

/-- The contravariant components of the packaged coordinate metric are `ginvComp S`. -/
@[simp]
lemma toCoordinateMetric_ginvComp (S : StaticSphericalMetric) (x : SpaceTime 3)
    (μ ν : Fin 1 ⊕ Fin 3) : (toCoordinateMetric S).ginvComp x μ ν = ginvComp S x μ ν :=
  CoordinateMetric.ofComponents_ginvComp x μ ν

/-- The Kretschmann scalar of the chart: the fully contracted square of the covariant Riemann
components, `K = R_{ρσμν} R^{ρσμν}`, with the raised copy taken by the inverse metric. -/
noncomputable def kretschmann (S : StaticSphericalMetric) (x : SpaceTime 3) : ℝ :=
  CoordinateMetric.kretschmann (toCoordinateMetric S) x

end Metrics.Spherical

end GeneralRelativity


