-- Prove2me | Definitions.hex_3c.hex_fa.Def_Lee2026_Defs
-- name    : Lee2026_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-06T12:50:11.542739+00:00
-- url     : https://prove2.me/theorems/3cfadf68-8299-53b7-960c-9a8b1471a99a
-- title:
--   Nearest points, the correction ratio $\theta$, $\delta_{\mathrm{eff}}$, the Lagrangian dual $v$ and the projected Polyak run
-- statement:
--   IsNearest $K\,w\,p$: $p\in K$ and $\|w-p\|\le\|w-q\|$ for all $q\in K$ ($p=\mathrm{Proj}_K(w)$). corrRatio $y\,w\,p=\|w-p\|/\|w-y\|$ ($\theta$). deltaEff $\delta\,\theta=\delta(1-\theta^2)/(1+\theta^2)$. With $X$ bounded ($R_0=\emptyset$), $X_0\subset\mathbb R^n$ finite nonempty and $E:\mathbb R^n\to\mathbb R^d$ linear, $v(y)=y'h+\min_{x\in X_0}(c'-y'E)x$; $C=\mathbb R^d_+$; Feasible means $Ex\ge h$; posPart$(w)=\max\{w,0\}$; slackZero$(\gamma,y)=\hat u(y)$ sets $y_i$ to $0$ where $\gamma_i<0$; $R$ is the set of $y\in C$ at which $\bar x$ is the unique minimizer of $(c'-y'E)x$ over $X_0$; IsRun records $y^{k+1}=\max\{y^k+\lambda_k\gamma^k,0\}$ with $\gamma^k=h-E\bar x^k$, $\bar x^k$ an oracle minimizer and $\lambda_k=(T-v(y^k))/\|\gamma^k\|^2$.
-- source:
--   J. Lee, Projection compensates for an overestimated Polyak target, arXiv:2612.04757v1 (2026), Section 2 (setting, method, correction ratio), Section 3 (display defining $\delta_{\mathrm{eff}}$) and Theorem 5.1 (definitions of $\hat u$, $R$)

import Mathlib

/-!
# Definitions for Lee (2026), projection compensates for an overestimated Polyak target

Source: Jon Lee, *Projection compensates for an overestimated Polyak target*,
arXiv:2612.04757v1 (2026), Sections 2, 3 and 5.

The concrete objects model the bounded case of Section 2 (`X` bounded, so `R0 = ∅`, there are
no feasibility cuts and `y^{k+1} = Proj_C(w^{k+1})`): `X0` is a finite nonempty set of points of
`ℝ^n`, `E : ℝ^n → ℝ^d` is linear (a `d × n` matrix), and `conv X = conv X0`.
-/

open RealInnerProductSpace

namespace Lee2026

/-- `p` is a point of `K` nearest to `w`, i.e. `p = Proj_K(w)` when `K` is closed and convex. -/
def IsNearest {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (K : Set F) (w p : F) : Prop :=
  p ∈ K ∧ ∀ q ∈ K, ‖w - p‖ ≤ ‖w - q‖

/-- The correction ratio `θ = ‖w - p‖ / ‖w - y‖` of a step `y ↦ w` corrected to `p`. -/
noncomputable def corrRatio {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (y w p : F) : ℝ :=
  ‖w - p‖ / ‖w - y‖

/-- The effective overestimate `δ_eff(θ) = δ (1 - θ²) / (1 + θ²)`. -/
noncomputable def deltaEff (δ θ : ℝ) : ℝ := δ * (1 - θ ^ 2) / (1 + θ ^ 2)

/-- The Lagrangian dual function `v(y) = y'h + min{(c' - y'E)x : x ∈ X0}` (bounded case). -/
noncomputable def dualFun {d n : ℕ} (X0 : Finset (EuclideanSpace ℝ (Fin n))) (hX0 : X0.Nonempty)
    (c : EuclideanSpace ℝ (Fin n))
    (E : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (h y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪y, h⟫ + X0.inf' hX0 (fun x => ⟪c, x⟫ - ⟪y, E x⟫)

/-- The nonnegative orthant `C = ℝ^d_+` (inequality case `Ex ≥ h`). -/
def orthant (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) := {y | ∀ i, 0 ≤ y i}

/-- `x` satisfies the relaxed constraints `Ex ≥ h` componentwise. -/
def Feasible {d n : ℕ} (E : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (h : EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ i, h i ≤ (E x) i

/-- `Proj_C(w) = max{w, 0}` (componentwise), the projection onto the orthant. -/
noncomputable def posPart {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i => max (w i) 0)

/-- `û(y)`: set to `0` the multipliers `y_i` of the slack constraints `i ∈ S = {i : γ_i < 0}`. -/
noncomputable def slackZero {d : ℕ} (γ y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i => if γ i < 0 then 0 else y i)

/-- The region `R` of Theorem 5.1 (bounded case, so `Δ = {x - x̄ : x ∈ X0 \ {x̄}}`): the points
`y ∈ C` at which `x̄` is the unique minimizer of `(c' - y'E)x` over `X0`, i.e. `(c' - y'E)p > 0`
for every `p ∈ Δ`. -/
def regionR {d n : ℕ} (X0 : Finset (EuclideanSpace ℝ (Fin n))) (c : EuclideanSpace ℝ (Fin n))
    (E : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (xbar : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin d)) :=
  {y | y ∈ orthant d ∧ ∀ x ∈ X0, x ≠ xbar → 0 < ⟪c, x - xbar⟫ - ⟪y, E (x - xbar)⟫}

/-- A run `y^1, y^2, …` (indexed from `0` here) of the projected subgradient method with the
Polyak step and target `T`, in the inequality case with `X` bounded: at `y^k` the oracle returns a
minimizer `x̄^k ∈ X0` of the Lagrangian subproblem, `γ^k = h - E x̄^k`,
`λ_k = (T - v(y^k)) / ‖γ^k‖²` and `y^{k+1} = max{y^k + λ_k γ^k, 0}`. -/
structure IsRun {d n : ℕ} (X0 : Finset (EuclideanSpace ℝ (Fin n))) (hX0 : X0.Nonempty)
    (c : EuclideanSpace ℝ (Fin n))
    (E : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (h : EuclideanSpace ℝ (Fin d)) (T : ℝ)
    (y : ℕ → EuclideanSpace ℝ (Fin d)) (xb : ℕ → EuclideanSpace ℝ (Fin n)) : Prop where
  start : y 0 ∈ orthant d
  mem : ∀ k, xb k ∈ X0
  argmin : ∀ k, ∀ x ∈ X0, ⟪c, xb k⟫ - ⟪y k, E (xb k)⟫ ≤ ⟪c, x⟫ - ⟪y k, E x⟫
  step : ∀ k, y (k + 1) = posPart (y k +
    ((T - dualFun X0 hX0 c E h (y k)) / ‖h - E (xb k)‖ ^ 2) • (h - E (xb k)))

end Lee2026


