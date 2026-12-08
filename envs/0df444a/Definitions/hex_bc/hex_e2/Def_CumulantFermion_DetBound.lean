-- Prove2me | Definitions.hex_bc.hex_e2.Def_CumulantFermion_DetBound
-- name    : CumulantFermion_DetBound
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T10:38:15.337495+00:00
-- url     : https://prove2.me/theorems/bce2cf9a-86d4-5d18-bc69-b488cdae6e4b
-- title:
--   Uniform determinant bound (Definition 8), the tensor $\varphi\otimes u$, $f_{<0}$, $f_{\ge0}$ and $\rho$ of Lemma 4.13
-- statement:
--   $M:X\times X\to\mathbb C$ satisfies the $\gamma$-uniform determinant bound if $|\det(M(x_k,y_l))_{k,l\le n}|\le\gamma^{2n}$ for every $n$ and all $x,y\in X^n$ (Definition 8). For $\varphi$ in a complex Hilbert space $H$ and $u\in\mathbb R^s$, $\varphi\otimes u\in H\otimes\mathbb C^s\cong\bigoplus_{j<s}H$ has components $u_j\varphi$. $f_{<0}(x)=e^{-\tau x}(1+e^{\beta x})^{-1}$, $f_{\ge0}(x)=e^{-\tau x}(1+e^{-\beta x})^{-1}$ and $\rho=\pi/(2\beta c)+\sqrt{1+\pi^2/(4\beta^2c^2)}$ for $c=\|h\|$.
-- source:
--   Chen, Rouzé, Chen, Jiang, Scalet, Zhan, Chan, Ying, Tong, Convergence of the Cumulant Expansion and Polynomial-Time Algorithm for Weakly Interacting Fermions, arXiv:2512.12010v2, Definition 8, p. 44; Lemma 4.7, p. 45; p. 52; Lemma 4.13, p. 53

import Mathlib

set_option autoImplicit false

noncomputable section

open Matrix

namespace CumulantFermion

/-- An `X × X`-matrix `M : X × X → ℂ` satisfies the `γ`-uniform determinant bound if
`|det (M(x_k, y_l))_{1 ≤ k,l ≤ n}| ≤ γ^{2n}` for every `n` and all `x_1..x_n, y_1..y_n ∈ X`
(repetitions allowed) (arXiv:2512.12010v2, Definition 8, p. 44). -/
def HasUniformDetBound {X : Type*} (M : X → X → ℂ) (γ : ℝ) : Prop :=
  ∀ (n : ℕ) (x y : Fin n → X), ‖(Matrix.of fun k l => M (x k) (y l)).det‖ ≤ γ ^ (2 * n)

/-- The elementary tensor `φ ⊗ u ∈ H ⊗ ℝ^s` for `φ ∈ H` and `u ∈ ℝ^s`, realised in the Hilbert space
`H ⊗ ℂ^s ≅ ⊕_{j < s} H` (`ℓ²`-sum of `s` copies of `H`): `(φ ⊗ u)_j = u_j φ`. Its inner products are
`⟪φ ⊗ u, φ' ⊗ u'⟫ = ⟪u, u'⟫ ⟪φ, φ'⟫` (arXiv:2512.12010v2, Lemma 4.7, p. 45). -/
def tensVec {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {s : ℕ} (φ : H)
    (u : EuclideanSpace ℝ (Fin s)) : PiLp 2 (fun _ : Fin s => H) :=
  (WithLp.equiv 2 (Fin s → H)).symm (fun j => ((u j : ℝ) : ℂ) • φ)

/-- `f_{<0}(x) = e^{−τx} (1 + e^{βx})^{−1}` (arXiv:2512.12010v2, p. 52); used for `τ ∈ [−β, 0]`. -/
def fNeg (β τ x : ℝ) : ℝ := Real.exp (-τ * x) / (1 + Real.exp (β * x))

/-- `f_{≥0}(x) = e^{−τx} (1 + e^{−βx})^{−1}` (arXiv:2512.12010v2, p. 52); used for `τ ∈ [0, β]`. -/
def fNonneg (β τ x : ℝ) : ℝ := Real.exp (-τ * x) / (1 + Real.exp (-β * x))

/-- `ρ = π/(2βc) + √(1 + π²/(4β²c²))` for `c = ‖h‖` (arXiv:2512.12010v2, Lemma 4.13, p. 53). -/
def chebRho (β c : ℝ) : ℝ := Real.pi / (2 * β * c) + Real.sqrt (1 + Real.pi ^ 2 / (4 * β ^ 2 * c ^ 2))

end CumulantFermion


