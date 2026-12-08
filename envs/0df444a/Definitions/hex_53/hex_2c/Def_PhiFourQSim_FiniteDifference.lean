-- Prove2me | Definitions.hex_53.hex_2c.Def_PhiFourQSim_FiniteDifference
-- name    : PhiFourQSim_FiniteDifference
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:08:24.909477+00:00
-- url     : https://prove2.me/theorems/532c3938-4e33-5e65-a8e5-48965929b606
-- title:
--   Finite-difference gradient $(\nabla_a\phi)_j(x) = \sum_y c_{x,j,y}\phi(y)$ and $(\nabla_a\phi)^2(x)$
-- statement:
--   Given field operators $\phi(y)$ on the lattice $\Omega$ and a real **stencil** $c:\Omega\times\{1,\dots,d\}\times\Omega\to\mathbb R$, the $j$-th component of the finite-difference gradient at $x$ is $(\nabla_a\phi)_j(x)=\sum_{y\in\Omega}c_{x,j,y}\,\phi(y)$, and its square is $(\nabla_a\phi)^2(x)=\sum_{j=1}^d\big((\nabla_a\phi)_j(x)\big)^2$. The **nearest-neighbour stencil** on the periodic lattice $(\mathbb Z/\hat L)^d$ is $c_{x,j,y} = (\delta_{y,x+e_j}-\delta_{y,x})/a$, giving $(\nabla_a\phi)_j(x) = (\phi(x+ae_j)-\phi(x))/a$.
--
--   **Formalization Note** The paper only says that $\nabla_a\phi$ is 'a discretized derivative, that is, a finite-difference operator' (p. 5); every such operator is a real linear combination of the $\phi(y)$, so the stencil is left arbitrary.
-- source:
--   arXiv:1111.3633v2, Eq. (3), p. 5; p. 7

import Mathlib

set_option autoImplicit false

namespace PhiFourQSim

/-- **Finite-difference gradient of the lattice field**, component `j` at site `x`:
`(∇_a φ)_j(x) = Σ_y c(x, j, y) φ(y)` with real coefficients `c`
(arXiv:1111.3633v2, Eq. (3), p. 5: "∇_aφ denotes a discretized derivative, that is, a
finite-difference operator").

**Formalization Note** The paper does not pin the stencil; every finite difference of the field
is a real linear combination of the `φ(y)`, so the stencil is an arbitrary real coefficient family
`c : Ω → Fin d → Ω → ℝ` (one component per spatial direction). The nearest-neighbour stencil
`nearestNeighbourStencil` below is one instance. -/
def gradComp {Ω K : Type*} [Fintype Ω] [NormedAddCommGroup K] [InnerProductSpace ℂ K] {d : ℕ}
    (φ : Ω → K →ₗ[ℂ] K) (c : Ω → Fin d → Ω → ℝ) (x : Ω) (j : Fin d) : K →ₗ[ℂ] K :=
  ∑ y, ((c x j y : ℝ) : ℂ) • φ y

/-- **Squared finite-difference gradient** `(∇_aφ)²(x) = Σ_j ((∇_aφ)_j(x))²`
(arXiv:1111.3633v2, Eq. (3), p. 5, and Eq. (15), p. 17). -/
def gradSq {Ω K : Type*} [Fintype Ω] [NormedAddCommGroup K] [InnerProductSpace ℂ K] {d : ℕ}
    (φ : Ω → K →ₗ[ℂ] K) (c : Ω → Fin d → Ω → ℝ) (x : Ω) : K →ₗ[ℂ] K :=
  ∑ j, gradComp φ c x j ∘ₗ gradComp φ c x j

/-- **Nearest-neighbour forward difference** on the periodic lattice `aℤ^d_L̂` (sites
`Fin d → ZMod L`): `(∇_aφ)_j(x) = (φ(x + a e_j) − φ(x))/a`, the stencil matching the dispersion
relation of p. 7 (arXiv:1111.3633v2, pp. 5, 7). One admissible choice of `c` in `gradComp`. -/
noncomputable def nearestNeighbourStencil (L d : ℕ) (a : ℝ) :
    (Fin d → ZMod L) → Fin d → (Fin d → ZMod L) → ℝ :=
  fun x j y => ((if y = x + Pi.single j 1 then (1 : ℝ) else 0) - (if y = x then 1 else 0)) / a

end PhiFourQSim


