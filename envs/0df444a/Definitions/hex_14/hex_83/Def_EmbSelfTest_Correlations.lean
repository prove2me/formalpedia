-- Prove2me | Definitions.hex_14.hex_83.Def_EmbSelfTest_Correlations
-- name    : EmbSelfTest_Correlations
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:37:43.696073+00:00
-- url     : https://prove2.me/theorems/14834c53-773d-546a-843b-f5969c792e61
-- title:
--   The correlation sets C_q, C_qa and C_qs
-- statement:
--   - $C_q(X,Y,A,B)$: the correlations $p(a,b\mid x,y)=\langle\psi,(M^x_a\otimes N^y_b)\psi\rangle$ with POVMs $\{M^x_a\}$ on $\mathbb C^{d_A}$, $\{N^y_b\}$ on $\mathbb C^{d_B}$ ($d_A,d_B$ finite) and a unit vector $\psi\in\mathbb C^{d_A}\otimes\mathbb C^{d_B}$.
--   - $C_{qa}(X,Y,A,B)=\overline{C_q(X,Y,A,B)}$, the closure in $\mathbb R^{A\times B\times X\times Y}$.
--   - $C_{qs}(X,Y,A,B)$: the same as $C_q$ with arbitrary (possibly infinite-dimensional) complex Hilbert spaces $H_A$, $H_B$ and the Hilbert-space tensor product $H_A\otimes H_B$.
--
--   $C_{qs}(4,4,3,3)$ means $|X|=|Y|=4$, $|A|=|B|=3$.
--
--   **Formalization Note** Vectors of $\mathbb C^{d_A}\otimes\mathbb C^{d_B}$ are functions on `Fin dA × Fin dB` and $M\otimes N$ is the Kronecker product. Mathlib has no completed Hilbert tensor product, so $H_A\otimes H_B$ is a Hilbert space $H$ with a bilinear map $\tau(u,v)=u\otimes v$ such that $\langle u\otimes v,u'\otimes v'\rangle=\langle u,u'\rangle\langle v,v'\rangle$ and the elementary tensors span a dense subspace (this determines $(H,\tau)$ up to a unique unitary); $M\otimes1$ and $1\otimes N$ are the operators on $H$ with $(M\otimes1)(u\otimes v)=Mu\otimes v$, $(1\otimes N)(u\otimes v)=u\otimes Nv$. All spaces of `Cqs.{u}` lie in universe `u`.
-- source:
--   Connor Paddock, Simon Schmidt, A commuting operator self-test for exact entanglement embezzlement, arXiv:2609.38083v2, Section 1, pp. 1–2

import Mathlib
import Definitions.hex_f6.hex_c5.Def_EmbSelfTest_Models

/-!
The quantum correlation sets `C_q`, `C_qa` and `C_qs` (Paddock–Schmidt, arXiv:2609.38083v2,
Section 1, pp. 1–2).

Conventions.
* `C_q(X, Y, A, B)`: correlations `p(a, b | x, y) = ⟨ψ| M^x_a ⊗ N^y_b |ψ⟩` of tensor-product
  models on `ℂ^{d_A} ⊗ ℂ^{d_B}` with finite `d_A, d_B`, POVMs `{M^x_a}` on `ℂ^{d_A}`,
  `{N^y_b}` on `ℂ^{d_B}` and a unit vector `ψ`. A vector of `ℂ^{d_A} ⊗ ℂ^{d_B}` is a function
  `Fin d_A × Fin d_B → ℂ`, and `M ⊗ N` is the Kronecker product `M ⊗ₖ N`.
* `C_qa := closure(C_q)` in `ℝ^{A × B × X × Y}`.
* `C_qs(X, Y, A, B)`: the same with arbitrary (possibly infinite-dimensional, non-separable)
  complex Hilbert spaces `H_A`, `H_B` and the Hilbert-space tensor product `H_A ⊗ H_B`. Mathlib
  has no completed Hilbert tensor product, so it is given by its characterization: a Hilbert
  space `H` with a bilinear map `τ : H_A × H_B → H`, `τ(u, v) = u ⊗ v`, such that
  `⟨u ⊗ v, u' ⊗ v'⟩ = ⟨u, u'⟩ ⟨v, v'⟩` and the elementary tensors span a dense subspace (this
  determines `(H, τ)` up to a unique unitary). The operators `M ⊗ 1` and `1 ⊗ N` on `H` are the
  (unique bounded) operators with `(M ⊗ 1)(u ⊗ v) = M u ⊗ v` and `(1 ⊗ N)(u ⊗ v) = u ⊗ N v`.
-/

namespace EmbSelfTest

open scoped InnerProductSpace Kronecker Matrix ComplexOrder

universe u

/-- `C_q(X, Y, A, B)`: correlations of finite-dimensional tensor-product models (p. 1). -/
def Cq (X Y A B : Type) [Fintype A] [Fintype B] : Set (Correlation X Y A B) :=
  {p | ∃ (dA dB : ℕ) (MA : X → A → Matrix (Fin dA) (Fin dA) ℂ)
      (NB : Y → B → Matrix (Fin dB) (Fin dB) ℂ) (ψ : Fin dA × Fin dB → ℂ),
      (∀ x a, (MA x a).PosSemidef) ∧ (∀ x, ∑ a, MA x a = 1) ∧
      (∀ y b, (NB y b).PosSemidef) ∧ (∀ y, ∑ b, NB y b = 1) ∧
      ∑ i, ‖ψ i‖ ^ 2 = 1 ∧
      ∀ a b x y, p a b x y = (star ψ ⬝ᵥ ((MA x a ⊗ₖ NB y b) *ᵥ ψ)).re}

/-- `C_qa(X, Y, A, B) = closure(C_q(X, Y, A, B))` in `ℝ^{A × B × X × Y}` (p. 2). -/
def Cqa (X Y A B : Type) [Fintype A] [Fintype B] : Set (Correlation X Y A B) :=
  closure (Cq X Y A B)

/-- `(H, τ)` is the Hilbert-space tensor product `H_A ⊗ H_B` with `τ u v = u ⊗ v`:
`⟨u ⊗ v, u' ⊗ v'⟩ = ⟨u, u'⟩⟨v, v'⟩` and the elementary tensors span a dense subspace. -/
def IsHilbertTensor {HA HB H : Type*} [NormedAddCommGroup HA] [InnerProductSpace ℂ HA]
    [NormedAddCommGroup HB] [InnerProductSpace ℂ HB] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (τ : HA →ₗ[ℂ] HB →ₗ[ℂ] H) : Prop :=
  (∀ u u' v v', ⟪τ u v, τ u' v'⟫_ℂ = ⟪u, u'⟫_ℂ * ⟪v, v'⟫_ℂ) ∧
    Dense ((Submodule.span ℂ (Set.range fun uv : HA × HB => τ uv.1 uv.2) : Submodule ℂ H) :
      Set H)

/-- `C_qs(X, Y, A, B)`: correlations `⟨ψ| M^x_a ⊗ N^y_b |ψ⟩` of tensor-product models on
`H_A ⊗ H_B` for arbitrary complex Hilbert spaces `H_A`, `H_B` (in the universe `u`), POVMs
`{M^x_a}` on `H_A`, `{N^y_b}` on `H_B` and a unit vector `ψ ∈ H_A ⊗ H_B` (p. 1). -/
def Cqs (X Y A B : Type) [Fintype A] [Fintype B] : Set (Correlation X Y A B) :=
  {p | ∃ (HA HB H : HilbSpace.{u}) (τ : HA →ₗ[ℂ] HB →ₗ[ℂ] H)
      (MA : X → A → (HA →L[ℂ] HA)) (NB : Y → B → (HB →L[ℂ] HB))
      (MA1 : X → A → (H →L[ℂ] H)) (NB1 : Y → B → (H →L[ℂ] H)) (ψ : H),
      IsHilbertTensor τ ∧
      (∀ x a, (MA x a).IsPositive) ∧ (∀ x, ∑ a, MA x a = 1) ∧
      (∀ y b, (NB y b).IsPositive) ∧ (∀ y, ∑ b, NB y b = 1) ∧
      (∀ x a u v, MA1 x a (τ u v) = τ (MA x a u) v) ∧
      (∀ y b u v, NB1 y b (τ u v) = τ u (NB y b v)) ∧
      ‖ψ‖ = 1 ∧
      ∀ a b x y, p a b x y = (⟪ψ, (MA1 x a * NB1 y b) ψ⟫_ℂ).re}

end EmbSelfTest


