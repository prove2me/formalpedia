-- Prove2me | Definitions.hex_88.hex_f4.Def_KeylQIT_Channels_IsStinespringDilation
-- name    : KeylQIT_Channels_IsStinespringDilation
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T13:16:47.350671+00:00
-- url     : https://prove2.me/theorems/88f4cbe2-2e3e-519f-92ff-76cedd372517
-- title:
--   Stinespring form $T(A)=V^*(A\otimes\mathbb 1_K)V$ (2.15) and minimal dilations
-- statement:
--   Let $T:B(H_1)\to B(H_2)$ be linear, $K=\mathbb C^k$ a further finite-dimensional Hilbert space and $V:H_2\to H_1\otimes K$. The operator $V$ is a **Stinespring dilation** of $T$ when
--   $$T(A)=V^*(A\otimes\mathbb 1_K)V\qquad\text{for all }A\in B(H_1)\quad(2.15).$$
--   It is **minimal** when the span of all vectors $(A\otimes\mathbb 1)V\varphi$, $A\in B(H_1)$, $\varphi\in H_2$, is all of $H_1\otimes K$.
--
--   **Formalization Note** The book asks for the span to be dense; in finite dimension every subspace is closed, so dense means equal.
-- source:
--   Keyl, Fundamentals of Quantum Information Theory, arXiv:quant-ph/0202122v1, Theorem 2.3.2, Equation (2.15), p. 20

import Mathlib

open scoped Matrix Kronecker

namespace KeylQIT.Channels

/-- **Stinespring form** (2.15), Keyl, arXiv:quant-ph/0202122v1, Theorem 2.3.2, p. 20: the
operator `V : H₂ → H₁ ⊗ K` (a matrix with rows indexed by `n1 × k`, columns by `n2`) represents
`T : B(H₁) → B(H₂)` when `T(A) = V* (A ⊗ 1_K) V` for every `A ∈ B(H₁)`. -/
def IsStinespringDilation {n1 n2 k : Type} [Fintype n1] [Fintype k] [DecidableEq k]
    (T : Matrix n1 n1 ℂ →ₗ[ℂ] Matrix n2 n2 ℂ) (V : Matrix (n1 × k) n2 ℂ) : Prop :=
  ∀ A : Matrix n1 n1 ℂ, T A = Vᴴ * (A ⊗ₖ (1 : Matrix k k ℂ)) * V

/-- **Minimality** of a Stinespring operator, Keyl, arXiv:quant-ph/0202122v1, Theorem 2.3.2,
p. 20: the span of all `(A ⊗ 1) V φ` with `A ∈ B(H₁)` and `φ ∈ H₂` is (dense in, hence, in finite
dimension, equal to) `H₁ ⊗ K`. -/
def IsMinimalDilation {n1 n2 k : Type} [Fintype n1] [Fintype n2] [Fintype k] [DecidableEq k]
    (V : Matrix (n1 × k) n2 ℂ) : Prop :=
  Submodule.span ℂ {v : n1 × k → ℂ | ∃ (A : Matrix n1 n1 ℂ) (φ : n2 → ℂ),
    v = (A ⊗ₖ (1 : Matrix k k ℂ)) *ᵥ (V *ᵥ φ)} = ⊤

end KeylQIT.Channels


