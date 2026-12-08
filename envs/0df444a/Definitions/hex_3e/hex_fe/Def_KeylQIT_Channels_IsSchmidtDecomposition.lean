-- Prove2me | Definitions.hex_3e.hex_fe.Def_KeylQIT_Channels_IsSchmidtDecomposition
-- name    : KeylQIT_Channels_IsSchmidtDecomposition
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T13:16:46.431769+00:00
-- url     : https://prove2.me/theorems/3efe0f47-b5ba-55ea-9819-06100904c067
-- title:
--   Schmidt decomposition $\Psi=\sum_j\sqrt{\lambda_j}\,\varphi_j\otimes\psi_j$ of a vector of $H\otimes K$
-- statement:
--   Let $\Psi\in H\otimes K$ with $H=\mathbb C^n$, $K=\mathbb C^m$. Numbers $\lambda_1,\dots,\lambda_r$ and vectors $\varphi_1,\dots,\varphi_r\in H$, $\psi_1,\dots,\psi_r\in K$ form a **Schmidt decomposition** of $\Psi$ when the $\varphi_j$ form an orthonormal system of $H$, the $\psi_j$ an orthonormal system of $K$, every $\lambda_j>0$, and
--   $$\Psi=\sum_{j=1}^r\sqrt{\lambda_j}\,\varphi_j\otimes\psi_j,\qquad(\varphi\otimes\psi)(i,a)=\varphi(i)\psi(a).$$
--   The $\sqrt{\lambda_j}$ are the Schmidt coefficients; $r$ may be smaller than $\dim H$ and $\dim K$, and $r=0$ for $\Psi=0$.
--
--   **Formalization Note** The book does not say whether $\lambda_j$ may vanish; its proof divides by $\lambda_j^{1/2}$, so only $\lambda_j>0$ occur, and terms with $\lambda_j=0$ contribute nothing.
-- source:
--   Keyl, Fundamentals of Quantum Information Theory, arXiv:quant-ph/0202122v1, Proposition 2.2.1, p. 16

import Mathlib

open scoped Matrix

namespace KeylQIT.Channels

/-- **Schmidt decomposition**, Keyl, arXiv:quant-ph/0202122v1, Proposition 2.2.1, p. 16. For
`Ψ ∈ H ⊗ K` (`H = ℂ^n`, `K = ℂ^m`, `H ⊗ K = ℂ^(n × m)`), the data `λ_j, φ_j, ψ_j`
(`j = 1, …, r`) form a Schmidt decomposition of `Ψ` when the `φ_j` and the `ψ_j` are orthonormal
systems of `H` and `K` (`⟨φ_j, φ_k⟩ = star φ_j ⬝ᵥ φ_k = δ_{jk}`), the `λ_j` are positive, and
`Ψ = ∑_j √λ_j φ_j ⊗ ψ_j`, where `(φ ⊗ ψ)(i, a) = φ(i) ψ(a)`. The `√λ_j` are the Schmidt
coefficients. -/
def IsSchmidtDecomposition {n m : Type} [Fintype n] [Fintype m] {r : ℕ} (Ψ : n × m → ℂ)
    (lam : Fin r → ℝ) (φ : Fin r → n → ℂ) (ψ : Fin r → m → ℂ) : Prop :=
  (∀ j k, star (φ j) ⬝ᵥ φ k = if j = k then 1 else 0) ∧
  (∀ j k, star (ψ j) ⬝ᵥ ψ k = if j = k then 1 else 0) ∧
  (∀ j, 0 < lam j) ∧
  Ψ = fun p => ∑ j, (Real.sqrt (lam j) : ℂ) * (φ j p.1 * ψ j p.2)

end KeylQIT.Channels


