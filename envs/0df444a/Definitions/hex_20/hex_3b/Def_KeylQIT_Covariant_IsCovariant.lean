-- Prove2me | Definitions.hex_20.hex_3b.Def_KeylQIT_Covariant_IsCovariant
-- name    : KeylQIT_Covariant_IsCovariant
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T14:28:39.901483+00:00
-- url     : https://prove2.me/theorems/203bba08-da39-54d0-b9dd-7d2c3bc2983d
-- title:
--   $(\pi_1,\pi_2)$-covariant maps $T[\pi_1(U)A\pi_1(U)^*]=\pi_2(U)T[A]\pi_2(U)^*$ (3.42)
-- statement:
--   Let $G$ be a group and $\pi_1:G\to\mathrm U(H_1)$, $\pi_2:G\to\mathrm U(H_2)$ unitary representations (group homomorphisms into the unitary groups; $H_j=\mathbb C^{n_j}$). A linear map $T:B(H_1)\to B(H_2)$ is **covariant** with respect to $\pi_1$ and $\pi_2$ if
--   $$T[\pi_1(U)A\pi_1(U)^*]=\pi_2(U)T[A]\pi_2(U)^*\qquad\forall A\in B(H_1)\ \forall U\in G\quad(3.42).$$
--
--   **Formalization Note** The book calls a *channel* covariant; covariance is defined here for any linear map, and the theorems add `IsChannel` separately. Following the book, group elements are written $U$.
-- source:
--   Keyl, Fundamentals of Quantum Information Theory, arXiv:quant-ph/0202122v1, Subsection 3.2.2, Equation (3.42), p. 32

import Mathlib

open scoped Matrix

namespace KeylQIT.Covariant

/-- **Covariant map** (3.42), Keyl, *Fundamentals of Quantum Information Theory*,
arXiv:quant-ph/0202122v1, Subsection 3.2.2, p. 32. For a group `G` and unitary representations
`π₁ : G → U(H₁)`, `π₂ : G → U(H₂)` (group homomorphisms into the unitary groups, `H_j = ℂ^{n_j}`),
a linear map `T : B(H₁) → B(H₂)` is covariant with respect to `π₁` and `π₂` when
`T[π₁(U) A π₁(U)*] = π₂(U) T[A] π₂(U)*` for all `A ∈ B(H₁)` and all `U ∈ G`. -/
def IsCovariant {G : Type*} [Group G] {n1 n2 : Type} [Fintype n1] [DecidableEq n1]
    [Fintype n2] [DecidableEq n2]
    (π1 : G →* Matrix.unitaryGroup n1 ℂ) (π2 : G →* Matrix.unitaryGroup n2 ℂ)
    (T : Matrix n1 n1 ℂ →ₗ[ℂ] Matrix n2 n2 ℂ) : Prop :=
  ∀ (U : G) (A : Matrix n1 n1 ℂ),
    T ((π1 U : Matrix n1 n1 ℂ) * A * (π1 U : Matrix n1 n1 ℂ)ᴴ) =
      (π2 U : Matrix n2 n2 ℂ) * T A * (π2 U : Matrix n2 n2 ℂ)ᴴ

end KeylQIT.Covariant


