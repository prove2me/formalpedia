-- Prove2me | Definitions.hex_88.hex_53.Def_KeylQIT_Channels_IsCompletelyPositive
-- name    : KeylQIT_Channels_IsCompletelyPositive
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T13:16:46.45948+00:00
-- url     : https://prove2.me/theorems/8853ebac-3ccd-5b54-a3a8-588c7362da45
-- title:
--   Positive, completely positive and unital maps $B(H_1)\to B(H_2)$; channels (Definition 2.3.1)
-- statement:
--   Let $T:B(H_1)\to B(H_2)$ be linear, $H_1=\mathbb C^{n_1}$, $H_2=\mathbb C^{n_2}$. For $r\in\mathbb N$, $T\otimes\mathrm{Id}:B(H_1)\otimes B(\mathbb C^r)\to B(H_2)\otimes B(\mathbb C^r)$ acts on block matrices blockwise, $(T\otimes\mathrm{Id})(A\otimes E)=T(A)\otimes E$. Then $T$ is
--
--   1. **positive** if $T(A)\ge0$ for every $A\ge0$;
--   2. **completely positive** if $T\otimes\mathrm{Id}$ is positive for every $r\in\mathbb N$;
--   3. **unital** if $T(\mathbb 1)=\mathbb 1$.
--
--   A **channel** (Heisenberg picture) is a completely positive unital map, following the book's convention "We will assume in the future that channels are unital if nothing else is explicitly stated" (p. 20).
--
--   **Formalization Note** Definition 2.3.1 is stated for arbitrary observable algebras; this chapter only uses the quantum case $\mathcal A=B(H_1)$, $\mathcal B=B(H_2)$, which is what is defined here. $B(H\otimes\mathbb C^r)$ is written as matrices indexed by $H\times\mathrm{Fin}\,r$.
-- source:
--   Keyl, Fundamentals of Quantum Information Theory, arXiv:quant-ph/0202122v1, Definition 2.3.1 and Subsection 2.3.1, p. 20

import Mathlib

open scoped Matrix ComplexOrder

namespace KeylQIT.Channels

/-- `T ⊗ Id : B(H₁) ⊗ B(ℂ^r) → B(H₂) ⊗ B(ℂ^r)` for a linear map `T : B(H₁) → B(H₂)`, with
`B(H ⊗ ℂ^r)` written as matrices on `H × Fin r`: the block `(p, q)` of the output is `T` applied
to the block `(p, q)` of the input, so `(T ⊗ Id)(A ⊗ E) = T(A) ⊗ E`. -/
def tensorId {n1 n2 : Type} (T : Matrix n1 n1 ℂ →ₗ[ℂ] Matrix n2 n2 ℂ) (r : ℕ)
    (A : Matrix (n1 × Fin r) (n1 × Fin r) ℂ) : Matrix (n2 × Fin r) (n2 × Fin r) ℂ :=
  fun p q => T (fun i j => A (i, p.2) (j, q.2)) p.1 q.1

/-- **Positive map**, Keyl, arXiv:quant-ph/0202122v1, Definition 2.3.1 (1), p. 20:
`T(A) ≥ 0` for every positive `A`. -/
def IsPositiveMap {n1 n2 : Type} [Fintype n1] [Fintype n2]
    (T : Matrix n1 n1 ℂ →ₗ[ℂ] Matrix n2 n2 ℂ) : Prop :=
  ∀ A : Matrix n1 n1 ℂ, A.PosSemidef → (T A).PosSemidef

/-- **Completely positive map**, Keyl, arXiv:quant-ph/0202122v1, Definition 2.3.1 (2), p. 20:
`T ⊗ Id : B(H₁) ⊗ B(ℂ^r) → B(H₂) ⊗ B(ℂ^r)` is positive for every `r ∈ ℕ`. -/
def IsCompletelyPositive {n1 n2 : Type} [Fintype n1] [Fintype n2]
    (T : Matrix n1 n1 ℂ →ₗ[ℂ] Matrix n2 n2 ℂ) : Prop :=
  ∀ (r : ℕ) (A : Matrix (n1 × Fin r) (n1 × Fin r) ℂ), A.PosSemidef → (tensorId T r A).PosSemidef

/-- **Unital map**, Keyl, arXiv:quant-ph/0202122v1, Definition 2.3.1 (3), p. 20: `T(1) = 1`. -/
def IsUnital {n1 n2 : Type} [DecidableEq n1] [DecidableEq n2]
    (T : Matrix n1 n1 ℂ →ₗ[ℂ] Matrix n2 n2 ℂ) : Prop :=
  T 1 = 1

/-- **Channel** (Heisenberg picture), Keyl, arXiv:quant-ph/0202122v1, Subsection 2.3.1, p. 20:
a completely positive linear map `T : B(H₁) → B(H₂)` which is unital ("We will assume in the
future that channels are unital if nothing else is explicitly stated"). -/
def IsChannel {n1 n2 : Type} [Fintype n1] [Fintype n2] [DecidableEq n1] [DecidableEq n2]
    (T : Matrix n1 n1 ℂ →ₗ[ℂ] Matrix n2 n2 ℂ) : Prop :=
  IsCompletelyPositive T ∧ IsUnital T

end KeylQIT.Channels


