-- Prove2me | Definitions.hex_7f.hex_99.Def_KeylQIT_Channels_IsHybridState
-- name    : KeylQIT_Channels_IsHybridState
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T13:16:47.584152+00:00
-- url     : https://prove2.me/theorems/7f9996ce-f8dd-544e-bf18-9eb49509f9b1
-- title:
--   States of observable algebras, of $\mathcal C(X)$ and of hybrid systems $\mathcal C(X)\otimes\mathcal B$; product states
-- statement:
--   An **observable algebra** $\mathcal B\subset B(K)$, $K=\mathbb C^m$, is a subspace containing $\mathbb 1$ and closed under products and adjoints (p. 11), i.e. a unital $*$-subalgebra of the $m\times m$ matrices. A **state** of $\mathcal B$ is a linear functional $\omega$ on $\mathcal B$ with $\omega(B)\ge0$ for every positive $B\in\mathcal B$ and $\omega(\mathbb 1)=1$ (2.1). A state of the classical algebra $\mathcal C(X)$ of functions on a finite set $X$ is a linear functional $p$ with $p(f)\ge0$ for $f\ge0$ and $p(\mathbb 1)=1$.
--
--   The hybrid algebra $\mathcal C(X)\otimes\mathcal B$ consists of the $\mathcal B$-valued functions $X\ni x\mapsto A_x$ (p. 17), an element being positive iff every $A_x$ is positive; a **state** of $\mathcal C(X)\otimes\mathcal B$ is a linear functional $\rho$ on these functions, nonnegative on positive elements, with $\rho(\mathbb 1)=1$. The **product state** of states $\rho^{\mathcal A}$ of $\mathcal C(X)$ and $\rho^{\mathcal B}$ of $\mathcal B$ is $(\rho^{\mathcal A}\otimes\rho^{\mathcal B})(f)=\sum_x\rho^{\mathcal A}(\delta_x)\,\rho^{\mathcal B}(f(x))$, i.e. $(\rho\otimes\sigma)(A\otimes B)=\rho(A)\sigma(B)$ (p. 16).
--
--   **Formalization Note** $\mathcal C(X)\otimes\mathcal B\subset B(\mathbb C^X\otimes K)$ is the algebra of block-diagonal operators with blocks in $\mathcal B$; the book identifies it with $\mathcal B$-valued functions on $X$ (p. 17), which is the encoding used.
-- source:
--   Keyl, Fundamentals of Quantum Information Theory, arXiv:quant-ph/0202122v1, Equation (2.1), p. 12, and Subsections 2.2.1–2.2.2, pp. 16–17

import Mathlib

open scoped Matrix ComplexOrder

namespace KeylQIT.Channels

/-- **State of an observable algebra** `B ⊂ B(K)`, Keyl, arXiv:quant-ph/0202122v1, Equation (2.1),
p. 12: a linear functional `ω` on `B` with `ω(A) ≥ 0` for every positive `A ∈ B` and `ω(1) = 1`.
An observable algebra (p. 11) is a subspace of `B(K)` containing `1` and closed under products and
adjoints, i.e. a unital `*`-subalgebra of the `m × m` matrices. -/
def IsStateOn {m : Type} [Fintype m] [DecidableEq m] (B : StarSubalgebra ℂ (Matrix m m ℂ))
    (ω : B →ₗ[ℂ] ℂ) : Prop :=
  (∀ b : B, (b : Matrix m m ℂ).PosSemidef → 0 ≤ ω b) ∧ ω 1 = 1

/-- **State of a classical algebra** `C(X)` (functions on the finite set `X`), Keyl,
arXiv:quant-ph/0202122v1, Equation (2.1), p. 12 and Subsection 2.1.3, p. 13: a linear functional
`p` on `C(X)` with `p(f) ≥ 0` for every `f ≥ 0` and `p(1) = 1`. -/
def IsClassicalState {X : Type} (p : (X → ℂ) →ₗ[ℂ] ℂ) : Prop :=
  (∀ f : X → ℂ, (∀ x, 0 ≤ f x) → 0 ≤ p f) ∧ p 1 = 1

/-- **State of a hybrid system** `C(X) ⊗ B`, Keyl, arXiv:quant-ph/0202122v1, Subsection 2.2.2,
p. 17: elements of `C(X) ⊗ B` are the `B`-valued functions `X ∋ x ↦ A_x ∈ B` (block-diagonal
operators on `ℂ^X ⊗ K`), positive iff every `A_x` is positive; a state is a linear functional `ρ`
on them, positive on positive elements, with `ρ(1) = 1`. -/
def IsHybridState {X m : Type} [Fintype m] [DecidableEq m] (B : StarSubalgebra ℂ (Matrix m m ℂ))
    (ρ : (X → B) →ₗ[ℂ] ℂ) : Prop :=
  (∀ f : X → B, (∀ x, (f x : Matrix m m ℂ).PosSemidef) → 0 ≤ ρ f) ∧ ρ 1 = 1

/-- The **product state** `ρ^A ⊗ ρ^B` on `C(X) ⊗ B` (p. 16: `(ρ ⊗ σ)(A ⊗ B) = ρ(A) σ(B)`), for
states `ρ^A` of `C(X)` and `ρ^B` of `B`: `f ↦ ∑_x ρ^A(δ_x) ρ^B(f x)`, `δ_x` the indicator of `x`. -/
def productState {X m : Type} [Fintype X] [DecidableEq X] [Fintype m] [DecidableEq m]
    (B : StarSubalgebra ℂ (Matrix m m ℂ)) (ρA : (X → ℂ) →ₗ[ℂ] ℂ) (ρB : B →ₗ[ℂ] ℂ) (f : X → B) : ℂ :=
  ∑ x, ρA (Pi.single x 1) * ρB (f x)

end KeylQIT.Channels


