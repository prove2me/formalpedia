-- Prove2me | Definitions.hex_9b.hex_22.Def_RQTClarify_marginal
-- name    : RQTClarify_marginal
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T02:55:31.645328+00:00
-- url     : https://prove2.me/theorems/9b225e42-8f0b-5683-8779-c55fd3020bce
-- title:
--   Marginal (partial trace onto one subsystem) of a multipartite operator
-- statement:
--   For an operator $\rho$ on $\mathcal H_1\otimes\cdots\otimes\mathcal H_n$ (finite-dimensional, over a field $\mathbb K$), its **marginal** on subsystem $i$ is the partial trace over every other subsystem:
--   $$
--   (\operatorname{Tr}_{\ne i}\rho)_{a,a'}=\sum_{z}\rho_{(a,z),(a',z)},
--   $$
--   the sum running over the basis indices $z$ of the remaining subsystems. For a two-rebit state the marginals on subsystems $1$ and $2$ are the two reduced states the paper calls "its marginals" (Sec. 2.1, p. 5).
--
--   **Formalization Note** Operators on the joint space are matrices indexed by $\forall j,\ \kappa_j$ (the layout of the published `RealQT.piKron`); the sum runs over joint indices $x$ with $x_i=a$, paired with $x$ updated at $i$ to $a'$.
-- source:
--   Hoffreumon and Woods, Clarifications on the Experimental Status of Real Quantum Theory, arXiv:2610.03644v1, Sec. 2.1, p. 5

import Mathlib

namespace RQTClarify

/-!
# Marginal (reduced state) of one subsystem

Hoffreumon and Woods, *Clarifications on the Experimental Status of Real Quantum Theory*,
arXiv:2610.03644v1, Sec. 2.1, p. 5 ("the product of its marginals").

A joint operator on `n` subsystems, subsystem `j` indexed by `κ j`, is a matrix indexed by
`∀ j, κ j` (the layout of the published `RealQT.piKron` / `RealQT.blockKron`). Its **marginal** on
subsystem `i` is the partial trace over all other subsystems:

  `(Tr_{≠ i} ρ)_{a, a'} = Σ_z ρ_{(a, z), (a', z)}`,

the sum ranging over the indices `z` of the other subsystems. In the formula below `x` ranges over
the joint indices with `x i = a`, i.e. over the `z`, and `Function.update x i a'` is `(a', z)`.
-/

variable {R : Type*} [AddCommMonoid R] {n : ℕ} {κ : Fin n → Type*}
  [∀ j, Fintype (κ j)] [∀ j, DecidableEq (κ j)]

/-- The marginal on subsystem `i`: the partial trace of `ρ` over every other subsystem. -/
def marginal (i : Fin n) (ρ : Matrix (∀ j, κ j) (∀ j, κ j) R) : Matrix (κ i) (κ i) R :=
  Matrix.of fun a a' => ∑ x : (∀ j, κ j), if x i = a then ρ x (Function.update x i a') else 0

end RQTClarify


