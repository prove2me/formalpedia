-- Prove2me | Definitions.hex_0e.hex_f1.Def_KeylQIT_Channels_partialTrace
-- name    : KeylQIT_Channels_partialTrace
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T13:16:46.652924+00:00
-- url     : https://prove2.me/theorems/0ef1da2d-ccd6-5ccd-89ce-81b7fca184c7
-- title:
--   Partial traces $\operatorname{tr}_K$ and $\operatorname{tr}_H$ on $B(H\otimes K)$ (Equation (2.7))
-- statement:
--   For finite-dimensional Hilbert spaces $H=\mathbb C^n$ and $K=\mathbb C^m$, with $H\otimes K=\mathbb C^{n\times m}$, the **partial trace** of $\rho\in B(H\otimes K)$ over $K$ is the operator $\operatorname{tr}_K\rho\in B(H)$ with $\operatorname{tr}[\operatorname{tr}_K(\rho)A]=\operatorname{tr}(\rho\,A\otimes\mathbb 1)$ for all $A\in B(H)$ (Equation (2.7)); in coordinates $(\operatorname{tr}_K\rho)_{ij}=\sum_a\rho_{(i,a),(j,a)}$. The partial trace over the first factor is $\operatorname{tr}_H\rho\in B(K)$, $(\operatorname{tr}_H\rho)_{ab}=\sum_i\rho_{(i,a),(i,b)}$, characterised by $\operatorname{tr}[\operatorname{tr}_H(\rho)B]=\operatorname{tr}(\rho\,\mathbb 1\otimes B)$.
--
--   **Formalization Note** The book defines the partial trace by the duality (2.7); the explicit matrix formula is the unique operator satisfying it.
-- source:
--   Keyl, Fundamentals of Quantum Information Theory, arXiv:quant-ph/0202122v1, Equation (2.7), p. 15

import Mathlib

open scoped Matrix

namespace KeylQIT.Channels

/-- **Partial trace** over the second factor, Keyl, *Fundamentals of Quantum Information Theory*,
arXiv:quant-ph/0202122v1, Equation (2.7), p. 15. For `ρ ∈ B(H ⊗ K)`, with `H = ℂ^n`, `K = ℂ^m`
and `H ⊗ K = ℂ^(n × m)`, `tr_K ρ ∈ B(H)` is the operator with
`tr[tr_K(ρ) A] = tr(ρ (A ⊗ 1))` for all `A ∈ B(H)`; its matrix entries are
`(tr_K ρ)_{ij} = ∑_a ρ_{(i,a),(j,a)}`. -/
def partialTrace {n m : Type} [Fintype m] (ρ : Matrix (n × m) (n × m) ℂ) : Matrix n n ℂ :=
  fun i j => ∑ a, ρ (i, a) (j, a)

/-- **Partial trace** over the first factor: for `ρ ∈ B(H ⊗ K)`, `tr_H ρ ∈ B(K)` is the operator
with `tr[tr_H(ρ) B] = tr(ρ (1 ⊗ B))` for all `B ∈ B(K)`; entries
`(tr_H ρ)_{ab} = ∑_i ρ_{(i,a),(i,b)}`. -/
def partialTraceLeft {n m : Type} [Fintype n] (ρ : Matrix (n × m) (n × m) ℂ) : Matrix m m ℂ :=
  fun a b => ∑ i, ρ (i, a) (i, b)

end KeylQIT.Channels


