-- Prove2me | Definitions.hex_fb.hex_ac.Def_TomamichelThesis_PurDist_partialTrace
-- name    : TomamichelThesis_PurDist_partialTrace
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T13:25:31.893985+00:00
-- url     : https://prove2.me/theorems/fbac6ca0-d60e-52f9-a4da-265d9c5a91f6
-- title:
--   Partial trace $\operatorname{tr}_{\mathcal H'}$ and extensions
-- statement:
--   For $\bar\rho$ an operator on $\mathcal H\otimes\mathcal H'$ with $\mathcal H=\mathbb C^n$, $\mathcal H'=\mathbb C^m$, the **partial trace** over $\mathcal H'$ is the operator on $\mathcal H$ with entries $(\operatorname{tr}_{\mathcal H'}\bar\rho)_{ij}=\sum_a\bar\rho_{(i,a),(j,a)}$. A state $\bar\rho$ on $\mathcal H\otimes\mathcal H'$ with $\operatorname{tr}_{\mathcal H'}\bar\rho=\rho$ is an **extension** of $\rho$.
-- source:
--   arXiv:1203.2142v2, Section 2.2 (Purifications and Extensions), p. 38

import Mathlib

open scoped Matrix ComplexOrder

namespace TomamichelThesis.PurDist

/-- The **partial trace** `tr_{H′} : L(H ⊗ H′) → L(H)` over the second factor,
arXiv:1203.2142v2, Section 2.2 (p. 38): with `H = ℂ^n`, `H′ = ℂ^m` and `H ⊗ H′ = ℂ^(n × m)`,
`(tr_{H′} ρ̄)_{ij} = ∑_a ρ̄_{(i,a),(j,a)}`. A state `ρ̄` on `H ⊗ H′` is an **extension** of `ρ`
on `H` when `tr_{H′} ρ̄ = ρ` (p. 38). -/
def partialTrace {n m : Type} [Fintype m] (ρ : Matrix (n × m) (n × m) ℂ) : Matrix n n ℂ :=
  fun i j => ∑ a, ρ (i, a) (j, a)

end TomamichelThesis.PurDist


