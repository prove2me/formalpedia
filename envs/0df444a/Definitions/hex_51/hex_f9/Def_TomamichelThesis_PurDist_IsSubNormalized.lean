-- Prove2me | Definitions.hex_51.hex_f9.Def_TomamichelThesis_PurDist_IsSubNormalized
-- name    : TomamichelThesis_PurDist_IsSubNormalized
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T13:25:31.822163+00:00
-- url     : https://prove2.me/theorems/51f9f070-d61b-57db-9713-eec51b9bcbe9
-- title:
--   Sub-normalized states $\mathcal S_\le(\mathcal H)$ and normalized states $\mathcal S_=(\mathcal H)$
-- statement:
--   For a finite-dimensional Hilbert space $\mathcal H=\mathbb C^n$, the **sub-normalized states** are $\mathcal S_\le(\mathcal H)=\{\rho\in\mathcal P(\mathcal H):0<\operatorname{tr}\rho\le1\}$ and the **normalized states** are $\mathcal S_=(\mathcal H)=\{\rho\in\mathcal P(\mathcal H):\operatorname{tr}\rho=1\}$, where $\mathcal P(\mathcal H)$ is the set of positive semidefinite operators. The zero operator is not a sub-normalized state.
-- source:
--   arXiv:1203.2142v2, Section 2.2.1, p. 35

import Mathlib

open scoped Matrix ComplexOrder

namespace TomamichelThesis.PurDist

/-- **Sub-normalized states** `S≤(H)`, Tomamichel, *A Framework for Non-Asymptotic Quantum
Information Theory*, arXiv:1203.2142v2, Section 2.2.1, p. 35:
`S≤(H) := {ρ ∈ P(H) : 0 < tr(ρ) ≤ 1}`. The finite-dimensional Hilbert space `H` is `ℂ^n` for a
finite index type `n`; `ρ` is a positive semidefinite matrix. The zero operator is excluded. -/
def IsSubNormalized {n : Type} [Fintype n] (ρ : Matrix n n ℂ) : Prop :=
  ρ.PosSemidef ∧ 0 < ρ.trace.re ∧ ρ.trace.re ≤ 1

/-- **Normalized states** `S=(H)`, arXiv:1203.2142v2, Section 2.2.1, p. 35:
`S=(H) := {ρ ∈ P(H) : tr(ρ) = 1}`. -/
def IsNormalized {n : Type} [Fintype n] (ρ : Matrix n n ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

end TomamichelThesis.PurDist


