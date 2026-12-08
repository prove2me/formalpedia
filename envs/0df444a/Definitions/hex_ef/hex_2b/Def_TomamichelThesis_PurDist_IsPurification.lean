-- Prove2me | Definitions.hex_ef.hex_2b.Def_TomamichelThesis_PurDist_IsPurification
-- name    : TomamichelThesis_PurDist_IsPurification
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T13:26:24.672877+00:00
-- url     : https://prove2.me/theorems/ef2ba262-9588-5fd2-af99-556355f313c6
-- title:
--   Rank-one operators $|\varphi\rangle\langle\varphi|$ and purifications
-- statement:
--   For a vector $\varphi$, $|\varphi\rangle\langle\varphi|$ is the rank-one operator with entries $\varphi_i\overline{\varphi_j}$; the thesis writes $\varphi$ for it. A vector $|\varphi\rangle\in\mathcal H\otimes\mathcal H'$ is a **purification** of an operator $\rho$ on $\mathcal H$ if $\operatorname{tr}_{\mathcal H'}|\varphi\rangle\langle\varphi|=\rho$. No normalization is imposed on $\varphi$: its squared norm is $\operatorname{tr}\rho$, so a sub-normalized state has sub-normalized purifications.
-- source:
--   arXiv:1203.2142v2, Section 2.2 (Purifications and Extensions), p. 38

import Mathlib
import Definitions.hex_fb.hex_ac.Def_TomamichelThesis_PurDist_partialTrace

open scoped Matrix ComplexOrder

namespace TomamichelThesis.PurDist

/-- The rank-one operator `|φ⟩⟨φ|` of a vector `φ ∈ ℂ^k`, entries `φ_i conj(φ_j)`. For a vector
`φ ∈ H ⊗ H′` the thesis writes `φ` for this operator (e.g. `P(φ, ϑ)`, p. 52). -/
def pureOp {k : Type} (φ : k → ℂ) : Matrix k k ℂ :=
  Matrix.vecMulVec φ (star φ)

/-- **Purification**, arXiv:1203.2142v2, Section 2.2 (p. 38): a vector `|φ⟩ ∈ H ⊗ H′` is a
purification of `ρ` on `H` when `tr_{H′} |φ⟩⟨φ| = ρ`. (No normalization of `φ` is imposed:
`‖φ‖² = tr ρ`, so sub-normalized states have sub-normalized purifications.) -/
def IsPurification {n m : Type} [Fintype m] (φ : n × m → ℂ) (ρ : Matrix n n ℂ) : Prop :=
  partialTrace (pureOp φ) = ρ

end TomamichelThesis.PurDist


