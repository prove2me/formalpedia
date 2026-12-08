-- Prove2me | Definitions.hex_5a.hex_5c.Def_TomamichelThesis_PurDist_hatExt
-- name    : TomamichelThesis_PurDist_hatExt
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T13:25:54.997015+00:00
-- url     : https://prove2.me/theorems/5a5c3d4b-0578-55c8-ae65-cf94062bc383
-- title:
--   Direct-sum extension $\hat\rho=\rho\oplus(1-\operatorname{tr}\rho)$ on $\mathcal H\oplus\mathbb C$
-- statement:
--   For an operator $\rho$ on $\mathcal H=\mathbb C^n$, $\hat\rho:=\rho\oplus(1-\operatorname{tr}\rho)$ is the block-diagonal operator on $\mathcal H\oplus\mathbb C$ with block $\rho$ on $\mathcal H$ and the scalar $1-\operatorname{tr}\rho$ on the added one-dimensional summand. For $\rho\in\mathcal S_\le(\mathcal H)$ it is a normalized state.
-- source:
--   arXiv:1203.2142v2, Lemma 3.1, p. 49

import Mathlib

open scoped Matrix ComplexOrder

namespace TomamichelThesis.PurDist

/-- The **direct-sum extension** `ρ̂ := ρ ⊕ (1 − tr ρ)` on `H ⊕ ℂ`, Tomamichel,
arXiv:1203.2142v2, Lemma 3.1, p. 49: the block-diagonal operator with block `ρ` on `H = ℂ^n`
and the scalar `1 − tr ρ` on the added one-dimensional summand (index `Unit`). For
`ρ ∈ S≤(H)` it is a normalized state on `H ⊕ ℂ`. -/
def hatExt {n : Type} [Fintype n] (ρ : Matrix n n ℂ) : Matrix (n ⊕ Unit) (n ⊕ Unit) ℂ :=
  Matrix.fromBlocks ρ 0 0 (fun _ _ => 1 - ρ.trace)

end TomamichelThesis.PurDist


