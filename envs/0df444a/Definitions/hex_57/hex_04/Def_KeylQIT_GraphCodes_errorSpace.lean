-- Prove2me | Definitions.hex_57.hex_04.Def_KeylQIT_GraphCodes_errorSpace
-- name    : KeylQIT_GraphCodes_errorSpace
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T13:16:55.39063+00:00
-- url     : https://prove2.me/theorems/5704abcf-7320-58d3-90fc-101f035707b6
-- title:
--   Error spaces 𝔈(Z) of (4.28) and the error space 𝔈 of "K errors" (span of 𝔈(Z), |Z| ≤ K)
-- statement:
--   Let $d,M\ge 0$ and $\mathcal K=\mathcal H_1^{\otimes M}$ with $\mathcal H_1=\mathbb C^d$. For a set $Z$ of tensor factors (an error configuration), the **error space**
--   $$\mathfrak E(Z)=\operatorname{span}\{A_1\otimes\cdots\otimes A_M\in\mathcal B(\mathcal K)\mid A_j\in\mathcal B(\mathcal H_1)\text{ arbitrary for } j\in Z,\ A_j=\mathbb 1\text{ otherwise}\}\qquad(4.28)$$
--   and the error space of **$K$ errors** is $\mathfrak E=\operatorname{span}\bigcup_{|Z|\le K}\mathfrak E(Z)$ (the length of $Z$ is $|Z|$).
--
--   **Formalization Note.** $(\mathbb C^d)^{\otimes M}$ is $\mathbb C^{\mathrm{Fin}\,M\to\mathrm{Fin}\,d}$ with the product basis $|j_1\dots j_M\rangle$, operators are matrices, and $\langle i|A_1\otimes\cdots\otimes A_M|j\rangle=\prod_m\langle i_m|A_m|j_m\rangle$ (`tensorOp`). The book labels the output vertices $Y=\{N+1,\dots,N+M\}$ and puts $A_j$ arbitrary for $j+N\in Z\subset Y$; here $Z$ is a `Finset (Fin M)` of 0-based factor positions, position $m$ being the vertex $N+m+1$. `errorSpaceUpTo d M K` is the supremum of the submodules $\mathfrak E(Z)$ over $|Z|\le K$, i.e. the span of their union.
-- source:
--   Keyl, Fundamentals of Quantum Information Theory, arXiv:quant-ph/0202122v1, Equation (4.28) and the definition of "corrects K errors", p. 52

import Mathlib

/-!
# Error spaces `𝔈(Z)` and `𝔈` ("corrects `K` errors") — Keyl, arXiv:quant-ph/0202122v1, (4.28), p. 52

Keyl, *Fundamentals of Quantum Information Theory*, arXiv:quant-ph/0202122v1, Section 4.4, p. 52
(PDF 53): `𝒦 = 𝓗₁^{⊗M}` with `𝓗₁ = ℂ^d`, output vertices `Y = {1 + N, …, M + N}`, and for each
`Z ⊂ Y`
`𝔈(Z) = span{A₁ ⊗ ⋯ ⊗ A_M ∈ 𝓑(𝒦) | A_j ∈ 𝓑(𝓗₁) arbitrary for j + N ∈ Z, A_j = 𝟙 otherwise}` (4.28).
"`𝔈` is now the span of all `𝔈(Z)` with `|Z| ≤ K` (i.e. the length of `Z` is less or equal to `K`)."

Encoding: `(ℂ^d)^{⊗M}` is `(Fin M → Fin d) → ℂ` with product basis `|j₁ … j_M⟩`; operators on it are
`Matrix (Fin M → Fin d) (Fin M → Fin d) ℂ`. The `m`-th tensor factor (`m : Fin M`, 0-based) is
the output vertex `N + m + 1`, so an error configuration `Z ⊂ Y` is a `Finset (Fin M)` of factor
positions and its length is `Z.card`.
-/

namespace KeylQIT.GraphCodes

open Matrix

/-- The tensor product `A₀ ⊗ ⋯ ⊗ A_{M-1}` of `M` operators on `ℂ^d`, as a matrix in the product basis
of `(ℂ^d)^{⊗M}`: `⟨i|A₀ ⊗ ⋯ ⊗ A_{M-1}|j⟩ = ∏_m ⟨i_m|A_m|j_m⟩`. -/
def tensorOp {d M : ℕ} (A : Fin M → Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin M → Fin d) (Fin M → Fin d) ℂ :=
  fun i j => ∏ m, A m (i m) (j m)

/-- The error space `𝔈(Z)` of (4.28): the span of all tensor products `A₀ ⊗ ⋯ ⊗ A_{M-1}` with
`A_m ∈ 𝓑(ℂ^d)` arbitrary for `m ∈ Z` and `A_m = 𝟙` otherwise. -/
def errorSpace (d M : ℕ) (Z : Finset (Fin M)) :
    Submodule ℂ (Matrix (Fin M → Fin d) (Fin M → Fin d) ℂ) :=
  Submodule.span ℂ
    {T | ∃ A : Fin M → Matrix (Fin d) (Fin d) ℂ, (∀ m, m ∉ Z → A m = 1) ∧ T = tensorOp A}

/-- The error space `𝔈` of "`K` errors" (p. 52): the span of all `𝔈(Z)` with `|Z| ≤ K`. -/
def errorSpaceUpTo (d M K : ℕ) : Submodule ℂ (Matrix (Fin M → Fin d) (Fin M → Fin d) ℂ) :=
  ⨆ (Z : Finset (Fin M)) (_ : Z.card ≤ K), errorSpace d M Z

end KeylQIT.GraphCodes


