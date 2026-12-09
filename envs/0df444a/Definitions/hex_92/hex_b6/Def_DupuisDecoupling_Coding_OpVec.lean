-- Prove2me | Definitions.hex_92.hex_b6.Def_DupuisDecoupling_Coding_OpVec
-- name    : DupuisDecoupling_Coding_OpVec
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-09T12:51:28.932165+00:00
-- url     : https://prove2.me/theorems/92b6b4ff-eabf-5a44-91a4-752c3b2246fe
-- title:
--   The transformations $\mathrm{op}_{A\to B}$ and $\mathrm{vec}$ (§2.6)
-- statement:
--   With standard orthonormal bases $\{|a_i\rangle\}$, $\{|b_j\rangle\}$ (p. 27), $\mathrm{op}_{A\to B}:A\otimes B\to L(A,B)$ is the linear map with
--   $$\mathrm{op}_{A\to B}(|a_i\rangle|b_j\rangle)=|b_j\rangle\langle a_i|,$$
--   and $\mathrm{vec}:L(A,B)\to A\otimes B$, $\mathrm{vec}(|b_j\rangle\langle a_i|)=|a_i\rangle|b_j\rangle$, is its inverse (p. 30).
--
--   **Formalization Note** The standard bases are the canonical bases of the index types. `op ψ` takes a vector indexed by $a\times b$ whose first factor is the input: $(\mathrm{op}\,\psi)_{j,i}=\psi(i,j)$. For $|\psi\rangle\in A\otimes B$ the thesis's $\mathrm{op}_{B\to A}(|\psi\rangle)$ (input $B$) is `op (ψ ∘ Prod.swap)`. `vec M (i, j) = M j i`.
-- source:
--   Dupuis, The decoupling approach to quantum information theory, arXiv:1004.1641v1, §2.6, pp. 27 and 30

import Mathlib

/-!
Dupuis, *The decoupling approach to quantum information theory*, arXiv:1004.1641v1, §2.6,
pp. 27 and 30 (PDF 39, 42).

"Endow A and B with standard orthonormal bases {|a_i⟩^A} and {|b_i⟩^B} respectively, and let
op_{A→B} : A ⊗ B → L(A, B) be defined as op_{A→B}(|a_i⟩|b_j⟩) = |b_j⟩⟨a_i| ∀ i, j." (p. 27)
"For any pair of systems A and B, define vec : L(A, B) → A ⊗ B as the transformation
vec(|b_j⟩⟨a_i|) = |a_i⟩|b_j⟩. It is simply the inverse of op." (p. 30)

The standard bases are the canonical bases of the index types. A vector of `A ⊗ B` is a
function `a × b → ℂ`; an operator `L(A, B)` is a matrix `Matrix b a ℂ`. `op ψ` is
`op_{A→B}(ψ)` for `ψ` indexed by `a × b` (the first factor is the input). For a vector of
`A ⊗ B` whose *second* factor is the input (the thesis's `op_{B→A}(|ψ⟩^{AB})`), compose with
`Prod.swap`: `op_{B→A}(ψ) = op (ψ ∘ Prod.swap)`.
-/

open Matrix

namespace DupuisDecoupling.Coding

/-- `op_{A→B} : A ⊗ B → L(A, B)`, the linear map with `op(|a_i⟩|b_j⟩) = |b_j⟩⟨a_i|`; on a vector
`ψ = Σ α_{ij}|a_i⟩|b_j⟩` it gives `Σ α_{ij}|b_j⟩⟨a_i|`, i.e. `(op ψ)_{j,i} = ψ(i, j)`. -/
def op {a b : Type} (ψ : a × b → ℂ) : Matrix b a ℂ :=
  Matrix.of fun j i => ψ (i, j)

/-- `vec : L(A, B) → A ⊗ B`, the linear map with `vec(|b_j⟩⟨a_i|) = |a_i⟩|b_j⟩`, the inverse
of `op`: `vec(M)(i, j) = M_{j,i}`. -/
def vec {a b : Type} (M : Matrix b a ℂ) : a × b → ℂ :=
  fun p => M p.2 p.1

end DupuisDecoupling.Coding


