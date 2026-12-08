-- Prove2me | Definitions.hex_5b.hex_95.Def_SuperaddPerm_Algorithm
-- name    : SuperaddPerm_Algorithm
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:30:57.618776+00:00
-- url     : https://prove2.me/theorems/5b95da2b-5429-5391-9ee0-da7cb179bfd7
-- title:
--   Deterministic polynomial-time algorithms that output permutation tuples (Turing machines, unary input)
-- statement:
--   An algorithm that, on input $M$, outputs an integer $N$ and a tuple $(\sigma_\theta)_{\theta\in\Theta}$ of permutations of $[N]$ is a function $f:\mathbb N\to\mathbb N\times\mathrm{List}(\mathrm{List}\,\mathbb N)$, $f(M)=(N,\text{tables})$, where the tables list for each $\theta$ (in a fixed order of $\Theta$) the images $\sigma_\theta(0),\dots,\sigma_\theta(N-1)$. It **runs in time polynomial in $M$** when it is computed by a deterministic multi-stack Turing machine (Mathlib's `Turing.TM2ComputableInPolyTime`) with the input $M$ written in unary and the output written in unary over a three-letter alphabet.
--
--   **Formalization Note** Unary input makes "polynomial in $M$" (Theorem 4.7, Corollary 4.9) a bound polynomial in $M$, not in $\log M$. Since the output size $N$ is at most polynomial in $M$ for the algorithms of the paper ($N\le M+o(M)$), the unary output encoding changes the time bound by a polynomial only.
-- source:
--   B. Lovitz and P. Wu, arXiv:2608.25961v2, Theorem 1.1, p. 4; Theorem 4.7, (166), p. 24; Corollary 4.9, p. 25

import Mathlib

/-!
# Deterministic polynomial-time algorithms producing permutation tuples

B. Lovitz and P. Wu, arXiv:2608.25961v2, Theorem 1.1 (p. 4), Theorem 4.7 (p. 24, (166)) and
Corollary 4.9 (p. 25).

An algorithm takes an input size `M` and outputs an integer `N` together with a tuple
`(σ_θ)_{θ ∈ Θ}` of permutations of `[N]`. It is modelled by a function
`f : ℕ → ℕ × List (List ℕ)`, `f M = (N, tables)`, where `tables` lists, for each `θ` in a fixed
order of `Θ`, the images `σ_θ(0), …, σ_θ(N − 1)`. "Runs in time polynomial in `M`" is Mathlib's
`Turing.TM2ComputableInPolyTime` (multi-stack Turing machines) for the **unary** encoding of the
input `M` (so the time bound is polynomial in `M`, not in `log M`) and a unary encoding of the
output over a three-letter alphabet.
-/

noncomputable section

namespace SuperaddPerm

/-- The input `M` in unary. -/
def unaryEnc (M : ℕ) : List Bool :=
  List.replicate M true

/-- The output `(N, tables)` over the alphabet `{0, 1, 2}`: `N` in unary, a separator `1`, then each
table as its entries in unary, each entry followed by `1`, each table followed by `2`. -/
def tablesEnc (x : ℕ × List (List ℕ)) : List (Fin 3) :=
  List.replicate x.1 0 ++ [1] ++
    (x.2.map fun row => (row.map fun v => List.replicate v 0 ++ [1]).flatten ++ [2]).flatten

/-- The tables of a tuple `σ : Θ → S_N`, listed in the fixed order `Fintype.equivFin Θ` of `Θ`. -/
def permTables {Θ : Type*} [Fintype Θ] {N : ℕ} (σ : Θ → Equiv.Perm (Fin N)) : List (List ℕ) :=
  (List.finRange (Fintype.card Θ)).map fun i =>
    (List.finRange N).map fun j => (σ ((Fintype.equivFin Θ).symm i) j).val

/-- `f` is computed by a deterministic Turing machine in time polynomial in the (unary) input
`M`. -/
def IsPolyTimeAlgorithm (f : ℕ → ℕ × List (List ℕ)) : Prop :=
  Nonempty (Turing.TM2ComputableInPolyTime unaryEnc tablesEnc f)

end SuperaddPerm


