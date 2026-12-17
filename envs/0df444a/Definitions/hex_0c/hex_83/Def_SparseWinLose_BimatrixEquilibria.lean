-- Prove2me | Definitions.hex_0c.hex_83.Def_SparseWinLose_BimatrixEquilibria
-- name    : SparseWinLose_BimatrixEquilibria
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T19:26:53.41926+00:00
-- url     : https://prove2.me/theorems/0c831ebb-95fd-5b16-a350-3537af81317f
-- title:
--   Payoffs, $\varepsilon$-Nash and $\varepsilon$-well-supported Nash equilibria of a bimatrix game
-- statement:
--   A bimatrix game $(A,B)$ has $n\times m$ real payoff matrices $A$ (row player) and $B$ (column player); players maximize. Mixed strategies are $x\in\Delta(n)$, $y\in\Delta(m)$ (the standard simplices) and the expected payoffs are $x^\top A y$ and $x^\top B y$.
--
--   - $(x,y)$ is an **$\varepsilon$-NE** if $x^\top A y+\varepsilon\ge x'^\top A y$ for all $x'\in\Delta(n)$ and $x^\top B y+\varepsilon\ge x^\top B y'$ for all $y'\in\Delta(m)$.
--   - $(x,y)$ is an **$\varepsilon$-WSNE** if $e_i^\top A y+\varepsilon\ge x'^\top A y$ for all $i$ with $x_i>0$ and all $x'\in\Delta(n)$, and $x^\top B e_j+\varepsilon\ge x^\top B y'$ for all $j$ with $y_j>0$ and all $y'\in\Delta(m)$.
--
--   The column-player clause is printed with $A$ on p. 4; it is the column player's condition and every use in the paper compares columns of $B$, so $B$ is used (a typo repair). The definitions are written for every real $\varepsilon$; for $\varepsilon<0$ no profile qualifies.
-- source:
--   Batziou, Fearnley, Ghosh and Savani, The Complexity of Sparse Win-Lose Bimatrix Games, arXiv:2602.18380v2, §3, pp. 3–4 (PDF 5–6)

import Mathlib

set_option autoImplicit false

namespace SparseWinLose

open scoped BigOperators

/-- **Expected payoff** `xᵀ M y` of a mixed-strategy profile in an `n × m` payoff matrix `M`
(Batziou, Fearnley, Ghosh and Savani, *The Complexity of Sparse Win-Lose Bimatrix Games*,
arXiv:2602.18380v2, §3, p. 3 (PDF 5): "Given a mixed profile (x, y) the expected payoffs to the
row and column players are x⊺Ay and x⊺By").

**Formalization Note** Rows and columns are `Fin n`, `Fin m` (the paper's `[n] = {0,…,n−1}`);
matrices are functions `Fin n → Fin m → ℝ`. -/
def payoff {n m : ℕ} (M : Fin n → Fin m → ℝ) (x : Fin n → ℝ) (y : Fin m → ℝ) : ℝ :=
  ∑ i, ∑ j, x i * M i j * y j

/-- **ε-Nash equilibrium** of the bimatrix game `(A, B)` (arXiv:2602.18380v2, §3, p. 4 (PDF 6)):
`x ∈ Δ(n)`, `y ∈ Δ(m)`, `xᵀAy + ε ≥ x′ᵀAy` for all `x′ ∈ Δ(n)` and `xᵀBy + ε ≥ xᵀBy′` for all
`y′ ∈ Δ(m)`. Payoffs are utilities (players maximize); `A` is the row player's and `B` the column
player's `n × m` payoff matrix.

**Formalization Note** `Δ(k)` is Mathlib's `stdSimplex ℝ (Fin k)` (nonnegative coordinates summing
to `1`). The paper defines the notion for `ε ≥ 0`; the definition is written for every real `ε`
(for `ε < 0` no profile qualifies, take `x′ = x`), which changes no instance with `ε ≥ 0`. -/
def IsEpsNE {n m : ℕ} (ε : ℝ) (A B : Fin n → Fin m → ℝ) (x : Fin n → ℝ) (y : Fin m → ℝ) :
    Prop :=
  x ∈ stdSimplex ℝ (Fin n) ∧ y ∈ stdSimplex ℝ (Fin m) ∧
    (∀ x' ∈ stdSimplex ℝ (Fin n), payoff A x' y ≤ payoff A x y + ε) ∧
    (∀ y' ∈ stdSimplex ℝ (Fin m), payoff B x y' ≤ payoff B x y + ε)

/-- **ε-well-supported Nash equilibrium** (ε-WSNE) of the bimatrix game `(A, B)`
(arXiv:2602.18380v2, §3, p. 4 (PDF 6)): `x ∈ Δ(n)`, `y ∈ Δ(m)`, and every pure strategy played with
positive probability is an ε-best response:
`e_iᵀAy + ε ≥ x′ᵀAy` for all `i ∈ supp(x)`, `x′ ∈ Δ(n)`, and
`xᵀBe_j + ε ≥ xᵀBy′` for all `j ∈ supp(y)`, `y′ ∈ Δ(m)`.

**Formalization Note** Source correction (typo): the column-player clause is printed
"x⊺Aej + ε ≥ x⊺Ay′" (with `A`); it is the column player's condition and every use in the paper
compares columns of `B` (e.g. Lemma 19, p. 32 (PDF 34): "(x∗)⊺·B′_j − (x∗)⊺·B′_j′"), so it is
stated with `B`. `e_i` is `Pi.single i 1`; `supp(x) = {i : x_i > 0}`. As for `IsEpsNE`, every real
`ε` is allowed (no profile qualifies when `ε < 0`). -/
def IsEpsWSNE {n m : ℕ} (ε : ℝ) (A B : Fin n → Fin m → ℝ) (x : Fin n → ℝ) (y : Fin m → ℝ) :
    Prop :=
  x ∈ stdSimplex ℝ (Fin n) ∧ y ∈ stdSimplex ℝ (Fin m) ∧
    (∀ i, 0 < x i → ∀ x' ∈ stdSimplex ℝ (Fin n),
      payoff A x' y ≤ payoff A (Pi.single i 1) y + ε) ∧
    (∀ j, 0 < y j → ∀ y' ∈ stdSimplex ℝ (Fin m),
      payoff B x y' ≤ payoff B x (Pi.single j 1) + ε)

end SparseWinLose


