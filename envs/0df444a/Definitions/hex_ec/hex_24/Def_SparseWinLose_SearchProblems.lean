-- Prove2me | Definitions.hex_ec.hex_24.Def_SparseWinLose_SearchProblems
-- name    : SparseWinLose_SearchProblems
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T19:44:59.894415+00:00
-- url     : https://prove2.me/theorems/ec24bfb0-abba-536d-8b6b-966989a6bf67
-- title:
--   Search problems: $\varepsilon$-RePolymatrix, $\varepsilon$-ReBimatrix$(m)$, and $N^{-c}$-WSNE / $N^{-c}$-NE of 3-sparse win–lose games
-- statement:
--   Finite-string search problems (validity predicate and answer relation on bit strings, the published `TetrisHard.Rows.SearchProblem`); games and strategies are rational and coded with the published `encRatMatrix`, `encRatVec`, `encRatRect`.
--
--   - **`RePolymatrix ε`**: instances are codes of $n$-player two-action rational polymatrix games in the class of Definition 5.1 (with $A^{ii}=0$); answers are codes of rational probabilities $p_i$ of action 1 forming an $\varepsilon$-WSNE.
--   - **`ReBimatrix ε`** ($\varepsilon:\mathbb N\to\mathbb R$): instances are codes of rational $m\times m$ games, $m\ge1$, in the class of Definition 5.2; answers are codes of rational $(x,y)$ forming an $\varepsilon(m)$-WSNE.
--   - **`SparseWinLoseWSNE c`** / **`SparseWinLoseNE c`**: instances are codes of $n\times m$ games ($n,m\ge1$) that are $\{0,1\}$-valued and 3-sparse; answers are codes of rational $(x,y)$ forming an $\varepsilon$-WSNE / $\varepsilon$-NE with $\varepsilon=1/N^c$, $N=\max(n,m)$.
--
--   Every valid instance has an answer (rational games have rational Nash equilibria).
-- source:
--   Batziou, Fearnley, Ghosh and Savani, The Complexity of Sparse Win-Lose Bimatrix Games, arXiv:2602.18380v2, Definitions 5.1, 5.2, pp. 11 (PDF 13); Theorem 6 and Corollary 1, p. 20 (PDF 22)

import Mathlib
import Definitions.hex_e2.hex_72.Def_TetrisHard_Rows_Search
import Definitions.hex_ef.hex_69.Def_CardinalMatching_encRatMatrix
import Definitions.hex_b7.hex_bc.Def_PacingComplexity_encRatRect
import Definitions.hex_0c.hex_83.Def_SparseWinLose_BimatrixEquilibria
import Definitions.hex_60.hex_cc.Def_SparseWinLose_Sparsity
import Definitions.hex_f6.hex_ff.Def_SparseWinLose_Polymatrix
import Definitions.hex_f3.hex_d3.Def_SparseWinLose_GameClasses

set_option autoImplicit false

namespace SparseWinLose

/-- A rational matrix read as a real one. -/
def realM {n m : ℕ} (A : Fin n → Fin m → ℚ) : Fin n → Fin m → ℝ := fun i j => (A i j : ℝ)

/-- A rational vector read as a real one. -/
def realV {n : ℕ} (x : Fin n → ℚ) : Fin n → ℝ := fun i => (x i : ℝ)

/-- A rational two-action polymatrix game read as a real one. -/
def realPoly {n : ℕ} (G : Fin n → Fin n → Fin 2 → Fin 2 → ℚ) : Fin n → Fin n → Fin 2 → Fin 2 → ℝ :=
  fun i j a b => (G i j a b : ℝ)

/-- The mixed-strategy profile of a two-action polymatrix game given by the probabilities `p i`
with which the players play action `1`: `σ i = (1 − p i, p i)`. -/
def mixOfProb {n : ℕ} (p : Fin n → ℚ) : Fin n → Fin 2 → ℝ := fun i => ![1 - (p i : ℝ), (p i : ℝ)]

/-- **Binary code of a rational two-action polymatrix game** with `n` players: its `2n × 2n` block
payoff matrix (row `(i, a)`, column `(j, b)` holds `A^{ij}_{ab}`, the pair `(i, a)` numbered
`2i + a` by `finProdFinEquiv`), written by the public `CardinalMatching.encRatMatrix`. -/
def polyCode (n : ℕ) (G : Fin n → Fin n → Fin 2 → Fin 2 → ℚ) : List Bool :=
  CardinalMatching.encRatMatrix (n * 2) (fun α β =>
    G (finProdFinEquiv.symm α).1 (finProdFinEquiv.symm β).1
      (finProdFinEquiv.symm α).2 (finProdFinEquiv.symm β).2)

/-- **Binary code of a rational `n × m` bimatrix game** `(A, B)`: the public
`PacingComplexity.encRatRect` code of `A` followed by that of `B`. -/
def gameCode (n m : ℕ) (A B : Fin n → Fin m → ℚ) : List Bool :=
  PacingComplexity.encRatRect n m A ++ PacingComplexity.encRatRect n m B

/-- **Binary code of a rational strategy profile** `(x, y)`: the public `CardinalMatching.encRatVec`
codes of `x` and of `y`. -/
def profileCode (n m : ℕ) (x : Fin n → ℚ) (y : Fin m → ℚ) : List Bool :=
  CardinalMatching.encRatVec n x ++ CardinalMatching.encRatVec m y

/-- **The ε-RePolymatrix problem** (arXiv:2602.18380v2, Definition 5.1, p. 11 (PDF 13): "The
ε-RePolymatrix problem is to find an ε-WSNE of a polymatrix game satisfying the assumptions given
above, for a given ε > 0").
* An instance is the code `polyCode n G` of a rational two-action polymatrix game `G` with `n`
  players in the class of Definition 5.1 (`IsRestricted`), with `G i i = 0`.
* An answer is the code `encRatVec n p` of rational probabilities `p i` of action `1` such that
  the profile `σ i = (1 − p i, p i)` is an ε-WSNE of `G` (`IsPolyWSNE`; this forces `0 ≤ p i ≤ 1`).

**Formalization Note** A finite-string search problem (`TetrisHard.Rows.SearchProblem`), the
setting of the published PPAD definitions. The entries `G i i`, which the paper does not define,
are fixed to `0` so that a game has one code. Rational answers lose nothing: a rational polymatrix
game has a rational Nash equilibrium, which is an ε-WSNE for every `ε ≥ 0`. -/
noncomputable def RePolymatrix (ε : ℝ) : TetrisHard.Rows.SearchProblem where
  valid s := ∃ (n : ℕ) (G : Fin n → Fin n → Fin 2 → Fin 2 → ℚ),
    IsRestricted (realPoly G) ∧ (∀ i a b, G i i a b = 0) ∧ s = polyCode n G
  answer s t := ∃ (n : ℕ) (G : Fin n → Fin n → Fin 2 → Fin 2 → ℚ) (p : Fin n → ℚ),
    IsRestricted (realPoly G) ∧ (∀ i a b, G i i a b = 0) ∧ s = polyCode n G ∧
      t = CardinalMatching.encRatVec n p ∧ IsPolyWSNE ε (realPoly G) (mixOfProb p)

/-- **The ε-ReBimatrix(m) problem** (arXiv:2602.18380v2, Definition 5.2, p. 11 (PDF 13): "The
ε-ReBimatrix(m) problem is to find an ε-WSNE of a bimatrix game (A, B) satisfying the assumptions
given above, for a given ε > 0").
* An instance is the code `gameCode m m A B` of a rational square `m × m` game, `m ≥ 1`, in the
  class of Definition 5.2 (`IsReBimatrixGame`).
* An answer is the code `profileCode m m x y` of rational vectors that, as real vectors, form an
  `ε m`-WSNE of `(A, B)`.

**Formalization Note** The approximation `ε` may depend on the size `m` (Theorem 2's bound is
`1/(48m)`), so it is a function `ε : ℕ → ℝ`; positivity is a hypothesis of the theorems. `m ≥ 1`
excludes the empty game, which has no mixed strategies. -/
noncomputable def ReBimatrix (ε : ℕ → ℝ) : TetrisHard.Rows.SearchProblem where
  valid s := ∃ (m : ℕ) (A B : Fin m → Fin m → ℚ),
    1 ≤ m ∧ IsReBimatrixGame (realM A) (realM B) ∧ s = gameCode m m A B
  answer s t := ∃ (m : ℕ) (A B : Fin m → Fin m → ℚ) (x y : Fin m → ℚ),
    1 ≤ m ∧ IsReBimatrixGame (realM A) (realM B) ∧ s = gameCode m m A B ∧
      t = profileCode m m x y ∧ IsEpsWSNE (ε m) (realM A) (realM B) (realV x) (realV y)

/-- A **3-sparse win–lose bimatrix game** (arXiv:2602.18380v2, §3, p. 4 (PDF 6); Theorem 6 and
Corollary 1, p. 20 (PDF 22)): `A` and `B` are `{0, 1}`-valued and 3-sparse. -/
def IsSparseWinLoseGame {n m : ℕ} (A B : Fin n → Fin m → ℝ) : Prop :=
  IsValuedGame {0, 1} A B ∧ IsSparseGame 3 A B

/-- **Finding an `N^{-c}`-WSNE of a 3-sparse win–lose bimatrix game** (the problem of Theorem 6,
arXiv:2602.18380v2, p. 20 (PDF 22)).
* An instance is the code `gameCode n m A B` of an `n × m` game (`n, m ≥ 1`) that is `{0, 1}`-valued
  and 3-sparse.
* An answer is the code `profileCode n m x y` of rational vectors forming an ε-WSNE with
  `ε = 1 / N^c`, `N = max n m` the larger number of actions.

**Formalization Note** "ε ∈ O(1/poly(n))" is read through the size `N = max n m` of the game (the
number of actions of a player); `n + m` would be polynomially equivalent. -/
noncomputable def SparseWinLoseWSNE (c : ℕ) : TetrisHard.Rows.SearchProblem where
  valid s := ∃ (n m : ℕ) (A B : Fin n → Fin m → ℚ),
    1 ≤ n ∧ 1 ≤ m ∧ IsSparseWinLoseGame (realM A) (realM B) ∧ s = gameCode n m A B
  answer s t := ∃ (n m : ℕ) (A B : Fin n → Fin m → ℚ) (x : Fin n → ℚ) (y : Fin m → ℚ),
    1 ≤ n ∧ 1 ≤ m ∧ IsSparseWinLoseGame (realM A) (realM B) ∧ s = gameCode n m A B ∧
      t = profileCode n m x y ∧
      IsEpsWSNE (1 / ((max n m : ℕ) : ℝ) ^ c) (realM A) (realM B) (realV x) (realV y)

/-- **Finding an `N^{-c}`-NE of a 3-sparse win–lose bimatrix game** (the problem of Corollary 1,
arXiv:2602.18380v2, p. 20 (PDF 22)). Same instances as `SparseWinLoseWSNE`; an answer is the code of
rational vectors forming an ε-NE (`IsEpsNE`) with `ε = 1 / N^c`, `N = max n m`. -/
noncomputable def SparseWinLoseNE (c : ℕ) : TetrisHard.Rows.SearchProblem where
  valid s := ∃ (n m : ℕ) (A B : Fin n → Fin m → ℚ),
    1 ≤ n ∧ 1 ≤ m ∧ IsSparseWinLoseGame (realM A) (realM B) ∧ s = gameCode n m A B
  answer s t := ∃ (n m : ℕ) (A B : Fin n → Fin m → ℚ) (x : Fin n → ℚ) (y : Fin m → ℚ),
    1 ≤ n ∧ 1 ≤ m ∧ IsSparseWinLoseGame (realM A) (realM B) ∧ s = gameCode n m A B ∧
      t = profileCode n m x y ∧
      IsEpsNE (1 / ((max n m : ℕ) : ℝ) ^ c) (realM A) (realM B) (realV x) (realV y)

end SparseWinLose


