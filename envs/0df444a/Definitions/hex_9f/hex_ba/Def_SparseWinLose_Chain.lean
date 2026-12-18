-- Prove2me | Definitions.hex_9f.hex_ba.Def_SparseWinLose_Chain
-- name    : SparseWinLose_Chain
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-17T21:58:30.062482+00:00
-- url     : https://prove2.me/theorems/9fba91d0-5caf-5409-a3a0-385223c27141
-- title:
--   Classes and search problems for the simulation chain of Theorem 6
-- statement:
--   Infrastructure for the chain of simulations in the proof of Theorem 6 (each simulation is applied to one player's matrix, and the players are swapped between steps).
--
--   1. $\mathrm{GameWSNE}(P,\varepsilon)$ is the search problem whose instances are codes of rational $n\times m$ games $(A,B)$ with $n,m\ge 1$ in a class $P$. Its answers are codes of rational profiles $(x,y)$ forming an $\varepsilon(\max(n,m))$-well-supported Nash equilibrium.
--   2. $\varepsilon_{a,c}(N)=1/(aN^c)$ is the family of approximation bounds used along the chain.
--   3. The side patterns $\mathrm{Side}_0,\dots,\mathrm{Side}_4$ constrain one matrix $M$, applied to $M=A$ and to $M=B^{\top}$:
--      - $\mathrm{Side}_0$ is the pattern of Definition 5.2;
--      - $\mathrm{Side}_1$ is the pattern of Definition 6.1 with every column non-zero;
--      - $\mathrm{Side}_2$ and $\mathrm{Side}_3$ are the patterns of Definitions 6.2 and 6.3, with every column non-zero and at most three $1$s per column;
--      - $\mathrm{Side}_4$ asks for a $\{0,1\}$-valued, $3$-sparse matrix with non-zero columns.
--   4. $\mathrm{Gm}(p,q)$ is the class of games $(A,B)$ with $p(A)$ and $q(B^{\top})$.
--
--   The extra conditions (non-zero columns, at most three $1$s per column) are invariants of the chain. They make the simulation theorems applicable: every row of the other player's matrix is non-zero, and every non-simple column contains a $2$.
-- source:
--   The Complexity of Sparse Win-Lose Bimatrix Games, arXiv:2602.18380v2, proof of Theorem 6 (p. 20, PDF 22) and Definitions 5.2, 6.1, 6.2, 6.3 (pp. 11, 14, 16, 18)

import Mathlib
import Definitions.hex_ec.hex_24.Def_SparseWinLose_SearchProblems
import Definitions.hex_f3.hex_d3.Def_SparseWinLose_GameClasses

set_option autoImplicit false

namespace SparseWinLose
namespace Chain

/-- **Finding an ε-WSNE of a game in a class `P`**: an instance is the code `gameCode n m A B` of a
rational `n × m` game (`n, m ≥ 1`) with `P n m A B` (on the real matrices); an answer is the code
`profileCode n m x y` of rational vectors forming an `ε (max n m)`-WSNE. -/
noncomputable def GameWSNE (P : (n m : ℕ) → (Fin n → Fin m → ℝ) → (Fin n → Fin m → ℝ) → Prop)
    (ε : ℕ → ℝ) : TetrisHard.Rows.SearchProblem where
  valid s := ∃ (n m : ℕ) (A B : Fin n → Fin m → ℚ),
    1 ≤ n ∧ 1 ≤ m ∧ P n m (realM A) (realM B) ∧ s = gameCode n m A B
  answer s t := ∃ (n m : ℕ) (A B : Fin n → Fin m → ℚ) (x : Fin n → ℚ) (y : Fin m → ℚ),
    1 ≤ n ∧ 1 ≤ m ∧ P n m (realM A) (realM B) ∧ s = gameCode n m A B ∧
      t = profileCode n m x y ∧ IsEpsWSNE (ε (max n m)) (realM A) (realM B) (realV x) (realV y)

/-- The approximation `ε(N) = 1 / (a · N^c)`. -/
noncomputable def epsF (a c N : ℕ) : ℝ := 1 / ((a : ℝ) * (N : ℝ) ^ c)

/-- Every column of `M` has a non-zero entry. -/
def NZCols {n m : ℕ} (M : Fin n → Fin m → ℝ) : Prop := ∀ j, ∃ i, M i j ≠ 0

/-- Every column of `M` has at most three entries equal to `1`. -/
def ColOnes3 {n m : ℕ} (M : Fin n → Fin m → ℝ) : Prop := ∀ j, cnt (fun i => M i j) {1} ≤ 3

/-- Stage 0 side (Definition 5.2 pattern). -/
def Side0 (n m : ℕ) (M : Fin n → Fin m → ℝ) : Prop := Re52Side M
/-- Stage 1 side (Definition 6.1 pattern) with non-zero columns. -/
def Side1 (n m : ℕ) (M : Fin n → Fin m → ℝ) : Prop := Stage1Side M ∧ NZCols M
/-- Stage 2 side (Definition 6.2 pattern) with non-zero columns and at most three 1s per column. -/
def Side2 (n m : ℕ) (M : Fin n → Fin m → ℝ) : Prop := Stage2Side M ∧ NZCols M ∧ ColOnes3 M
/-- Stage 3 side (Definition 6.3 pattern) with non-zero columns and at most three 1s per column. -/
def Side3 (n m : ℕ) (M : Fin n → Fin m → ℝ) : Prop := Stage3Side M ∧ NZCols M ∧ ColOnes3 M
/-- Final side: `{0, 1}`-valued, 3-sparse, non-zero columns. -/
def Side4 (n m : ℕ) (M : Fin n → Fin m → ℝ) : Prop :=
  IsValued {0, 1} M ∧ IsSparse 3 M ∧ NZCols M

/-- The game class: `A` satisfies the side pattern `p` and `Bᵀ` satisfies `q`. -/
def Gm (p q : (n m : ℕ) → (Fin n → Fin m → ℝ) → Prop) (n m : ℕ) (A B : Fin n → Fin m → ℝ) :
    Prop := p n m A ∧ q m n (tr B)

end Chain
end SparseWinLose


