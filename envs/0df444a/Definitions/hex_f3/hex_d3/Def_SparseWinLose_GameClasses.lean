-- Prove2me | Definitions.hex_f3.hex_d3.Def_SparseWinLose_GameClasses
-- name    : SparseWinLose_GameClasses
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T19:36:00.760893+00:00
-- url     : https://prove2.me/theorems/f3d3ebed-abfb-5ac4-94aa-32ec9635cb23
-- title:
--   Payoff-pattern classes: Definition 5.2 and stage 1, 2, 3 games (Definitions 6.1–6.3)
-- statement:
--   Each class constrains every column and every row of $A$ and of $B^\top$ ("all other entries are 0" in every alternative); the `…Side M` predicates state the constraints for one matrix and the game predicates ask them of $A$ and $B^\top$.
--
--   - **Definition 5.2** (`IsReBimatrixGame`): 3-sparse and $\{0,1,2,8\}$-valued; every column has one or two 1s (and nothing else), or one 8 and at most two entries from $\{1,2\}$; every row has at most three entries from $\{1,2\}$, or exactly two 8s. (Square shape is imposed where the class is used.)
--   - **Stage 1** (Definition 6.1): columns: at most three non-zero entries in $\{1,2\}$ with at most one 2, or a single 4 with at most three 1s; rows: at most three 1s, or a single 2 with at most one 1, or exactly two 4s.
--   - **Stage 2** (Definition 6.2): columns: at most four non-zero entries in $\{1,2\}$ with at most one 2; rows: at most three 1s, or a single 2 with at most one 1, or exactly two 2s; and each column holding one of the 2s of a row with exactly two 2s contains exactly one 1.
--   - **Stage 3** (Definition 6.3): stage 2 columns; rows: at most three 1s, or a single 2 with at most one 1.
-- source:
--   Batziou, Fearnley, Ghosh and Savani, The Complexity of Sparse Win-Lose Bimatrix Games, arXiv:2602.18380v2, Definitions 5.2, 6.1, 6.2, 6.3, pp. 11, 14, 16, 18 (PDF 13, 16, 18, 20)

import Mathlib
import Definitions.hex_60.hex_cc.Def_SparseWinLose_Sparsity

set_option autoImplicit false

namespace SparseWinLose

/-! Payoff-pattern classes of Definitions 5.2, 6.1, 6.2 and 6.3 (arXiv:2602.18380v2). Each class
constrains "every column of A and Bᵀ" and "every row of A and Bᵀ"; the `…Side M` predicate states
the constraints for one matrix `M` (used with `M = A` and `M = Bᵀ`), and the game predicate asks
them of both. "All other entries are 0s" is read into every alternative. -/

/-- The transpose `Bᵀ` of an `n × m` matrix, as an `m × n` matrix. -/
def tr {n m : ℕ} (B : Fin n → Fin m → ℝ) : Fin m → Fin n → ℝ := fun j i => B i j

/-- Column pattern of Definition 5.2 (p. 11 (PDF 13)): "either has one or two 1s, or has one 8 and
at most two entries from {1, 2}, and all other entries are 0s". -/
def Re52Col {n : ℕ} (v : Fin n → ℝ) : Prop :=
  ((∀ i, v i = 0 ∨ v i = 1) ∧ (cnt v {1} = 1 ∨ cnt v {1} = 2)) ∨
    ((∀ i, v i ∈ ({0, 1, 2, 8} : Set ℝ)) ∧ cnt v {8} = 1 ∧ cnt v {1, 2} ≤ 2)

/-- Row pattern of Definition 5.2 (p. 11 (PDF 13)): "either has at most three entries from
{1, 2}, or has exactly two 8s, and all other entries are 0s". -/
def Re52Row {m : ℕ} (v : Fin m → ℝ) : Prop :=
  ((∀ j, v j ∈ ({0, 1, 2} : Set ℝ)) ∧ cnt v {1, 2} ≤ 3) ∨
    ((∀ j, v j = 0 ∨ v j = 8) ∧ cnt v {8} = 2)

/-- One side (`A` or `Bᵀ`) of Definition 5.2: `{0, 1, 2, 8}`-valued, 3-sparse, every column of
pattern `Re52Col` and every row of pattern `Re52Row`. -/
def Re52Side {n m : ℕ} (M : Fin n → Fin m → ℝ) : Prop :=
  IsValued {0, 1, 2, 8} M ∧ IsSparse 3 M ∧ (∀ j, Re52Col (fun i => M i j)) ∧ ∀ i, Re52Row (M i)

/-- **The game class of ε-ReBimatrix(m)** (arXiv:2602.18380v2, Definition 5.2, p. 11 (PDF 13)):
`(A, B)` is 3-sparse and `{0, 1, 2, 8}`-valued and every column (row) of `A` and of `Bᵀ` has the
column (row) pattern above.

**Formalization Note** Definition 5.2 takes square `m × m` matrices; the predicate is written for
`n × m` matrices and the square shape is imposed where the class is used (the search problem
`ReBimatrix`, Theorem 3, Lemma 5). -/
def IsReBimatrixGame {n m : ℕ} (A B : Fin n → Fin m → ℝ) : Prop :=
  Re52Side A ∧ Re52Side (tr B)

/-- Column pattern of a stage 1 game (Definition 6.1, p. 14 (PDF 16)): "(i) At most three non-zero
payoffs in the set {1, 2} with at most one 2, or (ii) A single 4 payoff along with at most three
1s". -/
def Stage1Col {n : ℕ} (v : Fin n → ℝ) : Prop :=
  ((∀ i, v i ∈ ({0, 1, 2} : Set ℝ)) ∧ cnt v {1, 2} ≤ 3 ∧ cnt v {2} ≤ 1) ∨
    ((∀ i, v i ∈ ({0, 1, 4} : Set ℝ)) ∧ cnt v {4} = 1 ∧ cnt v {1} ≤ 3)

/-- Row pattern of a stage 1 game (Definition 6.1, p. 14 (PDF 16)): "(i) At most three 1 payoffs,
or (ii) A single 2 along with at most one 1, or (iii) Exactly two 4 payoffs". -/
def Stage1Row {m : ℕ} (v : Fin m → ℝ) : Prop :=
  ((∀ j, v j = 0 ∨ v j = 1) ∧ cnt v {1} ≤ 3) ∨
    ((∀ j, v j ∈ ({0, 1, 2} : Set ℝ)) ∧ cnt v {2} = 1 ∧ cnt v {1} ≤ 1) ∨
    ((∀ j, v j = 0 ∨ v j = 4) ∧ cnt v {4} = 2)

/-- One side of Definition 6.1: "A′ satisfies the requirements of a stage 1 game" (Lemma 5). -/
def Stage1Side {n m : ℕ} (M : Fin n → Fin m → ℝ) : Prop :=
  (∀ j, Stage1Col (fun i => M i j)) ∧ ∀ i, Stage1Row (M i)

/-- **Stage 1 game** (arXiv:2602.18380v2, Definition 6.1, p. 14 (PDF 16)): `A` and `Bᵀ` both
satisfy the stage 1 column and row patterns. -/
def IsStage1Game {n m : ℕ} (A B : Fin n → Fin m → ℝ) : Prop :=
  Stage1Side A ∧ Stage1Side (tr B)

/-- Column pattern of stage 2 and stage 3 games (Definitions 6.2, 6.3, pp. 16, 18 (PDF 18, 20)):
"at most four non-zero payoffs in the set {1, 2} with at most one 2". -/
def Stage2Col {n : ℕ} (v : Fin n → ℝ) : Prop :=
  (∀ i, v i ∈ ({0, 1, 2} : Set ℝ)) ∧ cnt v {1, 2} ≤ 4 ∧ cnt v {2} ≤ 1

/-- Row pattern of a stage 3 game (Definition 6.3, p. 18 (PDF 20)): "(i) At most three 1 payoffs,
or (ii) A single 2 along with at most one 1". -/
def Stage3Row {m : ℕ} (v : Fin m → ℝ) : Prop :=
  ((∀ j, v j = 0 ∨ v j = 1) ∧ cnt v {1} ≤ 3) ∨
    ((∀ j, v j ∈ ({0, 1, 2} : Set ℝ)) ∧ cnt v {2} = 1 ∧ cnt v {1} ≤ 1)

/-- Row pattern of a stage 2 game (Definition 6.2, p. 16 (PDF 18)): a stage 3 row, or "(iii) Exactly
two 2 payoffs". -/
def Stage2Row {m : ℕ} (v : Fin m → ℝ) : Prop :=
  Stage3Row v ∨ ((∀ j, v j = 0 ∨ v j = 2) ∧ cnt v {2} = 2)

/-- One side of Definition 6.2, including its last clause (p. 16 (PDF 18)): "if a row contains
exactly two 2 payoffs, then those 2s share a column with exactly one 1" — each column holding one
of those 2s contains exactly one 1. -/
def Stage2Side {n m : ℕ} (M : Fin n → Fin m → ℝ) : Prop :=
  (∀ j, Stage2Col (fun i => M i j)) ∧ (∀ i, Stage2Row (M i)) ∧
    ∀ i, cnt (M i) {2} = 2 → ∀ j, M i j = 2 → cnt (fun i' => M i' j) {1} = 1

/-- **Stage 2 game** (arXiv:2602.18380v2, Definition 6.2, p. 16 (PDF 18)). -/
def IsStage2Game {n m : ℕ} (A B : Fin n → Fin m → ℝ) : Prop :=
  Stage2Side A ∧ Stage2Side (tr B)

/-- One side of Definition 6.3 (p. 18 (PDF 20)). -/
def Stage3Side {n m : ℕ} (M : Fin n → Fin m → ℝ) : Prop :=
  (∀ j, Stage2Col (fun i => M i j)) ∧ ∀ i, Stage3Row (M i)

/-- **Stage 3 game** (arXiv:2602.18380v2, Definition 6.3, p. 18 (PDF 20)): every column of `A` and
`Bᵀ` has at most four non-zero payoffs in `{1, 2}` with at most one 2, and every row of `A` and
`Bᵀ` has at most three 1s, or a single 2 and at most one 1. -/
def IsStage3Game {n m : ℕ} (A B : Fin n → Fin m → ℝ) : Prop :=
  Stage3Side A ∧ Stage3Side (tr B)

end SparseWinLose


