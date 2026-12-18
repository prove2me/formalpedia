-- Prove2me | Definitions.hex_42.hex_3f.Def_BudgetWelfare_RationalEncoding
-- name    : BudgetWelfare_RationalEncoding
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:17:51.947462+00:00
-- url     : https://prove2.me/theorems/423fa071-e308-5ea8-b54c-55d1d0c8c5ef
-- title:
--   Binary codes of rational profiles and rational vectors
-- statement:
--   For the complexity claims, instances are finite strings over $\{0,1\}$. A rational $q = \mathrm{num}/\mathrm{den}$ in lowest terms is coded by a sign block, the binary digits of $|\mathrm{num}|$, an end marker, the digits of $\mathrm{den}$ and an end marker (every symbol a two-bit block: $0b$ = data bit $b$, $10$ = end of number, $11$ = end of row). A rational vector is coded by the codes of its entries, a matrix (a profile given by its rows of votes) by each row followed by $11$. `RatProfileRep rows P` says that the rational rows are the votes of the real profile $P \in \mathcal P_{n,m}$; `RatVecRep q a` that the rational list $q$ is the vector $a$.
-- source:
--   Cembrano, Freeman, Schmidt-Kraepelin, Utke, Social Welfare in Budget Aggregation, arXiv:2602.23027v2, Definition 1, p. 20 (PDF p. 21); Proposition 3, p. 10 (PDF p. 11)

import Mathlib
import Definitions.hex_98.hex_30.Def_BudgetWelfare_Model

namespace BudgetWelfare

/-! Binary encodings of rational profiles and rational vectors, used for the complexity claims
(Proposition 3, p. 10, PDF p. 11; Definition 1 and Theorem 4, pp. 20–21, PDF pp. 21–22). An input
of a Turing machine is a finite string, so instances are rational ("an instance consists of a
profile `P` and a rational number `C ∈ ℚ`", Definition 1). Every symbol is a two-bit block:
`0b` is the data bit `b`, `10` ends a number, `11` ends a row; the codes parse uniquely from left
to right. -/

/-- Binary digits of `k` (least significant first, no leading zeros), each as the block `0b`. -/
def encodeNatBits (k : ℕ) : List Bool := (Nat.bits k).flatMap (fun b => [false, b])

/-- Code of a rational `q = num/den` (lowest terms, `den > 0`): the sign block `0s`
(`s = true` iff `q < 0`), the digits of `|num|`, the end marker `10`, the digits of `den`, the
end marker `10`. -/
def encodeRat (q : ℚ) : List Bool :=
  [false, decide (q.num < 0)] ++ encodeNatBits q.num.natAbs ++ [true, false] ++
    encodeNatBits q.den ++ [true, false]

/-- Code of a finite list of rationals (a rational vector): the codes of its entries in order. -/
def encodeRatList (l : List ℚ) : List Bool := l.flatMap encodeRat

/-- Code of a rational matrix given by its rows: each row's entries followed by the end-of-row
marker `11`. -/
def encodeRows (rows : List (List ℚ)) : List Bool :=
  rows.flatMap (fun r => encodeRatList r ++ [true, true])

/-- The rows `rows` (row `i` = the vote of voter `i`) represent the real profile `P ∈ 𝒫_{n,m}`:
there are `n` rows, each of length `m`, and `rows[i][j] = p_{i,j}`. -/
def RatProfileRep {n m : ℕ} (rows : List (List ℚ)) (P : Profile n m) : Prop :=
  rows.length = n ∧ ∀ i : Fin n, (rows.getD i []).length = m ∧
    ∀ j : Fin m, (((rows.getD i []).getD j 0 : ℚ) : ℝ) = vote P i j

/-- The rational list `q` represents the real vector `a ∈ ℝ^m`: `q` has length `m` and
`q[j] = a_j`. -/
def RatVecRep {m : ℕ} (q : List ℚ) (a : Fin m → ℝ) : Prop :=
  q.length = m ∧ ∀ j : Fin m, ((q.getD j 0 : ℚ) : ℝ) = a j

end BudgetWelfare


