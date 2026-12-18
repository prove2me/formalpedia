-- Prove2me | Definitions.hex_43.hex_15.Def_BudgetWelfare_DWT
-- name    : BudgetWelfare_DWT
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:20:14.343321+00:00
-- url     : https://prove2.me/theorems/43156bda-2854-5c9f-830f-e08ccaf87b5a
-- title:
--   Definition 1: DecomposableWelfareThreshold
-- statement:
--   **Definition 1 (DecomposableWelfareThreshold, DWT).** An instance consists of a profile $P$ and a rational number $C \in \mathbb Q$. The question is whether there exist a decomposable allocation $a$ and voter contributions $(c_{i,j})$ such that $w(a) \ge C$.
--
--   **Formalization Note** DWT is the language over $\{0,1\}$ of the codes (`encodeDWTInstance`) of yes-instances; an instance is a list of rational rows (the votes) and $C$, and it is a yes-instance iff the rows form a profile in $\mathcal P_{n,m}$ with $n \ge 1$, $m \ge 2$ that has a decomposable allocation of welfare at least $C$. Strings that code no instance, or rows that are not a profile, are not in DWT.
-- source:
--   Cembrano, Freeman, Schmidt-Kraepelin, Utke, Social Welfare in Budget Aggregation, arXiv:2602.23027v2, Definition 1, p. 20 (PDF p. 21)

import Mathlib
import Definitions.hex_42.hex_3f.Def_BudgetWelfare_RationalEncoding
import Definitions.hex_3e.hex_23.Def_BudgetWelfare_Welfare
import Definitions.hex_ba.hex_32.Def_BudgetWelfare_Decomposable

namespace BudgetWelfare

/-- Code of a DecomposableWelfareThreshold instance `(P, C)`: the code of `C` followed by the
code of the rows of `P` (see `encodeRows`). -/
def encodeDWTInstance (x : List (List ℚ) × ℚ) : List Bool := encodeRat x.2 ++ encodeRows x.1

/-- **Definition 1** (DecomposableWelfareThreshold, p. 20, PDF p. 21), yes-instances: the instance
`(P, C)` (a profile given by rational rows and `C ∈ ℚ`) is a yes-instance iff the rows form a
profile `P ∈ 𝒫_{n,m}` (`n ≥ 1`, `m ≥ 2`) and there exist a decomposable allocation `a` and voter
contributions `(c_{i,j})` such that `w(a) ≥ C`. -/
def DWTYes (x : List (List ℚ) × ℚ) : Prop :=
  ∃ (n m : ℕ) (P : Profile n m), 1 ≤ n ∧ 2 ≤ m ∧ RatProfileRep x.1 P ∧
    ∃ a, IsDecomposable P a ∧ (x.2 : ℝ) ≤ welfare P a

/-- **DecomposableWelfareThreshold (DWT)** as a language over `{0,1}` (Definition 1, p. 20,
PDF p. 21): the binary codes of yes-instances. Strings that code no instance, or code rows that
are not a profile, are not in `DWT`. -/
def DWT : Language Bool := {w | ∃ x, encodeDWTInstance x = w ∧ DWTYes x}

end BudgetWelfare


