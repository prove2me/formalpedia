-- Prove2me | Definitions.hex_2b.hex_28.Def_NetworkEquilibriumCLS_LinearNash_EitherSolution
-- name    : NetworkEquilibriumCLS_LinearNash_EitherSolution
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T10:39:13.295772+00:00
-- url     : https://prove2.me/theorems/2b28e5b6-3456-57fb-88a1-fdbadb0f71fa
-- title:
--   Either-Solution(A, B)
-- statement:
--   **Either-Solution(A, B)** (Daskalakis–Papadimitriou; FGHS22, Proposition 3.1).
--
--   For search problems $A$ and $B$, an instance of Either-Solution$(A,B)$ is a pair $(I_A,I_B)$ consisting of an instance $I_A$ of $A$ and an instance $I_B$ of $B$; a solution is a solution of $I_A$ or a solution of $I_B$.
--
--   If $A$ is PPAD-complete and $B$ is PLS-complete, then Either-Solution$(A,B)$ is PPAD ∩ PLS-complete; FGHS22 reduce from Either-Solution(End-of-Line, Iter) to obtain their main hardness result.
--
--   **Formalization Note** The pair is coded self-delimitingly as `encNat |I_A| ++ I_A ++ I_B`. Answers carry a tag bit: `false :: u` with $u$ a solution of $I_A$, or `true :: u` with $u$ a solution of $I_B$.
-- source:
--   Fearnley, Goldberg, Hollender, Savani, The Complexity of Gradient Descent: CLS = PPAD ∩ PLS, J. ACM 70(1):7 (2022), arXiv:2011.01929, Section 3.1.2, Proposition 3.1 and Corollary 3.2 (p. 14)

import Mathlib
import Definitions.hex_37.hex_c6.Def_NetworkEquilibriumCLS_LinearNash_Encoding

namespace NetworkEquilibriumCLS.LinearNash.FGHS22

/-- Either-Solution(A, B): an instance is a pair of instances `a` of `A` and `b` of `B`, coded
self-delimitingly as `encNat |a| ++ a ++ b`; an answer is a tagged answer of `a` (tag `false`)
or of `b` (tag `true`). -/
def EitherSolution (A B : SearchProblem) : SearchProblem where
  valid s := ∃ a b : List Bool, A.valid a ∧ B.valid b ∧ s = encNat a.length ++ a ++ b
  answer s t := ∃ a b : List Bool, A.valid a ∧ B.valid b ∧ s = encNat a.length ++ a ++ b ∧
    ((∃ u, t = false :: u ∧ A.answer a u) ∨ (∃ u, t = true :: u ∧ B.answer b u))

end NetworkEquilibriumCLS.LinearNash.FGHS22


