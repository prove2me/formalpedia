-- Prove2me | Definitions.hex_3c.hex_c6.Def_CasiniHuerta_Entropy_mutualInfo
-- name    : CasiniHuerta_Entropy_mutualInfo
-- status  : Definition
-- author  : @naimengye
-- created : 2026-11-25T18:26:02.768158+00:00
-- url     : https://prove2.me/theorems/3cc6d8a9-f9a0-5828-9fc6-1b66921a846a
-- title:
--   Mutual information, tripartite information and strong subadditivity of an entropy set function
-- statement:
--   Let $X$ be a set and $S$ a real-valued function on the subsets of $X$ (an *entropy function*; in the paper $S(V) = -\operatorname{tr}\rho_V\log\rho_V$ is the entanglement entropy of the vacuum restricted to the region $V$).
--
--   1. The **mutual information** of two regions $A, B$ is
--   $$I(A,B) = S(A) + S(B) - S(A\cup B). \qquad (1)$$
--   2. The **tripartite information** of three regions is
--   $$I(A,B,C) = I(A,B) + I(A,C) - I(A, B\cup C). \qquad (9)$$
--   3. $S$ is **strongly subadditive** if for all regions $A, B$
--   $$S(A) + S(B) \ge S(A\cup B) + S(A\cap B). \qquad (6)$$
--
--   These are the set-function notions of Sections 1–2 of the paper, used to derive positivity and monotonicity of $I$ and the permutation symmetry of $I(A,B,C)$.
--
--   **Formalization Note** The formulas are defined for arbitrary subsets; the paper applies (1) to non-intersecting regions, and the theorems that need this assume it.
-- source:
--   Casini & Huerta, Remarks on the entanglement entropy for disconnected regions, arXiv:0812.1773v2 (JHEP 2009; preprint basis), p. 1 (PDF 1), Eq. (1); p. 3 (PDF 3), Eqs. (6), (9)

import Mathlib

namespace CasiniHuerta.Entropy

/-- Mutual information of an entropy set function, arXiv:0812.1773v2, Eq. (1), p. 1 (PDF 1):
`I(A, B) = S(A) + S(B) - S(A ∪ B)`. The paper uses it for non-intersecting regions `A`, `B`;
the definition is the formula itself, for any pair of sets.

Formalization Note: `S` is an abstract real-valued function on the subsets of a type `X`
(the paper's `S(V) = -tr ρ_V log ρ_V` is one instance). -/
def mutualInfo {X : Type*} (S : Set X → ℝ) (A B : Set X) : ℝ :=
  S A + S B - S (A ∪ B)

/-- Tripartite information, arXiv:0812.1773v2, Eq. (9), p. 3 (PDF 3):
`I(A, B, C) = I(A, B) + I(A, C) - I(A, B ∪ C)`, with `I` the mutual information (1). -/
def tripartiteInfo {X : Type*} (S : Set X → ℝ) (A B C : Set X) : ℝ :=
  mutualInfo S A B + mutualInfo S A C - mutualInfo S A (B ∪ C)

/-- Strong subadditivity of an entropy set function, arXiv:0812.1773v2, Eq. (6), p. 3 (PDF 3):
`S(A) + S(B) ≥ S(A ∪ B) + S(A ∩ B)` for all regions `A`, `B`. -/
def StrongSubadditive {X : Type*} (S : Set X → ℝ) : Prop :=
  ∀ A B : Set X, S (A ∪ B) + S (A ∩ B) ≤ S A + S B

end CasiniHuerta.Entropy


