-- Prove2me | Definitions.hex_7e.hex_93.Def_SPGT_S9D_KnotOutcome4b
-- name    : SPGT_S9D_KnotOutcome4b
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T13:34:06.279901+00:00
-- url     : https://prove2.me/theorems/7e938006-8bf1-54ac-8f89-644f51fddb69
-- title:
--   Corrected outcome 4 of 9.3: $f\sim x_1$ off $Q_1$, $f$ misses a vertex of $Q_1\setminus x_1$
-- statement:
--   **Corrected outcome 4 of the knot attachment theorem.**
--
--   Let $(P_1,P_2,Q_1,Q_2)$ be a knot in a graph $G$ and let $F\subseteq V(G)$. Write $x_1$ for the first vertex of the antipath $Q_1$. The knot satisfies the corrected outcome 4 for $F$ when there is a vertex $f\in F$ such that
--
--   1. $f$ and $x_1$ have the same neighbours in $V(P_1)\cup V(P_2)\cup V(Q_2)$, and
--   2. $f$ has a non-neighbour in $V(Q_1)\setminus\{x_1\}$.
--
--   This replaces statement 4 of 9.3 in Chudnovsky–Robertson–Seymour–Thomas, which asks that $f$ be non-adjacent to the last vertex $y_1$ of $Q_1$. When $Q_1$ has one edge the two conditions coincide. For longer $Q_1$ the published version fails: the argument of claim (2) on p. 110 (theorem 5.8.2(a) applied in $\overline G$) only produces a non-neighbour of $f$ in $V(Q_1)\setminus\{x_1\}$. An 11-vertex Berge graph with $Q_1$ of three edges satisfies every hypothesis of 9.3 and none of its four outcomes, but it does satisfy this corrected outcome.
--
--   **Formalization Note.** The knot is given by four lists; $x_1$ is `Q₁.head?`.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006), https://annals.math.princeton.edu/2006/164-1/p02, p. 109, Theorem 9.3 statement 4 and p. 110 claim (2) (corrected)

import Mathlib

namespace SPGT.S9D

/-- Corrected outcome 4 of CRST 9.3 for the knot `(P₁, P₂, Q₁, Q₂)` with `x₁ = Q₁.head`: a vertex
`f ∈ F` such that `f, x₁` have the same neighbours in `V(P₁) ∪ V(P₂) ∪ V(Q₂)` and `f` has a
non-neighbour in `V(Q₁) \ {x₁}`. -/
def KnotOutcome4b {V : Type*} (G : SimpleGraph V) (P₁ P₂ Q₁ Q₂ : List V) (F : Set V) : Prop :=
  ∃ x₁ : V, Q₁.head? = some x₁ ∧
    ∃ f ∈ F, (∀ w, (w ∈ P₁ ∨ w ∈ P₂ ∨ w ∈ Q₂) → (G.Adj f w ↔ G.Adj x₁ w)) ∧
      ∃ q ∈ Q₁, q ≠ x₁ ∧ ¬ G.Adj f q

end SPGT.S9D


