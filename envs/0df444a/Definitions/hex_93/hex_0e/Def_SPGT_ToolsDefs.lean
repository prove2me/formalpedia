-- Prove2me | Definitions.hex_93.hex_0e.Def_SPGT_ToolsDefs
-- name    : SPGT_ToolsDefs
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T09:38:03.716786+00:00
-- url     : https://prove2.me/theorems/930e6ff6-e509-5c8c-a20e-ddffb0b59d22
-- title:
--   Interiors, leaps, loose skew partitions, path and antipath pairs (CRST §2–4 vocabulary)
-- statement:
--   Auxiliary vocabulary for the tool lemmas of Sections 2–4 of Chudnovsky–Robertson–Seymour–Thomas, *The strong perfect graph theorem*. Paths and antipaths are induced and are listed as sequences of vertices.
--
--   1. The **interior** $P^*$ of a path or antipath $P=p_1\cdots p_n$ is $\{p_2,\dots,p_{n-1}\}$.
--   2. $P$ is a path **from $u$ to $v$ with interior in $S$** if $P$ is an induced path with first vertex $u$, last vertex $v$ and $P^*\subseteq S$; applied to $\overline G$ this describes antipaths.
--   3. An edge $p_ip_{i+1}$ of $P$ is **$X$-complete** if both ends are adjacent to every vertex of $X$.
--   4. A **leap** for $P=p_1\cdots p_n$ is a pair of nonadjacent vertices $a,b$ such that the only edges between $\{a,b\}$ and $V(P)$ are $ap_1,ap_2,ap_n,bp_1,bp_{n-1},bp_n$ (CRST p. 60).
--   5. A skew partition $(A,B)$ is **loose** if some vertex of $B$ has no neighbour in some component of $A$, or some vertex of $A$ is complete to some anticomponent of $B$ (CRST p. 68).
--   6. For a component $A'$ of $A$ and an anticomponent $B'$ of $B$, $(A',B')$ is a **path pair** if an odd path joins two nonadjacent vertices of $B'$ with interior in $A'$, and an **antipath pair** if an odd antipath joins two adjacent vertices of $A'$ with interior in $B'$ (CRST pp. 69–70).
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006), pp. 60, 68–70

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin

namespace SPGT

open StrongPerfectGraph.Main

variable {V : Type*}

/-- The interior of a path or antipath listed as `P`: its vertices other than the two ends. -/
def Interior (P : List V) : Set V :=
  {v | ∃ i, 0 < i ∧ i + 1 < P.length ∧ P[i]? = some v}

/-- `P` is an induced path of `G` from `u` to `v` whose interior lies in `S`
(applied to `Gᶜ` this says `P` is an antipath). -/
def IsPathVia (G : SimpleGraph V) (P : List V) (u v : V) (S : Set V) : Prop :=
  IsInducedPath G P ∧ P.head? = some u ∧ P.getLast? = some v ∧ Interior P ⊆ S

/-- Some edge of the path `P` is `X`-complete. -/
def HasCompleteEdge (G : SimpleGraph V) (X : Set V) (P : List V) : Prop :=
  ∃ i u w, P[i]? = some u ∧ P[i + 1]? = some w ∧ IsCompleteTo G u X ∧ IsCompleteTo G w X

/-- `a, b` is a leap for the path `P = p₁ … pₙ`: `a, b` are nonadjacent and the only edges
between `{a, b}` and `V(P)` are `ap₁, ap₂, apₙ, bp₁, bpₙ₋₁, bpₙ`. -/
def IsLeap (G : SimpleGraph V) (P : List V) (a b : V) : Prop :=
  ¬ G.Adj a b ∧
    (∀ i v, P[i]? = some v → (G.Adj a v ↔ i = 0 ∨ i = 1 ∨ i + 1 = P.length)) ∧
    (∀ i v, P[i]? = some v → (G.Adj b v ↔ i = 0 ∨ i + 2 = P.length ∨ i + 1 = P.length))

/-- A skew partition `(A, B)` is loose: some vertex of `B` has no neighbour in some component of
`A`, or some vertex of `A` is complete to some anticomponent of `B`. -/
def IsLoose (G : SimpleGraph V) (A B : Set V) : Prop :=
  (∃ b ∈ B, ∃ C, IsComponentOf G A C ∧ ∀ c ∈ C, ¬ G.Adj b c) ∨
    (∃ a ∈ A, ∃ D, IsComponentOf Gᶜ B D ∧ IsCompleteTo G a D)

/-- `(C, D)` is a path pair: an odd path joins two nonadjacent vertices of `D` with interior
in `C`. -/
def IsPathPair (G : SimpleGraph V) (C D : Set V) : Prop :=
  ∃ P u v, IsPathVia G P u v C ∧ u ∈ D ∧ v ∈ D ∧ ¬ G.Adj u v ∧ Odd (P.length - 1)

/-- `(C, D)` is an antipath pair: an odd antipath joins two adjacent vertices of `C` with
interior in `D`. -/
def IsAntipathPair (G : SimpleGraph V) (C D : Set V) : Prop :=
  ∃ Q u v, IsPathVia Gᶜ Q u v D ∧ u ∈ C ∧ v ∈ C ∧ G.Adj u v ∧ Odd (Q.length - 1)

end SPGT


