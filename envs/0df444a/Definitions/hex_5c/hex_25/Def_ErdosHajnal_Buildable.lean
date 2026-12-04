-- Prove2me | Definitions.hex_5c.hex_25.Def_ErdosHajnal_Buildable
-- name    : ErdosHajnal_Buildable
-- status  : Definition
-- author  : @nirsi_math
-- created : 2026-12-04T19:42:43.051434+00:00
-- url     : https://prove2.me/theorems/5c254be8-7620-56f6-8d19-12467dfde152
-- title:
--   Buildable graphs: every prime induced subgraph has a vertex of degree one
-- statement:
--   **Buildable graphs.**
--
--   Let $G$ be a finite simple graph. An induced subgraph $G[S]$ is **prime** when every module of $G[S]$ is empty, all of $S$, or a singleton. The graph $G$ is **buildable** when every prime induced subgraph of $G$ on at least three vertices has a vertex of degree one.
--
--   Equivalently, every induced subgraph of $G$ either is not prime or has a vertex of degree at most one: a prime graph on at least three vertices has no isolated vertex, so a vertex of degree at most one is a vertex of degree exactly one. This is the class $\mathcal J$ of Nguyen, Scott and Seymour, *Induced subgraph density. IV. New graphs with the Erdős–Hajnal property* (Transactions of the AMS, 2026). The class contains every forest and is closed under vertex substitution. Its role in the Erdős–Hajnal conjecture is that a graph which is buildable together with its complement has the Erdős–Hajnal property, and the class supplies infinitely many prime graphs with the property.
--
--   **Formalization Note** `ErdosHajnal.IsBuildable G` unfolds to: for every `Finset s` with `3 ≤ s.card`, if the induced subgraph `G.induce (s : Set V)` is prime (`ErdosHajnal.IsPrimeGraph`), then there is a vertex `v ∈ s` with exactly one neighbour in `s`.
-- source:
--   T. Nguyen, A. Scott, P. Seymour, Induced subgraph density. IV. New graphs with the Erdős–Hajnal property, Transactions of the American Mathematical Society (2026), arXiv:2307.06455, Section 1 (the class $\mathcal J$ and its equivalent description) and Theorem 1.10.

import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Fintype.Basic
import Definitions.hex_62.hex_ca.Def_ErdosHajnal_Prime

set_option autoImplicit false

open SimpleGraph

namespace ErdosHajnal

/-- A graph is buildable when every prime induced subgraph on at least three
vertices has a vertex of degree one. Equivalently, every induced subgraph is
either non-prime or has a vertex of degree at most one. This is the class
`𝒥` of Nguyen–Scott–Seymour, *Induced subgraph density. IV*. -/
def IsBuildable {V : Type} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∀ s : Finset V, 3 ≤ s.card → IsPrimeGraph (G.induce (s : Set V)) →
    ∃ v ∈ s, ∃ w ∈ s, G.Adj v w ∧ ∀ u ∈ s, G.Adj v u → u = w

end ErdosHajnal


