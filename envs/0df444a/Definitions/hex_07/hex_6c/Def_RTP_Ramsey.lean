-- Prove2me | Definitions.hex_07.hex_6c.Def_RTP_Ramsey
-- name    : RTP_Ramsey
-- status  : Definition
-- author  : @LG
-- created : 2026-12-06T12:56:15.370651+00:00
-- url     : https://prove2.me/theorems/076cde0f-38b9-5041-8ee0-8c128852d2a4
-- title:
--   Ramsey graphs: $k$-cliques, $k$-element independent sets, and the Ramsey property
-- statement:
--   The extremal-combinatorics vocabulary of the mission, for simple graphs on an arbitrary vertex type:
--
--   1. `RTP.IsKClique k G S` says that the vertex set `S : Finset α` is a *$k$-clique* of `G`: it has exactly `k` elements and its distinct elements are pairwise adjacent.
--   2. `RTP.IsKIndepSet k G S` says that `S` is a *$k$-element independent set*: exactly `k` elements, pairwise non-adjacent.
--   3. `RTP.IsRamseyGraph k G` says that `G` is a *Ramsey graph* for `k`: it has no $k$-clique and no $k$-element independent set.
--
--   **Formalization Note.** The cardinality condition is `S.card = k` exactly (not `≤`), and both predicates are stated on `Finset α` with pairwise conditions over distinct elements, avoiding Mathlib's `Set`-based cliques; nothing depends on the vertex type being finite.
-- source:
--   P. Erdos and A. Szekeres, "A combinatorial problem in geometry", Compositio Mathematica 2 (1935), 463-470, http://www.numdam.org/item/CM_1935__2__463_0/.P. Erdos, "Some remarks on the theory of graphs", Bulletin of the American Mathematical Society 53 (1947), 292-294, https://doi.org/10.1090/S0002-9904-1947-08785-1. — the diagonal Ramsey problem: clique-free and independent-set-free graphs.

import Mathlib

namespace RTP

variable {α : Type}

/-- An `k`-clique of `G`: a `k`-element vertex set whose elements are pairwise adjacent. -/
def IsKClique (k : ℕ) (G : SimpleGraph α) (S : Finset α) : Prop :=
  S.card = k ∧ ∀ ⦃a b⦄, a ∈ S → b ∈ S → a ≠ b → G.Adj a b

/-- An `k`-element independent set of `G`: a `k`-element vertex set with no edges inside. -/
def IsKIndepSet (k : ℕ) (G : SimpleGraph α) (S : Finset α) : Prop :=
  S.card = k ∧ ∀ ⦃a b⦄, a ∈ S → b ∈ S → a ≠ b → ¬ G.Adj a b

/-- A Ramsey graph for parameter `k`: no clique on `k` vertices and no independent set on
`k` vertices. -/
def IsRamseyGraph (k : ℕ) (G : SimpleGraph α) : Prop :=
  ¬ ∃ S : Finset α, IsKClique k G S ∧ ¬ ∃ S : Finset α, IsKIndepSet k G S

end RTP


