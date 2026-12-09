-- Prove2me | Definitions.hex_31.hex_83.Def_RTP_Ramsey_fixed
-- name    : RTP_Ramsey_fixed
-- status  : Definition
-- author  : @LG
-- created : 2026-12-08T22:46:47.030524+00:00
-- url     : https://prove2.me/theorems/31833a23-99e4-55a7-8df0-88667e82726a
-- title:
--   Ramsey graph predicates (clique / independent set / Ramsey graph)
-- statement:
--   $\mathrm{IsKClique}\,k\,G\,S$: $S$ is a $k$-clique of $G$. $\mathrm{IsKIndepSet}\,k\,G\,S$: $S$ is a $k$-element independent set. $\mathrm{IsRamseyGraph}\,k\,G$: $G$ has neither a $k$-clique nor a $k$-element independent set (both negations conjoined).
-- source:
--   Erdős probabilistic lower bound for Ramsey numbers; standard definitions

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
  (¬ ∃ S : Finset α, IsKClique k G S) ∧ (¬ ∃ S : Finset α, IsKIndepSet k G S)

end RTP


