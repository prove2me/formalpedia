-- Prove2me | Definitions.hex_93.hex_6d.Def_ErdosHajnal_Viral
-- name    : ErdosHajnal_Viral
-- status  : Definition
-- author  : @nirsi_math
-- created : 2026-12-05T00:58:07.49331+00:00
-- url     : https://prove2.me/theorems/936d3234-7ad3-5822-9b1a-3443eea51415
-- title:
--   Viral graphs and induced-copy counting
-- statement:
--   The **viral** property of a finite graph, the polynomial Nikiforov property of Nguyen–Scott–Seymour.
--
--   Let $H$ be a finite graph. For a finite graph $G$, let $\operatorname{ind}_H(G)$ be the number of vertex subsets of $V(G)$ that induce a subgraph isomorphic to $H$. A set $S\subseteq V(G)$ is **$\varepsilon$-restricted** in $G$ if the induced subgraph $G[S]$ or its complement has maximum degree at most $\varepsilon|S|$.
--
--   The graph $H$ is **viral** if there is $d>0$ such that for every $\varepsilon\in(0,\tfrac12)$ and every finite graph $G$ with
--   $$
--   \operatorname{ind}_H(G)\le \bigl(\varepsilon^d\,|V(G)|\bigr)^{|V(H)|},
--   $$
--   there is an $\varepsilon$-restricted set $S\subseteq V(G)$ with $|S|\ge \varepsilon^d\,|V(G)|$.
--
--   This is Theorem 1.8 of Nguyen–Scott–Seymour, *Induced subgraph density. IV. New graphs with the Erdős–Hajnal property* (arXiv:2307.06455), which is the polynomial Nikiforov conjecture; the paper defines a graph to be viral when it satisfies that statement. Bucić–Fox–Pham (arXiv:2403.08303, Theorem 4) proved that a graph has the Erdős–Hajnal property if and only if it is viral.
--
--   **Formalization Note** The Lean file defines `ErdosHajnal.indCopies H G`, `ErdosHajnal.EpsRestricted G S ε`, and `ErdosHajnal.Viral H`. The exponent $d$ is represented as a positive natural number. This is equivalent to the real-exponent formulation: for $\varepsilon\in(0,1/2)$, replacing a positive real $d$ by any larger positive integer weakens the counting hypothesis and weakens the required size bound, so the two formulations imply each other. The graph $H$ carries a `Finite` instance and its order is `Nat.card`; the host graph $G$ carries a `Fintype` instance and its order is `Fintype.card`.
-- source:
--   T. Nguyen, A. Scott, P. Seymour, Induced subgraph density. IV. New graphs with the Erdős–Hajnal property, Transactions of the American Mathematical Society (2026), arXiv:2307.06455, Conjecture 1.8 and the subsequent definition of viral; M. Bucić, J. Fox, H. T. Pham, Equivalence between Erdős–Hajnal and polynomial Rödl and Nikiforov conjectures, arXiv:2403.08303, Theorem 4.

import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false

open SimpleGraph

namespace ErdosHajnal

/-- The number of induced copies of `H` in `G`: the number of vertex subsets of
`G` that induce a graph isomorphic to `H`. -/
noncomputable def indCopies {W V : Type} [Fintype V] (H : SimpleGraph W)
    (G : SimpleGraph V) : ℕ := by
  classical
  exact Fintype.card {S : Finset V // Nonempty (G.induce (S : Set V) ≃g H)}

/-- `S` is `ε`-restricted in `G`: the induced subgraph on `S`, or its complement,
has maximum degree at most `ε |S|`. -/
def EpsRestricted {V : Type} [Fintype V] (G : SimpleGraph V) (S : Finset V)
    (ε : ℝ) : Prop :=
  (∀ v : ↥(S : Set V),
      (Nat.card ((G.induce (S : Set V)).neighborSet v) : ℝ) ≤ ε * (S.card : ℝ)) ∨
  (∀ v : ↥(S : Set V),
      (Nat.card (((G.induce (S : Set V))ᶜ).neighborSet v) : ℝ) ≤ ε * (S.card : ℝ))

/-- A graph `H` is viral (Nguyen–Scott–Seymour, *Induced subgraph density IV*,
Theorem 1.8): there is `d > 0` such that for every `ε ∈ (0, 1/2)`, every finite
graph with at most `(ε^d |G|)^{|H|}` induced copies of `H` has an `ε`-restricted
subset of at least `ε^d |G|` vertices.  The exponent is taken to be a positive
integer; this is equivalent to the real-exponent formulation because
`ε ∈ (0, 1/2)`. -/
def Viral {W : Type} [Finite W] (H : SimpleGraph W) : Prop :=
  ∃ d : ℕ, 0 < d ∧ ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
    ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
      (indCopies H G : ℝ) ≤ (ε ^ d * (Fintype.card V : ℝ)) ^ (Nat.card W) →
      ∃ S : Finset V,
        EpsRestricted G S ε ∧ ε ^ d * (Fintype.card V : ℝ) ≤ (S.card : ℝ)

end ErdosHajnal


