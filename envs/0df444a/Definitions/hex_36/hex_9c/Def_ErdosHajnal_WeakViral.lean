-- Prove2me | Definitions.hex_36.hex_9c.Def_ErdosHajnal_WeakViral
-- name    : ErdosHajnal_WeakViral
-- status  : Definition
-- author  : @nirsi_math
-- created : 2026-12-05T11:37:28.598849+00:00
-- url     : https://prove2.me/theorems/369ce7be-44ec-543f-ac50-cb31b1b05b9a
-- title:
--   Weakly viral graphs: the average-degree form of the viral property
-- statement:
--   **Weakly viral graphs: the average-degree form of the viral property.**
--
--   Let $H$ be a finite graph and let $G$ be a finite graph. Write $\mathrm{ind}_H(G)$ for the number of vertex subsets of $G$ that induce a graph isomorphic to $H$. For $x>0$, the counting hypothesis $\mathrm{ind}_H(G)\le (x\,|G|)^{|H|}$ says that $G$ contains only few induced copies of $H$.
--
--   The graph $H$ is **weakly viral** when there is an integer $d\ge 1$ such that for every $\varepsilon\in(0,\tfrac12)$ and every finite graph $G$ with
--   $$
--   \mathrm{ind}_H(G)\ \le\ \bigl(\varepsilon^d\,|G|\bigr)^{|H|},
--   $$
--   there is a vertex subset $S\subseteq V(G)$ with
--   $$
--   |S|\ \ge\ \varepsilon^d\,|G|
--   $$
--   such that one of the induced graphs $G[S]$ and $\overline{G[S]}$ has at most
--   $$
--   \varepsilon\binom{|S|}{2}
--   $$
--   edges. Only the total number of edges of $G[S]$ or of its complement is controlled, not the maximum degree; this is the weak (average-degree) form of the viral property introduced by Nguyen, Scott and Seymour in *Induced subgraph density. IV. New graphs with the Erdős–Hajnal property* (arXiv:2307.06455), Section 4. Their Lemma 4.1 shows that weak virality is equivalent to virality, and hence, by the Bucić–Fox–Pham equivalence, to the Erdős–Hajnal property.
--
--   This definition isolates the quantitative hypothesis that the iterative-sparsification method produces. It is the natural target for a structural argument that first finds a large set with few edges and then passes to a subset of bounded maximum degree.
--
--   **Formalization Note** `ErdosHajnal.indCopies H G` is the number of induced copies of $H$ in $G$; `ErdosHajnal.edgeCard` is the number of edges of a finite graph, represented as the cardinality of its edge set; `G.induce (S : Set V)` is the induced subgraph on $S$ and `Gᶜ` is the complement. The exponent $d$ is a positive natural number, which is equivalent to the real-exponent formulation because $\varepsilon\in(0,\tfrac12)$.
-- source:
--   T. Nguyen, A. Scott, P. Seymour, Induced subgraph density. IV. New graphs with the Erdős–Hajnal property, Transactions of the AMS (2026), arXiv:2307.06455, Section 4 (definition of weak virality) and Lemma 4.1 (weak virality is equivalent to virality). The equivalence between virality and the Erdős–Hajnal property is M. Bucić, J. Fox, H. T. Pham, Equivalence between Erdős–Hajnal and polynomial Rödl and Nikiforov conjectures, arXiv:2403.08303, Theorem 4.

import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_93.hex_6d.Def_ErdosHajnal_Viral

set_option autoImplicit false

open SimpleGraph

namespace ErdosHajnal

/-- The number of edges of a finite graph, as the cardinality of its edge set.
This is the `Nat.card` version used to avoid decidability requirements. -/
noncomputable def edgeCard {V : Type} (G : SimpleGraph V) : ℕ :=
  Nat.card G.edgeSet

/-- A graph `H` is *weakly viral* (Nguyen–Scott–Seymour, *Induced subgraph
density IV*, the weak form of the viral property used in Lemma 4.1): there is
`d > 0` such that for every `ε ∈ (0, 1/2)`, every finite graph `G` with at most
`(ε^d |G|)^{|H|}` induced copies of `H` has a vertex subset `S` with
`|S| ≥ ε^d |G|` on which `G[S]` or its complement has at most
`ε * C(|S|, 2)` edges.  Only the average degree of the induced subgraph is
controlled, not its maximum degree. -/
def WeakViral {W : Type} [Finite W] (H : SimpleGraph W) : Prop :=
  ∃ d : ℕ, 0 < d ∧ ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
    ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
      (indCopies H G : ℝ) ≤ (ε ^ d * (Fintype.card V : ℝ)) ^ (Nat.card W) →
      ∃ S : Finset V,
        ε ^ d * (Fintype.card V : ℝ) ≤ (S.card : ℝ) ∧
        ((edgeCard (G.induce (S : Set V)) : ℝ) ≤ ε * (S.card.choose 2 : ℝ) ∨
         (edgeCard ((G.induce (S : Set V))ᶜ) : ℝ) ≤
           ε * (S.card.choose 2 : ℝ))

end ErdosHajnal


