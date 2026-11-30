-- Prove2me | Definitions.hex_8b.hex_28.Def_WeightedThreeSetPacking_Main_NonfinalGroup
-- name    : WeightedThreeSetPacking_Main_NonfinalGroup
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T18:25:50.744779+00:00
-- url     : https://prove2.me/theorems/8b28cbc8-c6dd-583c-b00a-dbf294456f85
-- title:
--   Groups and pieces of Thiery's non-final layer decomposition
-- statement:
--   Groups and pieces of the non-final part of Thiery's recursive layer decomposition, in the setting of the weighted conflict graph $(G,w,A,O)$ of `WeightedThreeSetPacking_Main_Analysis`.
--
--   Write $S_1,S_2,S_3$ for the first three layer classes of $A$ and $H_{\le q}$ for the witnessed arcs $(o,b,v)$ of layer at most $q$ (talon $o$ of the claw centred at $v$, secondary blocker $b$). A **piece of class $q$** inside a vertex set $\mathcal G$ is a nonempty set $P\subseteq \mathcal G\cap S_q$, $q\in\{1,2,3\}$, such that
--
--   1. $P$ is connected by arcs of $H_{\le q}$ with both endpoints in $P$;
--   2. every arc whose centre lies in $P$ and whose blocker lies in $S_q\setminus P$ has layer at least $q$;
--   3. either $|P|\ge 7=\ell$ (a **root piece**), or there is a **bridge** arc of layer exactly $q$ joining $P$ to a vertex of $\mathcal G\setminus P$ lying in a lower class $S_p$, $1\le p<q$ (a **pendant piece**).
--
--   A **group** is a set $\mathcal G$ of at most $s_0$ vertices together with a partition of $\mathcal G$ into pieces.
--
--   Groups play the role of the decomposition trees $\mathcal T$ of Thiery's Eq. (3.1) (a root tree together with its pendant trees, Corollary 3.2.8): the size bound makes Thiery's tree-slack Lemma 2.4.5 applicable to the whole group, root pieces carry the large-tree coefficients $\chi^{(7)}_{j-1}$ and pendant pieces the coefficients $\nu_{j-1}$.
--
--   **Formalization Note** Unlike Thiery's trees, pieces are not required to induce trees; condition 2 replaces his requirement that small lower-layer components are not split between trees.
-- source:
--   Thiery, Approximation Algorithms for Independence Systems, PhD thesis (QMUL 2023), Eq. (3.1) and Corollary 3.2.8 (decomposition into root and pendant trees), Section 3.4–3.6; Tong and Xu, arXiv:2610.10036v1, proof of Theorem 4.8 (pp. 21–22)

import Definitions.hex_37.hex_82.Def_WeightedThreeSetPacking_Main_Analysis

namespace WeightedThreeSetPacking.Main
open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V]

/-- A piece of layer class `q ∈ {1,2,3}` inside a group `G` (Thiery's root tree or pendant
tree, Cor. 3.2.8): it is connected by witnessed arcs of layer at most `q`, no arc of layer
below `q` leaves it inside its own class, and it is either large (a root piece, at least
`7 = ℓ` vertices) or attached to a lower class of the same group by a bridge arc of layer
exactly `q` (a pendant piece). -/
def NonfinalPiece (D : Analysis V) (G P : Finset V) (q : ℕ) : Prop :=
  P.Nonempty ∧ P ⊆ G ∧ 1 ≤ q ∧ q ≤ 3 ∧ P ⊆ layerClass D q ∧
  (∀ u ∈ P, ∀ v ∈ P, Relation.ReflTransGen (linked D q P) u v) ∧
  (∀ e ∈ arcs D, e.2.2 ∈ P → e.2.1 ∈ layerClass D q → e.2.1 ∉ P → q ≤ arcLayer D e) ∧
  (7 ≤ P.card ∨
    ∃ e ∈ arcs D, arcLayer D e = q ∧ ∃ p, 1 ≤ p ∧ p < q ∧
      ((e.2.2 ∈ P ∧ e.2.1 ∈ G \ P ∧ e.2.1 ∈ layerClass D p) ∨
       (e.2.1 ∈ P ∧ e.2.2 ∈ G \ P ∧ e.2.2 ∈ layerClass D p)))

/-- A group (one decomposition tree of Thiery's Eq. (3.1)): at most `s₀` vertices,
partitioned into pieces. -/
def NonfinalGroup (D : Analysis V) (G : Finset V) : Prop :=
  G.card ≤ s₀ ∧ ∃ pieces : Finset (Finset V),
    (∀ v ∈ G, ∃ P ∈ pieces, v ∈ P) ∧
    (∀ P ∈ pieces, ∀ P' ∈ pieces, P ≠ P' → Disjoint P P') ∧
    ∀ P ∈ pieces, ∃ q, NonfinalPiece D G P q

end WeightedThreeSetPacking.Main


