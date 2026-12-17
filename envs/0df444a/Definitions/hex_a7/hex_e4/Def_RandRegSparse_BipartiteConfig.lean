-- Prove2me | Definitions.hex_a7.hex_e4.Def_RandRegSparse_BipartiteConfig
-- name    : RandRegSparse_BipartiteConfig
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T22:32:48.26956+00:00
-- url     : https://prove2.me/theorems/a7e42c4b-5f3f-536f-b892-128a83be01b5
-- title:
--   The bipartite configuration model $G(n,n,d)$, $N(S)$ and $e(S,T)$
-- statement:
--   **Definition 3.2.** Attach $d$ half-edges to each of the $n$ supply and the $n$ demand vertices and pair the $nd$ supply half-edges with the $nd$ demand half-edges by a uniformly random bijection $\sigma$; each pair is an edge (multi-edges kept). $G(n,n,d)$ is the uniform law on the $(nd)!$ bijections, with probability $P_G$ and expectation $E_G$.
--
--   Supply $i$ and demand $j$ are adjacent when some half-edge of $i$ is paired with a half-edge of $j$. $N(S)$ is the set of demand nodes adjacent to the supply set $S$, and $e(S,T)$ is the number of edges between the supply set $S$ and the demand set $T$, counted with multiplicity.
--
--   **Formalization Note** Half-edges are $\mathrm{Fin}\,n\times\mathrm{Fin}\,d$ on each side and an outcome is a permutation of that type.
-- source:
--   Li, Niu, Wei and Xu, Optimality of Random Regular Graphs in Sparse Network Designs, arXiv:2606.14995v2, Definition 3.2, p. 10; Section 3.3, p. 11

import Mathlib

/-!
# The bipartite configuration model `G(n, n, d)` (Definition 3.2)

Li, Niu, Wei and Xu, *Optimality of Random Regular Graphs in Sparse Network Designs*,
arXiv:2606.14995v2, Definition 3.2 (p. 10) and the notation of Section 3.3 (p. 11).

**Formalization Note.**
* Left (supply) half-edges are `Fin n × Fin d` (vertex, slot) and so are right (demand)
  half-edges. An outcome of `G(n, n, d)` is a bijection `σ` from left to right half-edges: the left
  half-edge `(i, a)` is merged with the right half-edge `σ (i, a)`. `G(n, n, d)` is the uniform law
  on the `(nd)!` bijections; `bcmProb` and `bcmE` are the probability and the expectation under it.
  Multi-edges are kept: the multiplicity of the edge `(i, j)` is the number of slots `a` with
  `(σ (i, a)).1 = j`.
* `BiConfig.Adj σ i j`: supply `i` and demand `j` are joined by at least one edge (the support of the
  multigraph, which is all the LP (2.1) sees).
* `BiConfig.edgeCount σ S T = e(S, T)`: the number of edges between supply set `S` and demand set
  `T`, counting multiplicity (p. 11).
* `BiConfig.nbhd σ S = N(S)`: the demand nodes adjacent to some supply node of `S`.
-/

namespace RandRegSparse

open scoped Classical

/-- An outcome of the bipartite configuration model: a bijection of half-edges. -/
abbrev BiConfig (n d : ℕ) : Type := Equiv.Perm (Fin n × Fin d)

/-- Supply `i` and demand `j` are adjacent in the multigraph of `σ`. -/
def BiConfig.Adj {n d : ℕ} (σ : BiConfig n d) (i j : Fin n) : Prop :=
  ∃ a : Fin d, (σ (i, a)).1 = j

/-- `e(S, T)`: edges between supply set `S` and demand set `T`, counted with multiplicity. -/
noncomputable def BiConfig.edgeCount {n d : ℕ} (σ : BiConfig n d) (S T : Finset (Fin n)) : ℕ :=
  (Finset.univ.filter (fun x : Fin n × Fin d => x.1 ∈ S ∧ (σ x).1 ∈ T)).card

/-- `N(S)`: the demand neighbourhood of the supply set `S`. -/
noncomputable def BiConfig.nbhd {n d : ℕ} (σ : BiConfig n d) (S : Finset (Fin n)) :
    Finset (Fin n) :=
  Finset.univ.filter (fun j => ∃ i ∈ S, σ.Adj i j)

/-- `P_G{A}` for `G ∼ G(n, n, d)`: the fraction of the `(nd)!` bijections with property `A`. -/
noncomputable def bcmProb {n d : ℕ} (A : BiConfig n d → Prop) : ℝ :=
  (Finset.univ.filter A).card / (Fintype.card (BiConfig n d) : ℝ)

/-- `E_G[X]` for `G ∼ G(n, n, d)`: the average of `X` over the `(nd)!` bijections. -/
noncomputable def bcmE {n d : ℕ} (X : BiConfig n d → ℝ) : ℝ :=
  (∑ σ, X σ) / (Fintype.card (BiConfig n d) : ℝ)

end RandRegSparse


