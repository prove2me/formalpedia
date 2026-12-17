-- Prove2me | Definitions.hex_08.hex_6b.Def_RandRegSparse_Transport
-- name    : RandRegSparse_Transport
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T22:35:03.497521+00:00
-- url     : https://prove2.me/theorems/086b8795-fdf4-59c6-8c99-9bd83fa6ccab
-- title:
--   Middle-mile transportation under $\mathcal D_p$: realized matching loss, joint law, $e(U,W)$, isolated vertices and $X_k$
-- statement:
--   Stations are $\mathrm{Fin}\,n$, a design is a simple graph $G$ and $K_n$ is the complete graph. Under $\mathcal D_p$ the half-truckload stations form a random set $S=\mathrm{supp}(D)$ that keeps each station independently with probability $p$, and $\mu(G,D)=\mu(G[S])$ (p. 15).
--
--   1. **Realized matching loss**: $L(G,D)=2(\mu(K_n[S])-\mu(G[S]))$, where $\mu$ is the matching number. Its expectation over $S$ is $L(G)$, the published matching loss.
--   2. **Joint law**: $E_{G,D}$ and $P_{G,D}$ for $G\sim G(n,d)$ (the published configuration model) and $D\sim\mathcal D_p$, independent.
--   3. **$e(U,W)$**: the number of edges of the configuration-model multigraph between $U$ and $W$, with multiplicity (used for disjoint $U,W$).
--   4. **$I$**: the isolated vertices of $G[V]$, i.e. the vertices of $V$ with no neighbour in $V$.
--   5. **$X_k$**: the number of connected components of $G[V]$ with exactly $k$ vertices.
--
--   **Formalization Note** The graph of a configuration-model outcome is its simple graph `AFIsingKS.toGraph` (self-loops dropped, multi-edges merged), which the paper allows (p. 16); $\mathrm{Ind}(G)$ is Mathlib's independence number of that graph (self-loops ignored, p. 38).
-- source:
--   Li, Niu, Wei and Xu, Optimality of Random Regular Graphs in Sparse Network Designs, arXiv:2606.14995v2, Section 2, eq. (2.2), p. 5; Section 4, p. 15; Lemma 4.6, p. 18

import Mathlib
import Definitions.hex_5b.hex_59.Def_AFIsingKS_toGraph
import Definitions.hex_61.hex_7a.Def_SparseMatchingDesign_matchingLoss

/-!
# Middle-mile transportation under `D_p` and the structures of Lemma 4.6

Li, Niu, Wei and Xu, *Optimality of Random Regular Graphs in Sparse Network Designs*,
arXiv:2606.14995v2, Section 2 (eq. (2.2), p. 5), Section 4 (p. 15), Definition 4.2 (p. 16) and
the notation of Lemma 4.6 (p. 18).

**Formalization Note.**
* Stations are `Fin n`; a design is a `SimpleGraph (Fin n)`, `K_n` is `⊤`. Under `D_p` the
  half-truckload stations form a random set `S = supp(D)` keeping each station independently with
  probability `p`, and `µ(G, D) = µ(G[S])` (p. 15). `µ` is the published
  `TuranMatching.Clique.matchingNumber` and `G[S]` is `G.induce S`.
* `matchLoss G S = L(G, D) = 2(µ(K_n[S]) − µ(G[S]))` for the realization with active set `S`. Its
  expectation over `S` is the published `SparseMatchingDesign.matchingLoss p ⊤ G = L(G)`.
* `G(n, d)` is the published configuration model `AFIsingKS.Matching n d` (uniform perfect matching
  of the `nd` half-edges `Fin n × Fin d`, nonempty iff `nd` is even), with `AFIsingKS.cmProb`,
  `AFIsingKS.cmE`; its simple graph (self-loops dropped, multi-edges merged) is
  `AFIsingKS.toGraph M`, which the paper allows for matchings (p. 16).
* `cmJointE n d p X = E_{G,D}[X(G, supp D)]` with `G ∼ G(n, d)` and `D ∼ D_p` independent, and
  `cmJointProb` the corresponding probability.
* `cmEdgeCount M U W = e(U, W)`: the number of half-edges at `U` matched to a half-edge at `W`; for
  disjoint `U, W` (the only use) this counts the edges between `U` and `W` with multiplicity.
* `isolatedSet G V = I`: the vertices of `V` with no neighbour in `V` (other than themselves:
  `toGraph` has no loops).
* `compCount G V k = X_k`: the number of connected components of `G[V]` with exactly `k` vertices.
* `Ind(G)` is Mathlib's `SimpleGraph.indepNum` of `toGraph M` (self-loops ignored, p. 38).
-/

namespace RandRegSparse

open scoped Classical

/-- The realized matching loss `L(G, D) = 2(µ(K_n[S]) − µ(G[S]))` for the active set `S`. -/
noncomputable def matchLoss {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : ℝ :=
  2 * ((TuranMatching.Clique.matchingNumber
        ((⊤ : SimpleGraph (Fin n)).induce (S : Set (Fin n))) : ℝ) -
      (TuranMatching.Clique.matchingNumber (G.induce (S : Set (Fin n))) : ℝ))

/-- `E_{G,D}[X(G, supp D)]` for `G ∼ G(n, d)` and `D ∼ D_p` independent. -/
noncomputable def cmJointE (n d : ℕ) (p : ℝ)
    (X : AFIsingKS.Matching n d → Finset (Fin n) → ℝ) : ℝ :=
  AFIsingKS.cmE (K := ℝ) (fun M => SparseMatchingDesign.expectation n p (X M))

/-- `P_{G,D}{A(G, supp D)}` for `G ∼ G(n, d)` and `D ∼ D_p` independent. -/
noncomputable def cmJointProb (n d : ℕ) (p : ℝ)
    (A : AFIsingKS.Matching n d → Finset (Fin n) → Prop) : ℝ :=
  cmJointE n d p (fun M S => if A M S then 1 else 0)

/-- `e(U, W)` in the configuration-model multigraph `M`, counted with multiplicity. -/
noncomputable def cmEdgeCount {n d : ℕ} (M : AFIsingKS.Matching n d) (U W : Finset (Fin n)) : ℕ :=
  (Finset.univ.filter (fun x : Fin n × Fin d => x.1 ∈ U ∧ (M.1 x).1 ∈ W)).card

/-- `I`: the isolated vertices of `G[V]`. -/
noncomputable def isolatedSet {n : ℕ} (G : SimpleGraph (Fin n)) (V : Finset (Fin n)) :
    Finset (Fin n) :=
  V.filter (fun v => ∀ w ∈ V, ¬ G.Adj v w)

/-- `X_k`: the number of connected components of `G[V]` with exactly `k` vertices. -/
noncomputable def compCount {n : ℕ} (G : SimpleGraph (Fin n)) (V : Finset (Fin n)) (k : ℕ) : ℕ :=
  Nat.card {c : (G.induce (V : Set (Fin n))).ConnectedComponent // c.supp.ncard = k}

end RandRegSparse


