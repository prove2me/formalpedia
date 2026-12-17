-- Prove2me | Definitions.hex_8e.hex_c4.Def_RandRegSparse_KChain
-- name    : RandRegSparse_KChain
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T22:33:37.528127+00:00
-- url     : https://prove2.me/theorems/8ec4765b-23e6-5582-93a8-086ecabf3f73
-- title:
--   The $K$-chain $C_{n,K}$ and the number of odd components
-- statement:
--   $C_{n,K}$: the vertices $1,\dots,n$ are placed on a circle; distinct $i,j$ are adjacent iff $\min\{|i-j|,\,n-|i-j|\}\le K$. $\mathrm{odd}(H)$ is the number of connected components of $H$ with an odd number of vertices; it is used for $H=C_{n,K}[V]$.
-- source:
--   Li, Niu, Wei and Xu, Optimality of Random Regular Graphs in Sparse Network Designs, arXiv:2606.14995v2, Appendix C, pp. 49–50

import Mathlib

/-!
# The K-chain `C_{n,K}` and the number of odd components (Appendix C)

Li, Niu, Wei and Xu, *Optimality of Random Regular Graphs in Sparse Network Designs*,
arXiv:2606.14995v2, Appendix C, p. 49 (definition of `C_{n,K}`) and p. 50 (`odd(·)`).

**Formalization Note.** Vertices `1, …, n` are `Fin n` (vertex `i` is index `i − 1`; circular
distances are unchanged by the shift). Distinct `i, j` are adjacent iff
`min{|i − j|, n − |i − j|} ≤ K`; `SimpleGraph.fromRel` adds `i ≠ j` (the relation is already
symmetric). `oddCount G V = odd(G[V])` is the number of connected components of the induced graph
`G[V]` with an odd number of vertices.
-/

namespace RandRegSparse

/-- The `K`-chain `C_{n,K}`. -/
def kChain (n K : ℕ) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel (fun i j : Fin n =>
    min (Int.natAbs ((i : ℤ) - j)) (n - Int.natAbs ((i : ℤ) - j)) ≤ K)

/-- `odd(G[V])`: the number of odd connected components of `G[V]`. -/
noncomputable def oddCount {n : ℕ} (G : SimpleGraph (Fin n)) (V : Finset (Fin n)) : ℕ :=
  Nat.card {c : (G.induce (V : Set (Fin n))).ConnectedComponent // Odd c.supp.ncard}

end RandRegSparse


