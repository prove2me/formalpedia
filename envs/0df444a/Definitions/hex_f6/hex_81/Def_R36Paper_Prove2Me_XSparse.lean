-- Prove2me | Definitions.hex_f6.hex_81.Def_R36Paper_Prove2Me_XSparse
-- name    : R36Paper_Prove2Me_XSparse
-- status  : Definition
-- author  : @mandolin
-- created : 2026-12-15T12:44:45.929287+00:00
-- url     : https://prove2.me/theorems/f68134ec-1620-56e3-9ec7-0106a643268c
-- title:
--   Seven-point sparse structure: isolated edge and five-point block
-- statement:
--   For a graph G and vertex set L, this structure records two distinct adjacent vertices p and q and a five-element set H partitioning L together with them. Both endpoints have degree one in L and neither is adjacent to H. Within H every vertex has degree two and each independent set has size at most two. For a triangle-free graph this describes a five-cycle and a disjoint edge.
-- source:
--   Wang Mite, Two Short Proofs of the Upper Bound R(3,6) ≤ 18, v1.1, https://hexagonmath.org/2612.02300v1, §4.3, X3, five-cycle and disjoint edge, PDF p. 6 (https://mandolin.github.io/mandolin-maths-base/ramsey/r36/papers/r36-two-short-proofs-v1.1-en.pdf#page=6).

import Mathlib.Combinatorics.SimpleGraph.Clique
import Definitions.hex_e1.hex_d4.Def_R36Paper_Prove2Me_blockLabel

open SimpleGraph Finset

namespace R36Paper.Prove2Me

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

structure XSparse (G : SimpleGraph V) [DecidableRel G.Adj] (L : Finset V) where
  p : V
  q : V
  H : Finset V
  pL : p ∈ L
  qL : q ∈ L
  pqne : p ≠ q
  pq : G.Adj p q
  Hsub : H ⊆ L
  Hcard : H.card = 5
  pHnot : p ∉ H
  qHnot : q ∉ H
  cover : insert p (insert q H) = L
  pHblack : ∀ s ∈ H, ¬ G.Adj p s
  qHblack : ∀ s ∈ H, ¬ G.Adj q s
  pDeg : (blockLabel G L p).card = 1
  qDeg : (blockLabel G L q).card = 1
  HnoThree : ∀ I ⊆ H, (∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b) → I.card ≤ 2
  HtwoRegular : ∀ s ∈ H, (blockLabel G H s).card = 2

end R36Paper.Prove2Me


