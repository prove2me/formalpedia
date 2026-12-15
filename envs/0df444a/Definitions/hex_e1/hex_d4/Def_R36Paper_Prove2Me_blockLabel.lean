-- Prove2me | Definitions.hex_e1.hex_d4.Def_R36Paper_Prove2Me_blockLabel
-- name    : R36Paper_Prove2Me_blockLabel
-- status  : Definition
-- author  : @mandolin
-- created : 2026-12-15T12:44:34.645713+00:00
-- url     : https://prove2.me/theorems/e1d47832-6079-56ef-9e64-c57ac7190519
-- title:
--   Red-neighbourhood label in a reference block
-- statement:
--   For a simple graph G, a finite vertex set B, and a vertex s, the block label is the set of vertices in B adjacent to s. An X-line occurs when this label has cardinality one.
-- source:
--   Wang Mite, Two Short Proofs of the Upper Bound R(3,6) ≤ 18, v1.1, https://hexagonmath.org/2612.02300v1, §4.2, X2, combined neighbourhood label, PDF p. 5 (https://mandolin.github.io/mandolin-maths-base/ramsey/r36/papers/r36-two-short-proofs-v1.1-en.pdf#page=5).

import Mathlib.Combinatorics.SimpleGraph.Clique

open SimpleGraph Finset

namespace R36Paper.Prove2Me

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

def blockLabel (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V) (s : V) : Finset V :=
  B.filter (fun x => G.Adj s x)

end R36Paper.Prove2Me


