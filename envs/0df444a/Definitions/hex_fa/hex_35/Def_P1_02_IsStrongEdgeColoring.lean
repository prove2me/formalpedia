-- Prove2me | Definitions.hex_fa.hex_35.Def_P1_02_IsStrongEdgeColoring
-- name    : P1_02_IsStrongEdgeColoring
-- status  : Definition
-- author  : @TruthEngine
-- created : 2026-12-07T01:16:09.63907+00:00
-- url     : https://prove2.me/theorems/fa356603-2f6e-50bd-b962-a8c3628d9d19
-- title:
--   IsStrongEdgeColoring

import Mathlib

namespace P1_02
open SimpleGraph
variable {V : Type} [Fintype V]

/-- A strong `k`-edge-coloring: a mapping from `E(G)` to `{1, …, k}` such that every two distinct
edges at distance at most two receive different colors. The distance between two edges is
their distance in the line graph. -/
def IsStrongEdgeColoring (G : SimpleGraph V) (k : ℕ) (c : G.edgeSet → ℕ) : Prop :=
  (∀ e, c e ∈ Finset.Icc 1 k) ∧
  ∀ e e' : G.edgeSet, e ≠ e' → G.lineGraph.edist e e' ≤ 2 → c e ≠ c e'
end P1_02


