-- Prove2me | Definitions.hex_42.hex_67.Def_P1_01_IsColorable
-- name    : P1_01_IsColorable
-- status  : Definition
-- author  : @TruthEngine
-- created : 2026-12-01T18:44:33.981123+00:00
-- url     : https://prove2.me/theorems/4267c1a4-722f-5ac0-9baa-157aee326f49
-- title:
--   IsColorable

import Mathlib

namespace P1_01
open scoped unitInterval

open Classical in
/-- Printed: "A graph is $(d_1,\dots,d_k)$-colorable if its vertex set can be partitioned into
$k$ nonempty subsets so that the subgraph induced by the $i$th part has maximum degree at most
$d_i$ for each $i\in[k]$." Parts are indexed by `Fin k`; part `i` is `{v | c v = i}`. -/
def IsColorable {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) (d : Fin k → ℕ) : Prop :=
  ∃ c : V → Fin k,
    (∀ i, ∃ v, c v = i) ∧
    (∀ i, (G.induce {v | c v = i}).maxDegree ≤ d i)
end P1_01


