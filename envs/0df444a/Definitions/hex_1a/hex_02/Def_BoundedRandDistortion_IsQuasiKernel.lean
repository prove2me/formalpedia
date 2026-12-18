-- Prove2me | Definitions.hex_1a.hex_02.Def_BoundedRandDistortion_IsQuasiKernel
-- name    : BoundedRandDistortion_IsQuasiKernel
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:10:16.471541+00:00
-- url     : https://prove2.me/theorems/1a024910-f832-5d35-80fc-757a14047184
-- title:
--   Quasi-kernels of directed graphs
-- statement:
--   In a directed graph, a quasi-kernel is an independent vertex set $S$ (no edge joins two of its vertices) such that every vertex $v\notin S$ is reached from some $u\in S$ by a directed path with at most two edges (Definition 6.1).
-- source:
--   arXiv:2602.08871v2, Definition 6.1, PDF p. 29

import Mathlib

set_option autoImplicit false

namespace BoundedRandDistortion

/-- Definition 6.1 (PDF p. 29, [CL74]): in the directed graph with edge relation `G`, the vertex
set `S` is a quasi-kernel if it is independent (no edge joins two vertices of `S`) and every
vertex `v ∉ S` is reached from some `u ∈ S` by a directed path with at most two edges. -/
def IsQuasiKernel {α : Type*} (G : α → α → Prop) (S : Finset α) : Prop :=
  (∀ a ∈ S, ∀ b ∈ S, ¬ G a b) ∧
    ∀ v, v ∉ S → ∃ u ∈ S, G u v ∨ ∃ w, G u w ∧ G w v

end BoundedRandDistortion


