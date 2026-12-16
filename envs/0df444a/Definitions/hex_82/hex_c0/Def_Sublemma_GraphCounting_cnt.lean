-- Prove2me | Definitions.hex_82.hex_c0.Def_Sublemma_GraphCounting_cnt
-- name    : Sublemma_GraphCounting_cnt
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-16T05:14:30.254473+00:00
-- url     : https://prove2.me/theorems/82c0970e-10eb-5966-b968-416389de5887
-- title:
--   Weighted graph-homomorphism count
-- statement:
--   Given a finite simple graph $G = (V, E)$, a binary colour constraint $R$ on a finite colour type $C$, and vertex weights $w : C \to A$ in a commutative semiring $A$, defines the weighted homomorphism / colouring sum
--
--   $$\text{cnt}(G, R, w) = \sum_{\substack{f : V \to C \\ \forall uv \in E,\; R(f(u), f(v))}} \prod_{v \in V} w(f(v)).$$
-- source:
--   https://github.com/1-13rm0d/sublemma/blob/main/lemmas/Sublemma/Combinatorics/GraphCounting.lean

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fintype.BigOperators

namespace Sublemma.Combinatorics.GraphCounting
open Classical in
/-- Sum of the products of vertex weights over assignments that send edges to `R`. -/
noncomputable def cnt {V C A : Type*} [Fintype V] [Fintype C] [CommSemiring A]
    (G : SimpleGraph V) (R : C → C → Prop) (w : C → A) : A :=
  ∑ f : V → C, if ∀ u v, G.Adj u v → R (f u) (f v) then ∏ v, w (f v) else 0
end Sublemma.Combinatorics.GraphCounting


