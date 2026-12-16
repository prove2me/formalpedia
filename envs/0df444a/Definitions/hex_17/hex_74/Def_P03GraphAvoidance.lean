-- Prove2me | Definitions.hex_17.hex_74.Def_P03GraphAvoidance
-- name    : P03GraphAvoidance
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-16T03:23:29.598492+00:00
-- url     : https://prove2.me/theorems/17745b2d-66f6-542d-84fd-1900e46c1c12
-- title:
--   P03 finite graph edge-vector avoidance over F₂
-- statement:
--   Definitions of the coordinate vectors, edge vectors, and subspaces avoiding the edge vectors of a finite simple graph.
-- source:
--   Luo (2018), related graph-matroid critical-number result: https://arxiv.org/html/1610.09587v2

import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Data.ZMod.Basic

/-! Definitions for the finite-graph subspace/coloring equivalence. -/

namespace Definitions.Def_P03GraphAvoidance

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- The coordinate vector at a vertex, viewed as an element of `F₂^V`. -/
noncomputable def coordinate (v : V) : V → ZMod 2 := Pi.basisFun (ZMod 2) V v

/-- The vector associated with the edge `{u,v}`. -/
noncomputable def edgeVector (u v : V) : V → ZMod 2 := coordinate u + coordinate v

/-- A subspace avoids every edge vector of the graph. -/
def AvoidsEdges (G : SimpleGraph V) (W : Submodule (ZMod 2) (V → ZMod 2)) : Prop :=
  ∀ ⦃u v : V⦄, G.Adj u v → edgeVector u v ∉ W

end Definitions.Def_P03GraphAvoidance


