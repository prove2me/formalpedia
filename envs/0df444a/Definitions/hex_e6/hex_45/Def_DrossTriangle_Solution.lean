-- Prove2me | Definitions.hex_e6.hex_45.Def_DrossTriangle_Solution
-- name    : DrossTriangle_Solution
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T20:32:56.550975+00:00
-- url     : https://prove2.me/theorems/e645af1c-448c-5872-82df-14cf241034f8
-- title:
--   Solution
-- statement:
--   Definitions and structural lemmas for Solution, from Juan Pablo Traverso Gianini (jtraverso/dross-fractional-triangle-decomposition; see pinned Apache-2.0 LICENSE and source headers)'s pinned Dross theorem on fractional triangle decompositions for minimum degree at least 9n/10 development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/Solution.lean

module
public import Mathlib
public import Definitions.hex_9d.hex_80.Def_LeanPool_DrossFractionalTriangleDecomposition
set_option autoImplicit true
@[expose] public section
@[expose] public section
open SimpleGraph Finset
namespace DrossTriangle
def triEdges {V : Type*} [DecidableEq V] (t : Finset V) : Finset (Sym2 V) :=
  t.sym2.filter (fun e => ¬ e.IsDiag)
def FractionalTriangleDecomp {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Prop :=
  ∃ w : Finset V → ℝ, (∀ t, 0 ≤ w t) ∧
    ∀ e ∈ G.edgeFinset,
      (∑ t ∈ G.cliqueFinset 3, if e ∈ triEdges t then w t else 0) = 1
end DrossTriangle


