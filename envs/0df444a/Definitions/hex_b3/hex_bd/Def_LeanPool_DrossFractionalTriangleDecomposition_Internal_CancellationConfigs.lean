-- Prove2me | Definitions.hex_b3.hex_bd.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_CancellationConfigs
-- name    : LeanPool_DrossFractionalTriangleDecomposition_Internal_CancellationConfigs
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T20:24:57.761824+00:00
-- url     : https://prove2.me/theorems/b3bd7f36-84c4-53be-878f-c1fe52c095fe
-- title:
--   Cancellation Configs
-- statement:
--   Definitions and structural lemmas for Cancellation Configs, from Juan Pablo Traverso Gianini (jtraverso/dross-fractional-triangle-decomposition; see pinned Apache-2.0 LICENSE and source headers)'s pinned Dross theorem on fractional triangle decompositions for minimum degree at least 9n/10 development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/CancellationConfigs.lean

module
public import Definitions.hex_22.hex_be.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_DoubleCount
set_option autoImplicit true
@[expose] public section
namespace LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V]
@[expose] public def cancellationConfigs (G : SimpleGraph V) [DecidableRel G.Adj]
    (e : Sym2 V) : Finset (Finset V × Sym2 V × Sym2 V) :=
  ((G.cliqueFinset 3) ×ˢ (Finset.univ : Finset (Sym2 V)) ×ˢ
    (Finset.univ : Finset (Sym2 V))).filter
    (fun p => e ∈ triEdges p.1 ∧ p.2.1 ∈ (triEdges p.1).erase e ∧
      K4pair G p.2.1 p.2.2 ∧
      ∃ v, v ∈ p.1 ∧ v ∈ p.2.2 ∧ v ∉ p.2.1)
end LeanPool.DrossFractionalTriangleDecomposition


