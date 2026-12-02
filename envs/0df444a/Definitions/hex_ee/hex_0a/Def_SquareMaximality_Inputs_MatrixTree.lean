-- Prove2me | Definitions.hex_ee.hex_0a.Def_SquareMaximality_Inputs_MatrixTree
-- name    : SquareMaximality_Inputs_MatrixTree
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T09:03:42.66149+00:00
-- url     : https://prove2.me/theorems/ee0af827-1135-5bfd-9fd8-8a20531851ec
-- title:
--   Matrix Tree
-- statement:
--   Definitions and structural lemmas for Matrix Tree, from Jiechen Zhang (novou/square-maximality-palomar; see pinned Apache-2.0 LICENSE)'s pinned Square maximality for spanning trees of square-lattice graphs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Inputs/MatrixTree.lean

import Definitions.hex_ae.hex_d8.Def_SquareMaximality_Infrastructure
import Definitions.hex_98.hex_4e.Def_SquareMaximality_Multigraph_All
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
set_option autoImplicit true
set_option autoImplicit false
namespace SquareMaximality
open SimpleGraph
def reducedLapMatrix {V R : Type*} [Fintype V] [DecidableEq V]
    [AddCommGroupWithOne R] (G : SimpleGraph V) [DecidableRel G.Adj]
    (root : V) : Matrix {v : V // v ≠ root} {v : V // v ≠ root} R :=
  (G.lapMatrix R).submatrix Subtype.val Subtype.val
noncomputable def rectangleReducedLapMatrix (r s : ℕ)
    (root : Fin r × Fin s) :
    Matrix {v : Fin r × Fin s // v ≠ root}
      {v : Fin r × Fin s // v ≠ root} ℤ := by
  classical
  exact reducedLapMatrix (pathGraph r □ pathGraph s) root
def RectangleCofactorInput : Prop :=
  ∀ (r s : ℕ) (_hr : 0 < r) (_hs : 0 < s) (root : Fin r × Fin s),
    (tauRect r s : ℤ) =
      Matrix.det (rectangleReducedLapMatrix r s root)
def LabeledMultigraphCofactorInput : Prop :=
  ∀ (V E : Type*) [Fintype V] [DecidableEq V] [Finite E]
      (G : Multigraph.LabeledMultigraph V E) (root : V),
    (G.spanningTreeCount : ℤ) =
      Matrix.det (G.reducedLaplacian ℤ root)
end SquareMaximality


