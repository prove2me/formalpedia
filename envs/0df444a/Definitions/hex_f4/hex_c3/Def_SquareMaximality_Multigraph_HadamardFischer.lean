-- Prove2me | Definitions.hex_f4.hex_c3.Def_SquareMaximality_Multigraph_HadamardFischer
-- name    : SquareMaximality_Multigraph_HadamardFischer
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T09:21:54.80029+00:00
-- url     : https://prove2.me/theorems/f4c30f29-edbb-5562-9273-2796d5d3874c
-- title:
--   Hadamard Fischer
-- statement:
--   Definitions and structural lemmas for Hadamard Fischer, from Jiechen Zhang (novou/square-maximality-palomar; see pinned Apache-2.0 LICENSE)'s pinned Square maximality for spanning trees of square-lattice graphs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Multigraph/HadamardFischer.lean

import Definitions.hex_cd.hex_27.Def_SquareMaximality_Multigraph_Events
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.SchurComplement
set_option autoImplicit true
set_option autoImplicit false
namespace SquareMaximality
namespace Multigraph
namespace HadamardFischer
open scoped BigOperators Matrix MatrixOrder
def principalSubmatrix {E : Type*} (K : Matrix E E ℝ)
    (F : Finset E) : Matrix {e // e ∈ F} {e // e ∈ F} ℝ :=
  K.submatrix Subtype.val Subtype.val
noncomputable def principalDet {E : Type*} (K : Matrix E E ℝ)
    (F : Finset E) : ℝ := by
  classical
  exact Matrix.det (principalSubmatrix K F)
end HadamardFischer
end Multigraph
end SquareMaximality


