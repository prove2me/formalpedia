-- Prove2me | Definitions.hex_cf.hex_ae.Def_SquareMaximality_Dual_RectangleTransferCurrent
-- name    : SquareMaximality_Dual_RectangleTransferCurrent
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T09:37:30.41031+00:00
-- url     : https://prove2.me/theorems/cfae6e33-2191-54c4-a3ab-fd44cc78239d
-- title:
--   Rectangle Transfer Current
-- statement:
--   Definitions and structural lemmas for Rectangle Transfer Current, from Jiechen Zhang (novou/square-maximality-palomar; see pinned Apache-2.0 LICENSE)'s pinned Square maximality for spanning trees of square-lattice graphs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/RectangleTransferCurrent.lean

import Definitions.hex_59.hex_15.Def_SquareMaximality_Dual_Rectangle
import Definitions.hex_b5.hex_04.Def_SquareMaximality_Multigraph_TransferCurrentConstruction
import Theorems.hex_c4.hex_5c.Thm_SquareMaximality_Dual_rectangleDual_connected
import Theorems.hex_69.hex_fb.Thm_SquareMaximality_Multigraph_LabeledMultigraph_connected_iff_toSimpleGraph_connected

set_option autoImplicit true
set_option autoImplicit false
namespace SquareMaximality
namespace Dual
open Multigraph
theorem rectangleDual_connected_pos
    {r s : ℕ} (hr : 0 < r) (hs : 0 < s) :
    (rectangleDual r s).Connected := by
  by_cases hr2 : 2 ≤ r
  · by_cases hs2 : 2 ≤ s
    · exact rectangleDual_connected hr2 hs2
    · have hs1 : s = 1 := by omega
      subst s
      letI : Subsingleton (RectangleDualVertex r 1) := by
        constructor
        intro a b
        cases a with
        | none =>
            cases b with
            | none => rfl
            | some y => exact Fin.elim0 y.2
        | some x => exact Fin.elim0 x.2
      rw [LabeledMultigraph.connected_iff_toSimpleGraph_connected]
      apply SimpleGraph.Connected.of_subsingleton
  · have hr1 : r = 1 := by omega
    subst r
    letI : Subsingleton (RectangleDualVertex 1 s) := by
      constructor
      intro a b
      cases a with
      | none =>
          cases b with
          | none => rfl
          | some y => exact Fin.elim0 y.1
      | some x => exact Fin.elim0 x.1
    rw [LabeledMultigraph.connected_iff_toSimpleGraph_connected]
    apply SimpleGraph.Connected.of_subsingleton
noncomputable def rectangleDualTransferCurrentDeterminantInput
    (hMatrixTree : LabeledMultigraphCofactorInput.{0, 0})
    (r s : ℕ) (hr : 0 < r) (hs : 0 < s) :
    (rectangleDual r s).TransferCurrentDeterminantInput :=
  LabeledMultigraph.transferCurrentDeterminantInputOfConnectedMatrixTreeSameUniverse
    (rectangleDual r s) hMatrixTree (rectangleDual_connected_pos hr hs) none
noncomputable def rectangleDualSuccTransferCurrentDeterminantInput
    (hMatrixTree : LabeledMultigraphCofactorInput.{0, 0})
    (R S : ℕ) :
    (rectangleDual (R + 1) (S + 1)).TransferCurrentDeterminantInput :=
  rectangleDualTransferCurrentDeterminantInput hMatrixTree (R + 1) (S + 1)
    (by omega) (by omega)
end Dual
end SquareMaximality


