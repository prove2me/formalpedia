-- Prove2me | Definitions.hex_41.hex_ff.Def_Tile_Construction_Tower_AuthEdgeReindex
-- name    : Tile_Construction_Tower_AuthEdgeReindex
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T20:35:06.864133+00:00
-- url     : https://prove2.me/theorems/41ffc549-422f-54f2-a597-f395a5dcb00f
-- title:
--   Tile.Construction.Tower.AuthEdgeReindex
-- statement:
--   Reindex equivariance of the complete native source join `AuthSourceEdge`,.
--
--   Definition layer of module `Tile.Construction.Tower.AuthEdgeReindex` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Tower/AuthEdgeReindex.lean

import Definitions.hex_14.hex_3e.Def_Tile_Construction_Tower_EdgeReindex

set_option autoImplicit false

namespace Tile.Construction.Tower.AuthEdgeReindex

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Tower.RecordReindex

open Tile.Construction.Tower.EdgeReindex

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- Every complete native source edge is preserved by one common reindexing
of all references, with the edge's child reference mapped by the same map. -/
theorem authSourceEdge_reindex (f : Nat → Nat) {childRef : EntryRef}
    {a b : AuthSource code hcode hseed} (h : AuthSourceEdge childRef a b) :
    AuthSourceEdge (childRef.reindex f) (AuthSource.reindex f a) (AuthSource.reindex f b) := by
  cases h with
  | receiver context before after edge =>
    exact .receiver _ _ _ (receiverEdge_reindex f context edge)
  | receiverSelect context index after last word side parity frame column first =>
    refine AuthSourceEdge.receiverSelect (SourceTransport.receiverContext f context) _
      (SelectStationRole.reindex f after)
      (last.trans (congrArg List.length
        (cdMoves_reindex (hcode := hcode) (hseed := hseed) f context)).symm)
      ?_ (by exact side) (by exact parity) (by exact frame) (by exact column) (by exact first)
    change after.word.reindex f = _
    rw [word]
    rfl
  | selectStation before after oldChoice newChoice edge choice =>
    exact .selectStation _ _ _ _ (selectStationEdge_reindex f edge)
      (selectChoiceStep_reindex f choice)
  | selectReset before after choice edge =>
    exact .selectReset _ _ _ (selectStationToReturn_reindex f edge)
  | selectReturn before after choice edge =>
    exact .selectReturn _ _ _ (selectReturnEdge_reindex f edge)
  | selectDispatch before choice after root phase column trace piece body last word sender job
      version anchor side parity frame phaseZero columnZero first pending =>
    refine AuthSourceEdge.selectDispatch (SelectReturnRole.reindex f before) _
      (dispatchReindex f after) (SourceTransport.dispatchRoot f root) phase column trace ?_
      (by exact body) (by exact last) (by exact word) (by exact sender) (by exact job)
      (by exact version) (congrArg (EntryRef.reindex f) anchor) (by exact side)
      (by exact parity) (by exact frame) (by exact phaseZero) (by exact columnZero)
      (by exact first) ?_
    · change SourceTransport.dispatchPiece f after.source = _
      rw [piece]
      rfl
    · change after.choice.map (EntryRef.reindex f) = Option.none
      rw [pending]
      rfl
  | dispatch before after edge =>
    exact .dispatch _ _ (dispatch_sourceSuccessor_reindex f edge)
  | dispatchOutgoing before after edge =>
    exact .dispatchOutgoing _ _ (outgoingSuccessor_reindex f edge)
  | outgoing before after edge =>
    exact .outgoing _ _ (outgoing_sourceSuccessor_reindex f edge)
  | outgoingReceiver before context column index target last gate firstColumn first =>
    refine AuthSourceEdge.outgoingReceiver (outgoingReindex f before)
      (SourceTransport.receiverContext f context) column
      (Fin.cast (congrArg List.length (q6Moves_reindex f context column)).symm index) ?_
      (last.trans (congrArg List.length
        (Tile.Construction.Tower.LineageTransport.outgoing_moves_reindex f before.source
            before.frame.turn)).symm)
      (congrArg (EntryRef.reindex f) gate) (by exact firstColumn) (by exact first)
    change (SourceTransport.outgoingPiece f before.source).handoff before.frame = _
    rw [handoff_reindex,target]
    rfl

/-- The initial-entry predicate is preserved by a common reindexing: its
seed gate and seed-anchored word are fixed, and HEAD maps with `self`. -/
theorem initial_reindex (f : Nat → Nat) {parent self : EntryRef}
    {a : AuthSource code hcode hseed} (h : a.Initial parent self) :
    (AuthSource.reindex f a).Initial (parent.reindex f) (self.reindex f) := by
  cases a with
  | receiver context role =>
    cases role with
    | q6 column index =>
      obtain ⟨anchor,original,receiver,side,frame,gate,parent_eq,head,column0,index0⟩ := h
      refine ⟨anchor,?_,receiver,side,frame,?_,?_,?_,column0,index0⟩
      · change context.original.reindex f = _
        rw [original]
        rfl
      · change context.gate.reindex f = _
        rw [gate]
        rfl
      · change parent.reindex f = context.gate.reindex f
        rw [parent_eq]
      · change context.head.reindex f = _
        rw [head]
    | _ => exact h.elim
  | _ => exact h.elim

/-- The declared-parent predicate is preserved by a common reindexing. -/
theorem declaredParent_reindex (f : Nat → Nat) {parent : EntryRef}
    {a : AuthSource code hcode hseed} (h : a.DeclaredParent parent) :
    (AuthSource.reindex f a).DeclaredParent (parent.reindex f) := by
  cases a with
  | dispatch role =>
    change role.parent.reindex f = parent.reindex f
    exact congrArg (EntryRef.reindex f) h
  | outgoing role =>
    change role.parent.reindex f = parent.reindex f
    exact congrArg (EntryRef.reindex f) h
  | receiver => trivial
  | selectStation => trivial
  | selectReturn => trivial

end

end Tile.Construction.Tower.AuthEdgeReindex


