-- Prove2me | Definitions.hex_b0.hex_90.Def_Tile_Construction_Tower_RecordReindex
-- name    : Tile_Construction_Tower_RecordReindex
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T19:59:14.402875+00:00
-- url     : https://prove2.me/theorems/b090148f-f7af-5bbb-a389-d7b3102420d8
-- title:
--   Tile.Construction.Tower.RecordReindex
-- statement:
--   Strict rank reindexing of authenticated source records,.
--
--   Definition layer of module `Tile.Construction.Tower.RecordReindex` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Tower/RecordReindex.lean

import Definitions.hex_2c.hex_c8.Def_Tile_Construction_Tower_LineageTransport
import Definitions.hex_b8.hex_dc.Def_Tile_Construction_Tower_OwnerTransport_grp

set_option autoImplicit false

namespace Tile.Construction.Tower.RecordReindex

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource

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

/-- Reading a list through an equality of lists. -/
theorem get_cast_eq {α : Type*} {l l' : List α} (e : l' = l) (i : Fin l.length) :
    l'.get (Fin.cast (congrArg List.length e).symm i) = l.get i := by
  subst e
  rfl

section Receiver

variable (f : Nat → Nat) (context : ReceiverContext code)

theorem q6Moves_reindex (column : Fin context.original.bits.length) :
    (SourceTransport.receiverContext f context).q6Moves column = context.q6Moves column := by
  unfold ReceiverContext.q6Moves
  rfl

theorem chainMoves_reindex :
    (SourceTransport.receiverContext f context).chainMoves = context.chainMoves := by
  unfold ReceiverContext.chainMoves
  rfl

theorem probeMoves_reindex (row : Fin (context.height+1)) :
    (SourceTransport.receiverContext f context).probeMoves hcode hseed row =
      context.probeMoves hcode hseed row := by
  unfold ReceiverContext.probeMoves
  rfl

theorem resetMoves_reindex (row : Fin context.height) :
    (SourceTransport.receiverContext f context).resetMoves hcode hseed row =
      context.resetMoves hcode hseed row := by
  unfold ReceiverContext.resetMoves
  rfl

theorem retMoves_reindex :
    (SourceTransport.receiverContext f context).retMoves hcode hseed =
      context.retMoves hcode hseed := by
  unfold ReceiverContext.retMoves
  rfl

theorem cdMoves_reindex :
    (SourceTransport.receiverContext f context).cdMoves hcode hseed =
      context.cdMoves hcode hseed := by
  unfold ReceiverContext.cdMoves
  rfl

/-- The same receiver role in the reindexed context. -/
def ReceiverRole.reindex :
    ReceiverRole hcode hseed context →
      ReceiverRole hcode hseed (SourceTransport.receiverContext f context)
  | .q6 column index =>
      .q6 column (Fin.cast (congrArg List.length (q6Moves_reindex f context column)).symm index)
  | .chain index =>
      .chain (Fin.cast (congrArg List.length (chainMoves_reindex f context)).symm index)
  | .probe row index =>
      .probe row (Fin.cast (congrArg List.length
        (probeMoves_reindex (hcode := hcode) (hseed := hseed) f context row)).symm index)
  | .reset row index =>
      .reset row (Fin.cast (congrArg List.length
        (resetMoves_reindex (hcode := hcode) (hseed := hseed) f context row)).symm index)
  | .apex index => .apex index
  | .claim => .claim
  | .ret index =>
      .ret (Fin.cast (congrArg List.length
        (retMoves_reindex (hcode := hcode) (hseed := hseed) f context)).symm index)
  | .cd index =>
      .cd (Fin.cast (congrArg List.length
        (cdMoves_reindex (hcode := hcode) (hseed := hseed) f context)).symm index)

theorem ReceiverRole.reindex_move (role : ReceiverRole hcode hseed context) :
    (ReceiverRole.reindex f context role).move = role.move := by
  cases role with
  | q6 column index => exact get_cast_eq (q6Moves_reindex f context column) index
  | chain index => exact get_cast_eq (chainMoves_reindex f context) index
  | probe row index =>
    exact get_cast_eq (probeMoves_reindex (hcode := hcode) (hseed := hseed) f context row) index
  | reset row index =>
    exact get_cast_eq (resetMoves_reindex (hcode := hcode) (hseed := hseed) f context row) index
  | apex index => rfl
  | claim => rfl
  | ret index =>
    exact get_cast_eq (retMoves_reindex (hcode := hcode) (hseed := hseed) f context) index
  | cd index =>
    exact get_cast_eq (cdMoves_reindex (hcode := hcode) (hseed := hseed) f context) index

theorem ReceiverRole.reindex_index (role : ReceiverRole hcode hseed context) :
    SourceTransport.receiverIndex (ReceiverRole.reindex f context role) =
      SourceTransport.receiverIndex role := by
  cases role <;> rfl

end Receiver

/-- A SELECT station role with its rooted word reindexed. -/
def SelectStationRole.reindex (f : Nat → Nat) (role : SelectStationRole) : SelectStationRole :=
  { role with word := role.word.reindex f }

/-- A SELECT return role with its rooted word reindexed. -/
def SelectReturnRole.reindex (f : Nat → Nat) (role : SelectReturnRole) : SelectReturnRole where
  word := role.word.reindex f
  side := role.side
  odd := role.odd
  frame := role.frame
  frame_eq := role.frame_eq
  exit := SourceTransport.cbpExit f role.exit
  extra := role.extra
  index := role.index

theorem dispatch_choiceReached_reindex (f : Nat → Nat) (piece : Dispatch.SourcePiece) (i : Nat) :
    (SourceTransport.dispatchPiece f piece).choiceReached i = piece.choiceReached i := by
  cases piece <;> rfl

theorem outgoing_choiceReached_reindex (f : Nat → Nat) (piece : SourcePiece) (i : Nat) :
    (SourceTransport.outgoingPiece f piece).choiceReached i = piece.choiceReached i := by
  cases piece <;> rfl

theorem outgoing_frameCompatible_reindex (f : Nat → Nat) (piece : SourcePiece)
    (frame : NativeFrame) (h : piece.FrameCompatible frame) :
    (SourceTransport.outgoingPiece f piece).FrameCompatible frame := by
  cases piece <;> exact h

theorem outgoing_bits_reindex (f : Nat → Nat) (piece : SourcePiece) :
    (SourceTransport.outgoingPiece f piece).context.word.bits = piece.context.word.bits := by
  cases piece <;> rfl

/-- A dispatch record with every rooted reference reindexed. -/
def dispatchReindex (f : Nat → Nat) (r : Dispatch.Occurrence) : Dispatch.Occurrence where
  ref := r.ref.reindex f
  parent := r.parent.reindex f
  source := SourceTransport.dispatchPiece f r.source
  index := Fin.cast (congrArg List.length
    (Tile.Construction.Tower.LineageTransport.dispatch_moves_reindex f r.source)).symm r.index
  choice := r.choice.map (EntryRef.reindex f)
  choice_eq := by
    rw [Option.isSome_map,dispatch_choiceReached_reindex]
    exact r.choice_eq

/-- An outgoing record with every rooted reference reindexed. -/
def outgoingReindex (f : Nat → Nat) (r : Occurrence) : Occurrence where
  ref := r.ref.reindex f
  parent := r.parent.reindex f
  source := SourceTransport.outgoingPiece f r.source
  frame := r.frame
  frame_eq := outgoing_frameCompatible_reindex f r.source r.frame r.frame_eq
  nonemptyWord := by rw [outgoing_bits_reindex]; exact r.nonemptyWord
  index := Fin.cast (congrArg List.length
    (Tile.Construction.Tower.LineageTransport.outgoing_moves_reindex f r.source r.frame.turn)).symm
        r.index
  choice := r.choice.map (EntryRef.reindex f)
  choice_eq := by
    rw [Option.isSome_map,outgoing_choiceReached_reindex]
    exact r.choice_eq

/-- L3: strict reindexing of an authenticated source record. -/
def AuthSource.reindex (f : Nat → Nat) : AuthSource code hcode hseed → AuthSource code hcode hseed
  | .receiver context role =>
      .receiver (SourceTransport.receiverContext f context) (ReceiverRole.reindex f context role)
  | .selectStation role choice =>
      .selectStation (SelectStationRole.reindex f role) (choice.map (EntryRef.reindex f))
  | .selectReturn role choice => .selectReturn (SelectReturnRole.reindex f role) (choice.reindex f)
  | .dispatch role => .dispatch (dispatchReindex f role)
  | .outgoing role => .outgoing (outgoingReindex f role)

theorem dispatching_reindex (f : Nat → Nat) (r : Dispatch.Occurrence) :
    SourceTransport.Dispatching f r (dispatchReindex f r) :=
  ⟨rfl,rfl,rfl,Or.inl ⟨rfl,rfl⟩⟩

theorem outgoing_reindex (f : Nat → Nat) (r : Occurrence) :
    SourceTransport.Outgoing f r (outgoingReindex f r) :=
  ⟨rfl,rfl,rfl,rfl,Or.inl ⟨rfl,rfl⟩⟩

theorem selecting_reindex (f : Nat → Nat) (role : SelectStationRole)
    (choice : Option EntryRef) :
    SourceTransport.Selecting f role (SelectStationRole.reindex f role) choice
      (choice.map (EntryRef.reindex f)) := by
  unfold SourceTransport.Selecting
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  cases choice with
  | none => exact ⟨rfl,rfl⟩
  | some ref => exact ⟨rfl,rfl⟩

theorem returning_reindex (f : Nat → Nat) (role : SelectReturnRole) :
    SourceTransport.Returning f role (SelectReturnRole.reindex f role) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- The reindexed record is the strict transport of the original. -/
theorem source_reindex (f : Nat → Nat) (source : AuthSource code hcode hseed) :
    SourceTransport.Source f source (AuthSource.reindex f source) := by
  cases source with
  | receiver context role => exact ⟨rfl,ReceiverRole.reindex_index f context role⟩
  | selectStation role choice => exact selecting_reindex f role choice
  | selectReturn role choice => exact ⟨returning_reindex f role,rfl⟩
  | dispatch role => exact dispatching_reindex f role
  | outgoing role => exact outgoing_reindex f role

theorem dispatchPiece_frame (f : Nat → Nat) (piece : Dispatch.SourcePiece) :
    (SourceTransport.dispatchPiece f piece).frame = piece.frame := by
  cases piece <;> rfl

theorem dispatchReindex_move (f : Nat → Nat) (r : Dispatch.Occurrence) :
    ((dispatchReindex f r).position,(dispatchReindex f r).tile) = (r.position,r.tile) := by
  have h := get_cast_eq (Tile.Construction.Tower.LineageTransport.dispatch_moves_reindex f r.source)
      r.index
  have frame : (dispatchReindex f r).frame = r.frame := dispatchPiece_frame f r.source
  unfold Dispatch.Occurrence.position Dispatch.Occurrence.tile Dispatch.Occurrence.localMove
  rw [frame]
  simp only [dispatchReindex, List.get_eq_getElem] at h ⊢
  rw [h]

theorem outgoingReindex_move (f : Nat → Nat) (r : Occurrence) :
    ((outgoingReindex f r).position,(outgoingReindex f r).tile) = (r.position,r.tile) := by
  have h := get_cast_eq
    (Tile.Construction.Tower.LineageTransport.outgoing_moves_reindex f r.source r.frame.turn)
        r.index
  unfold Occurrence.position Occurrence.tile Occurrence.localMove
  simp only [outgoingReindex, List.get_eq_getElem] at h ⊢
  rw [h]

/-- Reindexing keeps the physical site and full tile of the record. -/
theorem move_reindex (f : Nat → Nat) (source : AuthSource code hcode hseed) :
    (AuthSource.reindex f source).move = source.move := by
  cases source with
  | receiver context role => exact ReceiverRole.reindex_move f context role
  | selectStation role choice => rfl
  | selectReturn role choice => rfl
  | dispatch role => exact dispatchReindex_move f role
  | outgoing role => exact outgoingReindex_move f role

/-- Reindexing keeps the owner. -/
theorem owner_reindex (f : Nat → Nat) (source : AuthSource code hcode hseed) :
    (AuthSource.reindex f source).owner = source.owner :=
  Tile.Construction.Tower.OwnerTransport.source_owner f (source_reindex f source)

end

end Tile.Construction.Tower.RecordReindex


