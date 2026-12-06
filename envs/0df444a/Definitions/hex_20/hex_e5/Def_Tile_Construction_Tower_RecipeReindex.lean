-- Prove2me | Definitions.hex_20.hex_e5.Def_Tile_Construction_Tower_RecipeReindex
-- name    : Tile_Construction_Tower_RecipeReindex
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T20:35:39.49085+00:00
-- url     : https://prove2.me/theorems/20e59bef-f749-55a3-94f8-75e1437ecb65
-- title:
--   Tile.Construction.Tower.RecipeReindex
-- statement:
--   # Stages -/.
--
--   Definition layer of module `Tile.Construction.Tower.RecipeReindex` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Tower/RecipeReindex.lean

import Definitions.hex_14.hex_3e.Def_Tile_Construction_Tower_EdgeReindex

set_option autoImplicit false

namespace Tile.Construction.Tower.RecipeReindex

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Tower.RecordReindex

open Tile.Construction.Tower.EdgeReindex SourceMaterial SourceTransport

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

def ReceiverPhase.reindex (f : Nat → Nat) (context : ReceiverContext code) :
    ReceiverPhase context → ReceiverPhase (receiverContext f context)
  | .q6 => .q6
  | .chain => .chain
  | .probe row => .probe row
  | .reset row => .reset row
  | .ret => .ret
  | .cd => .cd

def DispatchPhase.reindex (f : Nat → Nat) (root : Dispatch.Root) :
    DispatchPhase root → DispatchPhase (dispatchRoot f root)
  | .cbp phase => .cbp phase
  | .fup pass => .fup pass
  | .fan => .fan

def Stage.reindex (f : Nat → Nat) : Stage code → Stage code
  | .receiver context phase => .receiver (receiverContext f context)
                                  (ReceiverPhase.reindex f context phase)
  | .select data => .select { data with word := data.word.reindex f }
  | .dispatch root phase => .dispatch (dispatchRoot f root) (DispatchPhase.reindex f root phase)
  | .outgoing context frame => .outgoing (RunContext.reindex f context) frame

theorem stage_reindex (f : Nat → Nat) (a : AuthSource code hcode hseed) :
    stage (AuthSource.reindex f a) = (stage a).map (Stage.reindex f) := by
  cases a with
  | receiver context role => cases role <;> rfl
  | selectStation role choice => rfl
  | selectReturn role choice => rfl
  | dispatch r =>
    rcases r with ⟨ref,par,src,idx,ch,ce⟩
    cases src <;> rfl
  | outgoing r =>
    change some (Stage.outgoing (outgoingPiece f r.source).context r.frame) =
      some (Stage.reindex f (.outgoing r.source.context r.frame))
    rw [outgoingPiece_context]
    rfl

theorem isEntry_reindex (f : Nat → Nat) (a : AuthSource code hcode hseed) :
    IsEntry (AuthSource.reindex f a) ↔ IsEntry a := by
  cases a with
  | receiver context role => cases role <;> exact Iff.rfl
  | selectStation role choice => exact Iff.rfl
  | selectReturn role choice => exact Iff.rfl
  | dispatch r =>
    rcases r with ⟨ref,par,src,idx,ch,ce⟩
    cases src <;> exact Iff.rfl
  | outgoing r =>
    rcases r with ⟨ref,par,src,fr,fe,nw,idx,ch,ce⟩
    cases src <;> exact Iff.rfl

theorem needs_reindex (f : Nat → Nat) (T : Stage code) :
    needs hcode hseed (Stage.reindex f T) = needs hcode hseed T := by
  cases T with
  | receiver context phase =>
    unfold needs
    cases phase <;> (unfold receiverNeeds; rfl)
  | select data => unfold needs; rfl
  | dispatch root phase =>
    unfold needs
    cases phase <;> rfl
  | outgoing context frame => unfold needs; rfl

theorem receiverWriter_reindex (f : Nat → Nat) {context : ReceiverContext code}
    (phase : ReceiverPhase context) (writer : ReceiverRole hcode hseed context)
    (h : receiverWriter phase writer) :
    receiverWriter (ReceiverPhase.reindex f context phase)
      (ReceiverRole.reindex f context writer) := by
  cases phase <;> cases writer <;> exact h

theorem selectReceiverWriter_reindex (f : Nat → Nat) {context : ReceiverContext code}
    (need : Need) (writer : ReceiverRole hcode hseed context)
    (h : selectReceiverWriter need writer) :
    selectReceiverWriter need (ReceiverRole.reindex f context writer) := by
  rcases need with ⟨kind,position⟩
  cases kind with
  | read column bit =>
    cases writer with
    | q6 sourceColumn index =>
      obtain ⟨h1,h2,h3⟩ := h
      refine ⟨h1,h2,?_⟩
      change ((receiverContext f context).q6Moves sourceColumn).get
        (Fin.cast (congrArg List.length (q6Moves_reindex f context sourceColumn)).symm index) = _
      rw [get_cast_eq (q6Moves_reindex f context sourceColumn)]
      exact h3
    | _ => exact h
  | exit column final =>
    cases final with
    | false =>
      cases writer with
      | chain index =>
        obtain ⟨h1,before,after,e1,e2,move,e3,e4⟩ := h
        refine ⟨h1,before,after,e1,e2,move,e3,?_⟩
        change (receiverContext f context).chainMoves.get
          (Fin.cast (congrArg List.length (chainMoves_reindex f context)).symm index) = _
        rw [get_cast_eq (chainMoves_reindex f context)]
        exact e4
      | _ => exact h
    | true =>
      cases writer with
      | chain index =>
        obtain ⟨h1,h2,before,after,e1,e2,move,e3,e4⟩ := h
        refine ⟨h1,h2,before,after,e1,e2,move,e3,?_⟩
        change (receiverContext f context).chainMoves.get
          (Fin.cast (congrArg List.length (chainMoves_reindex f context)).symm index) = _
        rw [get_cast_eq (chainMoves_reindex f context)]
        exact e4
      | _ => exact h
  | cap =>
    cases writer with
    | chain index =>
      obtain ⟨before,after,e1,e2,move,e3,e4⟩ := h
      refine ⟨before,after,e1,e2,move,e3,?_⟩
      change (receiverContext f context).chainMoves.get
        (Fin.cast (congrArg List.length (chainMoves_reindex f context)).symm index) = _
      rw [get_cast_eq (chainMoves_reindex f context)]
      exact e4
    | _ => exact h
  | stop =>
    cases writer with
    | chain index =>
      obtain ⟨before,after,e1,e2,move,e3,e4⟩ := h
      refine ⟨before,after,e1,e2,move,e3,?_⟩
      change (receiverContext f context).chainMoves.get
        (Fin.cast (congrArg List.length (chainMoves_reindex f context)).symm index) = _
      rw [get_cast_eq (chainMoves_reindex f context)]
      exact e4
    | _ => exact h
  | parent =>
    cases writer with
    | cd index =>
      exact h.trans (congrArg List.length
        (cdMoves_reindex (hcode := hcode) (hseed := hseed) f context)).symm
    | _ => exact h
  | cut => cases writer <;> exact h

theorem incomingNeed_reindex (f : Nat → Nat) {context : ReceiverContext code}
    (phase : ReceiverPhase context) (need : Need) (h : IncomingNeed context phase need) :
    IncomingNeed (receiverContext f context) (ReceiverPhase.reindex f context phase) need := by
  cases phase <;> exact h

theorem dispatchPrecedes_reindex (f : Nat → Nat) {root : Dispatch.Root}
    (phase : DispatchPhase root) (piece : Dispatch.SourcePiece)
        (h : DispatchPrecedes root phase piece) :
    DispatchPrecedes (dispatchRoot f root) (DispatchPhase.reindex f root phase)
      (dispatchPiece f piece) := by
  cases phase <;> cases piece <;>
    first
      | exact ⟨congrArg (dispatchRoot f) h.1,h.2⟩
      | exact ⟨congrArg (dispatchRoot f) h.1,h.2.1,h.2.2⟩
      | exact h

theorem selectorWriter_reindex (f : Nat → Nat) (final : SelectReturnRole)
    (writer : AuthSource code hcode hseed) (h : SelectorWriter final writer) :
    SelectorWriter (SelectReturnRole.reindex f final) (AuthSource.reindex f writer) := by
  cases writer with
  | selectStation role choice =>
    exact ⟨congrArg (WordVersion.reindex f) h.1,h.2.1,h.2.2.1,h.2.2.2⟩
  | selectReturn role choice =>
    exact ⟨congrArg (WordVersion.reindex f) h.1,h.2.1,h.2.2.1,h.2.2.2⟩
  | _ => exact h

theorem fanWriter_reindex (f : Nat → Nat) (root : Dispatch.Root) (piece : Dispatch.SourcePiece)
    (h : FanWriter root piece) : FanWriter (dispatchRoot f root) (dispatchPiece f piece) := by
  cases piece <;> first | exact congrArg (dispatchRoot f) h | exact h

theorem delayWriter_reindex (f : Nat → Nat) (final : DelayRun) (piece : SourcePiece)
    (h : DelayWriter final piece) : DelayWriter (delayRun f final) (outgoingPiece f piece) := by
  cases piece <;> first | exact ⟨congrArg (WordVersion.reindex f) h.1,h.2⟩ | exact h

/-- The strict reindex of a recipe. -/
def Recipe.reindex (f : Nat → Nat) {T : Stage code} {need : Need} :
    Recipe code hcode hseed T need → Recipe code hcode hseed (Stage.reindex f T) need
  | .receiver context phase need writer allowed site =>
      .receiver (receiverContext f context) (ReceiverPhase.reindex f context phase) need
        (ReceiverRole.reindex f context writer) (receiverWriter_reindex f phase writer allowed)
        (by rw [ReceiverRole.reindex_move]; exact site)
  | .selectReceiver context data need writer allowed word side parity frame site =>
      .selectReceiver (receiverContext f context) { data with word := data.word.reindex f } need
        (ReceiverRole.reindex f context writer) (selectReceiverWriter_reindex f need writer allowed)
        (by change data.word.reindex f = _; rw [word]; rfl) side parity frame
        (by rw [ReceiverRole.reindex_move]; exact site)
  | .incoming context phase need allowed gate writer target last gateRef sameSource frame site =>
      .incoming (receiverContext f context) (ReceiverPhase.reindex f context phase) need
        (incomingNeed_reindex f phase need allowed) (outgoingReindex f gate)
            (outgoingReindex f writer)
        (by
          change (outgoingPiece f gate.source).handoff gate.frame = _
          rw [handoff_reindex,target]
          rfl)
        (last.trans (congrArg List.length
          (Tile.Construction.Tower.LineageTransport.outgoing_moves_reindex f gate.source
              gate.frame.turn)).symm)
        (congrArg (EntryRef.reindex f) gateRef)
        (by
          change (outgoingPiece f writer.source).context = (outgoingPiece f gate.source).context
          rw [outgoingPiece_context,outgoingPiece_context,sameSource])
        frame (by rw [outgoingReindex_position]; exact site)
  | .seed context phase need allowed anchor word receiver side frame gate tile present =>
      .seed (receiverContext f context) (ReceiverPhase.reindex f context phase) need
        (incomingNeed_reindex f phase need allowed) anchor
        (by change context.original.reindex f = _; rw [word]; rfl) receiver side frame
        (by change context.gate.reindex f = _; rw [gate]; rfl) tile present
  | .dispatchPrevious root phase need writer previous site =>
      .dispatchPrevious (dispatchRoot f root) (DispatchPhase.reindex f root phase) need
        (dispatchReindex f writer) (dispatchPrecedes_reindex f phase writer.source previous)
        (by rw [dispatchReindex_position]; exact site)
  | .selectPhaseZero root phase need zero final choice writer allowed word owner side parity frame
      body last site =>
      .selectPhaseZero (dispatchRoot f root) phase need zero (SelectReturnRole.reindex f final)
        (choice.reindex f) (AuthSource.reindex f writer) (selectorWriter_reindex f final writer
            allowed)
        (by exact word) (by exact owner) side parity frame body (by exact last)
        (by rw [move_reindex]; exact site)
  | .fanOutgoing context frame need gate writer root live bay source word kind nativeFrame allowed
      site =>
      .fanOutgoing (RunContext.reindex f context) frame need (dispatchReindex f gate)
        (dispatchReindex f writer) (dispatchRoot f root) live bay
        (by change dispatchPiece f gate.source = _; rw [source]; rfl)
        (by change context.word.reindex f = _; rw [word]; rfl)
        (by change RunKind.reindex f context.kind = _; rw [kind]; rfl) nativeFrame
        (fanWriter_reindex f root writer.source allowed)
        (by rw [dispatchReindex_position]; exact site)
  | .outgoing context frame need gate writer target last sameSource sameFrame site =>
      .outgoing (RunContext.reindex f context) frame need (outgoingReindex f gate)
        (outgoingReindex f writer)
        (by
          change (outgoingPiece f gate.source).handoff gate.frame = _
          rw [handoff_reindex,target]
          rfl)
        (last.trans (congrArg List.length
          (Tile.Construction.Tower.LineageTransport.outgoing_moves_reindex f gate.source
              gate.frame.turn)).symm)
        (by
          change (outgoingPiece f writer.source).context = (outgoingPiece f gate.source).context
          rw [outgoingPiece_context,outgoingPiece_context,sameSource])
        sameFrame (by rw [outgoingReindex_position]; exact site)
  | .delayFinal context frame need gate writer run deposit source target last allowed writerFrame
      site =>
      .delayFinal (RunContext.reindex f context) frame need (outgoingReindex f gate)
        (outgoingReindex f writer) (delayRun f run) deposit
        (by change outgoingPiece f gate.source = _; rw [source]; rfl)
        (by
          change (outgoingPiece f gate.source).handoff gate.frame = _
          rw [handoff_reindex,target]
          rfl)
        (last.trans (congrArg List.length
          (Tile.Construction.Tower.LineageTransport.outgoing_moves_reindex f gate.source
              gate.frame.turn)).symm)
        (delayWriter_reindex f run writer.source allowed)
        (by
          obtain ⟨old,hk,hf⟩ := writerFrame
          refine ⟨delayRun f old,?_,hf⟩
          change (outgoingPiece f writer.source).context.kind = _
          rw [outgoingPiece_context]
          change RunKind.reindex f writer.source.context.kind = _
          rw [hk]
          rfl)
        (by rw [outgoingReindex_position]; exact site)

theorem Recipe.writer_reindex (f : Nat → Nat) {T : Stage code} {need : Need}
    (r : Recipe code hcode hseed T need) :
    (Recipe.reindex f r).writer = r.writer.map (AuthSource.reindex f) := by
  cases r <;> rfl

theorem Recipe.auxiliary_reindex (f : Nat → Nat) {T : Stage code} {need : Need}
    (r : Recipe code hcode hseed T need) :
    (Recipe.reindex f r).auxiliary = r.auxiliary.map (AuthSource.reindex f) := by
  cases r <;> rfl

end

end Tile.Construction.Tower.RecipeReindex


