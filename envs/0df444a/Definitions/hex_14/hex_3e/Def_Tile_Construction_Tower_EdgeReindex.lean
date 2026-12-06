-- Prove2me | Definitions.hex_14.hex_3e.Def_Tile_Construction_Tower_EdgeReindex
-- name    : Tile_Construction_Tower_EdgeReindex
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T20:11:19.890922+00:00
-- url     : https://prove2.me/theorems/143eddf9-adbe-5db6-ba90-3044f01347d8
-- title:
--   Tile.Construction.Tower.EdgeReindex
-- statement:
--   # Receiver edges -/.
--
--   Definition layer of module `Tile.Construction.Tower.EdgeReindex` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Tower/EdgeReindex.lean

import Definitions.hex_b0.hex_90.Def_Tile_Construction_Tower_RecordReindex

set_option autoImplicit false

namespace Tile.Construction.Tower.EdgeReindex

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource Tile.Construction.Tower.RecordReindex

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- List access through equal lists and equal indices. -/
theorem getElem_congr' {α : Type*} {l l' : List α} (h : l' = l) {i j : Nat} (hij : i = j)
    (hi : i < l'.length) (hj : j < l.length) : l'[i] = l[j] := by
  subst h
  subst hij
  rfl

section Receiver

variable (f : Nat → Nat) (context : ReceiverContext code)

theorem receiverEdge_reindex {before after : ReceiverRole hcode hseed context}
    (h : ReceiverEdge before after) :
    ReceiverEdge (ReceiverRole.reindex f context before) (ReceiverRole.reindex f context after) := by
  cases h with
  | q6 c i j next =>
    dsimp only [ReceiverRole.reindex]
    exact ReceiverEdge.q6 (context := SourceTransport.receiverContext f context) c _ _ (by exact next)
  | q6Column c d i j column last first =>
    dsimp only [ReceiverRole.reindex]
    exact ReceiverEdge.q6Column (context := SourceTransport.receiverContext f context) c d _ _ (by exact column)
      (last.trans (congrArg List.length (q6Moves_reindex f context c)).symm) (by exact first)
  | q6Chain c i j column last first =>
    dsimp only [ReceiverRole.reindex]
    exact ReceiverEdge.q6Chain (context := SourceTransport.receiverContext f context) c _ _ (by exact column) (last.trans (congrArg List.length (q6Moves_reindex f context c)).symm) (by exact first)
  | chain i j next =>
    dsimp only [ReceiverRole.reindex]
    exact ReceiverEdge.chain (context := SourceTransport.receiverContext f context) _ _ (by exact next)
  | chainProbe i row j last zero first =>
    dsimp only [ReceiverRole.reindex]
    exact ReceiverEdge.chainProbe (context := SourceTransport.receiverContext f context) _ row _ (last.trans (congrArg List.length (chainMoves_reindex f context)).symm) (by exact zero)
      (by exact first)
  | probe row i j next =>
    dsimp only [ReceiverRole.reindex]
    exact ReceiverEdge.probe (context := SourceTransport.receiverContext f context) row _ _ (by exact next)
  | probeReset row reset i j same last first =>
    dsimp only [ReceiverRole.reindex]
    exact ReceiverEdge.probeReset (context := SourceTransport.receiverContext f context) row reset _ _ (by exact same) (last.trans (congrArg List.length (probeMoves_reindex (hcode := hcode) (hseed := hseed) f context row)).symm)
      (by exact first)
  | reset row i j next =>
    dsimp only [ReceiverRole.reindex]
    exact ReceiverEdge.reset (context := SourceTransport.receiverContext f context) row _ _ (by exact next)
  | resetProbe reset row i j next last first =>
    dsimp only [ReceiverRole.reindex]
    exact ReceiverEdge.resetProbe (context := SourceTransport.receiverContext f context) reset row _ _ (by exact next) (last.trans (congrArg List.length (resetMoves_reindex (hcode := hcode) (hseed := hseed) f context reset)).symm)
      (by exact first)
  | probeApex row i apex terminal last first =>
    dsimp only [ReceiverRole.reindex]
    exact ReceiverEdge.probeApex (context := SourceTransport.receiverContext f context) row _ apex (by exact terminal) (last.trans (congrArg List.length (probeMoves_reindex (hcode := hcode) (hseed := hseed) f context row)).symm)
      (by exact first)
  | apex i j next =>
    dsimp only [ReceiverRole.reindex]
    exact ReceiverEdge.apex (context := SourceTransport.receiverContext f context) i j next
  | claim i tip =>
    dsimp only [ReceiverRole.reindex]
    exact ReceiverEdge.claim (context := SourceTransport.receiverContext f context) i tip
  | claimRet i first =>
    dsimp only [ReceiverRole.reindex]
    exact ReceiverEdge.claimRet (context := SourceTransport.receiverContext f context) _ (by exact first)
  | ret i j next =>
    dsimp only [ReceiverRole.reindex]
    exact ReceiverEdge.ret (context := SourceTransport.receiverContext f context) _ _ (by exact next)
  | retCd i j last first =>
    dsimp only [ReceiverRole.reindex]
    exact ReceiverEdge.retCd (context := SourceTransport.receiverContext f context) _ _ (last.trans (congrArg List.length (retMoves_reindex (hcode := hcode) (hseed := hseed) f context)).symm) (by exact first)
  | cd i j next =>
    dsimp only [ReceiverRole.reindex]
    exact ReceiverEdge.cd (context := SourceTransport.receiverContext f context) _ _ (by exact next)

end Receiver

theorem selectStationEdge_reindex (f : Nat → Nat) {before after : SelectStationRole}
    (h : SelectStationEdge before after) :
    SelectStationEdge (SelectStationRole.reindex f before) (SelectStationRole.reindex f after) := by
  cases h with
  | serial word side odd frame column row control written next =>
    exact .serial _ _ (congrArg (WordVersion.reindex f) word) side odd frame column row
      control written next
  | pending refinement next =>
    obtain ⟨word,side,odd,frame,column,state,written,reached,seen⟩ := refinement
    exact .pending _ _ ⟨congrArg (WordVersion.reindex f) word,side,odd,frame,column,state,
      written,reached,seen⟩ next
  | nextColumn word side odd frame last first column control written =>
    exact .nextColumn _ _ (congrArg (WordVersion.reindex f) word) side odd frame last first
      column control written

theorem selectChoiceStep_reindex (f : Nat → Nat) {oldChoice newChoice : Option EntryRef}
    {birth : EntryRef} {flag : Bool} (h : SelectChoiceStep oldChoice newChoice birth flag) :
    SelectChoiceStep (oldChoice.map (EntryRef.reindex f)) (newChoice.map (EntryRef.reindex f))
      (birth.reindex f) flag := by
  unfold SelectChoiceStep at h ⊢
  cases flag with
  | true => simp only [if_true] at h ⊢; rw [h]; rfl
  | false =>
    simp only [Bool.false_eq_true, if_false] at h ⊢
    cases oldChoice with
    | none =>
      rcases h with h | h <;> rw [h]
      · exact Or.inl rfl
      · exact Or.inr rfl
    | some ref => rw [h]; rfl

theorem selectStationToReturn_reindex (f : Nat → Nat) {before : SelectStationRole}
    {after : SelectReturnRole} (h : SelectStationToReturn before after) :
    SelectStationToReturn (SelectStationRole.reindex f before) (SelectReturnRole.reindex f after) := by
  obtain ⟨word,side,odd,frame,column,row,state,written,last,extra,index⟩ := h
  exact ⟨congrArg (WordVersion.reindex f) word,side,odd,frame,column,row,state,written,last,
    extra,index⟩

theorem selectReturnEdge_reindex (f : Nat → Nat) {before after : SelectReturnRole}
    (h : SelectReturnEdge before after) :
    SelectReturnEdge (SelectReturnRole.reindex f before) (SelectReturnRole.reindex f after) := by
  obtain ⟨word,side,odd,frame,column,row,key,state,written,step⟩ := h
  exact ⟨congrArg (WordVersion.reindex f) word,side,odd,frame,column,row,key,state,written,step⟩

section Dispatch

open SourceTransport

theorem dispatchPiece_producer (f : Nat → Nat) (piece : Dispatch.SourcePiece) :
    (dispatchPiece f piece).producer = piece.producer := by
  cases piece <;> rfl

theorem dispatchReindex_localMove (f : Nat → Nat) (r : Dispatch.Occurrence) :
    (dispatchReindex f r).localMove = r.localMove := by
  unfold Dispatch.Occurrence.localMove
  exact getElem_congr' (Tile.Construction.Tower.LineageTransport.dispatch_moves_reindex f r.source) rfl _ _

theorem dispatchReindex_predecessorLocal (f : Nat → Nat) (r : Dispatch.Occurrence) :
    (dispatchReindex f r).predecessorLocal = r.predecessorLocal := by
  unfold Dispatch.Occurrence.predecessorLocal
  by_cases h0 : r.index.val = 0
  · rw [dif_pos h0, dif_pos (show (dispatchReindex f r).index.val = 0 from h0)]
    exact dispatchPiece_producer f r.source
  · rw [dif_neg h0, dif_neg (show ¬ (dispatchReindex f r).index.val = 0 from h0)]
    exact congrArg Prod.fst
      (getElem_congr' (Tile.Construction.Tower.LineageTransport.dispatch_moves_reindex f r.source) rfl _ _)

theorem dispatchReindex_frame (f : Nat → Nat) (r : Dispatch.Occurrence) :
    (dispatchReindex f r).frame = r.frame := dispatchPiece_frame f r.source

theorem dispatchReindex_position (f : Nat → Nat) (r : Dispatch.Occurrence) :
    (dispatchReindex f r).position = r.position := by
  unfold Dispatch.Occurrence.position
  rw [dispatchReindex_frame,dispatchReindex_localMove]

theorem dispatchReindex_tile (f : Nat → Nat) (r : Dispatch.Occurrence) :
    (dispatchReindex f r).tile = r.tile := by
  unfold Dispatch.Occurrence.tile
  rw [dispatchReindex_localMove]

theorem dispatchReindex_predecessorPosition (f : Nat → Nat) (r : Dispatch.Occurrence) :
    (dispatchReindex f r).predecessorPosition = r.predecessorPosition := by
  unfold Dispatch.Occurrence.predecessorPosition
  rw [dispatchReindex_frame,dispatchReindex_predecessorLocal]

theorem dispatchReindex_inputFace (f : Nat → Nat) (r : Dispatch.Occurrence) :
    (dispatchReindex f r).inputFace = r.inputFace := by
  unfold Dispatch.Occurrence.inputFace
  rw [dispatchReindex_frame,dispatchReindex_localMove,dispatchReindex_predecessorLocal]

theorem dispatch_pieceJoin_reindex (f : Nat → Nat) {a b : Dispatch.SourcePiece}
    (h : Dispatch.PieceJoin a b) : Dispatch.PieceJoin (dispatchPiece f a) (dispatchPiece f b) := by
  cases h with
  | cbpNext root phase c d before after column control written =>
    exact .cbpNext (dispatchRoot f root) phase c d before after column control written
  | cbpReset root phase exit key => exact .cbpReset (dispatchRoot f root) phase (cbpExit f exit) key
  | cbpBody root phase exit key => exact .cbpBody (dispatchRoot f root) phase (cbpExit f exit) key
  | cbpPhase root phase next exit key step output c first trace =>
    exact .cbpPhase (dispatchRoot f root) phase next (cbpExit f exit) key step output c first trace
  | cbpFup root phase last exit key output c first =>
    exact .cbpFup (dispatchRoot f root) phase last (cbpExit f exit) key output c first
  | fupNext root pass c d column => exact .fupNext (dispatchRoot f root) pass c d column
  | fupReset root pass c last => exact .fupReset (dispatchRoot f root) pass c last
  | fupFirstSegment root pass segment first =>
    exact .fupFirstSegment (dispatchRoot f root) pass segment first
  | fupSegment root pass segment next step =>
    exact .fupSegment (dispatchRoot f root) pass segment next step
  | fupHead root pass segment last => exact .fupHead (dispatchRoot f root) pass segment last
  | fupPass root pass next step c first => exact .fupPass (dispatchRoot f root) pass next step c first
  | fupFan root pass last c first => exact .fupFan (dispatchRoot f root) pass last c first
  | fanNext root c d column => exact .fanNext (dispatchRoot f root) c d column
  | fanReset root c last live => exact .fanReset (dispatchRoot f root) c last live
  | fanHead root live => exact .fanHead (dispatchRoot f root) live

theorem dispatch_choiceStep_reindex (f : Nat → Nat) {a b : Dispatch.Occurrence}
    (h : Dispatch.ChoiceStep a b) : Dispatch.ChoiceStep (dispatchReindex f a) (dispatchReindex f b) := by
  unfold Dispatch.ChoiceStep at h ⊢
  change match a.choice.map (EntryRef.reindex f) with
    | some ref => b.choice.map (EntryRef.reindex f) = some ref
    | none => b.choice.map (EntryRef.reindex f) = none ∨
        b.choice.map (EntryRef.reindex f) = some (b.ref.reindex f)
  cases ha : a.choice with
  | none =>
    rw [ha] at h
    rcases h with h | h <;> rw [h]
    · exact Or.inl rfl
    · exact Or.inr rfl
  | some ref =>
    rw [ha] at h
    rw [h]
    rfl

theorem dispatch_pending_reindex (f : Nat → Nat) {a b : Dispatch.Occurrence}
    (h : Dispatch.PendingRefinement a b) :
    Dispatch.PendingRefinement (dispatchReindex f a) (dispatchReindex f b) := by
  rcases a with ⟨aref,apar,asrc,aidx,ach,ace⟩
  rcases b with ⟨bref,bpar,bsrc,bidx,bch,bce⟩
  cases asrc <;> cases bsrc <;> simp only [Dispatch.PendingRefinement] at h <;>
    try exact h.elim
  obtain ⟨root,phase,column,state,written,none,seen⟩ := h
  refine ⟨congrArg (dispatchRoot f) root,phase,column,state,written,?_,?_⟩
  · change ach.map (EntryRef.reindex f) = Option.none
    rw [none]
    rfl
  · exact seen

theorem dispatch_fanBranch_reindex (f : Nat → Nat) {a b : Dispatch.Occurrence}
    (h : Dispatch.FanBranch a b) : Dispatch.FanBranch (dispatchReindex f a) (dispatchReindex f b) := by
  rcases a with ⟨aref,apar,asrc,aidx,ach,ace⟩
  rcases b with ⟨bref,bpar,bsrc,bidx,bch,bce⟩
  cases asrc <;> cases bsrc <;> simp only [Dispatch.FanBranch] at h <;> try exact h.elim
  obtain ⟨root,first,point⟩ := h
  exact ⟨congrArg (dispatchRoot f) root,first,point⟩

theorem dispatch_sourceGraph_reindex (f : Nat → Nat) {a b : Dispatch.Occurrence}
    (h : Dispatch.SourceGraph a b) :
    Dispatch.SourceGraph (dispatchReindex f a) (dispatchReindex f b) := by
  cases h with
  | serial source index choice =>
    exact .serial _ _ (congrArg (dispatchPiece f) source) index
      (dispatch_choiceStep_reindex f choice)
  | pending index refine choice =>
    exact .pending _ _ index (dispatch_pending_reindex f refine)
      (dispatch_choiceStep_reindex f choice)
  | join join last first choice =>
    refine .join _ _ (dispatch_pieceJoin_reindex f join) ?_ first ?_
    · change a.index.val + 1 = (dispatchPiece f a.source).moves.length
      rw [Tile.Construction.Tower.LineageTransport.dispatch_moves_reindex]
      exact last
    · rcases a with ⟨aref,apar,asrc,aidx,ach,ace⟩
      rcases b with ⟨bref,bpar,bsrc,bidx,bch,bce⟩
      cases join <;> simp only [Dispatch.JoinChoice] at choice ⊢ <;>
        (change bch.map (EntryRef.reindex f) = _ ; first | (rw [choice]; rfl) | rw [choice])
  | fanBranch branch => exact .fanBranch _ _ (dispatch_fanBranch_reindex f branch)

theorem dispatch_sourceSuccessor_reindex (f : Nat → Nat) {a b : Dispatch.Occurrence}
    (h : Dispatch.SourceSuccessor a b) :
    Dispatch.SourceSuccessor (dispatchReindex f a) (dispatchReindex f b) := by
  obtain ⟨graph,parent_eq,position,adjacent,port⟩ := h
  refine ⟨dispatch_sourceGraph_reindex f graph,congrArg (EntryRef.reindex f) parent_eq,?_,?_,?_⟩
  · rw [dispatchReindex_position,dispatchReindex_predecessorPosition]
    exact position
  · rw [dispatchReindex_position,dispatchReindex_inputFace,dispatchReindex_position]
    exact adjacent
  · rw [dispatchReindex_tile,dispatchReindex_inputFace,dispatchReindex_tile]
    exact port

end Dispatch

section Outgoing

open SourceTransport

theorem outgoingPiece_producer (f : Nat → Nat) (piece : SourcePiece) :
    (outgoingPiece f piece).producer = piece.producer := by
  cases piece <;> rfl

theorem outgoingPiece_output (f : Nat → Nat) (piece : SourcePiece) :
    (outgoingPiece f piece).output = piece.output := by
  cases piece <;> rfl

theorem outgoingReindex_localMove (f : Nat → Nat) (r : Occurrence) :
    (outgoingReindex f r).localMove = r.localMove := by
  unfold Occurrence.localMove
  exact getElem_congr'
    (Tile.Construction.Tower.LineageTransport.outgoing_moves_reindex f r.source r.frame.turn) rfl _ _

theorem outgoingReindex_predecessorLocal (f : Nat → Nat) (r : Occurrence) :
    (outgoingReindex f r).predecessorLocal = r.predecessorLocal := by
  unfold Occurrence.predecessorLocal
  by_cases h0 : r.index.val = 0
  · rw [dif_pos h0, dif_pos (show (outgoingReindex f r).index.val = 0 from h0)]
    exact outgoingPiece_producer f r.source
  · rw [dif_neg h0, dif_neg (show ¬ (outgoingReindex f r).index.val = 0 from h0)]
    exact congrArg Prod.fst (getElem_congr'
      (Tile.Construction.Tower.LineageTransport.outgoing_moves_reindex f r.source r.frame.turn) rfl _ _)

theorem outgoingReindex_position (f : Nat → Nat) (r : Occurrence) :
    (outgoingReindex f r).position = r.position := by
  unfold Occurrence.position
  rw [outgoingReindex_localMove]
  rfl

theorem outgoingReindex_tile (f : Nat → Nat) (r : Occurrence) :
    (outgoingReindex f r).tile = r.tile := by
  unfold Occurrence.tile
  rw [outgoingReindex_localMove]

theorem outgoingReindex_predecessorPosition (f : Nat → Nat) (r : Occurrence) :
    (outgoingReindex f r).predecessorPosition = r.predecessorPosition := by
  unfold Occurrence.predecessorPosition
  rw [outgoingReindex_predecessorLocal]
  rfl

theorem outgoingReindex_inputFace (f : Nat → Nat) (r : Occurrence) :
    (outgoingReindex f r).inputFace = r.inputFace := by
  unfold Occurrence.inputFace
  rw [outgoingReindex_localMove,outgoingReindex_predecessorLocal]
  rfl

theorem outgoing_pieceJoin_reindex (f : Nat → Nat) {a b : SourcePiece} (h : PieceJoin a b) :
    PieceJoin (outgoingPiece f a) (outgoingPiece f b) := by
  cases h with
  | outNext word side odd c d before after column control written =>
    exact .outNext (word.reindex f) side odd c d before after column control written
  | outReset word side odd exit => exact .outReset (word.reindex f) side odd (outExit f exit)
  | outBody word side odd exit => exact .outBody (word.reindex f) side odd (outExit f exit)
  | travelNext word p mode c d column => exact .travelNext (word.reindex f) p mode c d column
  | travelReset word p mode c column key live =>
    exact .travelReset (word.reindex f) p mode c column key live
  | delayNext run c d column => exact .delayNext (delayRun f run) c d column
  | delayIdle run c column phase key => exact .delayIdle (delayRun f run) c column phase key
  | delayNew run c column deposit => exact .delayNew (delayRun f run) c column deposit
  | delayRejoin run deposit continuing => exact .delayRejoin (delayRun f run) deposit continuing
  | tdmNext word pass mode p c d column => exact .tdmNext (word.reindex f) pass mode p c d column
  | tdmReset word pass mode p c column => exact .tdmReset (word.reindex f) pass mode p c column
  | tdnNext word pass p c d column => exact .tdnNext (word.reindex f) pass p c d column
  | tdnReset word pass p c column => exact .tdnReset (word.reindex f) pass p c column

/-- Reindexed run kinds: only a DELAY run carries an anchored word. -/
def RunKind.reindex (f : Nat → Nat) : RunKind → RunKind
  | .delay run => .delay (delayRun f run)
  | kind => kind

def RunContext.reindex (f : Nat → Nat) (context : RunContext) : RunContext :=
  ⟨context.word.reindex f,RunKind.reindex f context.kind⟩

def HandoffTarget.reindex (f : Nat → Nat) : HandoffTarget → HandoffTarget
  | .outgoing context frame => .outgoing (RunContext.reindex f context) frame
  | .q6 word parity frame => .q6 (word.reindex f) parity frame

theorem delayRun_word (f : Nat → Nat) (run : DelayRun) :
    (delayRun f run).word = run.word.reindex f := by
  rcases run with ⟨⟨sender,anchor,job,version,bits⟩,entryFrame,mode,entryParity,generation⟩
  rfl

theorem outgoingPiece_context (f : Nat → Nat) (piece : SourcePiece) :
    (outgoingPiece f piece).context = RunContext.reindex f piece.context := by
  cases piece <;> simp only [outgoingPiece,SourcePiece.context,RunContext.reindex,RunKind.reindex,
    delayRun_word]

theorem travelReceiver_reindex (f : Nat → Nat) (word : WordVersion)
    (p : Tile.Construction.Passes.Delay.Control.Parity) (key : Tile.Construction.Travel.TrvKey.Key) (frame : NativeFrame) :
    travelReceiver (word.reindex f) p key frame =
      HandoffTarget.reindex f (travelReceiver word p key frame) := by
  unfold travelReceiver
  split <;> simp only [HandoffTarget.reindex,RunContext.reindex,RunKind.reindex]
  rcases word with ⟨sender,anchor,job,version,bits⟩
  rfl

theorem handoff_reindex (f : Nat → Nat) (piece : SourcePiece) (frame : NativeFrame) :
    (outgoingPiece f piece).handoff frame = (piece.handoff frame).map (HandoffTarget.reindex f) := by
  cases piece
  case copy word p pass mode =>
    simp only [outgoingPiece,SourcePiece.handoff]
    split <;> rfl
  case travelRoute word p mode key live =>
    simp only [outgoingPiece,SourcePiece.handoff,Option.map_some]
    rw [← travelReceiver_reindex]
    rfl
  case delayIdle run phase key =>
    simp only [outgoingPiece,SourcePiece.handoff,Option.map_some,HandoffTarget.reindex,
      RunContext.reindex,RunKind.reindex]
    rcases run with ⟨⟨sender,anchor,job,version,bits⟩,entryFrame,mode,entryParity,generation⟩
    rfl
  case delayTail run deposit continuing =>
    simp only [outgoingPiece,SourcePiece.handoff,Option.map_some,HandoffTarget.reindex,
      RunContext.reindex,RunKind.reindex]
    rcases run with ⟨⟨sender,anchor,job,version,bits⟩,entryFrame,mode,entryParity,generation⟩
    rfl
  case delayNew run deposit =>
    have hk : (delayRun f run).key = run.key := rfl
    simp only [outgoingPiece,SourcePiece.handoff,hk]
    split
    · simp only [Option.map_some,HandoffTarget.reindex,RunContext.reindex,RunKind.reindex]
      rcases run with ⟨⟨sender,anchor,job,version,bits⟩,entryFrame,mode,entryParity,generation⟩
      rfl
    · rfl
  case tdmRoute word pass mode p =>
    simp only [outgoingPiece,SourcePiece.handoff]
    split <;> rfl
  case tdnRoute word pass p =>
    simp only [outgoingPiece,SourcePiece.handoff]
    split <;> rfl
  case lift1 word p key live =>
    simp only [outgoingPiece,SourcePiece.handoff,Option.map_some,HandoffTarget.reindex,
      RunContext.reindex,RunKind.reindex,outgoingPiece_output]
    cases key <;> rfl
  all_goals rfl

theorem outgoing_choiceStep_reindex (f : Nat → Nat) {a b : Occurrence}
    (h : Tile.Construction.Passes.Out.OutgoingSource.ChoiceStep a b) :
    Tile.Construction.Passes.Out.OutgoingSource.ChoiceStep (outgoingReindex f a) (outgoingReindex f b) := by
  unfold Tile.Construction.Passes.Out.OutgoingSource.ChoiceStep at h ⊢
  change match a.choice.map (EntryRef.reindex f) with
    | some ref => b.choice.map (EntryRef.reindex f) = some ref
    | none => b.choice.map (EntryRef.reindex f) = none ∨
        b.choice.map (EntryRef.reindex f) = some (b.ref.reindex f)
  cases ha : a.choice with
  | none =>
    rw [ha] at h
    rcases h with h | h <;> rw [h]
    · exact Or.inl rfl
    · exact Or.inr rfl
  | some ref =>
    rw [ha] at h
    rw [h]
    rfl

theorem outgoing_pending_reindex (f : Nat → Nat) {a b : Occurrence}
    (h : Tile.Construction.Passes.Out.OutgoingSource.PendingRefinement a b) :
    Tile.Construction.Passes.Out.OutgoingSource.PendingRefinement (outgoingReindex f a) (outgoingReindex f b) := by
  rcases a with ⟨aref,apar,asrc,afr,afe,anw,aidx,ach,ace⟩
  rcases b with ⟨bref,bpar,bsrc,bfr,bfe,bnw,bidx,bch,bce⟩
  cases asrc <;> cases bsrc <;> simp only [Tile.Construction.Passes.Out.OutgoingSource.PendingRefinement] at h <;>
    try exact h.elim
  obtain ⟨word,side,odd,column,state,written,none,seen⟩ := h
  refine ⟨congrArg (WordVersion.reindex f) word,side,odd,column,state,written,?_,?_⟩
  · change ach.map (EntryRef.reindex f) = Option.none
    rw [none]
    rfl
  · exact seen

theorem outgoing_sourceGraph_reindex (f : Nat → Nat) {a b : Occurrence}
    (h : Tile.Construction.Passes.Out.OutgoingSource.SourceGraph a b) :
    Tile.Construction.Passes.Out.OutgoingSource.SourceGraph (outgoingReindex f a) (outgoingReindex f b) := by
  cases h with
  | serial source frame index choice =>
    exact .serial _ _ (congrArg (outgoingPiece f) source) frame index
      (outgoing_choiceStep_reindex f choice)
  | pending frame index refine choice =>
    exact .pending _ _ frame index (outgoing_pending_reindex f refine)
      (outgoing_choiceStep_reindex f choice)
  | join join frame last first choice =>
    refine .join _ _ (outgoing_pieceJoin_reindex f join) frame ?_ first ?_
    · change a.index.val + 1 = ((outgoingPiece f a.source).moves a.frame.turn).length
      rw [Tile.Construction.Tower.LineageTransport.outgoing_moves_reindex]
      exact last
    · rcases a with ⟨aref,apar,asrc,afr,afe,anw,aidx,ach,ace⟩
      rcases b with ⟨bref,bpar,bsrc,bfr,bfe,bnw,bidx,bch,bce⟩
      cases join <;> simp only [Tile.Construction.Passes.Out.OutgoingSource.JoinChoice] at choice ⊢ <;>
        (change bch.map (EntryRef.reindex f) = _ ; first | (rw [choice]; rfl) | rw [choice])
  | handoff target last first choice =>
    refine .handoff _ _ ?_ ?_ first ?_
    · change (outgoingPiece f a.source).handoff a.frame =
        some (.outgoing (outgoingPiece f b.source).context b.frame)
      rw [handoff_reindex,target,outgoingPiece_context]
      rfl
    · change a.index.val + 1 = ((outgoingPiece f a.source).moves a.frame.turn).length
      rw [Tile.Construction.Tower.LineageTransport.outgoing_moves_reindex]
      exact last
    · change b.choice.map (EntryRef.reindex f) = Option.none
      rw [choice]
      rfl

theorem outgoing_sourceSuccessor_reindex (f : Nat → Nat) {a b : Occurrence}
    (h : Tile.Construction.Passes.Out.OutgoingSource.SourceSuccessor a b) :
    Tile.Construction.Passes.Out.OutgoingSource.SourceSuccessor (outgoingReindex f a) (outgoingReindex f b) := by
  obtain ⟨graph,parent_eq,position,adjacent,port⟩ := h
  refine ⟨outgoing_sourceGraph_reindex f graph,congrArg (EntryRef.reindex f) parent_eq,?_,?_,?_⟩
  · rw [outgoingReindex_position,outgoingReindex_predecessorPosition]
    exact position
  · rw [outgoingReindex_position,outgoingReindex_inputFace,outgoingReindex_position]
    exact adjacent
  · rw [outgoingReindex_tile,outgoingReindex_inputFace,outgoingReindex_tile]
    exact port

theorem bayWord_reindex (f : Nat → Nat) (root : Dispatch.Root) (bay : Fin 3) (fork : EntryRef) :
    (root.bayWord bay fork).reindex f = (dispatchRoot f root).bayWord bay (fork.reindex f) := rfl

theorem outgoingJoin_reindex (f : Nat → Nat) {a : Dispatch.Occurrence} {b : Occurrence}
    (h : Dispatch.OutgoingJoin a b) :
    Dispatch.OutgoingJoin (dispatchReindex f a) (outgoingReindex f b) := by
  rcases a with ⟨aref,apar,asrc,aidx,ach,ace⟩
  rcases b with ⟨bref,bpar,bsrc,bfr,bfe,bnw,bidx,bch,bce⟩
  cases asrc <;> cases bsrc <;> simp only [Dispatch.OutgoingJoin] at h <;> try exact h.elim
  obtain ⟨word,side,odd,column,first,frame,none,tile⟩ := h
  refine ⟨?_,side,odd,column,first,frame,?_,?_⟩
  · change _ = (dispatchRoot f _).bayWord _ (apar.reindex f)
    rw [← bayWord_reindex,word]
  · change bch.map (EntryRef.reindex f) = Option.none
    rw [none]
    rfl
  · rw [outgoingReindex_tile]
    exact tile

theorem outgoingSuccessor_reindex (f : Nat → Nat) {a : Dispatch.Occurrence} {b : Occurrence}
    (h : Dispatch.OutgoingSuccessor a b) :
    Dispatch.OutgoingSuccessor (dispatchReindex f a) (outgoingReindex f b) := by
  obtain ⟨graph,parent_eq,position,adjacent,port⟩ := h
  refine ⟨outgoingJoin_reindex f graph,congrArg (EntryRef.reindex f) parent_eq,?_,?_,?_⟩
  · rw [dispatchReindex_position,outgoingReindex_predecessorPosition]
    exact position
  · rw [outgoingReindex_position,outgoingReindex_inputFace,dispatchReindex_position]
    exact adjacent
  · rw [outgoingReindex_tile,outgoingReindex_inputFace,dispatchReindex_tile]
    exact port

end Outgoing

end

end Tile.Construction.Tower.EdgeReindex


