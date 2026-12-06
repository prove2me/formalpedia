-- Prove2me | Definitions.hex_ea.hex_4c.Def_Tile_Construction_Tower_PredCell
-- name    : Tile_Construction_Tower_PredCell
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T12:20:39.983139+00:00
-- url     : https://prove2.me/theorems/ea4c63b6-8d39-51f3-bf06-1d4dd010e49d
-- title:
--   Tile.Construction.Tower.PredCell
-- statement:
--   Predecessor cells and blocked cells of a native source value (Lemma PC).
--
--   Definition layer of module `Tile.Construction.Tower.PredCell` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Tower/PredCell.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_f0.hex_ac.Def_Tile_Construction_Passes_Cbp_Adm0

set_option autoImplicit false

namespace Tile.Construction.Tower.PredCell

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- The cell of the last move of a list, `fallback` for an empty list. -/
def lastCell (fallback : Position 3)
    (l : List Tile.Construction.Passes.Out.OutgoingSource.StringMove) : Position 3 :=
  match l.getLast? with
  | some m => m.1
  | none => fallback

/-- The receiver source predecessor cell. -/
def receiverPred (context : ReceiverContext code) :
    ReceiverRole hcode hseed context → Position 3
  | .q6 c i =>
      if h : 0 < i.val then ((context.q6Moves c).get ⟨i.val - 1, by have := i.isLt; omega⟩).1
      else if hc : 0 < c.val then
        lastCell context.gatePosition (context.q6Moves ⟨c.val - 1, by have := c.isLt; omega⟩)
      else context.gatePosition
  | .chain i =>
      if h : 0 < i.val then (context.chainMoves.get ⟨i.val - 1, by have := i.isLt; omega⟩).1
      else if hl : 0 < context.original.bits.length then
        lastCell context.gatePosition
          (context.q6Moves ⟨context.original.bits.length - 1, by omega⟩)
      else context.gatePosition
  | .probe row i =>
      if h : 0 < i.val then
        ((context.probeMoves hcode hseed row).get ⟨i.val - 1, by have := i.isLt; omega⟩).1
      else if hr : 0 < row.val then
        lastCell context.gatePosition
          (context.resetMoves hcode hseed ⟨row.val - 1, by have := row.isLt; omega⟩)
      else lastCell context.gatePosition context.chainMoves
  | .reset row i =>
      if h : 0 < i.val then
        ((context.resetMoves hcode hseed row).get ⟨i.val - 1, by have := i.isLt; omega⟩).1
      else lastCell context.gatePosition
        (context.probeMoves hcode hseed ⟨row.val, by have := row.isLt; omega⟩)
  | .apex i =>
      if h : 0 < i.val then (context.apexMove hcode hseed ⟨i.val - 1, by have := i.isLt; omega⟩).1
      else lastCell context.gatePosition
        (context.probeMoves hcode hseed ⟨context.height, by omega⟩)
  | .claim => (context.apexMove hcode hseed ⟨54, by omega⟩).1
  | .ret i =>
      if h : 0 < i.val then
        ((context.retMoves hcode hseed).get ⟨i.val - 1, by have := i.isLt; omega⟩).1
      else context.centre hcode hseed
  | .cd i =>
      if h : 0 < i.val then
        ((context.cdMoves hcode hseed).get ⟨i.val - 1, by have := i.isLt; omega⟩).1
      else lastCell context.gatePosition (context.retMoves hcode hseed)

/-- **The source predecessor cell** (paper §1.2). -/
def _root_.Tile.Construction.Prefix.Source.AuthSource.predCell : AuthSource code hcode hseed →
    Position 3
  | .receiver context role => receiverPred context role
  | .selectStation role _ => role.predecessorPosition
  | .selectReturn role _ => role.predecessorPosition
  | .dispatch role => role.predecessorPosition
  | .outgoing role => role.predecessorPosition

/-- Cells of the moves strictly before index `i` of a list. -/
def cellsBefore (l : List Tile.Construction.Passes.Out.OutgoingSource.StringMove) (i : Nat) :
    List (Position 3) :=
  (l.take i).map Prod.fst

/-- The receiver source-earlier cells of the same phase. -/
def receiverPrior (context : ReceiverContext code) :
    ReceiverRole hcode hseed context → List (Position 3)
  | .q6 c i =>
      ((List.finRange context.original.bits.length).filter
          (fun d => decide (d.val < c.val))).flatMap
        (fun d => (context.q6Moves d).map Prod.fst) ++ cellsBefore (context.q6Moves c) i.val
  | .chain i => cellsBefore context.chainMoves i.val
  | .probe row i => cellsBefore (context.probeMoves hcode hseed row) i.val
  | .reset row i => cellsBefore (context.resetMoves hcode hseed row) i.val
  | .apex i => ((List.finRange 55).filter (fun j => decide (j.val < i.val))).map
      (fun j => (context.apexMove hcode hseed j).1)
  | .claim => (List.finRange 55).map (fun j => (context.apexMove hcode hseed j).1)
  | .ret i => cellsBefore (context.retMoves hcode hseed) i.val
  | .cd i => cellsBefore (context.cdMoves hcode hseed) i.val

/-- **The source-earlier cells of the same pass** (paper §1.2 `Prior`). -/
def _root_.Tile.Construction.Prefix.Source.AuthSource.prior : AuthSource code hcode hseed →
    List (Position 3)
  | .receiver context role => receiverPrior context role
  | .selectStation role _ => (role.sourcePrefix.take role.slot.val).map Prod.fst
  | .selectReturn role _ =>
      (if role.extra then [] else role.exit.extraMoves.map fun m => role.frame.place m.1) ++
        ((role.moves.take role.index.val).map fun m => role.frame.place m.1)
  | .dispatch role =>
      (role.source.moves.take role.index.val).map fun m => role.frame.place m.1
  | .outgoing role =>
      ((role.source.moves role.frame.turn).take role.index.val).map fun m => role.frame.place m.1

/-- **The blocked cells** `Blk s = predCell :: needs(stage s) ++ prior s` (paper §1.2). -/
def _root_.Tile.Construction.Prefix.Source.AuthSource.Blk (s : AuthSource code hcode hseed) :
    List (Position 3) :=
  s.predCell :: (((stage s).elim [] (needs hcode hseed)).map Need.position ++ s.prior)

/-- The slot list of a SELECT station role. -/
abbrev slotsOf (r : SelectStationRole) : List Tile.Construction.Select.Select.Slot :=
  (Tile.Construction.Passes.Out.OutgoingSource.cbpData r.side r.odd).slots r.trace.row.b
      r.trace.row.bp

/-- **Static seam CD → SELECT**: the last CD move of a receiver is the SELECT LU's
predecessor cell `(-1,1,0)` in the SELECT frame. -/
def CdSelectSeam (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) : Prop :=
  ∀ (context : ReceiverContext code) (index : Fin (context.cdMoves hcode hseed).length),
    index.val + 1 = (context.cdMoves hcode hseed).length →
    ((context.cdMoves hcode hseed).get index).1 =
      (context.selectFrame hcode hseed).place (Tile.Checker.TreeStock.pos (-1) 1 0)

/-- **Static seam TDN.12 → Q6**: the last move of a source handing off to odd Q6 in the
context's first frame is that context's gate cell. -/
def TdnGateSeam (code : CanonicalTargetCode 2) : Prop :=
  ∀ (before : Tile.Construction.Passes.Out.OutgoingSource.Occurrence)
      (context : ReceiverContext code),
    before.source.handoff before.frame = some (.q6 context.original true context.firstFrame) →
    before.index.val + 1 = (before.source.moves before.frame.turn).length →
    before.position = context.gatePosition

end

end Tile.Construction.Tower.PredCell


