-- Prove2me | Definitions.hex_7f.hex_66.Def_Tile_Construction_Select_TrunkConsistent
-- name    : Tile_Construction_Select_TrunkConsistent
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T21:06:25.034111+00:00
-- url     : https://prove2.me/theorems/7f66d1e8-3aac-48d1-9853-4d1773821369
-- title:
--   Tile.Construction.Select.TrunkConsistent
-- statement:
--   Intrinsic consistency of the original SELECT continuation and complete.
--
--   Definition layer of module `Tile.Construction.Select.TrunkConsistent` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Select/TrunkConsistent.lean

import Definitions.hex_d9.hex_1c.Def_Tile_Construction_Select_ContinuationConsistent
import Definitions.hex_ab.hex_78.Def_Tile_Construction_Passes_Fup_Consistent
import Definitions.hex_5a.hex_55.Def_Tile_Construction_Passes_Fan_Consistent
import Definitions.hex_13.hex_e3.Def_Tile_Construction_Passes_Fup_Level

set_option autoImplicit false

namespace Tile.Construction.Select.TrunkConsistent

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root SourcePiece)

open Tile.Construction.Intake.DeliveryMoves Tile.Construction.Select.ContinuationConsistent

noncomputable section

/-- Rows of the original root's actual CBP phase. -/
def phaseRows (root : Root) (phase : Fin (root.content.n+1))
    (c : Fin (root.phaseWord phase.val).bits.length) : Tile.Construction.Select.Select.Row :=
  (Tile.Construction.Transport.TrunkTraces.phaseTrace root phase c).row

/-- Read/write bits of those exact rows, with the accepted padding convention. -/
def phaseBeta (root : Root) (phase : Fin (root.content.n+1)) : Nat →
    Tile.Construction.Passes.Cbp.GridNodup.Bits :=
  beta (phaseRows root phase)

open Tile.Construction.Passes.Cbp.GridNodup Tile.Construction.Intake.SourceSelection

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {G : (Tile.Construction.Tower.History.simulator code hcode hseed).State}
      {alpha : (code.system hcode).State}
  {cert : Tile.Construction.Passes.Cbp.Adm0.LineageCertificate code hcode hseed G alpha}
      {x : Position 2}
  {u : TileType 2 (GluePort code.Label)}

/-- Original SELECT full row followed by the original CBP rows, before placement. -/
def rowMoves (sel : SourceSelection cert x u) (k : Fin (sel.root.content.n+2)) : List StringMove :=
  if h : k.val = 0 then fullRow (selectedRows sel) sel.exit
  else fullRow (phaseRows sel.root ⟨k.val-1,by omega⟩)
    (Tile.Construction.Transport.TrunkTraces.phaseExit sel.root ⟨k.val-1,by omega⟩)

def rowOdd (sel : SourceSelection cert x u) (k : Fin (sel.root.content.n+2)) : Bool :=
  if k.val = 0 then sel.role.odd else sel.root.phaseParity (k.val-1)

def rowBeta (sel : SourceSelection cert x u) (k : Fin (sel.root.content.n+2)) : Nat → Bits :=
  if h : k.val = 0 then beta (selectedRows sel)
  else phaseBeta sel.root ⟨k.val-1,by omega⟩

/-- Original rows translated into the single SELECT frame; all tile payloads are retained. -/
def levelMoves (sel : SourceSelection cert x u) (k : Fin (sel.root.content.n+2)) :
    List StringMove :=
  (rowMoves sel k).map fun m =>
    (Position.translate (Tile.Construction.Select.Select.pos 0 (17*(k.val:Int)) 0) m.1,m.2)

open Tile.Construction.Passes.Fup.Consistent Tile.Construction.Passes.Fup.Level

open Tile.Construction.Passes.Fup.Consistent

/-- Original full SELECT/CBP rows followed by the original nine FUP source rows. -/
def allRows (sel : SourceSelection cert x u) (k : Fin (sel.root.content.n+11)) : List StringMove :=
  if h : k.val < sel.root.content.n+2 then rowMoves sel ⟨k.val,h⟩
  else Tile.Construction.Passes.Fup.Consistent.sourceRow sel.root
          ⟨k.val-(sel.root.content.n+2),by omega⟩

def allData (sel : SourceSelection cert x u) (k : Fin (sel.root.content.n+11)) : LevelData :=
  if h : k.val < sel.root.content.n+2 then Tile.Construction.Passes.Cbp.Level.cbpLevel
                                              (rowOdd sel ⟨k.val,h⟩)
  else fupLevel ⟨k.val-(sel.root.content.n+2),by omega⟩
    (sel.root.fupParity ⟨k.val-(sel.root.content.n+2),by omega⟩)

def allBeta (sel : SourceSelection cert x u) (k : Fin (sel.root.content.n+11)) : Nat → Bits :=
  if h : k.val < sel.root.content.n+2 then rowBeta sel ⟨k.val,h⟩
  else fupBeta sel.root ⟨k.val-(sel.root.content.n+2),by omega⟩

def allOffset (sel : SourceSelection cert x u) (k : Fin (sel.root.content.n+11)) : Pt :=
  (0,17*(k.val:Int),7*((k.val-(sel.root.content.n+2):Nat):Int))

def allLevelMoves (sel : SourceSelection cert x u) (k : Fin (sel.root.content.n+11)) :
    List StringMove :=
  (allRows sel k).map fun m =>
    (Position.translate (Tile.Construction.Select.Select.pos 0 (17*(k.val:Int))
      (7*((k.val-(sel.root.content.n+2):Nat):Int))) m.1,m.2)

open Tile.Construction.Passes.Fan.Level

/-- The already fixed full original rows, with the actual FAN row appended once. -/
def deliveryLevelMoves (sel : SourceSelection cert x u) (bay : Fin 3)
    (k : Fin (sel.root.content.n+12)) : List StringMove :=
  if h : k.val < sel.root.content.n+11 then allLevelMoves sel ⟨k.val,h⟩
  else (Tile.Construction.Passes.Fan.Consistent.sourceRow sel.root bay).map fun m =>
    (Position.translate (Tile.Construction.Select.Select.pos 0 (17*(k.val:Int)) 63) m.1,m.2)

def deliveryData (sel : SourceSelection cert x u) (bay : Fin 3)
    (k : Fin (sel.root.content.n+12)) : LevelData :=
  if h : k.val < sel.root.content.n+11 then allData sel ⟨k.val,h⟩ else
                                              fanLevel sel.root.fanParity bay

def deliveryBeta (sel : SourceSelection cert x u) (k : Fin (sel.root.content.n+12)) : Nat →
    Bits :=
  if h : k.val < sel.root.content.n+11 then allBeta sel ⟨k.val,h⟩ else
                                              Tile.Construction.Passes.Fan.Consistent.fanBeta
                                                  sel.root

def deliveryOffset (sel : SourceSelection cert x u) (k : Fin (sel.root.content.n+12)) :
    Pt :=
  if h : k.val < sel.root.content.n+11 then allOffset sel ⟨k.val,h⟩ else (0,17*(k.val:Int),63)

end

end Tile.Construction.Select.TrunkConsistent


