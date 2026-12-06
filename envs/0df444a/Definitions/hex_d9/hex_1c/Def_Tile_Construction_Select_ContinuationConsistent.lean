-- Prove2me | Definitions.hex_d9.hex_1c.Def_Tile_Construction_Select_ContinuationConsistent
-- name    : Tile_Construction_Select_ContinuationConsistent
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T20:19:37.380417+00:00
-- url     : https://prove2.me/theorems/d91c665d-d35d-5d12-9ffe-823e2feb9062
-- title:
--   Tile.Construction.Select.ContinuationConsistent
-- statement:
--   Intrinsic consistency of the actual SELECT continuation.  Arbitrary.
--
--   Definition layer of module `Tile.Construction.Select.ContinuationConsistent` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Select/ContinuationConsistent.lean

import Definitions.hex_95.hex_d5.Def_Tile_Construction_Intake_ProspectiveReceiver_grp
import Definitions.hex_08.hex_7f.Def_Tile_Construction_Passes_Cbp_GridNodup

set_option autoImplicit false

namespace Tile.Construction.Select.ContinuationConsistent

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (CbpExit)

open Tile.Construction.Intake.DeliveryMoves

open Tile.Construction.Passes.Out.BtermLiftJ (Pt sh tailC segC headPiece segsC bodyM)

open Tile.Construction.Passes.Cbp.GridNodup (Bits X fam LevelData)

open Tile.Construction.Passes.Lift.Lift1J (P3)

noncomputable section

/-- Position projection, polymorphic in the unchanged source payload. -/
def cells {K : Type} (ms : List (Tile.Checker.FiniteSingletonTrace.PhysicalMove 3 K)) : List Pt :=
    ms.map (fun m => P3 m.1)

def eastLocal : List Pt := (tailC ++ segC .first).map (· + ((31,0,0) : Pt))

/-- The original full row, retaining every actual tile and the chosen exit. -/
def fullRow {w : WordVersion} {side : Fin 4} {odd : Bool} {start : Nat}
    (rows : Fin w.bits.length → Tile.Construction.Select.Select.Row)
        (ex : CbpExit w side odd start) :
    List StringMove :=
  ((List.finRange w.bits.length).flatMap fun c =>
    stationRaw side odd w.bits.length c.val (rows c)) ++
      (ex.extraMoves ++ ex.returnMoves)

/-- Read/write bits of the actual rows, padded outside the word length. -/
def beta {L : Nat} (rows : Fin L → Tile.Construction.Select.Select.Row) (i : Nat) : Bits :=
  if h : i < L then ((rows ⟨i,h⟩).b,(rows ⟨i,h⟩).bp,0) else (false,false,0)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {G : (Tile.Construction.Tower.History.simulator code hcode hseed).State}
      {alpha : (code.system hcode).State}
  {cert : LineageCertificate code hcode hseed G alpha} {x : Position 2}
  {u : TileType 2 (GluePort code.Label)}

open Tile.Construction.Intake.SourceSelection

/-- The original TAKE row at its column and original exit-derived rows elsewhere. -/
def selectedRows (sel : SourceSelection cert x u) (c : Fin sel.role.word.bits.length) :
    Tile.Construction.Select.Select.Row :=
  if c.val = sel.role.column.val then sel.role.trace.row
  else (Tile.Construction.Select.Tail.colTrace sel.exit c.val c.isLt).row

end

end Tile.Construction.Select.ContinuationConsistent


