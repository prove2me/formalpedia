-- Prove2me | Definitions.hex_34.hex_72.Def_Tile_Construction_Passes_Out_Consistent
-- name    : Tile_Construction_Passes_Out_Consistent
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T20:43:18.239142+00:00
-- url     : https://prove2.me/theorems/3472f4f9-5dc7-5680-a1f0-ff5257e63dc8
-- title:
--   Tile.Construction.Passes.Out.Consistent
-- statement:
--   Internal positional uniqueness of the original OUT pass.
--
--   Definition layer of module `Tile.Construction.Passes.Out.Consistent` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Out/Consistent.lean

import Definitions.hex_68.hex_6f.Def_Tile_Construction_Arm_Trajectory_grp
import Definitions.hex_08.hex_7f.Def_Tile_Construction_Passes_Cbp_GridNodup

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.Consistent

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Out.BtermLiftJ (Pt P sh tailC segC headPiece segsC segsM bodyM)

open Tile.Construction.Passes.Cbp.GridNodup (Bits X fam LevelData)

open Tile.Construction.Passes.Lift.Lift1J (P3)

noncomputable section

def localStation (side : Fin 4) (odd b bp : Bool) : List Pt :=
  ((cbpData side odd).slots b bp).map (fun sl => P3 sl.1)

def eastLocal : List Pt :=
  (tailC ++ segC .first).map (fun q => q + ((31,0,0) : Pt))

def middleLocal : List Pt :=
  (segC .middle).map (fun q => q + ((31,0,0) : Pt))

def westLocal : List Pt :=
  (headPiece.map Prod.fst).map (fun q => q + ((-1,0,0) : Pt))

/-- These are precisely the four original source components. The variant
index is only a geometry placeholder, never a replacement for a row. -/
def outGrid (side : Fin 4) (odd : Bool) : LevelData where
  dom := [(false,false,0),(false,true,0),(true,false,0),(true,true,0)]
  S := fun bb => localStation side odd bb.1 bb.2.1
  Lst := ((31,2,0) : Pt) :: eastLocal
  NL := middleLocal
  Fst := westLocal

def beta {w : WordVersion} {side : Fin 4} {odd : Bool}
    (ex : OutExit w side odd) (i : Nat) : Bits :=
  if h : i < w.bits.length then
    let tr := Tile.Construction.Arm.Passes.outTrace ex ⟨i,h⟩
    (tr.row.b,tr.row.bp,0)
  else (false,false,0)

def outMoves (w : WordVersion) (side : Fin 4) (odd : Bool)
    (ex : OutExit w side odd) (turn : Fin 4) : List StringMove :=
  ((List.finRange w.bits.length).flatMap fun c =>
    (SourcePiece.outStation w side odd c (Tile.Construction.Arm.Passes.outTrace ex c)).moves
        turn) ++
  (SourcePiece.outExtra w side odd ex).moves turn ++
  (SourcePiece.bterm w side odd ex).moves turn

/-- Position projection is polymorphic in the untouched tile payload. -/
def cells {K : Type}
    (moves : List (Tile.Checker.FiniteSingletonTrace.PhysicalMove 3 K)) : List Pt :=
  moves.map (fun m => P3 m.1)

end

end Tile.Construction.Passes.Out.Consistent


