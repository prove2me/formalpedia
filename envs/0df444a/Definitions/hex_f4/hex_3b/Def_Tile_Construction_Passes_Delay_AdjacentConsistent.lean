-- Prove2me | Definitions.hex_f4.hex_3b.Def_Tile_Construction_Passes_Delay_AdjacentConsistent
-- name    : Tile_Construction_Passes_Delay_AdjacentConsistent
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T09:32:57.433088+00:00
-- url     : https://prove2.me/theorems/f43b5bb0-6519-4660-a9cd-f904122c6586
-- title:
--   Tile.Construction.Passes.Delay.AdjacentConsistent
-- statement:
--   Whole-pass position separation for original DELAY generations joined by.
--
--   Definition layer of module `Tile.Construction.Passes.Delay.AdjacentConsistent` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Delay/AdjacentConsistent.lean

import Definitions.hex_26.hex_65.Def_Tile_Construction_Passes_Out_OutgoingSource
import Definitions.hex_7d.hex_f4.Def_Tile_Construction_Passes_Delay_Stage

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.AdjacentConsistent

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.DepositRepairGeometry

open Tile.Construction.Passes.Delay.StageGeometry

open Tile.Construction.Passes.Fan.StructuralGuide (Pt)

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Out.OutgoingSource

def statePhase (s : DState) : Nat :=
  match s.val with
  | .idle ph => ph.val
  | .output ph _ _ _ => ph.val

def stateFirst (s : DState) : Bool :=
  match s.val with
  | .idle _ => false
  | .output _ first _ _ => first

namespace LegacyAtlas

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Delay.StructuralRoutePrefix

open Tile.Construction.Passes.Delay.StructuralRouteContinuation

open Tile.Construction.Passes.Delay.StageGeometry

open Tile.Construction.Passes.Delay.SegmentGeometry

open Tile.Construction.Passes.Out.OutgoingSource

abbrev LMove :=
  Tile.Checker.FiniteSingletonTrace.PhysicalMove 3 Tile.Construction.Passes.Delay.Core.Label

abbrev SMove := Tile.Construction.Passes.Out.OutgoingSource.StringMove

/-- Source-only normalization, precisely one change of x origin.
    It is NOT another word, source emitter, or full-tile transformation. -/
def atlasSite (run : DelayRun) (p : Position 3) : Position 3 :=
  Position.translate
    (Tile.Construction.Passes.Delay.Stage.ofs (-32 * ((run.word.bits.length - 1 : Nat) : Int))
           (17 * (run.generation : Int))) p

/-- The predicate does not create an alternate emitted list; it simply
    distinguishes old constructors of an actual member of delayPieces.
    delayNew fails this predicate. -/
def OldConstructor : SourcePiece → Prop
  | .delayStation _ _ | .delayIdle _ _ _ | .delayTail _ _ _ => True
  | _ => False

end LegacyAtlas

end Tile.Construction.Passes.Delay.AdjacentConsistent


