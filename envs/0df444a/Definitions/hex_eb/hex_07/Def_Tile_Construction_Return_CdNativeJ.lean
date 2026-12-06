-- Prove2me | Definitions.hex_eb.hex_07.Def_Tile_Construction_Return_CdNativeJ
-- name    : Tile_Construction_Return_CdNativeJ
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T03:36:46.60119+00:00
-- url     : https://prove2.me/theorems/eb07da11-ffe0-4e3c-b34e-f64ae2afa221
-- title:
--   Tile.Construction.Return.CdNativeJ
-- statement:
--   Route C′/D′ in the native frame, and its seam into SELECT.
--
--   Definition layer of module `Tile.Construction.Return.CdNativeJ` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Return/CdNativeJ.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_d5.hex_cc.Def_Tile_Construction_Passes_Out_BtermLiftJ
import Definitions.hex_a1.hex_47.Def_Tile_Construction_Platform_Platform_grp

set_option autoImplicit false

namespace Tile.Construction.Return.CdNativeJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.CDprime

open Tile.Construction.Passes.Out.BtermLiftJ (Pt dv mv P GoodStep GoodRoute walk blk)

/-- The stand-in for RET's KONN (the last RET tile): its `-x` face carries `konn` to `c 0`. -/
def konnTile : PhysicalTile 3 Port := fun d => if d = xm then some .konn else none

/-- The stand-in for the B_GATE tile: its `+y` face receives the gate glue. -/
def gateTile : PhysicalTile 3 Port := fun d => if d = yp then some .dGate else none

/-- A tile of the reference stock: a source role, KONN or the gate. -/
inductive RT
  | role (r : Role)
  | konn
  | gate
  deriving DecidableEq, Fintype

/-- The tile of a reference entry. -/
def tileOf : RT → PhysicalTile 3 Port
  | .role r => sourceFaces r
  | .konn => konnTile
  | .gate => gateTile

/-- The unique receiver of a port. -/
def recvR : Port → RT
  | .konn => .role (.c 0)
  | .cEdge i => .role (.c i.succ)
  | .dEntry => .role .fork
  | .dCont => .role (.cont 0)
  | .dStop => .role .stop
  | .contEdge i => .role (.cont i.succ)
  | .dGate => .gate

/-- The face on which the receiver of a port carries it. -/
def inDir : Port → Direction 3
  | .konn => xp
  | .cEdge i => (cStep i).opposite
  | .dEntry => yp
  | .dCont => zp
  | .dStop => yp
  | .contEdge i => (contStep i).opposite
  | .dGate => yp

/-- Unit-strength glue on the source ports. -/
def refPh : GluePhysics Port := ⟨fun _ => 1⟩

/-- The reference stock: every C′/D′ role, the KONN and the gate stand-ins. -/
def refStock : Finset (PhysicalTile 3 Port) := (Finset.univ : Finset RT).image tileOf

theorem tileOf_mem (t : RT) : tileOf t ∈ refStock :=
  Finset.mem_image_of_mem _ (Finset.mem_univ t)

/-- **The reference system of route C′/D′** (one-tile seed; only its receivers are used). -/
def refSys : System 3 Port :=
  Tile.Construction.Travel.TdnJ.oneTileSystem refPh refStock konnTile (tileOf_mem .konn)

/-- The six directions. -/
def dirs : List (Direction 3) := [xp, xm, yp, ym, zp, zm]

/-- An entry `(cell, tile)` placed at shift `s`. -/
def toMove (s : Pt) (x : Pt × RT) : PhysicalMove 3 Port := (P (x.1 + s), tileOf x.2)

/-- The checked step grammar (as `Tile.Construction.Passes.Out.BtermLiftJ.stepB`, on the C′/D′
roles). -/
def stepB (Bl : List Pt) (pred : Pt) (a b : Pt × RT) : Bool :=
  dirs.any fun d =>
    match tileOf a.2 d with
    | some p => decide (d = (inDir p).opposite) && decide (recvR p = b.2) &&
        decide (mv a.1 d = b.1) &&
        dirs.all fun e => decide (e = d) || (tileOf a.2 e).isNone ||
          decide (mv a.1 e = pred) || decide (mv a.1 e ∈ Bl)
    | none => false

/-- The checked route grammar. -/
def routeB (Bl : List Pt) : Pt → List (Pt × RT) → Bool
  | _, [] => true
  | _, [_] => true
  | pred, a :: b :: rest => stepB Bl pred a b && routeB Bl a.1 (b :: rest)

/-- C′: the thirteen chain cells from `KONN + (-1,0,0)`, then the fork of the station. -/
def headPiece : List (Pt × RT) :=
  (walk (-3, -4, -2) (List.ofFn cStep)).zip (List.ofFn fun i : Fin 13 => RT.role (.c i)) ++
    [((-1, 3, 0), .role .fork)]

/-- One D′ period: the 35 continuation cells from below the fork, then the fork of the next
station west. -/
def perPiece : List (Pt × RT) :=
  (walk (-1, 3, -1) (List.ofFn contStep)).zip (List.ofFn fun i : Fin 35 => RT.role (.cont i)) ++
    [((-33, 3, 0), .role .fork)]

/-- DSTOP. -/
def stopPiece : List (Pt × RT) := [((-1, 2, 0), .role .stop)]

/-- The B_GATE stand-in. -/
def gateEntry : Pt × RT := ((-1, 1, 0), .gate)

/-- KONN, the predecessor of the first C′ cell. -/
def konnC : Pt := (-2, -4, -2)

/-- The writer-reset cell `s` below every fork but the last. -/
def sC : Pt := (-1, 2, 0)

/-- The writer-head cell `c` below the last fork. -/
def cC : Pt := (-1, 3, -1)

/-- The fork cell. -/
def forkC : Pt := (-1, 3, 0)

/-- The anchor of station `i`. -/
def sh (i : ℕ) : Pt := (32 * (i : ℤ), 0, 0)

/-- The periods at `a_k, …, a_1`. -/
def persM : ℕ → List (PhysicalMove 3 Port)
  | 0 => []
  | i + 1 => perPiece.map (toMove (sh (i + 1))) ++ persM i

/-- DSTOP and the gate at `a_0`. -/
def tailM : List (PhysicalMove 3 Port) := (stopPiece ++ [gateEntry]).map (toMove (sh 0))

/-- **Route C′/D′ over entry station `k`, ending with the gate** (reference tiles, writer
frame). -/
def routeM (k : ℕ) : List (PhysicalMove 3 Port) :=
  headPiece.map (toMove (sh k)) ++ (persM k ++ tailM)

/-- The blockers: KONN, the writer head `c` at `a_0`, the writer resets `s` at `a_1 … a_k`. -/
def blockersL (k : ℕ) : List Pt :=
  (konnC + sh k) :: (cC + sh 0) :: (List.range k).map fun j => sC + sh (j + 1)

/-- The blocker set. -/
def blockers (k : ℕ) : Finset (Position 3) := ((blockersL k).map P).toFinset

/-- Local cells of C′ and the fork. -/
def headC : List Pt := headPiece.map Prod.fst

/-- Local cells of a period. -/
def perC : List Pt := perPiece.map Prod.fst

/-- Local cells of DSTOP and the gate. -/
def tailC : List Pt := (stopPiece ++ [gateEntry]).map Prod.fst

/-- The periods' cells. -/
def persC : ℕ → List Pt
  | 0 => []
  | i + 1 => perC.map (· + sh (i + 1)) ++ persC i

/-- All cells of route C′/D′ over entry station `k`, the gate cell last. -/
def cellsK (k : ℕ) : List Pt := headC.map (· + sh k) ++ (persC k ++ tailC.map (· + sh 0))

section Transport

variable {La L' : Type} [DecidableEq La] [DecidableEq L']

/-- Relocate a move's cell by `ρ` and rename its tile by `f`. -/
def mapM (ρ : Position 3 → Position 3) (f : PhysicalTile 3 La → PhysicalTile 3 L')
    (m : PhysicalMove 3 La) : PhysicalMove 3 L' := (ρ m.1, f m.2)

open Tile.Construction.Passes.Choice (Entry)

end Transport

section Joint

variable {L' : Type} [DecidableEq L']

open Tile.Construction.Passes.Choice (Entry)

/-- The route without the gate. -/
def bodyM (k : ℕ) : List (PhysicalMove 3 Port) :=
  headPiece.map (toMove (sh k)) ++ (persM k ++ stopPiece.map (toMove (sh 0)))

/-- Role entries. -/
def isRole : RT → Bool
  | .role _ => true
  | _ => false

/-- **The C′/D′ walk in `U`** at the frame `ρ` (entry station `k`), without the gate. -/
def routeJ (f : PhysicalTile 3 Port → PhysicalTile 3 L') (ρ : Position 3 → Position 3)
    (k : ℕ) : List (PhysicalMove 3 L') := (bodyM k).map (mapM ρ f)

/-- The renamed B_GATE move at `a_0 + (-1, 1, 0)` (the exit of the walk). -/
def gateJ (f : PhysicalTile 3 Port → PhysicalTile 3 L') (ρ : Position 3 → Position 3) :
    PhysicalMove 3 L' := mapM ρ f (toMove (sh 0) gateEntry)

/-- **The native C′/D′ schedule**: the walk as declared entries (no alternatives). -/
def cdSchedJ (f : PhysicalTile 3 Port → PhysicalTile 3 L') (ρ : Position 3 → Position 3)
    (k : ℕ) : List (Entry 3 L') := (routeJ f ρ k).map fun m => (m, none)

end Joint

noncomputable section

section Native

open Tile.Simulation Tile.Blocks

open Tile.Construction.Model.Witness (R5CodeData)

open Tile.Construction.Passes.Choice (Entry)

open Tile.ATAM.R5Service (Macro)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code
    hcode)

/-- The native C′/D′ schedule followed by the B_GATE entry. -/
def cdFullJ (f : PhysicalTile 3 Port → PhysicalTile 3 String) (ρ : Position 3 → Position 3)
    (k : ℕ) : List (Entry 3 String) :=
  cdSchedJ f ρ k ++ [(gateJ f ρ, none)]

open Tile.Construction.Return.Generated (cprimeIn bstopT)

/-- The shift from the C′/D′ writer frame of entry station `k` to the RET frame. -/
def cdOff (k : ℕ) : Position 3 := ![-(32 * (k : ℤ)), 0, 14]

/-- RET's KONN: the last BSTOP tile, at `(-2, -4, 12)` of the RET frame. -/
def konnR : Tile.Construction.Return.Generated.Entry := ((-2), (-4), 12, 299)

end Native

end

end Tile.Construction.Return.CdNativeJ


