-- Prove2me | Definitions.hex_47.hex_14.Def_Tile_Construction_Passes_Lift_Lift1RouteJBase
-- name    : Tile_Construction_Passes_Lift_Lift1RouteJBase
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T21:34:11.760537+00:00
-- url     : https://prove2.me/theorems/471475a1-8aac-4aa5-b532-f570f7fb28a7
-- title:
--   Tile.Construction.Passes.Lift.Lift1RouteJBase
-- statement:
--   The typed LIFT_1 keyed-route generator (sections 1–3, 7, 8 of.
--
--   Definition layer of module `Tile.Construction.Passes.Lift.Lift1RouteJBase` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Lift/Lift1RouteJBase.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_b0.hex_15.Def_Tile_Construction_Travel_Word_grp

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lift1RouteJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey)

open Tile.Construction.Passes.Lift.Lift1J (Parity Pt SMove relabel relabelMove)

/-- Context-free labels of the LIFT_1 keyed return route (key and parity are
the context). -/
inductive LR
  | resetStart
  | tailEdge (i : ℕ)
  | tailFork
  | lowerStart (first : Bool)
  | lowerEdge (first : Bool) (i : ℕ)
  | westIn
  | westEdge (i : ℕ)
  | westArrive
  | upperStart
  | headEdge (i : ℕ)
  | launch
  | shear (l : LR) (k : ℕ)
  | missing
  deriving DecidableEq

/-- Base spelling of the non-shear route labels in the context `(p, k)`. -/
def baseR (p : Parity) (k : RouteKey) : LR → String
  | .resetStart => Tile.Construction.Passes.Lift.Lft1Route.resetStart p k
  | .tailEdge i => Tile.Construction.Passes.Lift.Lft1Route.tailEdge p k i
  | .tailFork => Tile.Construction.Passes.Lift.Lft1Route.tailFork p k
  | .lowerStart f => Tile.Construction.Passes.Lift.Lft1Route.lowerStart p k f
  | .lowerEdge f i => Tile.Construction.Passes.Lift.Lft1Route.lowerEdge p k f i
  | .westIn => Tile.Construction.Passes.Lift.Lft1Route.westIn p k
  | .westEdge i => Tile.Construction.Passes.Lift.Lft1Route.westEdge p k i
  | .westArrive => Tile.Construction.Passes.Lift.Lft1Route.westArrive p k
  | .upperStart => Tile.Construction.Passes.Lift.Lft1Route.upperStart p k
  | .headEdge i => Tile.Construction.Passes.Lift.Lft1Route.headEdge p k i
  | .launch => Tile.Construction.Passes.Lift.Lft1Route.nextLaunch p k
  | .shear _ _ => ""
  | .missing => ""

/-- Spelling with the source shear labels. -/
def spellWR (g : LR → String) : LR → String
  | .shear l k => Tile.Construction.Passes.Lift.Lft1Shear.shearLabel (spellWR g l) k
  | .missing => "<missing-crossing>"
  | l => g l

/-- The source spelling of a route label in context `(p, k)`. -/
def spellR (p : Parity) (k : RouteKey) : LR → String := spellWR (baseR p k)

section Mirror

open Tile.Construction.Passes.Lift.Lft1Route (point prior)

open Tile.Construction.Passes.Fan.StructuralGuide (toward)

open Tile.Construction.Passes.Delay.StructuralRouteGeometry (tailPoints lowerPoints headPoints)

/-- Mirror of `Tile.Construction.Passes.Lift.Lft1Route.serialTile`. -/
def serialTileR (xs : List Pt) (producer : Pt) (incoming : LR) (edge : ℕ → LR)
    (finalPort : Option (Direction 3 × LR)) (i : Fin xs.length) : PhysicalTile 3 LR :=
  let here := point xs i
  let prev := prior xs producer i
  let inLabel := if i.val = 0 then incoming else edge (i.val - 1)
  let outFace :=
    if h : i.val + 1 < xs.length then
      some (toward here (point xs ⟨i.val + 1, h⟩), edge i.val)
    else finalPort
  fun e =>
    if e = toward here prev then some inLabel
    else match outFace with
      | some (d, g) => if e = d then some g else none
      | none => none

def serialPieceR (xs : List Pt) (producer : Pt) (incoming : LR) (edge : ℕ → LR)
    (finalPort : Option (Direction 3 × LR)) : List (Position 3 × PhysicalTile 3 LR) :=
  (List.finRange xs.length).map fun i =>
    let q := point xs i
    (pos q.1 q.2.1 q.2.2, serialTileR xs producer incoming edge finalPort i)

def tailPieceR (x : Int) : List (Position 3 × PhysicalTile 3 LR) :=
  serialPieceR (tailPoints x 0 false) (x, 1, 0) .resetStart .tailEdge (some (xm, .tailFork))

def tailForkTileR : PhysicalTile 3 LR := fun e =>
  if e = xp then some .tailFork
  else if e = zm then some (.lowerStart true)
  else if e = zp then some .upperStart
  else none

def lowerPieceR (first : Bool) (x : Int) : List (Position 3 × PhysicalTile 3 LR) :=
  serialPieceR (lowerPoints x 0 first) (x, 8, 5) (.lowerStart first) (.lowerEdge first)
    (some (xm, .westIn))

def westTileR (i : Fin 30) : PhysicalTile 3 LR := fun e =>
  let incoming := if i.val = 0 then LR.westIn else .westEdge (i.val - 1)
  let outgoing := if _h : i.val + 1 < 30 then LR.westEdge i.val else .westArrive
  if e = xp then some incoming else if e = xm then some outgoing else none

def westPieceR (x : Int) : List (Position 3 × PhysicalTile 3 LR) :=
  (List.finRange 30).map fun i => (pos (x - 2 - (i.val : Int)) 8 5, westTileR i)

def middleForkTileR : PhysicalTile 3 LR := fun e =>
  if e = xp then some .westArrive
  else if e = zm then some (.lowerStart false)
  else if e = zp then some .upperStart
  else none

def headPieceR : List (Position 3 × PhysicalTile 3 LR) :=
  serialPieceR (headPoints (-1) 0) (-1, 8, 5) .upperStart .headEdge (some (zp, .launch))

end Mirror

section Shear

/-- A local route move. -/
abbrev MoveR := Position 3 × PhysicalTile 3 LR

def setFaceR (t : PhysicalTile 3 LR) (d : Direction 3) (g : Option LR) : PhysicalTile 3 LR :=
  fun e => if e = d then g else t e

def shiftedR (m : MoveR) : MoveR :=
  (pos (m.1 0) (m.1 1) (m.1 2 + if 13 ≤ m.1 1 then 7 else 0), m.2)

def crossesUpR (a b : MoveR) : Bool := decide (a.1 1 < 13 ∧ 13 ≤ b.1 1)

def crossesDownR (a b : MoveR) : Bool := decide (13 ≤ a.1 1 ∧ b.1 1 < 13)

def crossedGlueR (a : MoveR) (up : Bool) : LR := (a.2 (if up then yp else ym)).getD .missing

def bridgeTileR (crossed : LR) (up : Bool) (k : Fin 7) : PhysicalTile 3 LR :=
  let incoming := if up then (if k.val = 0 then ym else zm)
                  else (if k.val = 0 then yp else zp)
  let outgoing := if up then zp else zm
  fun d =>
    if d = incoming then some (.shear crossed k.val)
    else if d = outgoing then some (.shear crossed (k.val + 1))
    else none

def bridgeMovesR (a b : MoveR) (crossed : LR) (up : Bool) : List MoveR :=
  (List.finRange 7).map fun k =>
    (pos (b.1 0) (b.1 1) (a.1 2 + if up then (k.val : Int) else -(k.val : Int)),
      bridgeTileR crossed up k)

def beforeBridgeR (a : MoveR) (crossed : LR) (up : Bool) : MoveR :=
  (a.1, setFaceR a.2 (if up then yp else ym) (some (.shear crossed 0)))

def afterBridgeR (b : MoveR) (crossed : LR) (up : Bool) : MoveR :=
  (b.1, setFaceR (setFaceR b.2 (if up then ym else yp) none) (if up then zm else zp)
    (some (.shear crossed 7)))

/-- Mirror of `Tile.Construction.Passes.Lift.Lft1Shear.shearGo`. -/
def shearGoR (oldPrev shiftedPrev : MoveR) : List MoveR → List MoveR
  | [] => [shiftedPrev]
  | cur :: rest =>
      let next := shiftedR cur
      if crossesUpR oldPrev cur then
        let g := crossedGlueR oldPrev true
        beforeBridgeR shiftedPrev g true ::
          bridgeMovesR shiftedPrev next g true ++
          shearGoR cur (afterBridgeR next g true) rest
      else if crossesDownR oldPrev cur then
        let g := crossedGlueR oldPrev false
        beforeBridgeR shiftedPrev g false ::
          bridgeMovesR shiftedPrev next g false ++
          shearGoR cur (afterBridgeR next g false) rest
      else
        shiftedPrev :: shearGoR cur next rest

/-- Mirror of `Tile.Construction.Passes.Lift.Lft1Shear.shearMoves`. -/
def shearMovesR : List MoveR → List MoveR
  | [] => []
  | first :: rest => shearGoR first (shiftedR first) rest

variable (base : LR → String)

end Shear

/-- The sheared tail block (frame of a one-station pass). -/
def TR : List MoveR := shearMovesR (tailPieceR 31 ++ [(pos 31 8 5, tailForkTileR)])

/-- The sheared lower path of the segment of frame `x = 31`. -/
def LoR (first : Bool) : List MoveR := shearMovesR (lowerPieceR first 31)

/-- The west chain and middle fork of the segment of frame `x = 31` (below the cut). -/
def WR : List MoveR := westPieceR 31 ++ [(pos (-1) 8 5, middleForkTileR)]

/-- The sheared head path. -/
def HR : List MoveR := shearMovesR headPieceR

section LocalCheck

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mv dv P)

open Tile.Construction.Passes.Lift.Lift1J (P3 dirTo)

/-- An annotated route entry: cell, local tile, receiving face. -/
structure EntR where
  c : Pt
  t : PhysicalTile 3 LR
  ind : Direction 3

/-- Annotate a local move list behind the cell `pr`. -/
def annotateR : Pt → List MoveR → List EntR
  | _, [] => []
  | pr, m :: rest => ⟨P3 m.1, m.2, dirTo (P3 m.1) pr⟩ :: annotateR (P3 m.1) rest

def eT : List EntR := annotateR (31, 1, 0) TR

def eLo (first : Bool) : List EntR := annotateR (31, 8, 5) (LoR first)

def eW : List EntR := annotateR (30, 8, 5) WR

def eH : List EntR := annotateR (-1, 8, 5) HR

/-- The stand-in for LIFT_2's first LU: its `zm` face is the launch. -/
def luTileR : PhysicalTile 3 LR := fun e => if e = zm then some .launch else none

def luE : EntR := ⟨(-1, 18, 8), luTileR, zm⟩

/-- Every entry of the route reference stock. -/
def allE : List EntR := eT ++ eLo true ++ eLo false ++ eW ++ eH ++ [luE]

/-- The label an entry receives. -/
def inLabR (en : EntR) : LR := (en.t en.ind).getD .missing

def headE (L : List EntR) : EntR := L.headD luE

/-- Every face: blank, receiving, or producing the label of one of the
successors `nx` against that successor's receiving face. -/
def faceOKR (en : EntR) (nx : List EntR) (e : Direction 3) : Bool :=
  match en.t e with
  | none => true
  | some l => e == en.ind || nx.any fun n => e == n.ind.opposite && l == inLabR n

/-- The face grammar of a block whose last entry has the successors `last`. -/
def facesCk (last : List EntR) : List EntR → Bool
  | [] => true
  | [en] => (en.t en.ind).isSome && dirs.all (faceOKR en last)
  | en :: en' :: rest =>
      (en.t en.ind).isSome && dirs.all (faceOKR en [en']) && facesCk last (en' :: rest)

/-- **The face grammar of all route blocks**: the tail fork produces the
first lower path and the head; a lower path the west chain; a middle fork the
next lower path and the head; the head LIFT_2's LU. -/
def facesOK : Bool :=
  facesCk [headE (eLo true), headE eH] eT && facesCk [headE eW] (eLo true) &&
    facesCk [headE eW] (eLo false) && facesCk [headE (eLo false), headE eH] eW &&
    facesCk [luE] eH && facesCk [] [luE] &&
    decide ((allE.map inLabR).Nodup)

/-- One route step (as `Tile.Construction.Passes.Lift.Lift1J.stepOK`, for route entries). -/
def stepR (Bl : List Pt) (pred : Pt) (en : EntR) (out : Direction 3) (nextC : Pt)
    (lab : LR) : Bool :=
  mv en.c out == nextC && en.t out == some lab && out != en.ind &&
    dirs.all fun e => e == out || (e == en.ind && mv en.c e == pred) ||
      (e != en.ind && (en.t e).isNone) || Bl.contains (mv en.c e)

/-- The route check of a block against blockers `Bl`, ending with the step
into the entry `nx`. -/
def blockCk (Bl : List Pt) (nx : EntR) : Pt → List EntR → Bool
  | _, [] => true
  | pred, [en] => stepR Bl pred en nx.ind.opposite nx.c (inLabR nx)
  | pred, en :: en' :: rest =>
      stepR Bl pred en en'.ind.opposite en'.c (inLabR en') && blockCk Bl nx en.c (en' :: rest)

/-- Shift an entry along `x`. -/
def shE (d : ℤ) (en : EntR) : EntR := ⟨(en.c.1 + d, en.c.2.1, en.c.2.2), en.t, en.ind⟩

/-- **The route checks of the blocks**: the tail fork's upper face is blocked
by the last station's guide cell `(31,8,6)`; a continuing middle fork's upper
face by the guide cell `(-1,8,6)` of the station before, the last middle
fork's lower face by the head guard `(-1,8,4)`. -/
def routeOK : Bool :=
  blockCk [(31, 8, 6)] (headE (eLo true)) (31, 1, 0) eT &&
  blockCk [] (headE eW) (31, 8, 5) (eLo true) &&
  blockCk [] (headE eW) (31, 8, 5) (eLo false) &&
  blockCk [(-1, 8, 6)] (shE (-32) (headE (eLo false))) (30, 8, 5) eW &&
  blockCk [(-1, 8, 4)] (headE eH) (30, 8, 5) eW &&
  blockCk [] luE (-1, 8, 5) eH

end LocalCheck

section RouteRef

open Tile.Construction.Passes.Out.BtermLiftJ (dirs)

open Tile.Construction.Passes.Lift.Lift1J (tileEqB)

/-- Global route labels: the context `(p, k)` and a local label. -/
abbrev GR := Parity × RouteKey × LR

/-- Tag a local route label with its context. -/
def tagR (p : Parity) (k : RouteKey) (l : LR) : GR := (p, k, l)

def searchR (l : LR) : Option EntR := allE.find? fun en => inLabR en == l

/-- The receiver of a route label: the (tagged) entry receiving it. -/
def recvR : GR → Option (PhysicalTile 3 GR)
  | (p, k, l) => (searchR l).map fun en => relabel (tagR p k) en.t

/-- The receiving face of a route label. -/
def dirR : GR → Direction 3
  | (_, _, l) => ((searchR l).map EntR.ind).getD xp

/-- **The route reference stock**: every entry of every block in every
context `(p, k)`, and LIFT_2's LU stand-in. -/
def stockR : Finset (PhysicalTile 3 GR) :=
  (Finset.univ : Finset (Parity × RouteKey)).biUnion fun pk =>
    (allE.map fun en => relabel (tagR pk.1 pk.2) en.t).toFinset

theorem luE_mem : luE ∈ allE := by simp [allE]

theorem mem_stockR (p : Parity) (k : RouteKey) (en : EntR) (h : en ∈ allE) :
    relabel (tagR p k) en.t ∈ stockR :=
  Finset.mem_biUnion.mpr ⟨(p, k), Finset.mem_univ _,
    List.mem_toFinset.mpr (List.mem_map_of_mem h)⟩

/-- Unit-strength glue on the route labels. -/
def refPhR : GluePhysics GR := ⟨fun _ => 1⟩

/-- **The route reference system** (one-tile seed; only its receivers are used). -/
def routeSys : System 3 GR :=
  Tile.Construction.Travel.TdnJ.oneTileSystem refPhR stockR
    (relabel (tagR .even .D) luE.t) (mem_stockR _ _ _ luE_mem)

/-- The face grammar of a route entry, as a proposition. -/
def FaceR (en : EntR) (e : Direction 3) : Prop :=
  en.t e = none ∨ e = en.ind ∨ ∃ n ∈ allE, e = n.ind.opposite ∧ en.t e = some (inLabR n)

end RouteRef

end Tile.Construction.Passes.Lift.Lift1RouteJ


