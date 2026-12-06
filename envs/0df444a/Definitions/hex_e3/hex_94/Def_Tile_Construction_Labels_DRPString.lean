-- Prove2me | Definitions.hex_e3.hex_94.Def_Tile_Construction_Labels_DRPString
-- name    : Tile_Construction_Labels_DRPString
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T21:33:15.932801+00:00
-- url     : https://prove2.me/theorems/e394d797-f0a9-4774-be85-e4e9eb4ca948
-- title:
--   Tile.Construction.Labels.DRPString
-- statement:
--   The source-shaped DRP family from `drp.stock([b2p.build(0)])`.
--
--   Definition layer of module `Tile.Construction.Labels.DRPString` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Labels/DRPString.lean

import Definitions.hex_2b.hex_bb.Def_Tile_Construction_Labels_DRPSourceNative

set_option autoImplicit false

namespace Tile.Construction.Labels.DRPString

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

abbrev Pt := Int × Int × Int

def parityText (p : Bool) : String := if p then "o" else "e"

def keyText (cont : Bool) : String := if cont then "DRP.cont" else "DRP.PFX"

def drp (s : String) : String := "c43-r1-DRP:" ++ s

def routeLabel (s : String) (key : String) : String := drp (s ++ "#" ++ key)

def stationFork (p : Bool) : PhysicalTile 3 String := fun e =>
  if e = xm then some <| drp ("guide-fork[" ++ parityText p ++ ",DRP.c]")
  else if e = zp then some <| drp ("north[north17[base,lo[" ++ parityText p ++
    "," ++ parityText p ++ ":kDRP.c,3]]]")
  else if e = yp then some <| drp ("reset-start[" ++ parityText p ++ ",DRP.PFX]")
  else none

def stationTiles (p b : Bool) : List (PhysicalTile 3 String) :=
  Tile.Construction.Labels.DRPSourceNative.nativeTiles p b ++
    (Tile.Construction.Prefix.ProbeGuide.guidePiece p .bad).map
      (fun (_, t) => GlueLift.liftTile Tile.Construction.Labels.DRPSourceNative.nativeLabel t) ++
    [stationFork p]

def toward (a b : Pt) : Direction 3 :=
  if b.1 = a.1 + 1 then xp else
  if b.1 = a.1 - 1 then xm else
  if b.2.1 = a.2.1 + 1 then yp else
  if b.2.1 = a.2.1 - 1 then ym else
  if b.2.2 = a.2.2 + 1 then zp else zm

def axisSegment (a b : Pt) : List Pt :=
  let dx := b.1 - a.1
  let dy := b.2.1 - a.2.1
  let dz := b.2.2 - a.2.2
  if dx != 0 then
    (List.range dx.natAbs).map fun i =>
      (a.1 + (if 0 < dx then 1 else -1) * ((i + 1 : Nat) : Int), a.2.1, a.2.2)
  else if dy != 0 then
    (List.range dy.natAbs).map fun i =>
      (a.1, a.2.1 + (if 0 < dy then 1 else -1) * ((i + 1 : Nat) : Int), a.2.2)
  else
    (List.range dz.natAbs).map fun i =>
      (a.1, a.2.1, a.2.2 + (if 0 < dz then 1 else -1) * ((i + 1 : Nat) : Int))

def polyline : List Pt → List Pt
  | [] => []
  | [a] => [a]
  | a :: b :: rest => a :: axisSegment a b ++ (polyline (b :: rest)).drop 1

def tailPoints (x : Int) : List Pt :=
  polyline [(x,2,0),(x,2,5),(x+1,2,5),(x+1,8,5)]

def lowerPoints (x : Int) (first : Bool) : List Pt :=
  let markerY : Int := if first then 18 else 19
  let markerZ : Int := if first then 1 else 0
  let initialCorners : List Pt :=
    [(x,8,4),(x,9,4),(x-1,9,4),(x-1,9,9),
     (x-1,markerY,9),(x-1,markerY,markerZ),(x,markerY,markerZ)]
  let suffix : List Pt :=
    if first then
      [(x+1,markerY,markerZ),(x+1,markerY,-1),(x-1,markerY,-1),
       (x-1,8,-1),(x-1,8,5)]
    else
      [(x,markerY,-1),(x-1,markerY,-1),(x-1,8,-1),(x-1,8,5)]
  polyline (initialCorners ++ suffix)

def westPoints (x : Int) : List Pt :=
  (List.range 30).map fun i => (x - 2 - (i : Int),8,5)

def headPoints : List Pt :=
  polyline [(-1,8,6),(-3,8,6),(-3,8,11),(-3,24,11),
    (-3,24,4),(-3,25,4),(-1,25,4),(1,25,4),
    (1,25,-1),(-1,25,-1),(-1,18,-1),(-1,18,0)]

def serialTile (points : List Pt) (producer : Pt)
    (incoming : String) (edge : Nat → String)
    (finalFace : Direction 3 × String)
    (i : Fin points.length) : PhysicalTile 3 String :=
  let here := points[i.val]'i.isLt
  let prev := if i.val = 0 then producer else
    points[i.val - 1]'(by omega)
  let inLabel := if i.val = 0 then incoming else edge (i.val - 1)
  let outFace := if h : i.val + 1 < points.length then
    (toward here (points[i.val + 1]'h), edge i.val)
    else finalFace
  fun d =>
    if d = toward here prev then some inLabel
    else if d = outFace.1 then some outFace.2 else none

def serialTiles (points : List Pt) (producer : Pt)
    (incoming : String) (edge : Nat → String)
    (finalFace : Direction 3 × String) : List (PhysicalTile 3 String) :=
  (List.finRange points.length).map
    (serialTile points producer incoming edge finalFace)

def routeEdge (p : Bool) (key phase : String) (i : Nat) : String :=
  routeLabel ("edge[" ++ phase ++ "," ++ parityText p ++ "," ++ toString i ++ "]") key

def lowerEdge (p : Bool) (key : String) (first : Bool) (i : Nat) : String :=
  routeLabel ("edge[lower," ++ parityText p ++ "," ++
    (if first then "first" else "middle") ++ "," ++ toString i ++ "]") key

def routePort (p : Bool) (key name : String) : String :=
  routeLabel (name ++ "[" ++ parityText p ++ "]") key

def lowerPort (p : Bool) (key : String) (first : Bool) : String :=
  routeLabel ("reset-lower[" ++ parityText p ++ "," ++
    (if first then "first" else "middle") ++ "]") key

def tailTiles (p : Bool) (key : String) (x : Int) : List (PhysicalTile 3 String) :=
  serialTiles (tailPoints x) (x,1,0)
    (drp ("reset-start[" ++ parityText p ++ "," ++ key ++ "]"))
    (routeEdge p key "tail") (xm, routePort p key "reset-tail-fork")

def tailFork (p : Bool) (key : String) : PhysicalTile 3 String := fun d =>
  if d = xp then some (routePort p key "reset-tail-fork")
  else if d = zm then some (lowerPort p key true)
  else if d = zp then some (routePort p key "reset-upper")
  else none

def lowerTiles (p : Bool) (key : String) (x : Int) (first : Bool) :
    List (PhysicalTile 3 String) :=
  serialTiles (lowerPoints x first) (x,8,5)
    (lowerPort p key first) (lowerEdge p key first)
    (xm, routePort p key "reset-west-in")

def westTiles (p : Bool) (key : String) (x : Int) : List (PhysicalTile 3 String) :=
  serialTiles (westPoints x) (x-1,8,5)
    (routePort p key "reset-west-in") (routeEdge p key "west")
    (xm, routePort p key "reset-arrive")

def middleFork (p : Bool) (key : String) : PhysicalTile 3 String := fun d =>
  if d = xp then some (routePort p key "reset-arrive")
  else if d = zm then some (lowerPort p key false)
  else if d = zp then some (routePort p key "reset-upper")
  else none

def portLabel : String :=
  "c43-r1-north[north17[base,lo[o,o:kQ6SER.HEAD,3]]]"

def oldLaunch (p : Bool) : String :=
  if p then "c43-r1-B0:north[north17[base,lo[e,e:kb372,3]]]"
  else "c43-r1-B0:north[north17[base,lo[o,o:kb372,3]]]"

def contLaunch (p : Bool) : String :=
  drp ("north[north17[base,lo[" ++ (if p then "e" else "o") ++ "," ++
    (if p then "e" else "o") ++ ":kDRP.c,3]]]")

def headTiles (p : Bool) (key launch : String) : List (PhysicalTile 3 String) :=
  serialTiles headPoints (-1,8,5) (routePort p key "reset-upper")
    (routeEdge p key "head") (zp, launch)

def routeTiles (p cont : Bool) (n : Fin 5) : List (PhysicalTile 3 String) :=
  let key := keyText cont
  let length := n.val + 1
  let xLast : Int := 32 * (length : Int) - 1
  let lower := (List.range length).reverse.flatMap fun j =>
    let x : Int := 32 * ((j + 1 : Nat) : Int) - 1
    lowerTiles p key x (j + 1 = length) ++ westTiles p key x ++
      [middleFork p key]
  tailTiles p key xLast ++ [tailFork p key] ++ lower ++
    headTiles p key (if cont then contLaunch p else oldLaunch p)

def routeBodyTiles (p cont : Bool) (n : Fin 5) : List (PhysicalTile 3 String) :=
  (routeTiles p cont n).dropLast

def headTile (p : Bool) (key launch : String) : PhysicalTile 3 String := fun d =>
  if d = zm then some (routeEdge p key "head" 49)
  else if d = zp then some launch else none

def oldHead (p : Bool) : PhysicalTile 3 String :=
  headTile p "DRP.PFX" (oldLaunch p)

def repairedHead : PhysicalTile 3 String :=
  headTile false "DRP.PFX" portLabel

def routeHead (p cont : Bool) : PhysicalTile 3 String :=
  headTile p (keyText cont) (if cont then contLaunch p else oldLaunch p)

abbrev StationParam := Bool × Bool

abbrev RouteParam := Bool × Bool × Fin 5

abbrev SourceRole :=
  ((Sigma fun s : StationParam => Fin (stationTiles s.1 s.2).length) ⊕
   (Sigma fun r : RouteParam => Fin (routeBodyTiles r.1 r.2.1 r.2.2).length)) ⊕
  (Bool × Bool)

def rawGen : SourceRole → PhysicalTile 3 String
  | .inl (.inl ⟨s, i⟩) => (stationTiles s.1 s.2)[i.val]'i.isLt
  | .inl (.inr ⟨r, i⟩) => (routeBodyTiles r.1 r.2.1 r.2.2)[i.val]'i.isLt
  | .inr (p, cont) => routeHead p cont

def rawFamily : Tile.Construction.Family.Family String where
  Index := SourceRole
  gen := rawGen

def keepRaw (i : SourceRole) : Prop :=
  rawGen i ≠ oldHead false ∧ rawGen i ≠ oldHead true

instance : DecidableEq (PhysicalTile 3 String) :=
  fun a b => Fintype.decidablePiFintype a b

instance : DecidablePred keepRaw := fun i => by
  unfold keepRaw
  infer_instance

/-- D1 retains every source role except the two retired B0 launch heads, then
adds the odd Q6SER-launch head as a separate semantic replacement role. -/
def base : Tile.Construction.Family.Family String :=
  (@Tile.Construction.Family.Family.restrict String rawFamily keepRaw
    (fun i => by
      unfold keepRaw
      infer_instance)).union (Tile.Construction.Family.Family.ofList [repairedHead])

def frame (j : Fin 4) : Tile.Construction.Family.Family String :=
    Tile.Construction.Frames.Frozen.family j base

end Tile.Construction.Labels.DRPString


