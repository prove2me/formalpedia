-- Prove2me | Definitions.hex_b0.hex_8a.Def_Tile_Construction_Passes_Tdn_Station
-- name    : Tile_Construction_Passes_Tdn_Station
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T20:07:42.99081+00:00
-- url     : https://prove2.me/theorems/b08afd55-c7fc-4ca8-8456-1bf4a66575dc
-- title:
--   Tile.Construction.Passes.Tdn.Station
-- statement:
--   TDN copy-station labels instantiated on the shared north17 and outer-shear.
--
--   Definition layer of module `Tile.Construction.Passes.Tdn.Station` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Tdn/Station.lean

import Definitions.hex_54.hex_93.Def_Tile_Construction_Passes_Tdm_North
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation
import Mathlib.Tactic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdn.Station

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Tdn.Core

open Tile.Construction.Family.F0Tdm (withFace)

open Tile.Construction.Passes.Tdm.North (Move point tile2 tile3 sourceStartY sourceStoreY storeX northRunCount returnPoints toward northShift)

/-- The seven-link outer-shear bridge uses TDN's private owner label. -/
def shearBridgeTile (crossed : String) (k : Nat)
    (incoming outgoing : Direction 3) : PhysicalTile 3 String :=
  tile2 incoming (shearSpelling crossed k) outgoing (shearSpelling crossed (k + 1))

def transitionFields (j : Pass) (p : Parity) (b : Bool) : List String :=
  [parityName p, stateName j p, bitName b, bitName b, stateName j p]

/-- `row.lab` for one raw R1 label. -/
def rawLab (family : String) (fields : List String) : String :=
  family ++ "[" ++ String.intercalate "," fields ++ "]"

/-- `north17` base wrapping and R1 private wrapping, without a mode suffix. -/
def baseLab (family : String) (fields : List String) : String :=
  northBase (rawLab family fields)

def localLab (j : Pass) (p : Parity)
    (family : String) (fields : List String) : String :=
  baseLab family (parityName p :: stateName j p :: fields)

def transitionLab (j : Pass) (p : Parity) (b : Bool)
    (family : String) (fields : List String) : String :=
  baseLab family (transitionFields j p b ++ fields)

/-- The two inserted crossings have separate `in` and `out` source glues. -/
def bridgeLab (j : Pass) (p : Parity) (b : Bool)
    (number : Fin 2) (outgoing : Bool) : String :=
  ("c43-r1-north[north17[bridge," ++
    String.intercalate "," (transitionFields j p b) ++ "," ++
    toString number.val ++ "," ++ (if outgoing then "out" else "in") ++ "]]")

def sa (j : Pass) (p : Parity) (b : Bool) : String :=
  localLab j p "sa" [bitName b]

/-- The eight reader cells, in the source's causal order. -/
def reader (j : Pass) (p : Parity) (b : Bool) : List Move :=
  let ln (k : Nat) := localLab j p "ln" [toString k]
  let bi := localLab j p "bi" []
  let cp := localLab j p "cp" []
  let branch (v : Bool) := localLab j p "branch" [bitName v]
  let q (v : Bool) := localLab j p "q" [bitName v]
  let d (v : Bool) := localLab j p "d" [bitName v]
  [(pos (-1) 1 1, tile2 zm (lo j p 3) xp (ln 0)),
   (pos 0 1 1, tile2 xm (ln 0) xp (ln 1)),
   (pos 1 1 1, tile2 xm (ln 1) zm bi),
   (pos 1 1 0, tile2 zp bi xp cp),
   (pos 2 1 0, tile3 xm cp ym (branch false) yp (branch true))] ++
  if b then
    [(pos 2 2 0, tile2 ym (branch true) xm (q true)),
     (pos 1 2 0, tile2 xp (q true) yp (d true)),
     (pos 1 3 0, tile2 ym (d true) xm (sa j p b))]
  else
    [(pos 2 0 0, tile2 yp (branch false) xm (q false)),
     (pos 1 0 0, tile2 xp (q false) ym (d false)),
     (pos 1 (-1) 0, tile2 yp (d false) xm (sa j p b))]

def store (j : Pass) (p : Parity) (b : Bool) : List Move :=
  let ys := sourceStartY b
  let y := sourceStoreY b
  let x := storeX p
  let st (edge : String) := transitionLab j p b "store" [edge]
  let np (k : Nat) := transitionLab j p b "np" [toString k]
  let ej (k : Nat) := transitionLab j p b "even-jog" [toString k]
  let ed (k : Nat) := transitionLab j p b "even-drop" [toString k]
  let od (k : Nat) := transitionLab j p b "odd-repair" [toString k]
  let ret (k : Nat) := transitionLab j p b "return" [toString k]
  let start := if p then
    [(pos 0 ys 0, tile2 xp (sa j p b) xm (st "sa-sa2")),
     (pos (-1) ys 0, tile2 xp (st "sa-sa2") zp (st "sa-sb"))]
    else [(pos 0 ys 0, tile2 xp (sa j p b) zp (st "sa-sb"))]
  let middle :=
    [(pos x ys 1, tile2 zm (st "sa-sb") zp (st "sb-sc")),
     (pos x ys 2, tile2 zm (st "sb-sc") yp (np 0))] ++
    (List.range (northRunCount b)).map (fun (k : Nat) =>
      (pos x (ys + 1 + (k : Int)) 2, tile2 ym (np k) yp (np (k + 1))))
  let k := northRunCount b
  let finish := if p then
    [(pos (-1) y 2, tile2 ym (np k) zm (od 0)),
     (pos (-1) y 1, tile2 zp (od 0) xp (od 1)),
     (pos 0 y 1, tile2 xm (od 1) xp (od 2)),
     (pos 1 y 1, tile2 xm (od 2) xp (od 3)),
     (pos 2 y 1, tile2 xm (od 3) zm (od 4)),
     (pos 2 y 0, tile2 zp (od 4) xp (ret 0))]
    else
    [(pos 0 y 2, tile2 ym (np k) xp (ej 0)),
     (pos 1 y 2, tile2 xm (ej 0) xp (ej 1)),
     (pos 2 y 2, tile2 xm (ej 1) zm (ed 0)),
     (pos 2 y 1, tile2 zp (ed 0) zm (ed 1)),
     (pos 2 y 0, tile2 zp (ed 1) xp (ret 0))]
  start ++ middle ++ finish

def returnTile (j : Pass) (p : Parity) (b : Bool)
    (i : Fin (returnPoints p b).length) : PhysicalTile 3 String :=
  let points := returnPoints p b
  let here := points[i.val]'i.isLt
  let prev := if i.val = 0 then (2, sourceStoreY b, 0)
    else (returnPoints p b)[i.val - 1]'(by omega)
  let next := if h : i.val + 1 < points.length then
      points[i.val + 1]'h
    else if p then (7,1,0) else (5,1,0)
  let input := transitionLab j p b "return" [toString i.val]
  let output := if i.val + 1 < points.length then
      transitionLab j p b "return" [toString (i.val + 1)]
    else lo j p 0
  tile2 (toward here prev) input (toward here next) output

def returning (j : Pass) (p : Parity) (b : Bool) : List Move :=
  (List.finRange (returnPoints p b).length).map fun i =>
    (point ((returnPoints p b)[i.val]'i.isLt), returnTile j p b i)

def loTail (j : Pass) (p : Parity) : List Move :=
  if p then
    [(pos 7 1 0, tile2 xm (lo j p 0) zp (lo j p 3))]
  else
    [(pos 5 1 0, tile2 xm (lo j p 0) xp (lo j p 1)),
     (pos 6 1 0, tile2 xm (lo j p 1) xp (lo j p 2)),
     (pos 7 1 0, tile2 xm (lo j p 2) zp (lo j p 3))]

def rawNative (j : Pass) (p : Parity) (b : Bool) : List Move :=
  reader j p b ++ store j p b ++ returning j p b ++ loTail j p

/-- The source `LO3` edit removes its old `zp` and exposes the guide entrance
on `xp` after the north17 path has been constructed. -/
def patchLo3 (j : Pass) (p : Parity)
    (q : Position 3) (t : PhysicalTile 3 String) : PhysicalTile 3 String :=
  if q = pos 7 1 0 then
    withFace (withFace t zp none) xp
      (some (guideIn j p))
  else t

def bridge0 (j : Pass) (p : Parity) (b : Bool) : Move :=
  (pos (storeX p) (sourceStoreY b) 2,
    tile2 ym (bridgeLab j p b ⟨0,by decide⟩ false)
      yp (bridgeLab j p b ⟨0,by decide⟩ true))

def bridge1 (j : Pass) (p : Parity) (b : Bool) : Move :=
  (pos (if p then 5 else 3) (sourceStoreY b) 3,
    tile2 yp (bridgeLab j p b ⟨1,by decide⟩ false)
      ym (bridgeLab j p b ⟨1,by decide⟩ true))

/-- Source `pitch17_path` on the copy transition, with both cut bridges and
the `private_native` LO3 guide patch. -/
def nativeStation (j : Pass) (p : Parity) (b : Bool) : List Move :=
  let y := sourceStoreY b
  let x₀ := storeX p
  let x₁ := if p then 5 else 3
  (rawNative j p b).flatMap fun (q,t) =>
    let patched :=
      if q = pos x₀ (y - 1) 2 then
        withFace t yp (some (bridgeLab j p b ⟨0,by decide⟩ false))
      else if q = pos x₀ y 2 then
        withFace t ym (some (bridgeLab j p b ⟨0,by decide⟩ true))
      else if q = pos x₁ y 3 then
        withFace t ym (some (bridgeLab j p b ⟨1,by decide⟩ false))
      else if q = pos x₁ (y - 1) 3 then
        withFace t yp (some (bridgeLab j p b ⟨1,by decide⟩ true))
      else t
    let translated := (northShift y q, patchLo3 j p q patched)
    if q = pos x₀ y 2 then [bridge0 j p b, translated]
    else if q = pos x₁ y 3 then [translated, bridge1 j p b]
    else [translated]

def northCrossed (j : Pass) (p : Parity) (b : Bool) : String :=
  transitionLab j p b "np" [toString (if b then 9 else 13)]

def returnCrossed (j : Pass) (p : Parity) (b : Bool) : String :=
  transitionLab j p b "return"
    [toString (9 + (if p then 4 else 0) + (if b then 2 else 0))]

def outerShift (q : Position 3) : Position 3 :=
  pos (q 0) (q 1) (q 2 + if 13 ≤ q 1 then (-7 : Int) else 0)

def northBefore (p : Parity) : Position 3 := pos (storeX p) 12 2

def northAfter (p : Parity) : Position 3 := pos (storeX p) 13 2

def returnX (p : Parity) : Int := if p then 5 else 3

def returnBefore (p : Parity) : Position 3 := pos (returnX p) 13 3

def returnAfter (p : Parity) : Position 3 := pos (returnX p) 12 3

/-- Transform one already-north17-patched station move.  Only the four
outer-cut endpoints change faces; every upper endpoint also moves by -7 in
z. -/
def outerBaseMove (j : Pass) (p : Parity) (b : Bool)
    (m : Move) : Move :=
  let q := m.1
  let t := m.2
  let changed :=
    if q = northBefore p then
      withFace t yp (some (shearSpelling (northCrossed j p b) 0))
    else if q = northAfter p then
      withFace (withFace t ym none) zp
        (some (shearSpelling (northCrossed j p b) 7))
    else if q = returnBefore p then
      withFace t ym (some (shearSpelling (returnCrossed j p b) 0))
    else if q = returnAfter p then
      withFace (withFace t yp none) zm
        (some (shearSpelling (returnCrossed j p b) 7))
    else t
  (outerShift q, changed)

def outerBaseMoves (j : Pass) (p : Parity) (b : Bool) : List Move :=
  (nativeStation j p b).map (outerBaseMove j p b)

abbrev BaseParam := (Pass × Parity) × Bool

abbrev BaseIndex := Σ q : BaseParam,
  Fin (outerBaseMoves q.1.1 q.1.2 q.2).length

/-- Every nonbridge physical type of the positioned station after the outer
shear endpoint edits. -/
def stationBaseFamily : Tile.Construction.Family.Family String where
  Index := BaseIndex
  fintype := inferInstance
  gen q :=
    (outerBaseMoves q.1.1.1 q.1.1.2 q.1.2)[q.2.val]'q.2.isLt |>.2

set_option backward.isDefEq.respectTransparency false in
inductive Crossing where
  | north
  | returning
  deriving DecidableEq, Fintype

def crossed (j : Pass) (p : Parity) (b : Bool) :
    Crossing → String
  | .north => northCrossed j p b
  | .returning => returnCrossed j p b

/-- Seven exact bridge types for either station crossing. -/
def bridgeTile (j : Pass) (p : Parity) (b : Bool)
    (c : Crossing) (k : Fin 7) : PhysicalTile 3 String :=
  match c with
  | .north =>
      if k.val = 0 then shearBridgeTile (crossed j p b c) 0 ym zm
      else shearBridgeTile (crossed j p b c) k.val zp zm
  | .returning =>
      if k.val = 0 then shearBridgeTile (crossed j p b c) 0 yp zp
      else shearBridgeTile (crossed j p b c) k.val zm zp

abbrev BridgeIndex := BaseParam × Crossing × Fin 7

def stationBridgeFamily : Tile.Construction.Family.Family String where
  Index := BridgeIndex
  fintype := inferInstance
  gen q := bridgeTile q.1.1.1 q.1.1.2 q.1.2 q.2.1 q.2.2

/-- The complete physical-type image of source-native stations after the
outer shear, including both Fin-7 bridge chains. -/
def shearedStationFamily : Tile.Construction.Family.Family String :=
  Tile.Construction.Family.Family.union stationBaseFamily stationBridgeFamily

end Tile.Construction.Passes.Tdn.Station


