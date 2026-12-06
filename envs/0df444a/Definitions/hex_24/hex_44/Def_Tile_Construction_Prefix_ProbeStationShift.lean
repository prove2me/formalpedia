-- Prove2me | Definitions.hex_24.hex_44.Def_Tile_Construction_Prefix_ProbeStationShift
-- name    : Tile_Construction_Prefix_ProbeStationShift
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T20:28:27.016489+00:00
-- url     : https://prove2.me/theorems/244493bb-f2f0-47f8-90bc-190f2a87bf79
-- title:
--   Tile.Construction.Prefix.ProbeStationShift
-- statement:
--   North17 lift of a PROBE6 native bit station.
--
--   Definition layer of module `Tile.Construction.Prefix.ProbeStationShift` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/ProbeStationShift.lean

import Definitions.hex_8d.hex_a1.Def_Tile_Construction_Prefix_ProbeGuide_grp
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
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeStationShift

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.ProbeState

open Tile.Construction.Prefix.ProbeReader

open Tile.Construction.Prefix.ProbeStore

open Tile.Construction.Prefix.ProbeNativeReturn

def northShift (y : Int) (q : Position 3) : Position 3 :=
  pos (q 0) (q 1 + if y ≤ q 1 then 1 else 0) (q 2)

def storeBridge (p : Parity) (s : State) (b : Bool) :
    Position 3 × PhysicalTile 3 Label :=
  let tr := transition p s b
  let y := sourceStoreY (step s b).1
  (pos (storeX p) y 2,
   tile2 ym (.north (.bridge tr 0 false)) yp (.north (.bridge tr 0 true)))

def shiftedStoreTile (p : Parity) (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) : PhysicalTile 3 Label :=
  let tr := transition p s b
  let y := sourceStoreY (step s b).1
  fun e =>
    if q = pos (storeX p) (y - 1) 2 ∧ e = yp then
      some (.north (.bridge tr 0 false))
    else if q = pos (storeX p) y 2 ∧ e = ym then
      some (.north (.bridge tr 0 true))
    else t e

def shiftedStorePiece (p : Parity) (s : State) (b : Bool) :
    List (Position 3 × PhysicalTile 3 Label) :=
  let y := sourceStoreY (step s b).1
  (rawStorePiece p s b).flatMap fun (q, t) =>
    let translated := (northShift y q, shiftedStoreTile p s b q t)
    if q = pos (storeX p) y 2 then [storeBridge p s b, translated]
    else [translated]

def returnBridge (p : Parity) (s : State) (b : Bool) :
    Position 3 × PhysicalTile 3 Label :=
  let tr := transition p s b
  let y := sourceStoreY (step s b).1
  let x : Int := if p then 5 else 3
  (pos x y 3,
   tile2 yp (.north (.bridge tr 1 false)) ym (.north (.bridge tr 1 true)))

def crossesDown (p : Parity) (w : Bool)
    (i : Fin (returnPoints p w).length) : Bool :=
  let here := returnPoint p w i
  let next := successor p w i
  decide (here.2.1 = sourceStoreY w ∧ next.2.1 = sourceStoreY w - 1)

def crossesIn (p : Parity) (w : Bool)
    (i : Fin (returnPoints p w).length) : Bool :=
  let here := returnPoint p w i
  let prev := predecessor p w i
  decide (here.2.1 = sourceStoreY w - 1 ∧ prev.2.1 = sourceStoreY w)

def shiftedReturnTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (step s b).1).length) : PhysicalTile 3 Label :=
  let w := (step s b).1
  let tr := transition p s b
  let original := returnTile p s b i
  fun e =>
    if crossesDown p w i ∧ e = ym then
      some (.north (.bridge tr 1 false))
    else if crossesIn p w i ∧ e = yp then
      some (.north (.bridge tr 1 true))
    else original e

def shiftedReturnPiece (p : Parity) (s : State) (b : Bool) :
    List (Position 3 × PhysicalTile 3 Label) :=
  let w := (step s b).1
  let y := sourceStoreY w
  (List.finRange (returnPoints p w).length).flatMap fun i =>
    let q := returnPoint p w i
    let translated := (northShift y (pos q.1 q.2.1 q.2.2), shiftedReturnTile p s b i)
    if crossesDown p w i then [translated, returnBridge p s b]
    else [translated]

def shiftedLoTail (p : Parity) (s : State) (b : Bool) :
    List (Position 3 × PhysicalTile 3 Label) :=
  let y := sourceStoreY (step s b).1
  (if p then oddLoTail p s b else evenLoTail p s b).map fun (q, t) =>
    (northShift y q, t)

end Tile.Construction.Prefix.ProbeStationShift


