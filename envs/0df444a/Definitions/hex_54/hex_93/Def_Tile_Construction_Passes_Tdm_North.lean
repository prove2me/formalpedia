-- Prove2me | Definitions.hex_54.hex_93.Def_Tile_Construction_Passes_Tdm_North
-- name    : Tile_Construction_Passes_Tdm_North
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T20:03:57.543052+00:00
-- url     : https://prove2.me/theorems/5493919b-abd6-412a-bfc6-bf8c3acd22f6
-- title:
--   Tile.Construction.Passes.Tdm.North
-- statement:
--   The source-native TDM station from `c3_row_repair.cell`,.
--
--   Definition layer of module `Tile.Construction.Passes.Tdm.North` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Tdm/North.lean

import Definitions.hex_a6.hex_47.Def_Tile_Construction_Family_F0Tdm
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
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.North

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Tdm.Core

open Tile.Construction.Family.F0Tdm

abbrev Pt := Int × Int × Int

abbrev Move := Position 3 × PhysicalTile 3 String

def point (q : Pt) : Position 3 := pos q.1 q.2.1 q.2.2

def tile2 (d₁ : Direction 3) (g₁ : String)
    (d₂ : Direction 3) (g₂ : String) : PhysicalTile 3 String := fun d =>
  if d = d₁ then some g₁ else if d = d₂ then some g₂ else none

def tile3 (d₁ : Direction 3) (g₁ : String)
    (d₂ : Direction 3) (g₂ : String)
    (d₃ : Direction 3) (g₃ : String) : PhysicalTile 3 String := fun d =>
  if d = d₁ then some g₁
  else if d = d₂ then some g₂
  else if d = d₃ then some g₃ else none

def bitName (b : Bool) : String := if b then "1" else "0"

/-- `state_name(pi, "TDM.j")` in the R1 source. -/
def stateName (j : Pass) (p : Parity) : String :=
  parityName p ++ ":k" ++ passName j

def transitionFields (j : Pass) (p : Parity) (b : Bool) : List String :=
  [parityName p, stateName j p, bitName b, bitName b, stateName j p]

/-- `row.lab` for one raw R1 label. -/
def rawLab (family : String) (fields : List String) : String :=
  family ++ "[" ++ String.intercalate "," fields ++ "]"

/-- `north17` base wrapping, R1 private wrapping, and the TDM mode suffix. -/
def baseLab (μ : Mode) (family : String) (fields : List String) : String :=
  modeSpell μ ("c43-r1-north[north17[base," ++ rawLab family fields ++ "]]")

def localLab (j : Pass) (μ : Mode) (p : Parity)
    (family : String) (fields : List String) : String :=
  baseLab μ family (parityName p :: stateName j p :: fields)

def transitionLab (j : Pass) (μ : Mode) (p : Parity) (b : Bool)
    (family : String) (fields : List String) : String :=
  baseLab μ family (transitionFields j p b ++ fields)

/-- The two inserted crossings have separate `in` and `out` source glues. -/
def bridgeLab (j : Pass) (μ : Mode) (p : Parity) (b : Bool)
    (number : Fin 2) (outgoing : Bool) : String :=
  modeSpell μ ("c43-r1-north[north17[bridge," ++
    String.intercalate "," (transitionFields j p b) ++ "," ++
    toString number.val ++ "," ++ (if outgoing then "out" else "in") ++ "]]")

def lo (j : Pass) (μ : Mode) (p : Parity) (k : Nat) : String :=
  localLab j μ p "lo" [toString k]

def sa (j : Pass) (μ : Mode) (p : Parity) (b : Bool) : String :=
  localLab j μ p "sa" [bitName b]

/-- The eight reader cells, in the source's causal order. -/
def reader (j : Pass) (μ : Mode) (p : Parity) (b : Bool) : List Move :=
  let ln (k : Nat) := localLab j μ p "ln" [toString k]
  let bi := localLab j μ p "bi" []
  let cp := localLab j μ p "cp" []
  let branch (v : Bool) := localLab j μ p "branch" [bitName v]
  let q (v : Bool) := localLab j μ p "q" [bitName v]
  let d (v : Bool) := localLab j μ p "d" [bitName v]
  [(pos (-1) 1 1, tile2 zm (lo j μ p 3) xp (ln 0)),
   (pos 0 1 1, tile2 xm (ln 0) xp (ln 1)),
   (pos 1 1 1, tile2 xm (ln 1) zm bi),
   (pos 1 1 0, tile2 zp bi xp cp),
   (pos 2 1 0, tile3 xm cp ym (branch false) yp (branch true))] ++
  if b then
    [(pos 2 2 0, tile2 ym (branch true) xm (q true)),
     (pos 1 2 0, tile2 xp (q true) yp (d true)),
     (pos 1 3 0, tile2 ym (d true) xm (sa j μ p b))]
  else
    [(pos 2 0 0, tile2 yp (branch false) xm (q false)),
     (pos 1 0 0, tile2 xp (q false) ym (d false)),
     (pos 1 (-1) 0, tile2 yp (d false) xm (sa j μ p b))]

def sourceStartY (b : Bool) : Int := if b then 3 else -1

def sourceStoreY (b : Bool) : Int := if b then 16 else 18

def storeX (p : Parity) : Int := if p then -1 else 0

def northRunCount (b : Bool) : Nat := if b then 12 else 18

def store (j : Pass) (μ : Mode) (p : Parity) (b : Bool) : List Move :=
  let ys := sourceStartY b
  let y := sourceStoreY b
  let x := storeX p
  let st (edge : String) := transitionLab j μ p b "store" [edge]
  let np (k : Nat) := transitionLab j μ p b "np" [toString k]
  let ej (k : Nat) := transitionLab j μ p b "even-jog" [toString k]
  let ed (k : Nat) := transitionLab j μ p b "even-drop" [toString k]
  let od (k : Nat) := transitionLab j μ p b "odd-repair" [toString k]
  let ret (k : Nat) := transitionLab j μ p b "return" [toString k]
  let start := if p then
    [(pos 0 ys 0, tile2 xp (sa j μ p b) xm (st "sa-sa2")),
     (pos (-1) ys 0, tile2 xp (st "sa-sa2") zp (st "sa-sb"))]
    else [(pos 0 ys 0, tile2 xp (sa j μ p b) zp (st "sa-sb"))]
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

/-- The positions RA through M. The last outgoing label is the successor
state's shared `lo[0]`, not another return-private glue. -/
def returnPoints (p : Parity) (b : Bool) : List Pt :=
  let y := sourceStoreY b
  if p then
    [(3,y,0), (4,y,0), (4,y,1), (4,y,2), (4,y,3)] ++
      (List.range (19 - y).toNat).map (fun k => (4, y + 1 + (k : Int), 3)) ++
      [(5,19,3)] ++
      (List.range 18).map (fun k => (5, 18 - (k : Int), 3)) ++
      [(5,1,2), (5,1,1), (5,1,0), (6,1,0)]
  else
    (if b then [(3,y,0), (3,17,0), (3,18,0)] else [(3,y,0)]) ++
      [(3,18,1), (3,18,2), (3,18,3)] ++
      (List.range 17).map (fun k => (3, 17 - (k : Int), 3)) ++
      [(3,1,2), (3,1,1), (3,1,0), (4,1,0)]

def toward (a c : Pt) : Direction 3 :=
  if c.1 = a.1 + 1 then xp else
  if c.1 = a.1 - 1 then xm else
  if c.2.1 = a.2.1 + 1 then yp else
  if c.2.1 = a.2.1 - 1 then ym else
  if c.2.2 = a.2.2 + 1 then zp else zm

def returnTile (j : Pass) (μ : Mode) (p : Parity) (b : Bool)
    (i : Fin (returnPoints p b).length) : PhysicalTile 3 String :=
  let points := returnPoints p b
  let here := points[i.val]'i.isLt
  let prev := if i.val = 0 then (2, sourceStoreY b, 0)
    else (returnPoints p b)[i.val - 1]'(by omega)
  let next := if h : i.val + 1 < points.length then
      points[i.val + 1]'h
    else if p then (7,1,0) else (5,1,0)
  let input := transitionLab j μ p b "return" [toString i.val]
  let output := if i.val + 1 < points.length then
      transitionLab j μ p b "return" [toString (i.val + 1)]
    else lo j μ p 0
  tile2 (toward here prev) input (toward here next) output

def returning (j : Pass) (μ : Mode) (p : Parity) (b : Bool) : List Move :=
  (List.finRange (returnPoints p b).length).map fun i =>
    (point ((returnPoints p b)[i.val]'i.isLt), returnTile j μ p b i)

def loTail (j : Pass) (μ : Mode) (p : Parity) : List Move :=
  if p then
    [(pos 7 1 0, tile2 xm (lo j μ p 0) zp (lo j μ p 3))]
  else
    [(pos 5 1 0, tile2 xm (lo j μ p 0) xp (lo j μ p 1)),
     (pos 6 1 0, tile2 xm (lo j μ p 1) xp (lo j μ p 2)),
     (pos 7 1 0, tile2 xm (lo j μ p 2) zp (lo j μ p 3))]

def rawNative (j : Pass) (μ : Mode) (p : Parity) (b : Bool) : List Move :=
  reader j μ p b ++ store j μ p b ++ returning j μ p b ++ loTail j μ p

def northShift (y : Int) (q : Position 3) : Position 3 :=
  pos (q 0) (q 1 + if y ≤ q 1 then 1 else 0) (q 2)

/-- The source `LO3` edit removes its old `zp` and exposes the guide entrance
on `xp` after the north17 path has been constructed. -/
def patchLo3 (j : Pass) (μ : Mode) (p : Parity)
    (q : Position 3) (t : PhysicalTile 3 String) : PhysicalTile 3 String :=
  if q = pos 7 1 0 then
    withFace (withFace t zp none) xp
      (some (modeSpell μ (guidePortSpell j p .entrance)))
  else t

def bridge0 (j : Pass) (μ : Mode) (p : Parity) (b : Bool) : Move :=
  (pos (storeX p) (sourceStoreY b) 2,
    tile2 ym (bridgeLab j μ p b ⟨0,by decide⟩ false)
      yp (bridgeLab j μ p b ⟨0,by decide⟩ true))

def bridge1 (j : Pass) (μ : Mode) (p : Parity) (b : Bool) : Move :=
  (pos (if p then 5 else 3) (sourceStoreY b) 3,
    tile2 yp (bridgeLab j μ p b ⟨1,by decide⟩ false)
      ym (bridgeLab j μ p b ⟨1,by decide⟩ true))

/-- Source `pitch17_path` on the copy transition, with both cut bridges and
the `private_native` LO3 guide patch. -/
def nativeStation (j : Pass) (μ : Mode) (p : Parity) (b : Bool) : List Move :=
  let y := sourceStoreY b
  let x₀ := storeX p
  let x₁ := if p then 5 else 3
  (rawNative j μ p b).flatMap fun (q,t) =>
    let patched :=
      if q = pos x₀ (y - 1) 2 then
        withFace t yp (some (bridgeLab j μ p b ⟨0,by decide⟩ false))
      else if q = pos x₀ y 2 then
        withFace t ym (some (bridgeLab j μ p b ⟨0,by decide⟩ true))
      else if q = pos x₁ y 3 then
        withFace t ym (some (bridgeLab j μ p b ⟨1,by decide⟩ false))
      else if q = pos x₁ (y - 1) 3 then
        withFace t yp (some (bridgeLab j μ p b ⟨1,by decide⟩ true))
      else t
    let translated := (northShift y q, patchLo3 j μ p q patched)
    if q = pos x₀ y 2 then [bridge0 j μ p b, translated]
    else if q = pos x₁ y 3 then [translated, bridge1 j μ p b]
    else [translated]

end Tile.Construction.Passes.Tdm.North


