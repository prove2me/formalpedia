-- Prove2me | Definitions.hex_2e.hex_0b.Def_Tile_Construction_Passes_Fan_Orientation
-- name    : Tile_Construction_Passes_Fan_Orientation
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T20:22:25.070466+00:00
-- url     : https://prove2.me/theorems/2e0b4a35-118f-4d81-aede-caa0505ad0a4
-- title:
--   Tile.Construction.Passes.Fan.Orientation
-- statement:
--   FAN: a receiving direction for every typed label, and one input face per own tile.
--
--   Definition layer of module `Tile.Construction.Passes.Fan.Orientation` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Fan/Orientation.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_b3.hex_39.Def_Tile_Construction_Passes_Tdn_Route_grp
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
import Std.Data.String.ToNat

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.Orientation

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralGuide (Pt toward guidePoints sourcePoint)

open Tile.Construction.Passes.Fan.StructuralStore (tile2)

/-- Total point lookup. -/
def ptD (xs : List Pt) (k : Nat) : Pt := xs.getD k (0, 0, 0)

/-- The receiving face of serial edge `k` of the polyline `xs`: from point `k+1` back to `k`. -/
def edgeRecv (xs : List Pt) (k : Nat) : Direction 3 := toward (ptD xs (k + 1)) (ptD xs k)

/-- The excursion polyline of a station. -/
def excPts (s : State) (b : Bool) : List Pt :=
  Tile.Construction.Passes.Fan.StructuralExcursion.excursionPoints (output s b)

/-- Receiving faces of the north ports. -/
def recvNorth : NorthPort → Direction 3
  | .lo _ _ n => if n = 3 then zm else xm
  | .ln _ _ _ => xm
  | .bi _ _ => zp
  | .cp _ _ => xm
  | .branch _ _ b => if b then ym else yp
  | .q _ _ _ => xp
  | .d _ _ b => if b then ym else yp
  | .sa _ _ _ => xp
  | .store _ .saSa2 => xp
  | .store _ .saSb => zm
  | .store _ .sbSc => zm
  | .northPath _ _ => ym
  | .evenJog _ _ => xm
  | .evenDrop _ _ => zp
  | .oddRepair _ e => if e = 0 ∨ e = 4 then zp else xm
  | .returnPath tr i =>
      edgeRecv (Tile.Construction.Passes.Fan.StructuralReturn.returnPoints tr.parity tr.writtenBit)
          (i - 1)
  | .bridge _ n _ => if n.val = 0 then ym else yp

/-- **The receiving face of every typed FAN label.** -/
def recv : Label → Direction 3
  | .north g => recvNorth g
  | .guide _ _ .entrance => xm
  | .guide _ _ (.edge j) => edgeRecv guidePoints (j.val + 1)
  | .guide _ _ .fork => xm
  | .excursion _ _ _ .entrance => zp
  | .excursion _ s b (.edge i) => edgeRecv (excPts s b) i
  | .excursion _ _ _ .exit => zm
  | .resetStart _ _ => ym
  | .west _ _ => xp
  | .route _ (.tailEdge k) => edgeRecv (Tile.Construction.Passes.Fan.Route.tailPoints 31) k
  | .route _ .tailFork => xp
  | .route _ (.lowerStart _) => zp
  | .route _ .upperStart => zm
  | .route _ (.lowerEdge first k) => edgeRecv (Tile.Construction.Passes.Fan.Route.lowerPoints first
                                      31) k
  | .route _ (.headEdge k) => edgeRecv (Tile.Construction.Passes.Fan.Route.headPoints (-1)) k
  | .gateWire _ _ => zm
  | .bfLaunch _ => zm
  | .bfReaderStart _ => xm

/-- `t` receives on `d0` and sends on every other nonblank face. -/
def Oriented (t : PhysicalTile 3 Label) (d0 : Direction 3) : Prop :=
  (∃ g, t d0 = some g ∧ recv g = d0) ∧
    ∀ d g, d ≠ d0 → t d = some g → d = (recv g).opposite

/-- Three-face tiles: one receiving face, two sending faces. -/
def tile3 (d₁ : Direction 3) (g₁ : Label) (d₂ : Direction 3) (g₂ : Label)
    (d₃ : Direction 3) (g₃ : Label) : PhysicalTile 3 Label := fun e =>
  if e = d₁ then some g₁ else if e = d₂ then some g₂ else if e = d₃ then some g₃ else none

/-- Consecutive points of `xs` are one unit apart in a way `toward` reverses. -/
def antiB (xs : List Pt) : Bool :=
  (List.range (xs.length - 1)).all fun i =>
    decide (toward (ptD xs i) (ptD xs (i + 1)) = (toward (ptD xs (i + 1)) (ptD xs i)).opposite)

open Tile.Construction.Passes.Fan.Route (serialTile point prior tailPoints lowerPoints headPoints headTile forkBay tailForkTile middleForkTile)

/-- At a fork bay of the head, the receiving face is not `+z`. -/
def headBayB : Bool :=
  (List.range (headPoints (-1)).length).all fun i =>
    match forkBay (-1) (ptD (headPoints (-1)) i) with
    | some _ => decide (toward (ptD (headPoints (-1)) i)
        (if i = 0 then (-1, 8, 5) else ptD (headPoints (-1)) (i - 1)) ≠ zp)
    | none => true

open Tile.Construction.Passes.Fan.StructuralRouteRoles (Role roleTile)

section Station

open Tile.Construction.Passes.Fan.StructuralReader (readerTile readerPiece)

open Tile.Construction.Passes.Fan.StructuralGuide (guideTile guidePiece thisPoint prevPoint nextPoint)

open Tile.Construction.Passes.Fan.Station

/-- The guide geometry: every guide tile receives its incoming port and sends its outgoing one. -/
def guideB : Bool :=
  (List.finRange 63).all fun i =>
    decide (toward (thisPoint i) (prevPoint i) = recv (.guide false .dead
        (Tile.Construction.Passes.Fan.StructuralGuide.incoming i))) &&
    decide (toward (thisPoint i) (nextPoint i) =
      (recv (.guide false .dead (Tile.Construction.Passes.Fan.StructuralGuide.outgoing
          i))).opposite)

/-- The receiving face of an excursion port of the written triple `w`. -/
def recvExc (w : Output) : ExcursionPort → Direction 3
  | .entrance => zp
  | .edge i => edgeRecv (Tile.Construction.Passes.Fan.StructuralExcursion.excursionPoints w) i
  | .exit => zm

open Tile.Construction.Passes.Fan.StructuralExcursion (excursionPoints excursionPoint excursionTile
  excursionPiece) in
/-- The excursion geometry, for each of the eight written triples. -/
def excB (w : Output) : Bool :=
  (List.finRange (excursionPoints w).length).all fun i =>
    decide
        (toward (excursionPoint w i) (Tile.Construction.Passes.Fan.StructuralExcursion.predecessor w
        i) =
      recvExc w (Tile.Construction.Passes.Fan.StructuralExcursion.incoming i)) &&
    decide (toward (excursionPoint w i) (Tile.Construction.Passes.Fan.StructuralExcursion.successor
        w i) =
      (recvExc w (Tile.Construction.Passes.Fan.StructuralExcursion.outgoing w i)).opposite)

open Tile.Construction.Passes.Fan.StructuralStore (storeX sourceStoreY sourceStartY northRunCount rawStorePiece startTile startSecondTile bridgeStartTile northCornerTile northRunTile evenTerminal oddTerminal transitionOf)

open Tile.Construction.Passes.Fan.StructuralReturn (returnPoints returnPoint returnTile)

/-- The return geometry, for each parity and written bit. -/
def retB (p : Parity) (w : Bool) : Bool :=
  (List.finRange (returnPoints p w).length).all fun i =>
    decide
        (i.val ≠ 0 →
        toward (returnPoint p w i) (Tile.Construction.Passes.Fan.StructuralReturn.predecessor p w
        i) =
      edgeRecv (returnPoints p w) (i.val - 1)) &&
    decide
        (i.val = 0 →
        toward (returnPoint p w i) (Tile.Construction.Passes.Fan.StructuralReturn.predecessor p w
        i) = xm) &&
    decide (toward (returnPoint p w i) (Tile.Construction.Passes.Fan.StructuralReturn.successor p w
        i) =
      (if i.val + 1 < (returnPoints p w).length then edgeRecv (returnPoints p w) i.val
        else xm).opposite) &&
    decide (crossesDown p w i = true →
      toward (returnPoint p w i) (Tile.Construction.Passes.Fan.StructuralReturn.predecessor p w i) ≠
          ym) &&
    decide (crossesIn p w i = true → i.val ≠ 0 ∧
      toward (returnPoint p w i) (Tile.Construction.Passes.Fan.StructuralReturn.predecessor p w i) =
          yp)

end Station

/-- The input face of a typed FAN tile: its receiving face. -/
noncomputable def input (t : PhysicalTile 3 Label) : Direction 3 := by
  classical
  exact if h : ∃ d0, Oriented t d0 then Classical.choose h else zm

end Tile.Construction.Passes.Fan.Orientation


