-- Prove2me | Definitions.hex_43.hex_cb.Def_Tile_Construction_Probe_StationFaces
-- name    : Tile_Construction_Probe_StationFaces
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-24T15:07:51.350813+00:00
-- url     : https://prove2.me/theorems/43cbd992-af8f-4e2e-b640-bd1578adc7db
-- title:
--   Tile.Construction.Probe.StationFaces
-- statement:
--   Typed PROBE station roles: one designated input, every other face an output.
--
--   Definition layer of module `Tile.Construction.Probe.StationFaces` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Probe/StationFaces.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_22.hex_76.Def_Tile_Construction_Probe_TailRouteProbeDecoder
import Init.Data.Repr
import Init.Data.String.Bootstrap
import Init.Data.String.Defs
import Init.Prelude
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

namespace Tile.Construction.Probe.StationFaces

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.ProbeTailRouteProbeGeom

open Tile.Construction.Probe.TailRouteProbeDecoder

open Tile.Construction.Prefix.ProbeState (State step)

open Tile.Construction.Prefix.ProbeReader (Parity Label NorthPort GuidePort Transition transition rawTile readerPiece readerPos)

open Tile.Construction.Prefix.ProbeStore (tile2 startTile startSecondTile bridgeStartTile northCornerTile northRunTile northRunCount sourceStartY sourceStoreY storeX evenTerminal oddTerminal rawStorePiece)

open Tile.Construction.Prefix.ProbeNativeReturn (returnPoints returnTile evenLoTail oddLoTail)

open Tile.Construction.Prefix.ProbeStationShift (northShift storeBridge shiftedStoreTile shiftedStorePiece returnBridge crossesDown crossesIn shiftedReturnTile shiftedReturnPiece shiftedLoTail)

open Tile.Construction.Prefix.ProbeGuide (guideTile guidePiece incoming outgoing)

open Tile.Construction.Prefix.ProbeStation (nativeLoTile resetKey forkTile stationPiece nativePiece)

/-- A reset-start port (received outside the station, by the reset family or nothing). -/
def IsRS : Label → Prop
  | .resetStart _ _ => True
  | _ => False

/-- **An output face**: a label received on the opposite face, or a reset-start port on `yp`. -/
def Out (f : Direction 3) (l : Label) : Prop :=
  (¬ IsRS l ∧ rface l = f.opposite) ∨ (IsRS l ∧ f = yp)

/-- One designated input face, decoded to the tile; every other labelled face an output. -/
def Spec2 (x : T3) : Prop :=
  ∃ fin : Direction 3, (∃ l, x fin = some l ∧ D fin l = some x) ∧
    ∀ f l, x f = some l → f ≠ fin → Out f l

section Reader

variable (p : Parity) (s : State) (b : Bool)

end Reader

section Store

variable (p : Parity) (s : State) (b : Bool)

end Store

section Return

variable (p : Parity) (s : State) (b : Bool)

end Return

section Station

variable (p : Parity) (s : State) (b : Bool)

end Station

/-- The typed PROBE station stock. -/
abbrev TS : Finset T3 := Tile.Construction.Prefix.ProbeFamily.stationFamily.stock

open Classical in
/-- **The designated input face** of a typed station tile: the face decoded to the tile. -/
noncomputable def inF (x : T3) : Direction 3 :=
  if h : ∃ f, ∃ l, x f = some l ∧ D f l = some x then Classical.choose h else zm

end Tile.Construction.Probe.StationFaces


