-- Prove2me | Definitions.hex_ee.hex_cc.Def_Tile_Construction_Passes_Delay_StationRoute
-- name    : Tile_Construction_Passes_Delay_StationRoute
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T22:56:06.406844+00:00
-- url     : https://prove2.me/theorems/eecc5c7e-3717-4cac-af91-ade1bc8aa0fb
-- title:
--   Tile.Construction.Passes.Delay.StationRoute
-- statement:
--   Composition of the actual structural DELAY station route. Phase cuts are.
--
--   Definition layer of module `Tile.Construction.Passes.Delay.StationRoute` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Delay/StationRoute.lean

import Definitions.hex_8c.hex_1a.Def_Tile_Construction_Passes_Delay_RouteForcing_grp
import Init.Core
import Init.Data.List.Basic
import Init.Data.List.Lemmas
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

namespace Tile.Construction.Passes.Delay.StationRoute

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Reader Tile.Construction.Passes.Delay.ReaderRoute

open Tile.Construction.Passes.Delay.Store Tile.Construction.Passes.Delay.StorePrefix

open Tile.Construction.Passes.Delay.StoreBridge Tile.Construction.Passes.Delay.StoreCorner

open Tile.Construction.Passes.Delay.StoreRun Tile.Construction.Passes.Delay.StoreBridge0

open Tile.Construction.Passes.Delay.PassRouteRun

open Tile.Construction.Passes.Delay.Return Tile.Construction.Passes.Delay.ReturnIndexed

open Tile.Construction.Passes.Delay.ReturnRoute

open Tile.Construction.Passes.Delay.LoRoute Tile.Construction.Passes.Delay.GuideEntrance

open Tile.Construction.Passes.Delay.GuideFork Tile.Construction.Passes.Delay.Guide

open Tile.Construction.Passes.Delay.Station Tile.Construction.Passes.Delay.Inventory

open Tile.Construction.Passes.Delay.Driver (driver readGuard exitGuard)

/-- Source prefix just before the terminal cells, ending at the inserted bridge. -/
def beforeTerminal (μ : Mode) (p : Parity) (s : DState) (b : Bool) :=
  readerCornerPrefix μ p s b ++
    (List.finRange (northRunCount b (delta s b).1)).map (runMove μ p s b) ++
    [storeBridge μ p s b]

def throughTerminal (μ : Mode) (p : Parity) (s : DState) (b : Bool) :=
  beforeTerminal μ p s b ++ terminalMoves μ p s b

def throughReturn (μ : Mode) (p : Parity) (s : DState) (b : Bool) :=
  throughTerminal μ p s b ++ nativeReturnPath μ p s b

def throughLo (μ : Mode) (p : Parity) (s : DState) (b : Bool) :=
  throughReturn μ p s b ++ loPiece μ p (delta s b).2

def throughGuide (μ : Mode) (p : Parity) (s : DState) (b : Bool) :=
  throughLo μ p s b ++ guidePiece μ p (delta s b).2

def wholeStation (μ : Mode) (p : Parity) (s : DState) (b : Bool) :=
  throughGuide μ p s b ++ [forkMove μ p s b]

/-- Actual carried and parent blockers used by Driver.Obligations.route. -/
def stationInitial (μ : Mode) (p : Parity) (s : DState) (b final : Bool) :
    Finset (Position 3) := (driver μ p).carried s b final ∪ (driver μ p).parent s b final

end Tile.Construction.Passes.Delay.StationRoute


