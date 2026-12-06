-- Prove2me | Definitions.hex_c1.hex_4a.Def_Tile_Construction_Passes_Delay_IndexedRoute
-- name    : Tile_Construction_Passes_Delay_IndexedRoute
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:31:29.848818+00:00
-- url     : https://prove2.me/theorems/c14af46f-8dc3-445b-9f04-611f45fa505e
-- title:
--   Tile.Construction.Passes.Delay.IndexedRoute
-- statement:
--   One indexed route induction for both DELAY station parities. Geometry and.
--
--   Definition layer of module `Tile.Construction.Passes.Delay.IndexedRoute` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Delay/IndexedRoute.lean

import Definitions.hex_81.hex_f0.Def_Tile_Checker_FiniteSingletonTraceCertificate
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.IndexedRoute

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace

/-- Occupied cells before a natural-indexed route edge: the initial cut and
exactly the previously placed indexed cells. -/
def rangeOccupied {d : Nat} {Label : Type*}
    (B : Finset (Position d)) (move : Nat → PhysicalMove d Label) (k : Nat) :
    Finset (Position d) :=
  B ∪ (Finset.range k).image (fun j => (move j).1)

/-- Occupancy accumulated along an arbitrary source prefix. -/
def occupiedAfter {d : Nat} {Label : Type*} (A : Finset (Position d))
    (xs : List (PhysicalMove d Label)) : Finset (Position d) :=
  xs.foldl (fun acc x => insert x.1 acc) A

end Tile.Construction.Passes.Delay.IndexedRoute


