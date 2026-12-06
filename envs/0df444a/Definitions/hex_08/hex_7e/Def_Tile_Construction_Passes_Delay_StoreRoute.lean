-- Prove2me | Definitions.hex_08.hex_7e.Def_Tile_Construction_Passes_Delay_StoreRoute
-- name    : Tile_Construction_Passes_Delay_StoreRoute
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:58:11.17546+00:00
-- url     : https://prove2.me/theorems/087ef456-71cd-4318-b4c4-0d3cf59ba8e3
-- title:
--   Tile.Construction.Passes.Delay.StoreRoute
-- statement:
--   The internal source store ports have no receiver outside native store.
--
--   Definition layer of module `Tile.Construction.Passes.Delay.StoreRoute` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Delay/StoreRoute.lean

import Definitions.hex_1c.hex_27.Def_Tile_Construction_Passes_Lift_Lft1Store_grp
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

namespace Tile.Construction.Passes.Delay.StoreRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.Core

open Tile.Construction.Passes.Delay.Store

def isStoreWire : Tile.Construction.Passes.Delay.Core.Label → Bool
  | .north _ (.store ..) | .north _ (.northPath ..)
  | .north _ (.evenJog ..) | .north _ (.evenDrop ..)
  | .north _ (.oddRepair ..) | .north _ (.bridge _ 0 _) => true
  | _ => false

def NoStoreWire (t : PhysicalTile 3 Tile.Construction.Passes.Delay.Core.Label) : Prop :=
  ∀ (e : Direction 3) (g : Tile.Construction.Passes.Delay.Core.Label),
    isStoreWire g = true → t e ≠ some g

end Tile.Construction.Passes.Delay.StoreRoute


