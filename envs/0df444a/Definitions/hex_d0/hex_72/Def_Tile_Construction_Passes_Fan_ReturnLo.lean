-- Prove2me | Definitions.hex_d0.hex_72.Def_Tile_Construction_Passes_Fan_ReturnLo
-- name    : Tile_Construction_Passes_Fan_ReturnLo
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T20:04:44.12893+00:00
-- url     : https://prove2.me/theorems/d072b647-762e-4e79-b120-a446688f6156
-- title:
--   Tile.Construction.Passes.Fan.ReturnLo
-- statement:
--   Native Lo suffix in its semantic next-state coordinates. Physical Lo.
--
--   Definition layer of module `Tile.Construction.Passes.Fan.ReturnLo` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Fan/ReturnLo.lean

import Definitions.hex_69.hex_87.Def_Tile_Construction_Passes_Fan_Station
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
import Std.Data.String.ToNat

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.ReturnLo

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralStore Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.StructuralReturn

open Tile.Construction.Passes.Fan.StructuralGuide (toward)

/-- The even return uses three Lo rows; the odd return uses its final row only. -/
def count (p : Parity) : Nat := if p then 1 else 3

/-- The final native Lo row emits the guide entrance instead of Lo3. -/
def loTile (p : Parity) (q : State) (k : Nat) : PhysicalTile 3 Label :=
  tile2 xm (.north (.lo p q k)) xp
    (if k+1 < count p then .north (.lo p q (k+1)) else .guide p q .entrance)

/-- Source Lo occurrence at x=5,6,7 when even, x=7 when odd. -/
def loMove (p : Parity) (q : State) (k : Nat) : PhysicalMove 3 Label :=
  (pos ((if p then 7 else 5) + (k : Int)) 1 0,loTile p q k)

end Tile.Construction.Passes.Fan.ReturnLo


