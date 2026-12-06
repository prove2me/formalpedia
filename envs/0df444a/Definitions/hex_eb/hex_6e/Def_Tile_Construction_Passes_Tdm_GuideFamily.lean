-- Prove2me | Definitions.hex_eb.hex_6e.Def_Tile_Construction_Passes_Tdm_GuideFamily
-- name    : Tile_Construction_Passes_Tdm_GuideFamily
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T20:04:35.853807+00:00
-- url     : https://prove2.me/theorems/eb6ed372-4f06-47ce-8673-7d16d97eda93
-- title:
--   Tile.Construction.Passes.Tdm.GuideFamily
-- statement:
--   The 63 interior guide tiles of each TDM station, from.
--
--   Definition layer of module `Tile.Construction.Passes.Tdm.GuideFamily` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Tdm/GuideFamily.lean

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

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.GuideFamily

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Tdm.Core

open Tile.Construction.Passes.Fan.StructuralGuide (toward prevPoint thisPoint nextPoint)

def inputPort (k : Fin 63) : GuidePort :=
  if k.val = 0 then .entrance else .edge ⟨k.val - 1, by omega⟩

def outputPort (k : Fin 63) : GuidePort :=
  if h : k.val + 1 < 63 then .edge ⟨k.val, by omega⟩ else .fork

/-- The source `serial_tiles` constructor on the guide's 63 interior points.
Only the two path faces are nonblank. -/
def baseTile (k : Fin 63) : PhysicalTile 3 GuidePort := fun e =>
  if e = toward (thisPoint k) (prevPoint k) then some (inputPort k)
  else if e = toward (thisPoint k) (nextPoint k) then some (outputPort k)
  else none

def baseFamily : Tile.Construction.Family.Family GuidePort where
  Index := Fin 63
  fintype := inferInstance
  gen := baseTile

abbrev Params := Pass × Mode × Parity

end Tile.Construction.Passes.Tdm.GuideFamily


