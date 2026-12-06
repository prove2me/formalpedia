-- Prove2me | Definitions.hex_ff.hex_ef.Def_Tile_Construction_Passes_Fan_String
-- name    : Tile_Construction_Passes_Fan_String
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T20:22:47.9158+00:00
-- url     : https://prove2.me/theorems/ffefeda7-96a6-4c09-8350-c57ef64c57d9
-- title:
--   Tile.Construction.Passes.Fan.String
-- statement:
--   Source-native String images of the FAN structural families. `systemFamily`.
--
--   Definition layer of module `Tile.Construction.Passes.Fan.String` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Fan/String.lean

import Definitions.hex_b3.hex_39.Def_Tile_Construction_Passes_Tdn_Route_grp
import Definitions.hex_68.hex_67.Def_Tile_Construction_Frames_FrozenBgateSides_grp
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

namespace Tile.Construction.Passes.Fan.String

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.Spelling

/-- The source-native FAN-owned roles, without the two BF launcher tiles. -/
def ownFamily : Tile.Construction.Family.Family Label := stationFamily.union routeRoleFamily

/-- Rename source-side namespaces before the physical outer frame. -/
def sideSpell (side : Fin 4) (s : String) : String :=
  (s.replace "FAN0" ("FAN" ++ toString side.val)).replace
    "BF0" ("BF" ++ toString side.val)

def labelName (side : Fin 4) (g : Label) : String := sideSpell side (spell g)

def sourceFamily (side : Fin 4) : Tile.Construction.Family.Family String :=
    ownFamily.lift (labelName side)

def outerFrame (side : Fin 4) : Fin 4 :=
  ⟨(4 - side.val) % 4, Nat.mod_lt _ (by decide)⟩

/-- Both parities of the FAN-owned source stock at physical side `side`. -/
def family (side : Fin 4) : Tile.Construction.Family.Family String :=
  Tile.Construction.Frames.Frozen.family (outerFrame side) (sourceFamily side)

end Tile.Construction.Passes.Fan.String


