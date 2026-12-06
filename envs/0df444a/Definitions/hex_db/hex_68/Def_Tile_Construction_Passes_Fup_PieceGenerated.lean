-- Prove2me | Definitions.hex_db.hex_68.Def_Tile_Construction_Passes_Fup_PieceGenerated
-- name    : Tile_Construction_Passes_Fup_PieceGenerated
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-23T00:09:12.738791+00:00
-- url     : https://prove2.me/theorems/db684c6b-3836-4a1f-94ea-942ef08a90aa
-- title:
--   Tile.Construction.Passes.Fup.PieceGenerated
-- statement:
--   FUP, the physical stage: canonical station and route templates (BOARD P11).
--
--   Definition layer of module `Tile.Construction.Passes.Fup.PieceGenerated` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Fup/PieceGenerated.lean

/- GENERATED FUP STAGE DATA. DO NOT EDIT BY HAND. -/

import Definitions.hex_37.hex_2b.Def_Tile_Construction_Passes_Fup_TypedTables
import Definitions.hex_1a.hex_f4.Def_Tile_Construction_Passes_Fup_G4Rows
import Init.Core
import Init.Data.Array.Basic
import Init.Data.Array.DecidableEq
import Init.Data.Bool
import Init.Data.Cast
import Init.Data.Char.Basic
import Init.Data.Fin.Basic
import Init.Data.Fin.Fold
import Init.Data.Int.Basic
import Init.Data.List.Basic
import Init.Data.List.FinRange
import Init.Data.List.Lemmas
import Init.Data.List.OfFn
import Init.Data.Repr
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import Init.Data.ToString.Basic
import Init.Data.Zero
import Init.GetElem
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
import Mathlib.Data.String.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

set_option linter.style.longLine false

namespace Tile.Construction.Passes.Fup.PieceGenerated

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSeed

/-- The number of labels of the stock. -/
abbrev labelCount : Nat := 7888

def physics : GluePhysics Label where strength := fun _ => 1

def pos (x y z : ℤ) : Position 3 := ![x, y, z]

/-- The number of stock rows. -/
abbrev stockCount : Nat := 7886

/-- The stock, one row per tile type. -/
def tileRows : List TileRow :=
  Tile.Construction.Passes.Fup.G4Rows.tileRowsG

/-- The stock as a finite set of physical tiles. -/
def tileSet : Finset PhysicalTile := (tileRows.map TileRow.toPhysical).toFinset

/-- `(x, y, z, stock row)`. -/
abbrev Entry := ℤ × ℤ × ℤ × Nat

def shiftEntry (n : Nat) (e : Entry) : Entry := (e.1, e.2.1, e.2.2.1, e.2.2.2 + n)

def shiftEntries (n : Nat) (l : List Entry) : List Entry := l.map (shiftEntry n)

/-- FUP.1, parity e, piece `stationB0`. -/
def j1EStationB0 : List Entry := Tile.Construction.Passes.Fup.TypedTables.stationT .even false

/-- FUP.1, parity e, piece `stationB1`. -/
def j1EStationB1 : List Entry := Tile.Construction.Passes.Fup.TypedTables.stationT .even true

/-- FUP.1, parity e, piece `first`. -/
def j1EFirst : List Entry := Tile.Construction.Passes.Fup.TypedTables.firstT .even

/-- FUP.1, parity e, piece `segEast`. -/
def j1ESegEast : List Entry := Tile.Construction.Passes.Fup.TypedTables.segT .even true

/-- FUP.1, parity e, piece `segWest`. -/
def j1ESegWest : List Entry := Tile.Construction.Passes.Fup.TypedTables.segT .even false

/-- FUP.1, parity e, piece `head`. -/
def j1EHead : List Entry := Tile.Construction.Passes.Fup.TypedTables.headT .even

/-- FUP.1, parity o, piece `stationB0`. -/
def j1OStationB0 : List Entry := Tile.Construction.Passes.Fup.TypedTables.stationT .odd false

/-- FUP.1, parity o, piece `stationB1`. -/
def j1OStationB1 : List Entry := Tile.Construction.Passes.Fup.TypedTables.stationT .odd true

/-- FUP.1, parity o, piece `first`. -/
def j1OFirst : List Entry := Tile.Construction.Passes.Fup.TypedTables.firstT .odd

/-- FUP.1, parity o, piece `segEast`. -/
def j1OSegEast : List Entry := Tile.Construction.Passes.Fup.TypedTables.segT .odd true

/-- FUP.1, parity o, piece `segWest`. -/
def j1OSegWest : List Entry := Tile.Construction.Passes.Fup.TypedTables.segT .odd false

/-- FUP.1, parity o, piece `head`. -/
def j1OHead : List Entry := Tile.Construction.Passes.Fup.TypedTables.headT .odd

def j2EStationB0 : List Entry := shiftEntries 876 j1EStationB0

def j2EStationB1 : List Entry := shiftEntries 876 j1EStationB1

def j2EFirst : List Entry := shiftEntries 876 j1EFirst

def j2ESegEast : List Entry := shiftEntries 876 j1ESegEast

def j2ESegWest : List Entry := shiftEntries 876 j1ESegWest

def j2EHead : List Entry := shiftEntries 876 j1EHead

def j2OStationB0 : List Entry := shiftEntries 876 j1OStationB0

def j2OStationB1 : List Entry := shiftEntries 876 j1OStationB1

def j2OFirst : List Entry := shiftEntries 876 j1OFirst

def j2OSegEast : List Entry := shiftEntries 876 j1OSegEast

def j2OSegWest : List Entry := shiftEntries 876 j1OSegWest

def j2OHead : List Entry := shiftEntries 876 j1OHead

def j3EStationB0 : List Entry := shiftEntries 1752 j1EStationB0

def j3EStationB1 : List Entry := shiftEntries 1752 j1EStationB1

def j3EFirst : List Entry := shiftEntries 1752 j1EFirst

def j3ESegEast : List Entry := shiftEntries 1752 j1ESegEast

def j3ESegWest : List Entry := shiftEntries 1752 j1ESegWest

def j3EHead : List Entry := shiftEntries 1752 j1EHead

def j3OStationB0 : List Entry := shiftEntries 1752 j1OStationB0

def j3OStationB1 : List Entry := shiftEntries 1752 j1OStationB1

def j3OFirst : List Entry := shiftEntries 1752 j1OFirst

def j3OSegEast : List Entry := shiftEntries 1752 j1OSegEast

def j3OSegWest : List Entry := shiftEntries 1752 j1OSegWest

def j3OHead : List Entry := shiftEntries 1752 j1OHead

def j4EStationB0 : List Entry := shiftEntries 2628 j1EStationB0

def j4EStationB1 : List Entry := shiftEntries 2628 j1EStationB1

def j4EFirst : List Entry := shiftEntries 2628 j1EFirst

def j4ESegEast : List Entry := shiftEntries 2628 j1ESegEast

def j4ESegWest : List Entry := shiftEntries 2628 j1ESegWest

def j4EHead : List Entry := shiftEntries 2628 j1EHead

def j4OStationB0 : List Entry := shiftEntries 2628 j1OStationB0

def j4OStationB1 : List Entry := shiftEntries 2628 j1OStationB1

def j4OFirst : List Entry := shiftEntries 2628 j1OFirst

def j4OSegEast : List Entry := shiftEntries 2628 j1OSegEast

def j4OSegWest : List Entry := shiftEntries 2628 j1OSegWest

def j4OHead : List Entry := shiftEntries 2628 j1OHead

def j5EStationB0 : List Entry := shiftEntries 3504 j1EStationB0

def j5EStationB1 : List Entry := shiftEntries 3504 j1EStationB1

def j5EFirst : List Entry := shiftEntries 3504 j1EFirst

def j5ESegEast : List Entry := shiftEntries 3504 j1ESegEast

def j5ESegWest : List Entry := shiftEntries 3504 j1ESegWest

def j5EHead : List Entry := shiftEntries 3504 j1EHead

def j5OStationB0 : List Entry := shiftEntries 3504 j1OStationB0

def j5OStationB1 : List Entry := shiftEntries 3504 j1OStationB1

def j5OFirst : List Entry := shiftEntries 3504 j1OFirst

def j5OSegEast : List Entry := shiftEntries 3504 j1OSegEast

def j5OSegWest : List Entry := shiftEntries 3504 j1OSegWest

def j5OHead : List Entry := shiftEntries 3504 j1OHead

def j6EStationB0 : List Entry := shiftEntries 4380 j1EStationB0

def j6EStationB1 : List Entry := shiftEntries 4380 j1EStationB1

def j6EFirst : List Entry := shiftEntries 4380 j1EFirst

def j6ESegEast : List Entry := shiftEntries 4380 j1ESegEast

def j6ESegWest : List Entry := shiftEntries 4380 j1ESegWest

def j6EHead : List Entry := shiftEntries 4380 j1EHead

def j6OStationB0 : List Entry := shiftEntries 4380 j1OStationB0

def j6OStationB1 : List Entry := shiftEntries 4380 j1OStationB1

def j6OFirst : List Entry := shiftEntries 4380 j1OFirst

def j6OSegEast : List Entry := shiftEntries 4380 j1OSegEast

def j6OSegWest : List Entry := shiftEntries 4380 j1OSegWest

def j6OHead : List Entry := shiftEntries 4380 j1OHead

def j7EStationB0 : List Entry := shiftEntries 5256 j1EStationB0

def j7EStationB1 : List Entry := shiftEntries 5256 j1EStationB1

def j7EFirst : List Entry := shiftEntries 5256 j1EFirst

def j7ESegEast : List Entry := shiftEntries 5256 j1ESegEast

def j7ESegWest : List Entry := shiftEntries 5256 j1ESegWest

def j7EHead : List Entry := shiftEntries 5256 j1EHead

def j7OStationB0 : List Entry := shiftEntries 5256 j1OStationB0

def j7OStationB1 : List Entry := shiftEntries 5256 j1OStationB1

def j7OFirst : List Entry := shiftEntries 5256 j1OFirst

def j7OSegEast : List Entry := shiftEntries 5256 j1OSegEast

def j7OSegWest : List Entry := shiftEntries 5256 j1OSegWest

def j7OHead : List Entry := shiftEntries 5256 j1OHead

def j8EStationB0 : List Entry := shiftEntries 6132 j1EStationB0

def j8EStationB1 : List Entry := shiftEntries 6132 j1EStationB1

def j8EFirst : List Entry := shiftEntries 6132 j1EFirst

def j8ESegEast : List Entry := shiftEntries 6132 j1ESegEast

def j8ESegWest : List Entry := shiftEntries 6132 j1ESegWest

def j8EHead : List Entry := shiftEntries 6132 j1EHead

def j8OStationB0 : List Entry := shiftEntries 6132 j1OStationB0

def j8OStationB1 : List Entry := shiftEntries 6132 j1OStationB1

def j8OFirst : List Entry := shiftEntries 6132 j1OFirst

def j8OSegEast : List Entry := shiftEntries 6132 j1OSegEast

def j8OSegWest : List Entry := shiftEntries 6132 j1OSegWest

def j8OHead : List Entry := shiftEntries 6132 j1OHead

def j9EStationB0 : List Entry := shiftEntries 7008 j1EStationB0

def j9EStationB1 : List Entry := shiftEntries 7008 j1EStationB1

def j9EFirst : List Entry := shiftEntries 7008 j1EFirst

def j9ESegEast : List Entry := shiftEntries 7008 j1ESegEast

def j9ESegWest : List Entry := shiftEntries 7008 j1ESegWest

def j9EHead : List Entry := shiftEntries 7008 j1EHead

def j9OStationB0 : List Entry := shiftEntries 7008 j1OStationB0

def j9OStationB1 : List Entry := shiftEntries 7008 j1OStationB1

def j9OFirst : List Entry := shiftEntries 7008 j1OFirst

def j9OSegEast : List Entry := shiftEntries 7008 j1OSegEast

def j9OSegWest : List Entry := shiftEntries 7008 j1OSegWest

def j9OHead : List Entry := shiftEntries 7008 j1OHead

end Tile.Construction.Passes.Fup.PieceGenerated


