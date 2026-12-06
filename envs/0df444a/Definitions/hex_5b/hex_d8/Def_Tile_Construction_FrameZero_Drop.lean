-- Prove2me | Definitions.hex_5b.hex_d8.Def_Tile_Construction_FrameZero_Drop
-- name    : Tile_Construction_FrameZero_Drop
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T20:53:19.703117+00:00
-- url     : https://prove2.me/theorems/5bd85af4-8ee2-4915-b32d-afeb0af0b20f
-- title:
--   Tile.Construction.FrameZero.Drop
-- statement:
--   Source shear success for the DROP7 components of Z10B. The renderer checks.
--
--   Definition layer of module `Tile.Construction.FrameZero.Drop` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/FrameZero/Drop.lean

import Definitions.hex_2d.hex_c4.Def_Tile_Construction_Prefix_DropSource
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

namespace Tile.Construction.FrameZero.Drop

open Tile.Construction.Prefix.DropSource

open Tile.Construction.Prefix.NativeReturn (Pt toward)

/-- A consecutive source pair either stays adjacent after lifting, or crosses
by seven vertical cells with the original source bond on its two facing ports. -/
def EdgeOK (y : Int) (a b : TileAt) : Prop :=
  distance (lift y b.1) (lift y a.1) = 1 ∨
    ∃ g : String, a.2 (toward a.1 b.1) = some g ∧
      b.2 (toward b.1 a.1) = some g ∧
      ((lift y b.1).2.2 - (lift y a.1).2.2).natAbs = 7

/-- Every consecutive source pair meets the checked crossing criterion. -/
def ChainOK (y : Int) : Option TileAt → List TileAt → Prop
  | _, [] => True
  | none, b :: bs => ChainOK y (some b) bs
  | some a, b :: bs => EdgeOK y a b ∧ ChainOK y (some b) bs

/-- The reverse accumulator ends at the lifted position of the last source
cell. Its patched faces are deliberately unrestricted. -/
def AccOK (y : Int) : Option TileAt → List TileAt → Prop
  | none, rev => rev = []
  | some old, rev => ∃ a rest, rev = a :: rest ∧ a.1 = lift y old.1

end Tile.Construction.FrameZero.Drop


