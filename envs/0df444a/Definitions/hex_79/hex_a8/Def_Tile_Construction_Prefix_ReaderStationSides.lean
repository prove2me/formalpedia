-- Prove2me | Definitions.hex_79.hex_a8.Def_Tile_Construction_Prefix_ReaderStationSides
-- name    : Tile_Construction_Prefix_ReaderStationSides
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T20:27:55.0738+00:00
-- url     : https://prove2.me/theorems/79a807ca-fe9b-4c79-9afd-c2fcf94a513a
-- title:
--   Tile.Construction.Prefix.ReaderStationSides
-- statement:
--   Q6SER station side facts, proved at a variable station.
--
--   Definition layer of module `Tile.Construction.Prefix.ReaderStationSides` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/ReaderStationSides.lean

import Definitions.hex_8d.hex_a1.Def_Tile_Construction_Prefix_ProbeGuide_grp
import Init.Core
import Init.Data.Bool
import Init.Data.List.Basic
import Init.Data.List.Lemmas
import Init.Data.List.Zip
import Init.Data.Nat.Basic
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
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Bits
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

set_option autoImplicit false

namespace Tile.Construction.Prefix.Q6serGen

open Tile.Geometry Tile.Checker.TreeStock

/-- The region facts of a cell at or above the working row (`z ≥ 0`), for read bit `b` and
written bit `w`. -/
abbrev GoodUp (b w : Bool) (x y z : ℤ) : Prop :=
  0 ≤ z → -1 ≤ x ∧ x ≤ 31 ∧ (x = -1 → z ≤ 2 ∧ (y ≠ 1 ∨ z ≠ 0)) ∧
    (x = 31 → (y = 1 ∧ z = 0) ∨ 6 ≤ z) ∧
    (x = 2 → z = 0 → y = 1 ∨ y = Tile.Construction.Prefix.PrefixStructuralReader.branchY b ∨
      y = Tile.Construction.Prefix.Store.sourceStoreY w + 1)

/-- The region facts of a cell below the working row (`z < 0`): it belongs to a tail or trigger
station, and outside the trigger detour it lies at `x ≥ -4` and meets the probe row `z = -14` at
`x = 2` only at the written bit's double store. -/
abbrev GoodDown (w tail trig : Bool) (x y z : ℤ) : Prop :=
  z < 0 → x ≤ 27 ∧ (tail = true ∨ trig = true) ∧
    (trig = false → -4 ≤ x ∧ (x = 2 → z = -14 → y = Tile.Construction.Prefix.Store.sourceStoreY w +
        1))

abbrev Good (b w tail trig : Bool) (x y z : ℤ) : Prop :=
  GoodUp b w x y z ∧ GoodDown w tail trig x y z

end Tile.Construction.Prefix.Q6serGen


