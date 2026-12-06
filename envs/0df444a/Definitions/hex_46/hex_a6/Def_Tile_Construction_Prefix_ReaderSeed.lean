-- Prove2me | Definitions.hex_46.hex_a6.Def_Tile_Construction_Prefix_ReaderSeed
-- name    : Tile_Construction_Prefix_ReaderSeed
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:20:22.692371+00:00
-- url     : https://prove2.me/theorems/46a6052c-285e-4483-a801-d4efee558d5a
-- title:
--   Tile.Construction.Prefix.ReaderSeed
-- statement:
--   A seed for the first 3 Q6SER stations of the real n = 1 word.
--
--   Definition layer of module `Tile.Construction.Prefix.ReaderSeed` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/ReaderSeed.lean

/- GENERATED Q6SER INSTANCE SEED. DO NOT EDIT BY HAND. -/

import Definitions.hex_a8.hex_ba.Def_Tile_Geometry_Position
import Init.Core
import Init.Data.Bool
import Init.Data.List.Basic
import Init.Data.List.Lemmas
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

namespace Tile.Construction.Prefix.Q6serGen

open Tile.Geometry

/-- The coordinate triple of a cell. -/
def cellKey (p : Position 3) : ℤ × ℤ × ℤ := (p 0, p 1, p 2)

end Tile.Construction.Prefix.Q6serGen


