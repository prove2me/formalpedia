-- Prove2me | Definitions.hex_a8.hex_77.Def_Tile_Construction_Select_Certificate
-- name    : Tile_Construction_Select_Certificate
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T20:30:07.748+00:00
-- url     : https://prove2.me/theorems/a87704aa-f4ba-4171-8baa-fcb2a26b870d
-- title:
--   Tile.Construction.Select.Certificate
-- statement:
--   The generated BF (CB/P wrapper) data is well formed.
--
--   Definition layer of module `Tile.Construction.Select.Certificate` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Select/Certificate.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_60.hex_19.Def_Tile_Construction_Select_Generated
import Definitions.hex_82.hex_f8.Def_Tile_Construction_Select_Fast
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
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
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

namespace Tile.Construction.Select.Select.BF

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- The record tree of the BF table lists its states (`Tile.Construction.Select.Fast`): the scan
checks of `Tile.Construction.Select.Align`, `Tile.Construction.Passes.Pace`,
`Tile.Construction.Select.PhysicalCarriedWord` and `Tile.Construction.Select.BF0eOut` read the table
through it. -/
theorem treeOK : Tile.Construction.Select.TraceTable.TreeOK data := by decide +kernel

end Tile.Construction.Select.Select.BF


