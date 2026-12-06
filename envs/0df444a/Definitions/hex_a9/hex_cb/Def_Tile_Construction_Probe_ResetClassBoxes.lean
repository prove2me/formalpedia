-- Prove2me | Definitions.hex_a9.hex_cb.Def_Tile_Construction_Probe_ResetClassBoxes
-- name    : Tile_Construction_Probe_ResetClassBoxes
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-23T01:23:06.043722+00:00
-- url     : https://prove2.me/theorems/a9cbb5c2-96df-4a7a-aa42-9d9c7adecd9e
-- title:
--   Tile.Construction.Probe.ResetClassBoxes
-- statement:
--   Boxes of the PROBE reset classes.
--
--   Definition layer of module `Tile.Construction.Probe.ResetClassBoxes` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Probe/ResetClassBoxes.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_99.hex_2a.Def_Tile_Construction_Probe_SpellFaithful3_grp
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

namespace Tile.Construction.Probe.ResetClassBoxes

open Tile.Construction.Chain.Chain

open Tile.Construction.Probe.ResetBoxes (tailBoxes colBoxes headBoxes)

open Tile.Checker.SegmentBoxes (Box Cover sepAllB shift segBox inBoxB)

/-- The boxes of reset class `k`: tail, first column, middle column, head, and the next row's
LU cell `(-1, 18, 1)`. -/
def classBoxes : ℕ → List Box
  | 0 => tailBoxes
  | 1 => colBoxes true
  | 2 => colBoxes false
  | 3 => headBoxes
  | 4 => [segBox (-1, 18, 1) (-1, 18, 1)]
  | _ => []

/-- A box whose height range lies in `[-1, 25]`. -/
def yBox (b : Box) : Bool := decide ((-1 : ℤ) ≤ b.1.2.1 ∧ b.2.2.1 ≤ 25)

end Tile.Construction.Probe.ResetClassBoxes


