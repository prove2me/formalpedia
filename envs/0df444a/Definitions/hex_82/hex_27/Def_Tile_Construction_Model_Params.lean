-- Prove2me | Definitions.hex_82.hex_27.Def_Tile_Construction_Model_Params
-- name    : Tile_Construction_Model_Params
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:25:54.48854+00:00
-- url     : https://prove2.me/theorems/82270bb9-0b84-4cc0-b8a2-ebbaa529a074
-- title:
--   Tile.Construction.Model.Params
-- statement:
--   R5 design parameters and the probe-chain width coupling.
--
--   Definition layer of module `Tile.Construction.Model.Params` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Model/Params.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_b2.hex_77.Def_Tile_Construction_Model_Scale
import Init.Core
import Init.Data.Bool
import Init.Data.Fin.Basic
import Init.Data.List.Basic
import Init.Data.List.Lemmas
import Init.Data.List.OfFn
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
import Mathlib.Data.Nat.Size
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation
import Mathlib.Tactic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Tile.Construction.Model

/-- A target size and self-consistent stored-counter/radius-counter widths.
All geometric quantities are derived from the checked `Tile.Construction.Model.Scale`
definitions. -/
structure _root_.Tile.Construction.Model.Params where
  targetN : ℕ
  w : ℕ
  wh : ℕ
  widths_ok : Tile.Construction.Model.Scale.widthStep targetN (w, wh) = (w, wh)

end Tile.Construction.Model

namespace Tile.Construction.Model.Params

/-- Select the least fixed widths already constructed by `Tile.Construction.Model.Scale`. -/
def ofTargetSize (n : ℕ) : Tile.Construction.Model.Params where
  targetN := n
  w := (Tile.Construction.Model.Scale.widths n).1
  wh := (Tile.Construction.Model.Scale.widths n).2
  widths_ok := by simpa using Tile.Construction.Model.Scale.widths_fixed n

/-- The value decremented by the probe rows. -/
def h (P : Tile.Construction.Model.Params) : ℕ := Tile.Construction.Model.Scale.height P.targetN P.w
    P.wh

/-- Exactly `width` low bits, in increasing significance, with zero padding.
Each recursion removes the bit just emitted by integer division by two. -/
def paddedBitsLE : ℕ → ℕ → List Bool
  | 0, _ => []
  | width + 1, value => (value % 2 == 1) :: paddedBitsLE width (value / 2)

/-- Padding fixes the digit count independently of the represented value. -/
@[simp] theorem paddedBitsLE_length (width value : ℕ) :
    (paddedBitsLE width value).length = width := by
  induction width generalizing value with
  | zero => rfl
  | succ width ih => simp only [paddedBitsLE, List.length_cons, ih]

/-- The radius counter encoded in the probe's value field. -/
def probeDs (P : Tile.Construction.Model.Params) : List Bool := paddedBitsLE P.wh P.h

end Tile.Construction.Model.Params


