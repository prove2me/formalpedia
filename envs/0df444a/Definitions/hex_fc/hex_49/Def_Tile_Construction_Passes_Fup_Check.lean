-- Prove2me | Definitions.hex_fc.hex_49.Def_Tile_Construction_Passes_Fup_Check
-- name    : Tile_Construction_Passes_Fup_Check
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-23T00:24:26.572681+00:00
-- url     : https://prove2.me/theorems/fc495abf-a6fa-4e6c-a788-f0af19064128
-- title:
--   Tile.Construction.Passes.Fup.Check
-- statement:
--   FUP: a linear contact checker over the FUP rows, and its soundness.
--
--   Definition layer of module `Tile.Construction.Passes.Fup.Check` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Fup/Check.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_62.hex_c8.Def_Tile_Construction_Passes_Fup_G4Contact
import Definitions.hex_db.hex_68.Def_Tile_Construction_Passes_Fup_PieceGenerated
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

namespace Tile.Construction.Passes.Fup.Check

open Tile.ATAM Tile.Geometry

open Tile.Checker.IndexTree

open Tile.Construction.Passes.Fup.PieceGenerated (TileRow tileRows Label decodePort xm xp ym yp zm zp)

/-- The assigned input faces of the FUP rows, base 8, row `k` at digit `k`
(`0 … 5` = `xm, xp, ym, yp, zm, zp`): each template's receiving face
(`Tile.Construction.Passes.Fup.G4Contact.predNatG`). -/
def predNat : Nat := Tile.Construction.Passes.Fup.G4Contact.predNatG

/-- The mask of label `c`: the producing face of the label the codec decodes (`0` past `7888`). -/
def maskOf (c : Nat) : Nat := Tile.Construction.Passes.Fup.G4Contact.maskOfG c

def dirOf : Nat → Option (Direction 3)
  | 0 => some xm
  | 1 => some xp
  | 2 => some ym
  | 3 => some yp
  | 4 => some zm
  | 5 => some zp
  | _ => none

/-- The local property of a face `d` of row `r` with input index `p`. -/
def faceOK (r : TileRow) (p : Nat) (d : Direction 3) : Bool :=
  code r d == 0 || idx d == p || bit (maskOf (code r d - 1)) (idx d)

/-- The local property of a row with input index `p`. -/
def rowOK (r : TileRow) (p : Nat) : Bool :=
  decide (p < 6) && dirs.all (faceOK r p)

/-- The first `m` rows, with the input indices read off the base-8 digits of `n`. -/
def rowsOK : Nat → List TileRow → Nat → Bool
  | 0, _, _ => true
  | m + 1, r :: rs, n => rowOK r (n % 8) && rowsOK m rs (n / 8)
  | _ + 1, [], _ => false

/-- **The FUP contact checker**: one pass over the rows, one over the masks. -/
def fupCheck : Bool :=
  rowsOK 7884 tileRows predNat &&
    (List.range 7888).all fun c => pairFree (maskOf c)

/-- The physical (numeric-label) tile of FUP row `k`. -/
def rowTile (k : Nat) : Tile.Construction.Passes.Fup.PieceGenerated.PhysicalTile :=
    (nth tileRows k blank).toPhysical

/-- The assigned input face of row `k`. -/
def predOf (k : Nat) : Option (Direction 3) := dirOf (predNat / 8 ^ k % 8)

end Tile.Construction.Passes.Fup.Check


