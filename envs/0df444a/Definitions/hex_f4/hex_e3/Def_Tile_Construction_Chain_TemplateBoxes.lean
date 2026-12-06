-- Prove2me | Definitions.hex_f4.hex_e3.Def_Tile_Construction_Chain_TemplateBoxes
-- name    : Tile_Construction_Chain_TemplateBoxes
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T20:04:09.865972+00:00
-- url     : https://prove2.me/theorems/f4e35bc2-a15a-49bc-9098-72556dcc1156
-- title:
--   Tile.Construction.Chain.TemplateBoxes
-- statement:
--   Chain templates: coordinate boxes and turning points, read off the corners.
--
--   Definition layer of module `Tile.Construction.Chain.TemplateBoxes` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Chain/TemplateBoxes.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_f9.hex_c4.Def_Tile_Geometry_Segments
import Definitions.hex_c4.hex_97.Def_Tile_Construction_Prefix_ReaderTriggerWord_grp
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

namespace Tile.Construction.Chain.TemplateBoxes

open Tile.Construction.Prefix.Q6serGen (CKind)

open Tile.Geometry.Segments (Pt InBox InReg axisSegment polyFrom polyline)

/-- Two corners are aligned when at least two coordinates agree. -/
def Aligned (a b : Pt) : Prop :=
  (a.1 = b.1 ∧ a.2.1 = b.2.1) ∨ (a.1 = b.1 ∧ a.2.2 = b.2.2) ∨ (a.2.1 = b.2.1 ∧ a.2.2 = b.2.2)

/-- Consecutive corners of a corner list are aligned. -/
def AllAligned : List Pt → Prop
  | a :: b :: rest => Aligned a b ∧ AllAligned (b :: rest)
  | _ => True

/-- The low corner of the box of each chain template (minimum over its turning points). -/
def chainLo : CKind → Pt
  | .P => (-1, 2, 0)
  | .F => (-1, 8, -1)
  | .M => (-1, 8, -1)
  | .HE => (-35, 8, -2)
  | .Q => (-32, 18, -2)
  | .TC => (-2, 2, -17)
  | .W => (-2, 18, -17)
  | .HS => (-3, 17, -16)
  | .X => (-1, 18, -13)

/-- The high corner of the box of each chain template (maximum over its turning points). -/
def chainHi : CKind → Pt
  | .P => (0, 8, 5)
  | .F => (32, 18, 9)
  | .M => (31, 19, 9)
  | .HE => (0, 25, 11)
  | .Q => (0, 19, -1)
  | .TC => (33, 20, -1)
  | .W => (31, 19, -14)
  | .HS => (-1, 18, -14)
  | .X => (-1, 18, -13)

/-- The cell `c` lies in the box of the chain template `k`. -/
def InChainBox (k : CKind) (c : Pt) : Prop :=
  (chainLo k).1 ≤ c.1 ∧ c.1 ≤ (chainHi k).1 ∧
    (chainLo k).2.1 ≤ c.2.1 ∧ c.2.1 ≤ (chainHi k).2.1 ∧
    (chainLo k).2.2 ≤ c.2.2 ∧ c.2.2 ≤ (chainHi k).2.2

end Tile.Construction.Chain.TemplateBoxes


