-- Prove2me | Definitions.hex_c7.hex_e0.Def_Tile_Construction_Seed_LaneVacant
-- name    : Tile_Construction_Seed_LaneVacant
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-23T02:20:21.963544+00:00
-- url     : https://prove2.me/theorems/c7e003f9-2518-4e3a-93f2-8658a2fed78f
-- title:
--   Tile.Construction.Seed.LaneVacant
-- statement:
--   The seed-neighbour Q6SER lanes are vacant in the rebuilt seed.
--
--   Definition layer of module `Tile.Construction.Seed.LaneVacant` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Seed/LaneVacant.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_ab.hex_d5.Def_Tile_Geometry_SegmentBoxes
import Definitions.hex_76.hex_bd.Def_Tile_Construction_Model_ServiceInstallLayout
import Aesop.Search.Queue
import Batteries.Data.Fin.Lemmas
import Init.Classical
import Init.Control.Id
import Init.Core
import Init.Data.Array.Basic
import Init.Data.Array.DecidableEq
import Init.Data.Bool
import Init.Data.ByteArray.Basic
import Init.Data.ByteArray.Bootstrap
import Init.Data.Cast
import Init.Data.Char.Basic
import Init.Data.Fin.Basic
import Init.Data.Fin.Fold
import Init.Data.Fin.Lemmas
import Init.Data.Function
import Init.Data.Int.Basic
import Init.Data.Int.DivMod.Basic
import Init.Data.List.Attach
import Init.Data.List.Basic
import Init.Data.List.FinRange
import Init.Data.List.Lemmas
import Init.Data.List.OfFn
import Init.Data.List.Perm
import Init.Data.List.Zip
import Init.Data.Nat.Basic
import Init.Data.Nat.Bitwise.Basic
import Init.Data.Nat.Internal.Linear
import Init.Data.Nat.Lemmas
import Init.Data.Nat.Log2
import Init.Data.Option.Basic
import Init.Data.Ord.Basic
import Init.Data.Repr
import Init.Data.String.Basic
import Init.Data.String.Bootstrap
import Init.Data.String.Decode
import Init.Data.String.Defs
import Init.Data.String.Extra
import Init.Data.String.FindPos
import Init.Data.String.Hashable
import Init.Data.String.Iter.Basic
import Init.Data.String.Iter.Intercalate
import Init.Data.String.Iterate
import Init.Data.String.Iterator
import Init.Data.String.Legacy
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import Init.Data.String.Length
import Init.Data.String.Modify
import Init.Data.String.OrderInstances
import Init.Data.String.Pattern.Basic
import Init.Data.String.Pattern.Char
import Init.Data.String.Pattern.Pred
import Init.Data.String.Pattern.String
import Init.Data.String.PosRaw
import Init.Data.String.Search
import Init.Data.String.Slice
import Init.Data.String.Stream
import Init.Data.String.Subslice
import Init.Data.String.Substring
import Init.Data.String.TakeDrop
import Init.Data.String.Termination
import Init.Data.String.ToSlice
import Init.Data.ToString.Basic
import Init.Data.Zero
import Init.Ext
import Init.GetElem
import Init.Omega.Coeffs
import Init.Omega.Constraint
import Init.Omega.IntList
import Init.Omega.LinearCombo
import Init.Prelude
import Init.PropLemmas
import Init.SizeOf
import Init.WF
import Mathlib
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Notation.Prod
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Defs
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Dedup
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Multiset.FinsetOps
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Multiset.Sum
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.BinaryRec
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.SuccPred
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.PNat.Notation
import Mathlib.Data.PNat.Xgcd
import Mathlib.Data.SProd
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.CoeSort
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.String.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Function.Defs
import Mathlib.Logic.Function.Iterate
import Mathlib.Logic.Relation
import Mathlib.Order.Basic
import Mathlib.Order.Bounds.Defs
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Defs
import Mathlib.Order.ConditionallyCompletePartialOrder.Defs
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Defs.Prop
import Mathlib.Order.Directed
import Mathlib.Order.Hom.Basic
import Mathlib.Order.Lattice
import Mathlib.Order.PropInstances
import Mathlib.Order.RelIso.Basic
import Mathlib.Order.SuccPred.Basic
import Mathlib.Tactic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Result
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Antilipschitz

set_option autoImplicit false

namespace Tile.Construction.Seed.LaneVacant

open Tile.ATAM Tile.Geometry Tile.Blocks

open Tile.ATAM.R5Service (Macro Side Edge Cell Tile3)

open Tile.Construction.Model.ServiceInstallLayout

open Tile.Construction.Model.Scale (Pt)

open Tile.Construction.Chain.RetentionCommit (InCube at_ dirOf)

open Tile.Construction.Chain.RetentionHome (Lz hz vec)

/-- Residue cells of one column at depth `≥ 113`: `(x - 32 j, depth, z)` for
column `j` holding `bit`, `first` iff `j = 0`. -/
def resCol : Bool → Bool → List (ℤ × ℤ × ℤ)
  | false, false => [(-2, 113, -1), (-2, 113, 9), (-2, 114, -1), (-2, 114, 9), (-2, 115, -1),
      (-2, 115, 9), (-2, 116, -1), (-2, 116, 0), (-2, 116, 1), (-2, 116, 2), (-2, 116, 3),
      (-2, 116, 4), (-2, 116, 5), (-2, 116, 6), (-2, 116, 7), (-2, 116, 8), (-2, 116, 9),
      (-1, 116, -1), (-1, 116, 0), (0, 113, 2), (0, 114, 2), (0, 115, 2), (0, 116, 2),
      (1, 116, 2), (2, 116, 0), (2, 116, 1), (2, 116, 2), (3, 113, 3), (3, 114, 3),
      (3, 115, 3), (3, 116, 0), (3, 116, 1), (3, 116, 2), (3, 116, 3)]
  | true, false => [(-2, 113, -1), (-2, 113, 9), (-2, 114, -1), (-2, 114, 9), (-2, 115, -1),
      (-2, 115, 9), (-2, 116, -1), (-2, 116, 0), (-2, 116, 1), (-2, 116, 2), (-2, 116, 3),
      (-2, 116, 4), (-2, 116, 5), (-2, 116, 6), (-2, 116, 7), (-2, 116, 8), (-2, 116, 9),
      (-1, 116, -1), (-1, 116, 0), (0, 113, 2), (0, 114, 2), (1, 114, 2), (2, 114, 0),
      (2, 114, 1), (2, 114, 2), (3, 113, 3), (3, 114, 0), (3, 114, 3), (3, 115, 0),
      (3, 115, 3), (3, 116, 0), (3, 116, 1), (3, 116, 2), (3, 116, 3)]
  | false, true => [(-3, 113, 11), (-3, 114, 11), (-3, 115, 11), (-3, 116, 11), (-3, 117, 11),
      (-3, 118, 11), (-3, 119, 11), (-3, 120, 11), (-3, 121, 4), (-3, 121, 5), (-3, 121, 6),
      (-3, 121, 7), (-3, 121, 8), (-3, 121, 9), (-3, 121, 10), (-3, 121, 11), (-3, 122, 4),
      (-2, 122, 4), (-1, 115, -1), (-1, 115, 0), (-1, 116, -1), (-1, 117, -1), (-1, 118, -1),
      (-1, 119, -1), (-1, 120, -1), (-1, 121, -1), (-1, 122, -1), (-1, 122, 4), (0, 113, 2),
      (0, 114, 2), (0, 115, 2), (0, 116, 2), (0, 122, -1), (0, 122, 4), (1, 116, 2),
      (1, 122, -1), (1, 122, 0), (1, 122, 1), (1, 122, 2), (1, 122, 3), (1, 122, 4),
      (2, 116, 0), (2, 116, 1), (2, 116, 2), (3, 113, 3), (3, 114, 3), (3, 115, 3),
      (3, 116, 0), (3, 116, 1), (3, 116, 2), (3, 116, 3)]
  | true, true => [(-3, 113, 11), (-3, 114, 11), (-3, 115, 11), (-3, 116, 11), (-3, 117, 11),
      (-3, 118, 11), (-3, 119, 11), (-3, 120, 11), (-3, 121, 4), (-3, 121, 5), (-3, 121, 6),
      (-3, 121, 7), (-3, 121, 8), (-3, 121, 9), (-3, 121, 10), (-3, 121, 11), (-3, 122, 4),
      (-2, 122, 4), (-1, 115, -1), (-1, 115, 0), (-1, 116, -1), (-1, 117, -1), (-1, 118, -1),
      (-1, 119, -1), (-1, 120, -1), (-1, 121, -1), (-1, 122, -1), (-1, 122, 4), (0, 113, 2),
      (0, 114, 2), (0, 122, -1), (0, 122, 4), (1, 114, 2), (1, 122, -1), (1, 122, 0),
      (1, 122, 1), (1, 122, 2), (1, 122, 3), (1, 122, 4), (2, 114, 0), (2, 114, 1),
      (2, 114, 2), (3, 113, 3), (3, 114, 0), (3, 114, 3), (3, 115, 0), (3, 115, 3),
      (3, 116, 0), (3, 116, 1), (3, 116, 2), (3, 116, 3)]

/-- Residue cells past the last column: `(x - 32·|w|, depth, z)`. -/
def resEnd : List (ℤ × ℤ × ℤ) :=
  [(-2, 113, -1), (-2, 113, 9), (-2, 114, -1), (-2, 114, 9), (-2, 115, -1), (-2, 115, 1),
    (-2, 115, 2), (-2, 115, 3), (-2, 115, 4), (-2, 115, 5), (-2, 115, 6), (-2, 115, 7),
    (-2, 115, 8), (-2, 115, 9), (-1, 115, -1), (-1, 115, 1), (0, 115, -1), (0, 115, 0),
    (0, 115, 1)]

/-- The wall of a column at depth `≥ 113`: a later column (`false`) or the first column
(`true`). -/
def wallBoxes : Bool → List Tile.Checker.SegmentBoxes.Box
  | false => [((-2, 113, -1), (-2, 115, -1)), ((-2, 113, 9), (-2, 115, 9)),
      ((-2, 116, -1), (-2, 116, 9)), ((-2, 116, -1), (-1, 116, 0))]
  | true => [((-3, 113, 11), (-3, 121, 11)), ((-3, 121, 4), (-3, 121, 10)),
      ((-3, 122, 4), (0, 122, 4)), ((-1, 115, -1), (-1, 115, 0)), ((-1, 115, -1), (-1, 122, -1)),
      ((-1, 122, -1), (0, 122, -1)), ((1, 122, -1), (1, 122, 4))]

/-- The read guard of a column holding `bit`: depth `116` for `0`, depth `114` for `1`. -/
def guardBoxes : Bool → List Tile.Checker.SegmentBoxes.Box
  | false => [((0, 113, 2), (0, 116, 2)), ((0, 116, 2), (1, 116, 2)), ((2, 116, 0), (3, 116, 2))]
  | true => [((0, 113, 2), (0, 113, 2)), ((0, 114, 2), (2, 114, 2)), ((2, 114, 0), (2, 114, 1)),
      ((3, 114, 0), (3, 116, 0)), ((3, 116, 0), (3, 116, 2))]

/-- The riser at `x = 3`, common to every column. -/
def riserBox : Tile.Checker.SegmentBoxes.Box := ((3, 113, 3), (3, 116, 3))

open Tile.Checker.SegmentBoxes (inBoxB)

/-- The boxes of the residue template of a column holding `bit`, `first` iff it is column `0`. -/
def resBoxes (bit first : Bool) : List Tile.Checker.SegmentBoxes.Box :=
  wallBoxes first ++ guardBoxes bit ++ [riserBox]

/-- A residue cell of word `w` at gate-relative column coordinate `u`, depth `d`,
height `z`. -/
def ResCell (w : List Bool) (u d z : ℤ) : Prop :=
  (∃ j, ∃ hj : j < w.length, (u - 32 * j, d, z) ∈ resCol w[j] (decide (j = 0))) ∨
    (u - 32 * w.length, d, z) ∈ resEnd

variable {SL : Type} [DecidableEq SL]

/-- **The P13 residue layout of the seed neighbours** (see the module docstring). -/
def NeighbourResidue (n : ℕ) (p₀ : Position 3) (U : System 3 SL) (ws : Side → List Bool) :
    Prop :=
  ∀ (s : Side) (t : Pt), InCube (Tile.Construction.Model.Repr.halfScale n) t →
    U.seedState.1 (at_ n (p₀ + vec (dirOf s)) (rotSide s t)) ≠ none →
      -32 * Lz n - 58 ≤ t.1 ∧ t.1 ≤ 0 ∧ t.2.1 + Tile.Construction.Model.Repr.halfScale n ≤ 122 ∧
        (t.2.1 + Tile.Construction.Model.Repr.halfScale n < 113 ∨
          ResCell (ws s) (t.1 + 32 * Lz n + 17) (t.2.1 + Tile.Construction.Model.Repr.halfScale n)
              t.2.2)

/-- A lane cell `p` of a station reading `b` against a residue cell `ρ` of a
column holding `b'` (`f`: the first column): any coincidence is infeasible. -/
def pairOK (b : Bool) (p : Position 3) (b' f : Bool) (ρ : ℤ × ℤ × ℤ) : Bool :=
  !(p 1 + 114 == ρ.2.1 && p 2 == ρ.2.2 && (p 0 - ρ.1) % 32 == 0) ||
    ((p 0 - ρ.1) / 32 == 0 && b' != b) || (f && decide (0 < (p 0 - ρ.1) / 32))

/-- A lane cell `p` never meets an end residue cell to its right. -/
def endOK (p : Position 3) (ρ : ℤ × ℤ × ℤ) : Bool :=
  !(p 1 + 114 == ρ.2.1 && p 2 == ρ.2.2 && (p 0 - ρ.1) % 32 == 0 && decide (0 < p 0 - ρ.1))

/-- **The column check** for station geometries `geom`, sorted by bit. -/
def colOK (geom : ℕ → List (Position 3)) (bitGeoms : Bool → List ℕ) : Bool :=
  [false, true].all fun b => (bitGeoms b).all fun g => (geom g).all fun p =>
    ([false, true].all fun b' => [false, true].all fun f => (resCol b' f).all (pairOK b p b' f)) &&
      resEnd.all (endOK p)

/-- The station geometries of the odd table, by bit. -/
def oddBitGeoms : Bool → List ℕ
  | false => [0, 3, 4, 5]
  | true => [1, 2, 6]

end Tile.Construction.Seed.LaneVacant


