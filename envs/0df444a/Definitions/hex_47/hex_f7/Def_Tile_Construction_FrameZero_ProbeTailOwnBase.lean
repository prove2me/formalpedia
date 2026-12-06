-- Prove2me | Definitions.hex_47.hex_f7.Def_Tile_Construction_FrameZero_ProbeTailOwnBase
-- name    : Tile_Construction_FrameZero_ProbeTailOwnBase
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T21:04:12.511+00:00
-- url     : https://prove2.me/theorems/47f7464c-578a-4842-9238-4456603fe12a
-- title:
--   Tile.Construction.FrameZero.ProbeTailOwnBase
-- statement:
--   The owners of the P5 class inside the frame-zero sources (P5T, step 5, part (iii), first half).
--
--   Definition layer of module `Tile.Construction.FrameZero.ProbeTailOwnBase` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/FrameZero/ProbeTailOwnBase.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_fe.hex_67.Def_Tile_Construction_FrameZero_ReaderDrop_grp
import Definitions.hex_c4.hex_97.Def_Tile_Construction_Prefix_ReaderTriggerWord_grp
import Init.Control.Id
import Init.Core
import Init.Data.Array.Basic
import Init.Data.BitVec.Basic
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
import Init.Data.List.Attach
import Init.Data.List.Basic
import Init.Data.List.BasicAux
import Init.Data.List.FinRange
import Init.Data.List.OfFn
import Init.Data.List.Perm
import Init.Data.List.Sublist
import Init.Data.Nat.Basic
import Init.Data.Nat.Bitwise.Basic
import Init.Data.Nat.Internal.Linear
import Init.Data.Nat.Lemmas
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
import Init.Data.Sum.Basic
import Init.Data.ToString.Basic
import Init.Data.UInt.Basic
import Init.Data.UInt.BasicAux
import Init.Data.Zero
import Init.GetElem
import Init.Omega.Coeffs
import Init.Omega.Constraint
import Init.Omega.IntList
import Init.Omega.LinearCombo
import Init.Prelude
import Init.PropLemmas
import Init.SizeOf
import Init.Util
import Init.WF
import Lean
import Lean.Elab.Tactic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Defs
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Monad
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Dedup
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Multiset.FinsetOps
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Multiset.Range
import Mathlib.Data.Multiset.Sum
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.SProd
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.String.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Function.Defs
import Mathlib.Logic.Relation
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Tactic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Std.Data.String.ToNat

set_option autoImplicit false

namespace Tile.Construction.FrameZero.ProbeTailOwnBase

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (pos xm xp ym yp zm zp)

open Tile.Construction.Family.ProbeTailOwnStrings

open Tile.Construction.FrameZero.ProbeTailOwnClass

/-- The heads of the class as character lists: the PROBE heads by their grammar
(`Tile.Construction.Prefix.NorthStationHeads.HProbeL`), then the reset heads. -/
def HP5c : List (List Char) := Tile.Construction.Prefix.NorthStationHeads.HProbeL ++
    HReset.map String.toList

/-- `HP5c` as explicit character lists (so `rfl` never unfolds a string literal). -/
def HP5cL : List (List Char) :=
  [['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
  's', 'e', ',', 'l', 'o', '[', 'o', ',', 'o', ':', 'k', 'P', 'R', 'O', 'B', 'E', '6', '.'],
 ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
  's', 'e', ',', 'l', 'n', '[', 'o', ',', 'o', ':', 'k', 'P', 'R', 'O', 'B', 'E', '6', '.'],
 ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
  's', 'e', ',', 'b', 'i', '[', 'o', ',', 'o', ':', 'k', 'P', 'R', 'O', 'B', 'E', '6', '.'],
 ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
  's', 'e', ',', 'c', 'p', '[', 'o', ',', 'o', ':', 'k', 'P', 'R', 'O', 'B', 'E', '6', '.'],
 ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
  's', 'e', ',', 'b', 'r', 'a', 'n', 'c', 'h', '[', 'o', ',', 'o', ':', 'k', 'P', 'R', 'O', 'B', 'E', '6', '.'],
 ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
  's', 'e', ',', 'q', '[', 'o', ',', 'o', ':', 'k', 'P', 'R', 'O', 'B', 'E', '6', '.'],
 ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
  's', 'e', ',', 'd', '[', 'o', ',', 'o', ':', 'k', 'P', 'R', 'O', 'B', 'E', '6', '.'],
 ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
  's', 'e', ',', 's', 'a', '[', 'o', ',', 'o', ':', 'k', 'P', 'R', 'O', 'B', 'E', '6', '.'],
 ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
  's', 'e', ',', 's', 't', 'o', 'r', 'e', '[', 'o', ',', 'o', ':', 'k', 'P', 'R', 'O', 'B', 'E', '6', '.'],
 ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
  's', 'e', ',', 'n', 'p', '[', 'o', ',', 'o', ':', 'k', 'P', 'R', 'O', 'B', 'E', '6', '.'],
 ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
  's', 'e', ',', 'e', 'v', 'e', 'n', '-', 'j', 'o', 'g', '[', 'o', ',', 'o', ':', 'k', 'P', 'R', 'O', 'B', 'E', '6',
  '.'],
 ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
  's', 'e', ',', 'e', 'v', 'e', 'n', '-', 'd', 'r', 'o', 'p', '[', 'o', ',', 'o', ':', 'k', 'P', 'R', 'O', 'B', 'E',
  '6', '.'],
 ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
  's', 'e', ',', 'o', 'd', 'd', '-', 'r', 'e', 'p', 'a', 'i', 'r', '[', 'o', ',', 'o', ':', 'k', 'P', 'R', 'O', 'B',
  'E', '6', '.'],
 ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
  's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'o', ',', 'o', ':', 'k', 'P', 'R', 'O', 'B', 'E', '6', '.'],
 ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'r',
  'i', 'd', 'g', 'e', ',', 'o', ',', 'o', ':', 'k', 'P', 'R', 'O', 'B', 'E', '6', '.'],
 ['c', '4', '3', '-', 'r', '1', '-', 'g', 'u', 'i', 'd', 'e', '-', 'i', 'n', '[', 'o', ',', 'P', 'R', 'O', 'B', 'E',
  '6', '.'],
 ['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'o', ',', 'P', 'R', 'O',
  'B', 'E', '6', '.'],
 ['c', '4', '3', '-', 'r', '1', '-', 'g', 'u', 'i', 'd', 'e', '-', 'f', 'o', 'r', 'k', '[', 'o', ',', 'P', 'R', 'O',
  'B', 'E', '6', '.'],
 ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 's', 't', 'a', 'r', 't', '[', 'o', ',', 'c', 'o',
  'n', 't', 'i', 'n', 'u', 'e', ']'],
 ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 's', 't', 'a', 'r', 't', '[', 'o', ',', 't', 'e',
  'r', 'm', 'i', 'n', 'a', 'l', ']'],
 ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 's', 't', 'a', 'r', 't', '[', 'o', ',', 'd', 'o',
  'r', 'm', 'a', 'n', 't', '-', 'P', 'R', 'O', 'B', 'E', '6', '.'],
 ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
  's', 'e', ',', 'l', 'o', '[', 'e', ',', 'e', ':', 'k', 'P', 'R', 'O', 'B', 'E', '6', '.'],
 ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
  's', 'e', ',', 'l', 'n', '[', 'e', ',', 'e', ':', 'k', 'P', 'R', 'O', 'B', 'E', '6', '.'],
 ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
  's', 'e', ',', 'b', 'i', '[', 'e', ',', 'e', ':', 'k', 'P', 'R', 'O', 'B', 'E', '6', '.'],
 ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
  's', 'e', ',', 'c', 'p', '[', 'e', ',', 'e', ':', 'k', 'P', 'R', 'O', 'B', 'E', '6', '.'],
 ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
  's', 'e', ',', 'b', 'r', 'a', 'n', 'c', 'h', '[', 'e', ',', 'e', ':', 'k', 'P', 'R', 'O', 'B', 'E', '6', '.'],
 ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
  's', 'e', ',', 'q', '[', 'e', ',', 'e', ':', 'k', 'P', 'R', 'O', 'B', 'E', '6', '.'],
 ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
  's', 'e', ',', 'd', '[', 'e', ',', 'e', ':', 'k', 'P', 'R', 'O', 'B', 'E', '6', '.'],
 ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
  's', 'e', ',', 's', 'a', '[', 'e', ',', 'e', ':', 'k', 'P', 'R', 'O', 'B', 'E', '6', '.'],
 ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
  's', 'e', ',', 's', 't', 'o', 'r', 'e', '[', 'e', ',', 'e', ':', 'k', 'P', 'R', 'O', 'B', 'E', '6', '.'],
 ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
  's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k', 'P', 'R', 'O', 'B', 'E', '6', '.'],
 ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
  's', 'e', ',', 'e', 'v', 'e', 'n', '-', 'j', 'o', 'g', '[', 'e', ',', 'e', ':', 'k', 'P', 'R', 'O', 'B', 'E', '6',
  '.'],
 ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
  's', 'e', ',', 'e', 'v', 'e', 'n', '-', 'd', 'r', 'o', 'p', '[', 'e', ',', 'e', ':', 'k', 'P', 'R', 'O', 'B', 'E',
  '6', '.'],
 ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
  's', 'e', ',', 'o', 'd', 'd', '-', 'r', 'e', 'p', 'a', 'i', 'r', '[', 'e', ',', 'e', ':', 'k', 'P', 'R', 'O', 'B',
  'E', '6', '.'],
 ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
  's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k', 'P', 'R', 'O', 'B', 'E', '6', '.'],
 ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'r',
  'i', 'd', 'g', 'e', ',', 'e', ',', 'e', ':', 'k', 'P', 'R', 'O', 'B', 'E', '6', '.'],
 ['c', '4', '3', '-', 'r', '1', '-', 'g', 'u', 'i', 'd', 'e', '-', 'i', 'n', '[', 'e', ',', 'P', 'R', 'O', 'B', 'E',
  '6', '.'],
 ['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ',', 'P', 'R', 'O',
  'B', 'E', '6', '.'],
 ['c', '4', '3', '-', 'r', '1', '-', 'g', 'u', 'i', 'd', 'e', '-', 'f', 'o', 'r', 'k', '[', 'e', ',', 'P', 'R', 'O',
  'B', 'E', '6', '.'],
 ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 's', 't', 'a', 'r', 't', '[', 'e', ',', 'c', 'o',
  'n', 't', 'i', 'n', 'u', 'e', ']'],
 ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 's', 't', 'a', 'r', 't', '[', 'e', ',', 't', 'e',
  'r', 'm', 'i', 'n', 'a', 'l', ']'],
 ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 's', 't', 'a', 'r', 't', '[', 'e', ',', 'd', 'o',
  'r', 'm', 'a', 'n', 't', '-', 'P', 'R', 'O', 'B', 'E', '6', '.'],
 ['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 't', 'a', 'i', 'l', ','],
 ['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'l', 'o', 'w', 'e', 'r', ','],
 ['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'w', 'e', 's', 't', ','],
 ['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'h', 'e', 'a', 'd', ','],
 ['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'b', 'r', 'i', 'd', 'g', 'e', ','],
 ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 't', 'a', 'i', 'l', '-', 'f', 'o', 'r', 'k', '['],
 ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 'l', 'o', 'w', 'e', 'r', '['],
 ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 'w', 'e', 's', 't', '-', 'i', 'n', '['],
 ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 'a', 'r', 'r', 'i', 'v', 'e', '['],
 ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 'u', 'p', 'p', 'e', 'r', '['],
 ['c', '4', '3', '-', 'r', '1', '-', 'r', '2', '-', 'p', 'o', 'r', 't', '[', ']']]

section Q6SER

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Spelling

end Q6SER

/-- Face-label freeness of a family from the class. -/
def Off (F : Tile.Construction.Family.Family String) : Prop :=
  ∀ τ ∈ F.stock, ∀ (e : Direction 3) (l : String), τ e = some l → ¬ P5Cls l

section Drop

open Tile.Construction.Prefix.DropSource

end Drop

section WorkingReset

open Tile.Construction.Prefix.WorkingReset

end WorkingReset

/-- The PROBE launch label the odd seal head emits (even parity, state `HEAD`). -/
abbrev oddLaunch : String := Tile.Construction.Prefix.ProbeReader.labelSpell
    (.north (.lo false .head 3))

section Even

open Tile.Construction.Prefix.EvenStation

end Even

/-- The PROBE launch label the even seal head emits (odd parity, state `HEAD`). -/
abbrev evenLaunch : String := Tile.Construction.Prefix.ProbeReader.labelSpell
    (.north (.lo true .head 3))

end Tile.Construction.FrameZero.ProbeTailOwnBase


