-- Prove2me | Definitions.hex_2d.hex_02.Def_Tile_Construction_Select_Codes_grp
-- name    : Tile_Construction_Select_Codes_grp
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T20:44:23.804245+00:00
-- url     : https://prove2.me/theorems/2d023670-35eb-4cc1-b0e7-b9dee4677f59
-- title:
--   Select.Codes and 14 more modules
-- statement:
--   Definition layer of 15 consecutive source modules of the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`, grouped into one file (each module in its own `section`, in import order): `Tile.Construction.Select.StoreSpelling`, `Tile.Construction.Select.StoreSpellingGrammar`, `Tile.Construction.Select.LaunchHeadSep`, `Tile.Construction.Select.OddElbowFaces`, `Tile.Construction.Select.StoreDescriptorCases`, `Tile.Construction.Select.StoreSpellingClass`, `Tile.Construction.Select.Output`, `Tile.Construction.Select.KeyedSep`, `Tile.Construction.Select.OutputPath`, `Tile.Construction.Select.SpellInj`, `Tile.Construction.Select.OddSpell`, `Tile.Construction.Select.CdSelectRawRegistration`, `Tile.Construction.Select.PathSepData`, `Tile.Construction.Select.PathSep`, `Tile.Construction.Select.Codes`. It contains the definitions, structures and instances of these modules that the Theorem 1.3 nodes need, with the small lemmas those definitions depend on, copied verbatim (`private` dropped, tactic macros expanded).
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Select/StoreSpelling.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Select/StoreSpellingGrammar.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Select/LaunchHeadSep.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Select/OddElbowFaces.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Select/StoreDescriptorCases.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Select/StoreSpellingClass.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Select/Output.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Select/KeyedSep.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Select/OutputPath.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Select/SpellInj.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Select/OddSpell.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Select/CdSelectRawRegistration.lean and 3 more modules

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_c4.hex_97.Def_Tile_Construction_Prefix_ReaderTriggerWord_grp
import Definitions.hex_5d.hex_0e.Def_Tile_Construction_Labels_CDprimeString_grp
import Definitions.hex_60.hex_19.Def_Tile_Construction_Select_Generated
import Definitions.hex_2d.hex_d4.Def_Tile_Construction_Select_Reach
import Definitions.hex_56.hex_97.Def_Tile_Construction_Select_StockSpell
import Definitions.hex_26.hex_73.Def_Tile_Construction_Family_SelectKeyedRoute
import Aesop.Tree.UnsafeQueue
import Batteries.Data.MLList.Basic
import Init.Core
import Init.Data.Char.Basic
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
import Init.Data.String.Lemmas.Splits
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
import Init.Prelude
import Init.System.IO
import Lean.Elab.DocString.Builtin
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk
import Mathlib.Computability.ContextFreeGrammar
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Data.String.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic
import Mathlib.Tactic.FinCases
import Std.Http.Protocol.H1
import Std.Http.Test.Helpers
import Init.Data.Nat.Lemmas
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.PNat.Basic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Aesop.Search.Queue
import Batteries.Data.Fin.Lemmas
import Init.Classical
import Init.Control.Basic
import Init.Control.Id
import Init.Data.Array.Basic
import Init.Data.Array.DecidableEq
import Init.Data.BitVec.Basic
import Init.Data.Bool
import Init.Data.ByteArray.Basic
import Init.Data.ByteArray.Bootstrap
import Init.Data.Cast
import Init.Data.Fin.Basic
import Init.Data.Fin.Fold
import Init.Data.Fin.Lemmas
import Init.Data.Function
import Init.Data.Int.Basic
import Init.Data.Int.DivMod.Basic
import Init.Data.Iterators.Basic
import Init.Data.Iterators.Consumers.Collect
import Init.Data.Iterators.Consumers.Loop
import Init.Data.Iterators.Consumers.Monadic.Collect
import Init.Data.Iterators.Consumers.Monadic.Loop
import Init.Data.Iterators.Lemmas.Consumers.Loop
import Init.Data.List.Attach
import Init.Data.List.Basic
import Init.Data.List.BasicAux
import Init.Data.List.FinRange
import Init.Data.List.Lemmas
import Init.Data.List.OfFn
import Init.Data.List.Perm
import Init.Data.List.Sort.Basic
import Init.Data.List.Sublist
import Init.Data.List.Zip
import Init.Data.Nat.Basic
import Init.Data.Nat.Bitwise.Basic
import Init.Data.Nat.Coprime
import Init.Data.Nat.Div.Basic
import Init.Data.Nat.Gcd
import Init.Data.Nat.Internal.Linear
import Init.Data.Nat.Log2
import Init.Data.Nat.ToString
import Init.Data.Option.Basic
import Init.Data.Option.Lemmas
import Init.Data.Ord.Basic
import Init.Data.Ord.String
import Init.Data.Order.Factories
import Init.Data.Order.PackageFactories
import Init.Data.Rat.Basic
import Init.Data.String.Lemmas.Pattern.Basic
import Init.Data.String.Lemmas.Pattern.String.Basic
import Init.Data.String.Lemmas.StringOrder
import Init.Data.Sum.Basic
import Init.Data.UInt.Basic
import Init.Data.UInt.BasicAux
import Init.Data.Vector.Basic
import Init.Data.Zero
import Init.Ext
import Init.GetElem
import Init.Omega.Coeffs
import Init.Omega.Constraint
import Init.Omega.IntList
import Init.Omega.LinearCombo
import Init.PropLemmas
import Init.SizeOf
import Init.Tactics
import Init.Util
import Init.WF
import Init.WFExtrinsicFix
import Lean
import Lean.Elab.Tactic.Omega
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Fin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Int
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat
import Mathlib
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.EuclideanDomain.Defs
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Notation.Prod
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.CauSeq.Basic
import Mathlib.Algebra.Order.CauSeq.Completion
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Ring.Unbundled.Rat
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Algebra.Ring.Rat
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Int
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Computability.Partrec
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Init
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.Int.SuccPred
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Defs
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Monad
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sort
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Dedup
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Multiset.FinsetOps
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Multiset.Pi
import Mathlib.Data.Multiset.Range
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Multiset.Sum
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Data.NNReal.Defs
import Mathlib.Data.Nat.BinaryRec
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.SuccPred
import Mathlib.Data.Option.NAry
import Mathlib.Data.PNat.Notation
import Mathlib.Data.PNat.Xgcd
import Mathlib.Data.Quot
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Rel
import Mathlib.Data.SProd
import Mathlib.Data.Set.BooleanAlgebra
import Mathlib.Data.Set.CoeSort
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Operations
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Logic.Basic
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.ExistsUnique
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Function.Defs
import Mathlib.Logic.Function.Iterate
import Mathlib.Order.Basic
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.BooleanAlgebra.Defs
import Mathlib.Order.BooleanAlgebra.Set
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Order.Bounds.Defs
import Mathlib.Order.BourbakiWitt
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.CompleteLattice.Defs
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Defs
import Mathlib.Order.ConditionallyCompletePartialOrder.Defs
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Defs.Prop
import Mathlib.Order.Directed
import Mathlib.Order.Disjoint
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Fin.Basic
import Mathlib.Order.GaloisConnection.Basic
import Mathlib.Order.GaloisConnection.Defs
import Mathlib.Order.Heyting.Basic
import Mathlib.Order.Hom.Basic
import Mathlib.Order.Lattice
import Mathlib.Order.Lex
import Mathlib.Order.Notation
import Mathlib.Order.OrderDual
import Mathlib.Order.PiLex
import Mathlib.Order.PropInstances
import Mathlib.Order.RelClasses
import Mathlib.Order.RelIso.Basic
import Mathlib.Order.SetNotation
import Mathlib.Order.SuccPred.Basic
import Mathlib.Order.TypeTags
import Mathlib.Order.WithBot
import Mathlib.Tactic.Abel
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Result
import Mathlib.Tactic.Tauto
import Mathlib.Topology.Bornology.Basic
import Mathlib.Topology.Bornology.Constructions
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Defs.Induced
import Mathlib.Topology.EMetricSpace.Defs
import Mathlib.Topology.Instances.Int
import Mathlib.Topology.MetricSpace.Antilipschitz
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order
import Mathlib.Topology.UniformSpace.Basic
import Mathlib.Topology.UniformSpace.Defs
import Mathlib.Topology.UniformSpace.OfFun
import Std.Data.String.ToNat
import Mathlib.Data.Finset.Fold
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Multiset.Fold
import Mathlib.Data.Nat.Nth
import Mathlib.Logic.Nonempty
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.Nat

-- source: Tile.Construction.Select.StoreSpelling
section

set_option autoImplicit false

namespace Tile.Construction.Select.StoreSpelling

open String String.Slice String.Slice.Pattern String.Slice.Pattern.Model

section Replace

/-- No occurrence of `pat` can start at a byte of `p` (a mismatch witness lies inside `p`).
Same definition as `Tile.Construction.Seed.ForeignLabelCensusHard.NoStartIn`. -/
def NoStartIn (p pat : String) : Prop :=
  ∀ q, q < p.toByteArray.size → ∃ k, k < pat.toByteArray.size ∧
    q + k < p.toByteArray.size ∧ p.toByteArray[q + k]? ≠ pat.toByteArray[k]?

instance (p pat : String) : Decidable (NoStartIn p pat) := by
  unfold NoStartIn; infer_instance

/-- No UTF-8 byte of `x` equals `b`. -/
def NoByte (b : UInt8) (x : String) : Prop :=
  ∀ i (hi : i < x.toByteArray.size), x.toByteArray[i] ≠ b

instance (b : UInt8) (x : String) : Decidable (NoByte b x) := by
  unfold NoByte; infer_instance

end Replace

end Tile.Construction.Select.StoreSpelling



end

-- source: Tile.Construction.Select.StoreSpellingGrammar
section

set_option autoImplicit false

namespace Tile.Construction.Select.StoreSpelling

/-- The 14 literal heads after `c43-r1-BF0` of the non-store side-`0` spellings. -/
def qHeads : List (List Char) :=
  [[':', 'e'], [':', 'g'],
    [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7',
      '[', 'b', 'a', 's', 'e', ',', 'b'],
    [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7',
      '[', 'b', 'a', 's', 'e', ',', 'c'],
    [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7',
      '[', 'b', 'a', 's', 'e', ',', 'd'],
    [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7',
      '[', 'b', 'a', 's', 'e', ',', 'e'],
    [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7',
      '[', 'b', 'a', 's', 'e', ',', 'l'],
    [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7',
      '[', 'b', 'a', 's', 'e', ',', 'n'],
    [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7',
      '[', 'b', 'a', 's', 'e', ',', 'o'],
    [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7',
      '[', 'b', 'a', 's', 'e', ',', 'q'],
    [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7',
      '[', 'b', 'a', 's', 'e', ',', 'r'],
    [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7',
      '[', 'b', 'a', 's', 'e', ',', 's', 'a'],
    [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'r'],
    [':', 'r']]

/-- `c43-r1-BF0`. -/
def bf0Chars : List Char := ['c', '4', '3', '-', 'r', '1', '-', 'B', 'F', '0']

/-- `:north[north17[base,store[`. -/
def storeChars : List Char :=
  [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7',
    '[', 'b', 'a', 's', 'e', ',',
    's', 't', 'o', 'r', 'e', '[']

/-- `c43-r1-BF0:north[north17[base,store[p,p:k{0},r,w,p:k{1},T]]]`. -/
def shapeChars (p0 r w tl : List Char) : List Char :=
  bf0Chars ++ (storeChars ++ (p0 ++ (',' :: (p0 ++ (':' :: 'k' :: '{' :: '0' :: '}' :: ',' ::
    (r ++ (',' :: (w ++ (',' :: (p0 ++ (':' :: 'k' :: '{' :: '1' :: '}' :: ',' ::
    (tl ++ [']', ']', ']']))))))))))))

/-- A store shape: class code, parity letter `p`, read field `r`, write field `w`, tail `T`. -/
abbrev Shape := Nat × List Char × List Char × List Char × List Char

/-- The 20 store-shaped templates (even: 8, odd: 12). -/
def storeShapes : Bool → List Shape
  | false =>
    [(112, ['e'], ['0'], ['0'], ['s', 'a', '-', 's', 'b']),
      (123, ['e'], ['0'], ['0'], ['s', 'b', '-', 's', 'c']),
      (184, ['e'], ['0'], ['1'], ['s', 'a', '-', 's', 'b']),
      (185, ['e'], ['0'], ['1'], ['s', 'b', '-', 's', 'c']),
      (235, ['e'], ['1'], ['0'], ['s', 'a', '-', 's', 'b']),
      (236, ['e'], ['1'], ['0'], ['s', 'b', '-', 's', 'c']),
      (286, ['e'], ['1'], ['1'], ['s', 'a', '-', 's', 'b']),
      (287, ['e'], ['1'], ['1'], ['s', 'b', '-', 's', 'c'])]
  | true =>
    [(7, ['o'], ['0'], ['0'], ['s', 'b', '-', 's', 'c']),
      (116, ['o'], ['0'], ['0'], ['s', 'a', '-', 's', 'a', '2']),
      (127, ['o'], ['0'], ['0'], ['s', 'a', '-', 's', 'b']),
      (138, ['o'], ['0'], ['1'], ['s', 'b', '-', 's', 'c']),
      (194, ['o'], ['0'], ['1'], ['s', 'a', '-', 's', 'a', '2']),
      (195, ['o'], ['0'], ['1'], ['s', 'a', '-', 's', 'b']),
      (196, ['o'], ['1'], ['0'], ['s', 'b', '-', 's', 'c']),
      (251, ['o'], ['1'], ['0'], ['s', 'a', '-', 's', 'a', '2']),
      (252, ['o'], ['1'], ['0'], ['s', 'a', '-', 's', 'b']),
      (253, ['o'], ['1'], ['1'], ['s', 'b', '-', 's', 'c']),
      (308, ['o'], ['1'], ['1'], ['s', 'a', '-', 's', 'a', '2']),
      (309, ['o'], ['1'], ['1'], ['s', 'a', '-', 's', 'b'])]

/-- `c43-r1-FUP0`. -/
def fupChars : List Char := ['c', '4', '3', '-', 'r', '1', '-', 'F', 'U', 'P', '0']

/-- `c43-r1-n`. -/
def lftChars : List Char := ['c', '4', '3', '-', 'r', '1', '-', 'n']

/-- `f n x₀ && f (n+1) x₁ && …`. -/
def allIdx {α : Type} (f : Nat → α → Bool) : Nat → List α → Bool
  | _, [] => true
  | n, x :: xs => f n x && allIdx f (n + 1) xs

end Tile.Construction.Select.StoreSpelling



end

-- source: Tile.Construction.Select.LaunchHeadSep
section

set_option autoImplicit false

namespace Tile.Construction.Select.StoreSpelling

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Select.Select (Label)

open Tile.Construction.Native.CommonSelectSourceDecoder (StateName)

/-- `P5`: the even launch head. -/
def P5 : String := ":north[north17[base,lo[e,e:k"

/-- `P37`: the even head-label head. -/
def P37 : String := ":reset-start[e,"

end Tile.Construction.Select.StoreSpelling



end

-- source: Tile.Construction.Select.OddElbowFaces
section

set_option autoImplicit false

namespace Tile.Construction.Select.OddElbowFaces

open Tile.ATAM Tile.Geometry

open Tile.Construction.Select.Select

open Tile.Checker.CBPDescriptor

attribute [local irreducible] Data.stock Data.rows

/-- The source names the second bond SA-to-SB, with both row bits retained. -/
def secondStoreRole : Bool → Bool → StoreRole true
  | false, false => .o_r0_w0_sa_sb
  | false, true => .o_r0_w1_sa_sb
  | true, false => .o_r1_w0_sa_sb
  | true, true => .o_r1_w1_sa_sb

end Tile.Construction.Select.OddElbowFaces



end

-- source: Tile.Construction.Select.StoreDescriptorCases
section

set_option autoImplicit false

namespace Tile.Construction.Select.StoreSpelling

open Tile.Checker.CBPDescriptor

/-- A structured role projected into the existing store-shape vocabulary. -/
def descriptorStoreShape {odd : Bool} (role : StoreRole odd) : Shape :=
  (role.classIndex, role.fields.1.toList,
    if role.fields.2.1 then ['1'] else ['0'],
    if role.fields.2.2.1 then ['1'] else ['0'], role.fields.2.2.2.toList)

end Tile.Construction.Select.StoreSpelling



end

-- source: Tile.Construction.Select.StoreSpellingClass
section

set_option autoImplicit false

namespace Tile.Construction.Select.StoreSpelling

open Tile.Construction.Family.SelectSpelling Tile.Construction.Prefix.Q6ECodebook

open Tile.Construction.Native.CommonSelectSourceDecoder (StateName)

open Tile.Construction.Select.Select (Label)

/-- `Tile.Construction.Native.CommonSelectSourceDecoder.bitText`, verbatim. -/
def bitTextU (bp : Bool) : String := if bp then "1" else "0"

/-- `Tile.Construction.Native.CommonSelectSourceDecoder.stateSpell`, verbatim. -/
def stateSpellU (p : Tile.Construction.Labels.SourceSpell.Parity) (s : StateName) : String :=
  p.text ++ ":k" ++ s.text

/-- `Tile.Construction.Native.CommonSelectSourceDecoder.wrap`, verbatim. -/
def wrapU (d : Fin 4) (raw : String) : String :=
  Tile.Construction.Labels.SourceSpell.pfx ("BF" ++ toString d.val)
    (Tile.Construction.Labels.SourceSpell.rlab "north"
        [Tile.Construction.Labels.SourceSpell.lab "north17" ["base", raw]])

/-- `Tile.Construction.Native.CommonSelectSourceDecoder.storeLabel`, verbatim. -/
def storeLabelU (d : Fin 4) (p : Tile.Construction.Labels.SourceSpell.Parity) (bp : Bool)
    (s t : StateName) : String :=
  wrapU d (Tile.Construction.Labels.SourceSpell.lab "store"
    [p.text, stateSpellU p s, "0", bitTextU bp, stateSpellU p t,
      match p with | .e => "sa-sb" | .o => "sa-sa2"])

/-- `Tile.Construction.Native.SelectClassifier.storeClass`, verbatim. -/
def storeClassU (odd bp : Bool) : Nat :=
  if odd then (if bp then 194 else 116) else (if bp then 184 else 112)

/-- The parity's store tail. -/
def tailText (p : Tile.Construction.Labels.SourceSpell.Parity) : String :=
  match p with | .e => "sa-sb" | .o => "sa-sa2"

/-- No byte of `A` equals `b`. -/
def NoByteBA (b : UInt8) (A : ByteArray) : Prop :=
  ∀ i (hi : i < A.size), A[i] ≠ b

instance (b : UInt8) (A : ByteArray) : Decidable (NoByteBA b A) :=
  inferInstanceAs (Decidable (∀ i (hi : i < A.size), A[i] ≠ b))

/-- `:north[north17[base,store[p,p:k` (after `c43-r1-BF0`, before `{0}`). -/
def headS (P0 : String) : String := String.ofList storeChars ++ (P0 ++ ("," ++ (P0 ++ ":k")))

/-- `,r,w,p:k` (between `{0}` and `{1}`). -/
def midS (P0 R W : String) : String := "," ++ (R ++ ("," ++ (W ++ ("," ++ (P0 ++ ":k")))))

/-- `,T]]]` (after `{1}`). -/
def endS (TL : String) : String := "," ++ (TL ++ "]]]")

/-- No `{`, `B`, `F` byte. -/
def NoB (x : String) : Prop := NoByte 123 x ∧ NoByte 66 x ∧ NoByte 70 x

instance (x : String) : Decidable (NoB x) := by
  unfold NoB; infer_instance

end Tile.Construction.Select.StoreSpelling



end

-- source: Tile.Construction.Select.Output
section

set_option autoImplicit false

namespace Tile.Construction.Select.Output

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Select.Select

open Tile.Construction.Encoding.SelectionAutomaton (Act)

open Tile.Construction.Passes.Out.CarriedWord (Sym SState selectStep scanO)

/-- A flag symbol. -/
def isFlag : Sym → Bool
  | .flag _ _ _ => true
  | _ => false

/-- The ordinal and act of a step at a LIVE flag (the only steps that read the schedule). -/
def liveEntry (q : SState) (s : Sym) (a : Act) : List (ℕ × Act) :=
  if q.live && isFlag s then [(q.ord, a)] else []

/-- A SELECT run in which every symbol may use its own act, recording the act of each LIVE
flag with its ordinal. -/
inductive ARun : SState → List Sym → List Sym → SState → List (ℕ × Act) → Prop
  | nil (q : SState) : ARun q [] [] q []
  | cons (q : SState) (s s' : Sym) (q1 : SState) (l l' : List Sym) (q2 : SState)
      (used : List (ℕ × Act)) (a : Act) (h : selectStep (fun _ => a) q s = some (s', q1))
      (t : ARun q1 l l' q2 used) :
      ARun q (s :: l) (s' :: l') q2 (liveEntry q s a ++ used)

open Tile.Construction.Passes.Out.CarriedWord (flagSyms segSyms recSyms recsFrom render preSyms postSyms segsOf selInMarks)

variable (code : CanonicalTargetCode 2) (hcode : code.Valid)

end Tile.Construction.Select.Output



end

-- source: Tile.Construction.Select.KeyedSep
section

set_option autoImplicit false

namespace Tile.Construction.Select.StoreSpelling

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Select.Select (Label)

open Tile.Construction.Family.SelectKeyedRoute (Key Port)

/-- `c43-r1-BF<k>` + `P5`. -/
def P5full (k : Fin 4) : List Char := ("c43-r1-BF" ++ toString k.val ++ P5).toList

/-- `c43-r1-BF<k>` + `P37`. -/
def P37full (k : Fin 4) : List Char := ("c43-r1-BF" ++ toString k.val ++ P37).toList

/-- The digit character of a side. -/
def digitChar (k : Fin 4) : Char := Char.ofNat (48 + k.val)

/-- The first characters of the stem of a port other than the launch. -/
def stemHead : Port → List Char
  | .tailEdge _ => ['e', 'd', 'g', 'e', '[']
  | .lowerEdge _ _ => ['e', 'd', 'g', 'e', '[']
  | .westEdge _ => ['e', 'd', 'g', 'e', '[']
  | .headEdge _ => ['e', 'd', 'g', 'e', '[']
  | .tailFork => ['r', 'e', 's', 'e', 't', '-', 't']
  | .resetLower _ => ['r', 'e', 's', 'e', 't', '-', 'l']
  | .resetWestIn => ['r', 'e', 's', 'e', 't', '-', 'w']
  | .resetArrive => ['r', 'e', 's', 'e', 't', '-', 'a']
  | .resetUpper => ['r', 'e', 's', 'e', 't', '-', 'u']
  | .launch => []

/-- The six stem heads. -/
def heads : List (List Char) :=
  [['e', 'd', 'g', 'e', '['], ['r', 'e', 's', 'e', 't', '-', 't'],
    ['r', 'e', 's', 'e', 't', '-', 'l'], ['r', 'e', 's', 'e', 't', '-', 'w'],
    ['r', 'e', 's', 'e', 't', '-', 'a'],
    ['r', 'e', 's', 'e', 't', '-', 'u']]

/-- `c43-r1-BF<k>:`, as characters. -/
def preK (k : Fin 4) : List Char := ("c43-r1-BF" ++ toString k.val ++ ":").toList

end Tile.Construction.Select.StoreSpelling



end

-- source: Tile.Construction.Select.OutputPath
section

set_option autoImplicit false

namespace Tile.Construction.Select.PrefixEffect

open Tile.Construction.Select.Select

/-- An actual option path with its emitted output retained as an index. -/
inductive OutputPath (D : Data) : Nat → List Bool → List Bool → Nat → Prop
  | nil (s : Nat) : OutputPath D s [] [] s
  | cons (s : Nat) (b : Bool) (bs out : List Bool) (t : Nat) (r : Row)
      (hr : r ∈ D.rows) (hs : r.s = s) (hb : r.b = b)
      (hk : 4 ≤ D.keyOf s) (h : OutputPath D r.t bs out t) :
      OutputPath D s (b :: bs) (r.bp :: out) t

end Tile.Construction.Select.PrefixEffect



end

-- source: Tile.Construction.Select.SpellInj
section

set_option autoImplicit false

namespace Tile.Construction.Select.SpellInj

open String String.Slice String.Slice.Pattern String.Slice.Pattern.Model

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Select.StoreSpelling

open Tile.Construction.Prefix.Q6ECodebook (asciiDecode)

open Tile.Construction.Select.Select (Label)

open Tile.Construction.Native.CommonSelectSourceDecoder (StateName)

/-- No occurrence of `pat` lies inside `p` (starts near the end are not constrained). -/
def NoOcc (p pat : String) : Prop :=
  ∀ q, q < p.toByteArray.size → q + pat.toByteArray.size ≤ p.toByteArray.size →
    ∃ k, k < pat.toByteArray.size ∧ p.toByteArray[q + k]? ≠ pat.toByteArray[k]?

instance (p pat : String) : Decidable (NoOcc p pat) := by
  unfold NoOcc; infer_instance

/-- An even template `c43-r1-BF0 ++ P ++ {0} ++ mid ++ {1} ++ suf`, cut at its placeholders
(arity `ar`, key mode `km`). -/
structure TEntry where
  ar : ℕ
  km : Bool
  P : List Char
  mid : List Char
  suf : List Char
deriving DecidableEq

/-- The template text of an entry. -/
def TEntry.tmpl (E : TEntry) : String :=
  "c43-r1-BF0" ++ match E.ar with
    | 0 => String.ofList E.P
    | 1 => String.ofList E.P ++ ("{0}" ++ String.ofList E.suf)
    | _ => String.ofList E.P ++ ("{0}" ++ (String.ofList E.mid ++ ("{1}" ++ String.ofList E.suf)))

def injTbl : List TEntry := [
  ⟨0, false, [':', 'e', 'd', 'g', 'e', '[', 't', 'a', 'i', 'l', ',', 'e', ',', '0', ']', '#', 'A',
      'L', 'I', 'G', 'N'], [], []⟩,
  ⟨0, false, [':', 'e', 'd', 'g', 'e', '[', 't', 'a', 'i', 'l', ',', 'e', ',', '0', ']', '#', 'F',
      'U', 'P'], [], []⟩,
  ⟨0, false, [':', 'e', 'd', 'g', 'e', '[', 't', 'a', 'i', 'l', ',', 'e', ',', '0', ']', '#', 'P',
      'A', 'C', 'E'], [], []⟩,
  ⟨0, false, [':', 'e', 'd', 'g', 'e', '[', 't', 'a', 'i', 'l', ',', 'e', ',', '0', ']', '#', 'b',
      't', 'e', 'r', 'm'], [], []⟩,
  ⟨1, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'l', 'n', '[', 'e', ',', 'e', ':', 'k'], [], [',', '0', ']', ']', ']']⟩,
  ⟨1, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'l', 'o', '[', 'e', ',', 'e', ':', 'k'], [], [',', '3', ']', ']', ']']⟩,
  ⟨1, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'l', 'n', '[', 'e', ',', 'e', ':', 'k'], [], [',', '1', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '0', ',', 'e', ':', 'k'], [',', '0', ']', ']', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '3', '6', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '3', '7', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '3', '8', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '3', '9', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '4', '0', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '4', '1', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '4', '2', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '4', '3', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '4', '4', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '4', '5', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '0', ',', 'e', ':', 'k'], [',', '1', ']', ']', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '4', '6', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '4', '7', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '4', '8', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '4', '9', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '5', '0', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '5', '1', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '5', '2', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '5', '3', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '5', '4', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '5', '5', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '0', ',', 'e', ':', 'k'], [',', '2', ']', ']', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '5', '6', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '5', '7', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '5', '8', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '5', '9', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '6', '0', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '6', '1', ']']⟩,
  ⟨1, false, [':', 'g', 'u', 'i', 'd', 'e', '-', 'f', 'o', 'r', 'k', '[', 'e', ','], [], [']']⟩,
  ⟨1, true, [':', 'r', 'e', 's', 'e', 't', '-', 's', 't', 'a', 'r', 't', '[', 'e', ','], [], [']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '0', ',', 'e', ':', 'k'], [',', '3', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '0', ',', 'e', ':', 'k'], [',', '4', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '0', ',', 'e', ':', 'k'], [',', '5', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '0', ',', 'e', ':', 'k'], [',', '6', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '0', ',', 'e', ':', 'k'], [',', '7', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '0', ',', 'e', ':', 'k'], [',', '8', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '0', ',', 'e', ':', 'k'], [',', '9', ']', ']', ']']⟩,
  ⟨1, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'b', 'i', '[', 'e', ',', 'e', ':', 'k'], [], [']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '0', ',', 'e', ':', 'k'], [',', '1', '0', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '0', ',', 'e', ':', 'k'], [',', '1', '1', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '0', ',', 'e', ':', 'k'], [',', '1', '2', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '0', ',', 'e', ':', 'k'], [',', '1', '3', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '0', ',', 'e', ':', 'k'], [',', '1', '4', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '0', ',', 'e', ':', 'k'], [',', '1', '5', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '0', ',', 'e', ':', 'k'], [',', '1', '6', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '0', ',', 'e', ':', 'k'], [',', '1', '7', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'r',
      'i', 'd', 'g', 'e', ',', 'e', ',', 'e', ':', 'k'], [',', '0', ',', '0', ',', 'e', ':', 'k'],
      [',', '0', ',', 'i', 'n', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'r',
      'i', 'd', 'g', 'e', ',', 'e', ',', 'e', ':', 'k'], [',', '0', ',', '0', ',', 'e', ':', 'k'],
      [',', '0', ',', 'o', 'u', 't', ']', ']']⟩,
  ⟨1, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'c', 'p', '[', 'e', ',', 'e', ':', 'k'], [], [']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'e', 'v', 'e', 'n', '-', 'j', 'o', 'g', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '0', ',', 'e', ':', 'k'], [',', '0', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'e', 'v', 'e', 'n', '-', 'j', 'o', 'g', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '0', ',', 'e', ':', 'k'], [',', '1', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'e', 'v', 'e', 'n', '-', 'd', 'r', 'o', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '0', ',', 'e', ':', 'k'], [',', '0', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'e', 'v', 'e', 'n', '-', 'd', 'r', 'o', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '0', ',', 'e', ':', 'k'], [',', '1', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '0', ',', 'e', ':', 'k'], [',', '0', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '0', ',', 'e', ':', 'k'], [',', '1', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '0', ',', 'e', ':', 'k'], [',', '2', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '0', ',', 'e', ':', 'k'], [',', '3', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'r',
      'i', 'd', 'g', 'e', ',', 'e', ',', 'e', ':', 'k'], [',', '0', ',', '0', ',', 'e', ':', 'k'],
      [',', '1', ',', 'i', 'n', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'r',
      'i', 'd', 'g', 'e', ',', 'e', ',', 'e', ':', 'k'], [',', '0', ',', '0', ',', 'e', ':', 'k'],
      [',', '1', ',', 'o', 'u', 't', ']', ']']⟩,
  ⟨1, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'b', 'r', 'a', 'n', 'c', 'h', '[', 'e', ',', 'e', ':', 'k'], [],
      [',', '0', ']', ']', ']']⟩,
  ⟨1, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'b', 'r', 'a', 'n', 'c', 'h', '[', 'e', ',', 'e', ':', 'k'], [],
      [',', '1', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '0', ',', 'e', ':', 'k'], [',', '5', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '0', ',', 'e', ':', 'k'], [',', '6', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '0', ',', 'e', ':', 'k'], [',', '7', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '0', ',', 'e', ':', 'k'], [',', '8', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '0', ',', 'e', ':', 'k'], [',', '9', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '0', ',', 'e', ':', 'k'], [',', '1', '0', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '0', ',', 'e', ':', 'k'], [',', '1', '1', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '0', ',', 'e', ':', 'k'], [',', '1', '2', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '0', ',', 'e', ':', 'k'], [',', '1', '3', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '0', ',', 'e', ':', 'k'], [',', '1', '4', ']', ']', ']']⟩,
  ⟨1, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'q', '[', 'e', ',', 'e', ':', 'k'], [], [',', '0', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '0', ',', 'e', ':', 'k'], [',', '1', '5', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '0', ',', 'e', ':', 'k'], [',', '1', '6', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '0', ',', 'e', ':', 'k'], [',', '1', '7', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '0', ',', 'e', ':', 'k'], [',', '1', '8', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '0', ',', 'e', ':', 'k'], [',', '1', '9', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '0', ',', 'e', ':', 'k'], [',', '2', '0', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '0', ',', 'e', ':', 'k'], [',', '2', '1', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '0', ',', 'e', ':', 'k'], [',', '2', '2', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '0', ',', 'e', ':', 'k'], [',', '2', '3', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '0', ',', 'e', ':', 'k'], [',', '2', '4', ']', ']', ']']⟩,
  ⟨1, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'd', '[', 'e', ',', 'e', ':', 'k'], [], [',', '0', ']', ']', ']']⟩,
  ⟨1, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'l', 'o', '[', 'e', ',', 'e', ':', 'k'], [], [',', '0', ']', ']', ']']⟩,
  ⟨1, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'l', 'o', '[', 'e', ',', 'e', ':', 'k'], [], [',', '1', ']', ']', ']']⟩,
  ⟨1, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'l', 'o', '[', 'e', ',', 'e', ':', 'k'], [], [',', '2', ']', ']', ']']⟩,
  ⟨1, false, [':', 'g', 'u', 'i', 'd', 'e', '-', 'i', 'n', '[', 'e', ','], [], [']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '0', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '1', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '2', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '3', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '4', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '5', ']']⟩,
  ⟨1, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 's', 'a', '[', 'e', ',', 'e', ':', 'k'], [], [',', '0', ']', ']', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '6', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '7', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '8', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '9', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '1', '0', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '1', '1', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '1', '2', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '1', '3', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '1', '4', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '1', '5', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 's', 't', 'o', 'r', 'e', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '0', ',', 'e', ':', 'k'], [',', 's', 'a', '-', 's', 'b', ']', ']', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '1', '6', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '1', '7', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '1', '8', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '1', '9', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '2', '0', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '2', '1', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '2', '2', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '2', '3', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '2', '4', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '2', '5', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 's', 't', 'o', 'r', 'e', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '0', ',', 'e', ':', 'k'], [',', 's', 'b', '-', 's', 'c', ']', ']', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '2', '6', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '2', '7', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '2', '8', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '2', '9', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '3', '0', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '3', '1', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '3', '2', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '3', '3', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '3', '4', ']']⟩,
  ⟨1, false, [':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e', ','], [],
      [',', '3', '5', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '1', ',', 'e', ':', 'k'], [',', '0', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '1', ',', 'e', ':', 'k'], [',', '1', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '1', ',', 'e', ':', 'k'], [',', '2', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '1', ',', 'e', ':', 'k'], [',', '3', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '1', ',', 'e', ':', 'k'], [',', '4', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '1', ',', 'e', ':', 'k'], [',', '5', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '1', ',', 'e', ':', 'k'], [',', '6', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '1', ',', 'e', ':', 'k'], [',', '7', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '1', ',', 'e', ':', 'k'], [',', '8', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '1', ',', 'e', ':', 'k'], [',', '9', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '1', ',', 'e', ':', 'k'], [',', '1', '0', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '1', ',', 'e', ':', 'k'], [',', '1', '1', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '1', ',', 'e', ':', 'k'], [',', '1', '2', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '1', ',', 'e', ':', 'k'], [',', '1', '3', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '1', ',', 'e', ':', 'k'], [',', '1', '4', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '1', ',', 'e', ':', 'k'], [',', '1', '5', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'r',
      'i', 'd', 'g', 'e', ',', 'e', ',', 'e', ':', 'k'], [',', '0', ',', '1', ',', 'e', ':', 'k'],
      [',', '0', ',', 'i', 'n', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'r',
      'i', 'd', 'g', 'e', ',', 'e', ',', 'e', ':', 'k'], [',', '0', ',', '1', ',', 'e', ':', 'k'],
      [',', '0', ',', 'o', 'u', 't', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'e', 'v', 'e', 'n', '-', 'j', 'o', 'g', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '1', ',', 'e', ':', 'k'], [',', '0', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'e', 'v', 'e', 'n', '-', 'j', 'o', 'g', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '1', ',', 'e', ':', 'k'], [',', '1', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'e', 'v', 'e', 'n', '-', 'd', 'r', 'o', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '1', ',', 'e', ':', 'k'], [',', '0', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'e', 'v', 'e', 'n', '-', 'd', 'r', 'o', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '1', ',', 'e', ':', 'k'], [',', '1', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '1', ',', 'e', ':', 'k'], [',', '0', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '1', ',', 'e', ':', 'k'], [',', '1', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '1', ',', 'e', ':', 'k'], [',', '2', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '1', ',', 'e', ':', 'k'], [',', '3', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '1', ',', 'e', ':', 'k'], [',', '4', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '1', ',', 'e', ':', 'k'], [',', '5', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '1', ',', 'e', ':', 'k'], [',', '6', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '1', ',', 'e', ':', 'k'], [',', '7', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'r',
      'i', 'd', 'g', 'e', ',', 'e', ',', 'e', ':', 'k'], [',', '0', ',', '1', ',', 'e', ':', 'k'],
      [',', '1', ',', 'i', 'n', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'r',
      'i', 'd', 'g', 'e', ',', 'e', ',', 'e', ':', 'k'], [',', '0', ',', '1', ',', 'e', ':', 'k'],
      [',', '1', ',', 'o', 'u', 't', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '1', ',', 'e', ':', 'k'], [',', '9', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '1', ',', 'e', ':', 'k'], [',', '1', '0', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '1', ',', 'e', ':', 'k'], [',', '1', '1', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '1', ',', 'e', ':', 'k'], [',', '1', '2', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '1', ',', 'e', ':', 'k'], [',', '1', '3', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '1', ',', 'e', ':', 'k'], [',', '1', '4', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '1', ',', 'e', ':', 'k'], [',', '1', '5', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '1', ',', 'e', ':', 'k'], [',', '1', '6', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '1', ',', 'e', ':', 'k'], [',', '1', '7', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '1', ',', 'e', ':', 'k'], [',', '1', '8', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '1', ',', 'e', ':', 'k'], [',', '1', '9', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '1', ',', 'e', ':', 'k'], [',', '2', '0', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '1', ',', 'e', ':', 'k'], [',', '2', '1', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '1', ',', 'e', ':', 'k'], [',', '2', '2', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '1', ',', 'e', ':', 'k'], [',', '2', '3', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '1', ',', 'e', ':', 'k'], [',', '2', '4', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '1', ',', 'e', ':', 'k'], [',', '2', '5', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '1', ',', 'e', ':', 'k'], [',', '2', '6', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 's', 't', 'o', 'r', 'e', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '1', ',', 'e', ':', 'k'], [',', 's', 'a', '-', 's', 'b', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 's', 't', 'o', 'r', 'e', '[', 'e', ',', 'e', ':', 'k'],
      [',', '0', ',', '1', ',', 'e', ':', 'k'], [',', 's', 'b', '-', 's', 'c', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '0', ',', 'e', ':', 'k'], [',', '0', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '0', ',', 'e', ':', 'k'], [',', '1', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '0', ',', 'e', ':', 'k'], [',', '2', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '0', ',', 'e', ':', 'k'], [',', '3', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '0', ',', 'e', ':', 'k'], [',', '4', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '0', ',', 'e', ':', 'k'], [',', '5', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '0', ',', 'e', ':', 'k'], [',', '6', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '0', ',', 'e', ':', 'k'], [',', '7', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '0', ',', 'e', ':', 'k'], [',', '8', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '0', ',', 'e', ':', 'k'], [',', '9', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '0', ',', 'e', ':', 'k'], [',', '1', '0', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '0', ',', 'e', ':', 'k'], [',', '1', '1', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '0', ',', 'e', ':', 'k'], [',', '1', '2', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '0', ',', 'e', ':', 'k'], [',', '1', '3', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'r',
      'i', 'd', 'g', 'e', ',', 'e', ',', 'e', ':', 'k'], [',', '1', ',', '0', ',', 'e', ':', 'k'],
      [',', '0', ',', 'i', 'n', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'r',
      'i', 'd', 'g', 'e', ',', 'e', ',', 'e', ':', 'k'], [',', '1', ',', '0', ',', 'e', ':', 'k'],
      [',', '0', ',', 'o', 'u', 't', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'e', 'v', 'e', 'n', '-', 'j', 'o', 'g', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '0', ',', 'e', ':', 'k'], [',', '0', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'e', 'v', 'e', 'n', '-', 'j', 'o', 'g', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '0', ',', 'e', ':', 'k'], [',', '1', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'e', 'v', 'e', 'n', '-', 'd', 'r', 'o', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '0', ',', 'e', ':', 'k'], [',', '0', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'e', 'v', 'e', 'n', '-', 'd', 'r', 'o', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '0', ',', 'e', ':', 'k'], [',', '1', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '0', ',', 'e', ':', 'k'], [',', '0', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '0', ',', 'e', ':', 'k'], [',', '1', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '0', ',', 'e', ':', 'k'], [',', '2', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '0', ',', 'e', ':', 'k'], [',', '3', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'r',
      'i', 'd', 'g', 'e', ',', 'e', ',', 'e', ':', 'k'], [',', '1', ',', '0', ',', 'e', ':', 'k'],
      [',', '1', ',', 'i', 'n', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'r',
      'i', 'd', 'g', 'e', ',', 'e', ',', 'e', ':', 'k'], [',', '1', ',', '0', ',', 'e', ':', 'k'],
      [',', '1', ',', 'o', 'u', 't', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '0', ',', 'e', ':', 'k'], [',', '5', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '0', ',', 'e', ':', 'k'], [',', '6', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '0', ',', 'e', ':', 'k'], [',', '7', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '0', ',', 'e', ':', 'k'], [',', '8', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '0', ',', 'e', ':', 'k'], [',', '9', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '0', ',', 'e', ':', 'k'], [',', '1', '0', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '0', ',', 'e', ':', 'k'], [',', '1', '1', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '0', ',', 'e', ':', 'k'], [',', '1', '2', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '0', ',', 'e', ':', 'k'], [',', '1', '3', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '0', ',', 'e', ':', 'k'], [',', '1', '4', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '0', ',', 'e', ':', 'k'], [',', '1', '5', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '0', ',', 'e', ':', 'k'], [',', '1', '6', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '0', ',', 'e', ':', 'k'], [',', '1', '7', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '0', ',', 'e', ':', 'k'], [',', '1', '8', ']', ']', ']']⟩,
  ⟨1, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'q', '[', 'e', ',', 'e', ':', 'k'], [], [',', '1', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '0', ',', 'e', ':', 'k'], [',', '1', '9', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '0', ',', 'e', ':', 'k'], [',', '2', '0', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '0', ',', 'e', ':', 'k'], [',', '2', '1', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '0', ',', 'e', ':', 'k'], [',', '2', '2', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '0', ',', 'e', ':', 'k'], [',', '2', '3', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '0', ',', 'e', ':', 'k'], [',', '2', '4', ']', ']', ']']⟩,
  ⟨1, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'd', '[', 'e', ',', 'e', ':', 'k'], [], [',', '1', ']', ']', ']']⟩,
  ⟨1, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 's', 'a', '[', 'e', ',', 'e', ':', 'k'], [], [',', '1', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 's', 't', 'o', 'r', 'e', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '0', ',', 'e', ':', 'k'], [',', 's', 'a', '-', 's', 'b', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 's', 't', 'o', 'r', 'e', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '0', ',', 'e', ':', 'k'], [',', 's', 'b', '-', 's', 'c', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '1', ',', 'e', ':', 'k'], [',', '0', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '1', ',', 'e', ':', 'k'], [',', '1', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '1', ',', 'e', ':', 'k'], [',', '2', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '1', ',', 'e', ':', 'k'], [',', '3', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '1', ',', 'e', ':', 'k'], [',', '4', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '1', ',', 'e', ':', 'k'], [',', '5', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '1', ',', 'e', ':', 'k'], [',', '6', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '1', ',', 'e', ':', 'k'], [',', '7', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '1', ',', 'e', ':', 'k'], [',', '8', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '1', ',', 'e', ':', 'k'], [',', '9', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '1', ',', 'e', ':', 'k'], [',', '1', '0', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'n', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '1', ',', 'e', ':', 'k'], [',', '1', '1', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'r',
      'i', 'd', 'g', 'e', ',', 'e', ',', 'e', ':', 'k'], [',', '1', ',', '1', ',', 'e', ':', 'k'],
      [',', '0', ',', 'i', 'n', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'r',
      'i', 'd', 'g', 'e', ',', 'e', ',', 'e', ':', 'k'], [',', '1', ',', '1', ',', 'e', ':', 'k'],
      [',', '0', ',', 'o', 'u', 't', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'e', 'v', 'e', 'n', '-', 'j', 'o', 'g', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '1', ',', 'e', ':', 'k'], [',', '0', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'e', 'v', 'e', 'n', '-', 'j', 'o', 'g', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '1', ',', 'e', ':', 'k'], [',', '1', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'e', 'v', 'e', 'n', '-', 'd', 'r', 'o', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '1', ',', 'e', ':', 'k'], [',', '0', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'e', 'v', 'e', 'n', '-', 'd', 'r', 'o', 'p', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '1', ',', 'e', ':', 'k'], [',', '1', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '1', ',', 'e', ':', 'k'], [',', '0', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '1', ',', 'e', ':', 'k'], [',', '1', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '1', ',', 'e', ':', 'k'], [',', '2', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '1', ',', 'e', ':', 'k'], [',', '3', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '1', ',', 'e', ':', 'k'], [',', '4', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '1', ',', 'e', ':', 'k'], [',', '5', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '1', ',', 'e', ':', 'k'], [',', '6', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '1', ',', 'e', ':', 'k'], [',', '7', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'r',
      'i', 'd', 'g', 'e', ',', 'e', ',', 'e', ':', 'k'], [',', '1', ',', '1', ',', 'e', ':', 'k'],
      [',', '1', ',', 'i', 'n', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'r',
      'i', 'd', 'g', 'e', ',', 'e', ',', 'e', ':', 'k'], [',', '1', ',', '1', ',', 'e', ':', 'k'],
      [',', '1', ',', 'o', 'u', 't', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '1', ',', 'e', ':', 'k'], [',', '9', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '1', ',', 'e', ':', 'k'], [',', '1', '0', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '1', ',', 'e', ':', 'k'], [',', '1', '1', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '1', ',', 'e', ':', 'k'], [',', '1', '2', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '1', ',', 'e', ':', 'k'], [',', '1', '3', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '1', ',', 'e', ':', 'k'], [',', '1', '4', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '1', ',', 'e', ':', 'k'], [',', '1', '5', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '1', ',', 'e', ':', 'k'], [',', '1', '6', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '1', ',', 'e', ':', 'k'], [',', '1', '7', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '1', ',', 'e', ':', 'k'], [',', '1', '8', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '1', ',', 'e', ':', 'k'], [',', '1', '9', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '1', ',', 'e', ':', 'k'], [',', '2', '0', ']', ']', ']']⟩,
  ⟨1, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'q', '[', 'e', ',', 'e', ':', 'k'], [], [',', '1', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '1', ',', 'e', ':', 'k'], [',', '2', '1', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '1', ',', 'e', ':', 'k'], [',', '2', '2', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '1', ',', 'e', ':', 'k'], [',', '2', '3', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '1', ',', 'e', ':', 'k'], [',', '2', '4', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '1', ',', 'e', ':', 'k'], [',', '2', '5', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'r', 'e', 't', 'u', 'r', 'n', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '1', ',', 'e', ':', 'k'], [',', '2', '6', ']', ']', ']']⟩,
  ⟨1, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 'd', '[', 'e', ',', 'e', ':', 'k'], [], [',', '1', ']', ']', ']']⟩,
  ⟨1, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 's', 'a', '[', 'e', ',', 'e', ':', 'k'], [], [',', '1', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 's', 't', 'o', 'r', 'e', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '1', ',', 'e', ':', 'k'], [',', 's', 'a', '-', 's', 'b', ']', ']', ']']⟩,
  ⟨2, false, [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a',
      's', 'e', ',', 's', 't', 'o', 'r', 'e', '[', 'e', ',', 'e', ':', 'k'],
      [',', '1', ',', '1', ',', 'e', ':', 'k'], [',', 's', 'b', '-', 's', 'c', ']', ']', ']']⟩
]

/-- `,` or `]`: the characters that may follow a placeholder. -/
def isSep (c : Char) : Bool := c == ',' || c == ']'

/-- The list begins with `,` or `]`. -/
def sepHead : List Char → Bool
  | c :: _ => isSep c
  | [] => false

/-- The per-entry conditions. -/
def EntryOK (E : TEntry) : Prop :=
  E.ar ≤ 2 ∧ (E.ar ≤ 1 → E.mid = []) ∧ (E.ar = 0 → E.suf = []) ∧
  0 < (String.ofList E.P).utf8ByteSize ∧
  NoByte 123 (String.ofList E.P) ∧ NoByte 123 (String.ofList E.mid) ∧
  NoByte 123 (String.ofList E.suf) ∧
  NoByte 66 (String.ofList E.P) ∧ NoByte 66 (String.ofList E.mid) ∧
  NoByte 66 (String.ofList E.suf) ∧
  NoByte 70 (String.ofList E.mid) ∧ NoByte 70 (String.ofList E.suf) ∧
  (E.ar = 0 → NoOcc (String.ofList E.P) "FUP0") ∧
  (1 ≤ E.ar → NoStartIn (String.ofList E.P) "FUP0") ∧
  (1 ≤ E.ar → sepHead E.suf = true ∧ 0 < (String.ofList E.suf).utf8ByteSize) ∧
  (E.ar = 2 → sepHead E.mid = true) ∧
  (E.km = true → E.ar = 1 ∧ E.suf = [']'])

instance (E : TEntry) : Decidable (EntryOK E) := by
  unfold EntryOK; infer_instance

/-- `Tile.Construction.Select.Fibres.canon`, verbatim. -/
def canonU (c : ℕ) : ℕ :=
  if c = 277 then 226 else if c = 284 then 233 else if c = 285 then 234 else c

/-- The literal after the last placeholder (the whole tail at arity `0`). -/
def lastLit (E : TEntry) : List Char := if E.ar = 0 then E.P else E.suf

/-- Neither list is a prefix of the other. -/
def incompP (a b : List Char) : Bool := !a.isPrefixOf b && !b.isPrefixOf a

/-- Neither list is a suffix of the other. -/
def incompS (a b : List Char) : Bool := !a.isSuffixOf b && !b.isSuffixOf a

/-- Two different entries are told apart by their first literal, their last literal, or (two
arity-two entries with the same first literal) the literal between the placeholders. -/
def distinct (E E' : TEntry) : Bool :=
  incompP E.P E'.P || incompS (lastLit E) (lastLit E') ||
    (E.P == E'.P && E.ar == 2 && E'.ar == 2 && incompP E.mid.tail E'.mid.tail)

/-- The pair check: equal entries have the same canonical class; different entries are told
apart. -/
def pairOK (c : ℕ) (E : TEntry) (c' : ℕ) (E' : TEntry) : Bool :=
  if E = E' then canonU c == canonU c' else distinct E E'

/-- The name table of a key mode. -/
def names : Bool → Array String
  | true => keyNames
  | false => stationNames

/-- The bytes of a string, as numbers. -/
def bytesN (x : String) : List ℕ := x.toByteArray.data.toList.map UInt8.toNat

/-- Strict lexicographic order. -/
def ltN : List ℕ → List ℕ → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => decide (a < b) || (a == b && ltN as bs)

/-- A strictly increasing list. -/
def chainN : List (List ℕ) → Bool
  | a :: b :: rest => ltN a b && chainN (b :: rest)
  | _ => true

/-- The byte conditions of a key name: no `{`, `B`, `,`, `]`, and no `F` unless it is `FUP`. -/
def keyOK (bs : List ℕ) : Bool :=
  !bs.contains 123 && !bs.contains 66 && !bs.contains 44 && !bs.contains 93 &&
    (!bs.contains 70 || bs == [70, 85, 80])

/-- A list without repetitions, by a bit mask. -/
def nodupMask : List ℕ → ℕ → Bool
  | [], _ => true
  | k :: ks, m => !(m.testBit k) && nodupMask ks (m ||| 2 ^ k)

/-- The key names before the numbered ones. -/
def keyFixed : List String :=
  ["ALIGN", "FUP", "PACE", "bterm", "dormant-A", "dormant-H.al", "dormant-H.out", "dormant-H.pa",
    "dormant-H.sel", "dormant-P", "dormant-bad", "dormant-q0"]

/-- The key name of state number `n`. -/
def dq (n : ℕ) : String := "dormant-q" ++ toString n

/-- What the spelling needs of a name. -/
structure NameP (km : Bool) (x : String) : Prop where
  b123 : NoByte 123 x
  b66 : NoByte 66 x
  b70 : km = false → NoByte 70 x
  fup : km = true → NoStartIn (x ++ "]") "FUP0"
  sep : ∀ z ∈ x.toList, isSep z = false

/-- What a label fills a template with. -/
def Fills (E : TEntry) (vs : List ℕ) (x y : String) : Prop :=
  (E.ar = 0 ∧ vs = []) ∨
  (E.ar = 1 ∧ ∃ a, ∃ ha : a < (names E.km).size, vs = [a] ∧ x = (names E.km)[a]) ∨
  (E.ar = 2 ∧ ∃ a b, ∃ ha : a < (names E.km).size, ∃ hb : b < (names E.km).size,
    vs = [a, b] ∧ x = (names E.km)[a] ∧ y = (names E.km)[b])

/-- The tail of the raw spelling after `c43-r1-BF0`. -/
def tailS (E : TEntry) (x y : String) : String :=
  match E.ar with
  | 0 => String.ofList E.P
  | 1 => String.ofList E.P ++ (x ++ String.ofList E.suf)
  | _ => String.ofList E.P ++ (x ++ (String.ofList E.mid ++ (y ++ String.ofList E.suf)))

/-- `tailS` as characters. -/
def tailL (E : TEntry) (xs ys : List Char) : List Char :=
  match E.ar with
  | 0 => E.P
  | 1 => E.P ++ (xs ++ E.suf)
  | _ => E.P ++ (xs ++ (E.mid ++ (ys ++ E.suf)))

end Tile.Construction.Select.SpellInj



end

-- source: Tile.Construction.Select.OddSpell
section

set_option autoImplicit false

namespace Tile.Construction.Select.StoreSpelling

open Tile.ATAM Tile.Geometry Tile.Construction.Prefix.Q6ECodebook

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Select.Select

open Tile.Checker.FiniteSingletonTrace (directions)

/-- A symbolic face `(c, A)` fits its template of parity `odd`. -/
def faceOKP (odd : Bool) (c : ℕ) (A : List Sel) : Bool :=
  match (if odd then oddTemplates else evenTemplates)[c]? with
  | some (ar, km, _) =>
      decide (A.length = ar) && decide (ar ≤ 2) &&
        (if km then A.all (fun a => decide (a = Sel.key)) else A.all
                                                                (fun a => decide (a ≠ Sel.key)))
  | none => false

/-- **The stock check** of a table of parity `odd`: slot faces fit, extras spell from templates,
values are in range. -/
def stockCheckP (odd : Bool) (D : Data) : Bool :=
  (shapes.all fun bb => (D.slots bb.1 bb.2).all fun x => (directions 3).all fun q =>
    match x.2.1.face q with
    | none => true
    | some f => faceOKP odd f.1 f.2) &&
  (D.extras.all fun v => (directions 3).all fun q =>
    match v q with
    | none => true
    | some L => ((if odd then oddTemplates else evenTemplates)[L.1]?).isSome &&
                    (nativeSpell? odd L).isSome) &&
  D.keyTable.all (fun k => decide (k < 2912)) &&
  D.optTable.all (fun os => os.all fun o => decide (o.2 < 2904)) &&
  decide (D.n ≤ 2904)

/-- `:north[north17[base,`. -/
def nbChars : List Char :=
  [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'a', 's', 'e',
    ',']

/-- `:reset-`. -/
def resetChars : List Char := [':', 'r', 'e', 's', 'e', 't', '-']

/-- The heads of the odd spellings after `c43-r1-BF0`, separated from the even launch head
`:north[north17[base,lo[e,e:k`. -/
def heads5 : List (List Char) :=
  [[':', 'e'], [':', 'g'], nbChars ++ ['b'], nbChars ++ ['c'], nbChars ++ ['d'],
    nbChars ++ ['l', 'n'], nbChars ++ ['l', 'o', '[', 'o'], nbChars ++ ['n'], nbChars ++ ['o'],
    nbChars ++ ['q'], nbChars ++ ['r'], nbChars ++ ['s'],
    [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'r'],
    [':', 'r']]

/-- The two odd private entries spelling an even-parity `H.sel`-free launch. -/
def exc5 : List String :=
  ["c43-r1-BF0:north[north17[base,lo[e,e:kH.al,3]]]",
    "c43-r1-BF0:north[north17[base,lo[e,e:kH.pa,3]]]"]

/-- The heads of the odd spellings after `c43-r1-BF0`, separated from the even head label's
`:reset-start[e,`. -/
def heads37 : List (List Char) :=
  [[':', 'e'], [':', 'g'], [':', 'n'], resetChars ++ ['a'], resetChars ++ ['l'],
    resetChars ++ ['s', 't', 'a', 'r', 't', '[', 'o'], resetChars ++ ['t'], resetChars ++ ['u'],
    resetChars ++ ['w']]

/-- `cs` begins with `c43-r1-BF0` and one of `heads`. -/
def headListOK (heads : List (List Char)) (cs : List Char) : Bool :=
  heads.any fun h => (bf0Chars ++ h).isPrefixOf cs

/-- Every template of parity `odd` begins with `c43-r1-BF0` and one of `heads`. -/
def tmplHeadsOK (odd : Bool) (heads : List (List Char)) : Bool :=
  (if odd then oddTemplates else evenTemplates).toList.all fun e =>
    match asciiDecode e.2.2.toByteArray.data.toList with
    | none => false
    | some cs => headListOK heads cs

/-- Every private entry of parity `odd` is an exception, or begins with `c43-r1-BF0` and one of
`heads`, or with `c43-r1-FUP0` or `c43-r1-n`. -/
def privHeadsOK (odd : Bool) (heads : List (List Char)) (exc : List String) : Bool :=
  (if odd then oddPrivate else evenPrivate).toList.all fun v =>
    decide (v ∈ exc) ||
    match asciiDecode v.toByteArray.data.toList with
    | none => false
    | some cs => headListOK heads cs || fupChars.isPrefixOf cs || lftChars.isPrefixOf cs

end Tile.Construction.Select.StoreSpelling



end

-- source: Tile.Construction.Select.CdSelectRawRegistration
section

set_option autoImplicit false

namespace Tile.Construction.Select.CdSelectRawRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (pos)

noncomputable section

def launchLabel (s : Fin 4) : String :=
  Tile.Construction.Frames.Frozen.label (Tile.Construction.Frames.FrozenBgateSides.totalFrame s 2)
    (Tile.Construction.Frames.FrozenBgate.bfLaunch
        (Tile.Construction.Frames.FrozenBgateSides.totalFrame s 2))

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

end

end Tile.Construction.Select.CdSelectRawRegistration



end

-- source: Tile.Construction.Select.PathSepData
section

set_option autoImplicit false

namespace Tile.Construction.Select.StoreSpelling

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Select.Select

open Tile.Construction.Family.SelectKeyedRoute (Key Port)

/-- The heads of the internal even path labels after `c43-r1-BF0` (all but `91, 92, 93`). -/
def headsPE : List (List Char) :=
  [[':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'e'],
    [':', 'g', 'u', 'i', 'd', 'e', '-', 'f', 'o', 'r', 'k', '[', 'e'],
    [':', 'g', 'u', 'i', 'd', 'e', '-', 'i', 'n', '[', 'e'], nbChars ++ ['b', 'i', '[', 'e'],
    nbChars ++ ['b', 'r', 'a', 'n', 'c', 'h', '[', 'e'], nbChars ++ ['c', 'p', '[', 'e'],
    nbChars ++ ['d', '[', 'e'], nbChars ++ ['e'], nbChars ++ ['l', 'n', '[', 'e'],
    nbChars ++ ['n', 'p', '[', 'e'], nbChars ++ ['q', '[', 'e'],
    nbChars ++ ['r', 'e', 't', 'u', 'r', 'n', '[', 'e'], nbChars ++ ['s', 'a', '[', 'e'],
    nbChars ++ ['s', 't', 'o', 'r', 'e', '[', 'e'],
    [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'r', 'i', 'd',
        'g', 'e', ',', 'e']]

/-- The heads of the odd spellings after `c43-r1-BF0`, separated from `headsPE`. -/
def headsPO : List (List Char) :=
  [[':', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd', 'e', ',', 'o'],
    [':', 'e', 'd', 'g', 'e', '[', 'h'], [':', 'e', 'd', 'g', 'e', '[', 'l'],
    [':', 'e', 'd', 'g', 'e', '[', 't'], [':', 'e', 'd', 'g', 'e', '[', 'w'],
    [':', 'g', 'u', 'i', 'd', 'e', '-', 'f', 'o', 'r', 'k', '[', 'o'],
    [':', 'g', 'u', 'i', 'd', 'e', '-', 'i', 'n', '[', 'o'], nbChars ++ ['b', 'i', '[', 'o'],
    nbChars ++ ['b', 'r', 'a', 'n', 'c', 'h', '[', 'o'], nbChars ++ ['c', 'p', '[', 'o'],
    nbChars ++ ['d', '[', 'o'], nbChars ++ ['l', 'n', '[', 'o'], nbChars ++ ['l', 'o'],
    nbChars ++ ['n', 'p', '[', 'o'], nbChars ++ ['o'], nbChars ++ ['q', '[', 'o'],
    nbChars ++ ['r', 'e', 't', 'u', 'r', 'n', '[', 'o'], nbChars ++ ['s', 'a', '[', 'o'],
    nbChars ++ ['s', 't', 'o', 'r', 'e', '[', 'o'],
    [':', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1', '7', '[', 'b', 'r', 'i', 'd',
        'g', 'e', ',', 'o'],
    [':', 'r']]

/-- The classes on internal faces of the even station shapes: every class in `[4, 288)` except
`5` (the `t` face) and `37` (the key face), in increasing order. -/
def intClasses : List Nat :=
  (List.range 288).filter fun c => 4 ≤ c ∧ c ≠ 5 ∧ c ≠ 37

/-- Every internal class but `91, 92, 93` has a `headsPE` head. -/
def evenHeadCheck : Bool :=
  intClasses.all fun c => decide (c ∈ [91, 92, 93]) ||
    match evenTemplates[c]? with
    | some e =>
      match Tile.Construction.Prefix.Q6ECodebook.asciiDecode e.2.2.toByteArray.data.toList with
      | some cs => headListOK headsPE cs
      | none => false
    | none => false

/-- `c43-r1-BF<k>`, as characters. -/
def bfkChars (k : Fin 4) : List Char := ['c', '4', '3', '-', 'r', '1', '-', 'B', 'F', digitChar k]

end Tile.Construction.Select.StoreSpelling



end

-- source: Tile.Construction.Select.PathSep
section

set_option autoImplicit false

namespace Tile.Construction.Select.StoreSpelling

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Select.Select

open Tile.Construction.Family.SelectKeyedRoute (Key Port)

/-- Two character lists differ at some position below both lengths. -/
def clashB : List Char → List Char → Bool
  | a :: as, b :: bs => a != b || clashB as bs
  | _, _ => false

/-- The five stem heads. -/
def stemHeads : List (List Char) :=
  [['e', 'd', 'g', 'e', '[', 't'], ['e', 'd', 'g', 'e', '[', 'l'], ['e', 'd', 'g', 'e', '[', 'w'],
    ['e', 'd', 'g', 'e', '[', 'h'], ['r', 'e', 's', 'e', 't', '-']]

/-- The fixed first characters of a launch spelling. -/
def launchHead (k : Fin 4) : Key → List Char
  | .align | .pace => bfkChars k ++ (nbChars ++ ['l', 'o', '['])
  | .fup => ['c', '4', '3', '-', 'r', '1', '-', 'F']
  | .bterm => ['c', '4', '3', '-', 'r', '1', '-', 'n']

end Tile.Construction.Select.StoreSpelling



end

-- source: Tile.Construction.Select.Codes
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

/-- The symbols an ALIGN pass reads: digits, undaggered headers, segment
headers, flags, and the auxiliary symbols of the wrapper. -/
def alignAlphabet : List Sym :=
  [Sym.D false, Sym.D true, Sym.B false false, Sym.B true false, Sym.SEG false, Sym.SEG true] ++
    flagAlphabet ++ auxAlphabet

/-- The steps `b2.py` `al` accepts: no second `B*`, no EM flag in the LIVE
segment after the EM cursor was met. -/
def alignAdm (q : AState) : Sym → Bool
  | Sym.B true _ => decide (q.bst = 0)
  | Sym.flag _ true _ => !q.live || decide (q.em = 0)
  | _ => true

/-- The initial ALIGN state. -/
def aq0 : AState := ⟨0, 0, false⟩

/-- The symbols a PACE pass reads: digits, all four headers, segment headers,
flags, and the auxiliary symbols of the wrapper. -/
def paceAlphabet : List Sym :=
  [Sym.D false, Sym.D true, Sym.B false false, Sym.B false true, Sym.B true false,
    Sym.B true true, Sym.SEG false, Sym.SEG true] ++ flagAlphabet ++ auxAlphabet

/-- The steps `b2.py` `pace` accepts: no second `B*`. -/
def paceAdm (q : PState) : Sym → Bool
  | Sym.B true _ => decide (q.wk = 0)
  | _ => true

/-- The initial PACE state. -/
def pq0 : PState := ⟨false, 0⟩

/-- The symbols SELECT reads on the BF table: the SELECT body alphabet (marks
clear) and the auxiliary symbols of the wrapper. -/
def selAlphabetF : List Sym := alphabet ++ auxAlphabet

namespace BF

/-- ALIGN symbol codes: ((phase), (bst, em, live)) ↦ table state. -/
def alignCode : List ((ℕ × ℕ × Bool) × (ℕ × ℕ × Bool) × ℕ) :=
  (scanReach (gstep alignStep) (admG alignAdm) alignAlphabet data alignKeyCode alignStart
      (ph0, aq0)).map
    fun x => (x.1.1, (x.1.2.bst, x.1.2.em, x.1.2.live), x.2)

/-- SELECT symbol codes: ((phase), (b0, live, first, taken)) ↦ table state. -/
def selCode : List ((ℕ × ℕ × Bool) × (Bool × Bool × Bool × Bool) × ℕ) :=
  (selReach selAlphabetF data selKeyCode selStart).map fun x => (x.1.1, x.1.2, x.2)

/-- PACE symbol codes: ((phase), (ds, wk)) ↦ table state. -/
def paceCode : List ((ℕ × ℕ × Bool) × (Bool × ℕ) × ℕ) :=
  (scanReach (gstep paceStep) (admG paceAdm) paceAlphabet data paceKeyCode paceStart (ph0, pq0)).map
    fun x => (x.1.1, (x.1.2.ds, x.1.2.wk), x.2)

end BF

end Tile.Construction.Select.Select



end


