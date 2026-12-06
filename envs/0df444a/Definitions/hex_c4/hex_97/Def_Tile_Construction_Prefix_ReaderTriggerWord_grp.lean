-- Prove2me | Definitions.hex_c4.hex_97.Def_Tile_Construction_Prefix_ReaderTriggerWord_grp
-- name    : Tile_Construction_Prefix_ReaderTriggerWord_grp
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:51:22.565641+00:00
-- url     : https://prove2.me/theorems/c497f53e-81f5-431e-855f-784ed802ef15
-- title:
--   Prefix.ReaderTriggerWord and 11 more modules
-- statement:
--   Definition layer of 12 consecutive source modules of the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`, grouped into one file (each module in its own `section`, in import order): `Tile.Construction.Prefix.ReaderChainKind`, `Tile.Construction.Prefix.EvenCodebookAscii`, `Tile.Construction.Prefix.NorthStationHeads`, `Tile.Construction.Prefix.ReturnSchedule`, `Tile.Construction.Prefix.EvenTdnReset`, `Tile.Construction.Prefix.ReturnLoTransition`, `Tile.Construction.Prefix.StockStates`, `Tile.Construction.Prefix.StationTemplateAgreement`, `Tile.Construction.Prefix.ReaderWord`, `Tile.Construction.Prefix.EvenSealPrivateExclusion`, `Tile.Construction.Prefix.PrefixLo3DRPRoleSeparation`, `Tile.Construction.Prefix.ReaderTriggerWord`. It contains the definitions, structures and instances of these modules that the Theorem 1.3 nodes need, with the small lemmas those definitions depend on, copied verbatim (`private` dropped, tactic macros expanded).
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/ReaderChainKind.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/EvenCodebookAscii.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/NorthStationHeads.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/ReturnSchedule.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/EvenTdnReset.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/ReturnLoTransition.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/StockStates.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/StationTemplateAgreement.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/ReaderWord.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/EvenSealPrivateExclusion.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/PrefixLo3DRPRoleSeparation.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/ReaderTriggerWord.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_99.hex_0a.Def_Tile_Construction_Odd_StationQueryHeads
import Definitions.hex_0f.hex_1a.Def_Tile_Construction_Prefix_Return_grp
import Definitions.hex_c9.hex_8c.Def_Tile_Construction_Prefix_ReaderDriver
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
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
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases
import Mathlib.Data.List.Infix
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.PNat.Basic
import Mathlib.Tactic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Aesop.Search.Queue
import Aesop.Tree.UnsafeQueue
import Batteries.Data.Fin.Lemmas
import Batteries.Data.MLList.Basic
import Init.Classical
import Init.Control.Basic
import Init.Control.Id
import Init.Core
import Init.Data.Array.Basic
import Init.Data.Array.DecidableEq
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
import Init.Data.Nat.Lemmas
import Init.Data.Nat.Log2
import Init.Data.Nat.ToString
import Init.Data.Option.Basic
import Init.Data.Option.Lemmas
import Init.Data.Ord.Basic
import Init.Data.Ord.String
import Init.Data.Order.Factories
import Init.Data.Order.PackageFactories
import Init.Data.Rat.Basic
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
import Init.Data.String.Lemmas.Pattern.Basic
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import Init.Data.String.Lemmas.Splits
import Init.Data.String.Lemmas.StringOrder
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
import Init.Data.Vector.Basic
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
import Init.System.IO
import Init.Tactics
import Init.Util
import Init.WF
import Init.WFExtrinsicFix
import Lean
import Lean.Elab.DocString.Builtin
import Lean.Elab.Tactic.Omega
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Fin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Int
import Mathlib
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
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
import Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk
import Mathlib.Computability.ContextFreeGrammar
import Mathlib.Computability.Partrec
import Mathlib.Computability.Primrec.List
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
import Mathlib.Data.String.Basic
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
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Result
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
import Std.Http.Protocol.H1
import Std.Http.Test.Helpers

-- source: Tile.Construction.Prefix.ReaderChainKind
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Q6serGen

/-- The piece kinds of the chain: working-reset tail `P`, first `F`, middle
`M` and head `HE`; Q6RET middle `Q` and terminal `TC`; Q6SEAL west `W` and
head `HS`; the exit `X` (the PROBE6 launch LU, one entry). -/
inductive CKind where
  | P | F | M | HE | Q | TC | W | HS | X
  deriving DecidableEq, Repr

end Tile.Construction.Prefix.Q6serGen



end

-- source: Tile.Construction.Prefix.EvenCodebookAscii
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Q6ECodebook

open Tile.Checker.IndexTree

/-- Decode a byte list in which every byte is ASCII; fail on any byte `≥ 128`. -/
def asciiDecode : List UInt8 → Option (List Char)
  | [] => some []
  | b :: bs => if b.toNat < 128 then (asciiDecode bs).map (Char.ofNat b.toNat :: ·) else none

/-- The 26 sixteen-character prefixes of the Q6E codebook entries. -/
def prefixes16 : List (List Char) :=
  [['c', '4', '3', '-', 'r', '1', '-', 'Q', '6', 'R', 'E', 'T', '-', 'e', 'v', 'e'],
    ['c', '4', '3', '-', 'r', '1', '-', 'Q', '6', 'S', 'E', 'A', 'L', '-', 'e', 'v'],
    ['c', '4', '3', '-', 'r', '1', '-', 'Q', '6', 'S', 'E', 'A', 'L', '-', 'm', 'a'],
    ['c', '4', '3', '-', 'r', '1', '-', 'Q', '6', 'S', 'E', 'R', '-', 'd', 'i', 'r'],
    ['c', '4', '3', '-', 'r', '1', '-', 'Q', '6', 'S', 'E', 'R', '-', 'd', 'o', 'u'],
    ['c', '4', '3', '-', 'r', '1', '-', 'Q', '6', 'S', 'E', 'R', '-', 'w', 'o', 'r'],
    ['c', '4', '3', '-', 'r', '1', '-', 'Q', '6', 'S', 'E', 'R', '[', 'b', 'a', 'c'],
    ['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'Q', '6', 'S', 'E'],
    ['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'b', 'r', 'i', 'd'],
    ['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'g', 'u', 'i', 'd'],
    ['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'h', 'e', 'a', 'd'],
    ['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'l', 'o', 'w', 'e'],
    ['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 't', 'a', 'i', 'l'],
    ['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'w', 'e', 's', 't'],
    ['c', '4', '3', '-', 'r', '1', '-', 'g', 'u', 'i', 'd', 'e', '-', 'f', 'o', 'r'],
    ['c', '4', '3', '-', 'r', '1', '-', 'g', 'u', 'i', 'd', 'e', '-', 'i', 'n', '['],
    ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r'],
    ['c', '4', '3', '-', 'r', '1', '-', 'r', '2', '-', 'p', 'o', 'r', 't', '[', ']'],
    ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 'a', 'r', 'r'],
    ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 'l', 'o', 'w'],
    ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 's', 't', 'a'],
    ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 't', 'a', 'i'],
    ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 'u', 'p', 'p'],
    ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 'w', 'e', 's'],
    ['z', '9', '-', 'd', 'o', 'w', 'n', '[', 'z', '9', '-', 'd', 'o', 'w', 'n', '['],
    ['Q', '6', 'S', 'E', 'R', '-', 'i', 'n', 's', 't', 'a', 'n', 'c', 'e', ':', 's']]

/-- The literal heads that the eight carried codebook premises separate from, in this order:
`SEED:`, `c43-r1-DRP:`, `Tile.Construction.Family.SeedFrozenRoots.tdnLaunch`,
`Tile.Construction.Labels.DRPString.portLabel`, the two gate targets `c43-r1-ret[D,gate]#side` and
`c43-r1-win-climb[in]#side`, `c43-r1-BF`, the centre stem `c43-r1-R5-centre-port[` and the edge stem
`c43-r1-edge[R5-apex39,`. -/
def premiseStems : List (List Char) :=
  [['S', 'E', 'E', 'D', ':'],
    ['c', '4', '3', '-', 'r', '1', '-', 'D', 'R', 'P', ':'],
    ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1',
        '7', '[', 'b', 'a', 's', 'e', ',', 'l', 'o', '[', 'e', ',', 'e', ':', 'k', 'T', 'D', 'N',
        '.', '1', '2', ',', '3', ']', ']', ']'],
    ['c', '4', '3', '-', 'r', '1', '-', 'n', 'o', 'r', 't', 'h', '[', 'n', 'o', 'r', 't', 'h', '1',
        '7', '[', 'b', 'a', 's', 'e', ',', 'l', 'o', '[', 'o', ',', 'o', ':', 'k', 'Q', '6', 'S',
        'E', 'R', '.', 'H', 'E', 'A', 'D', ',', '3', ']', ']', ']'],
    ['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 't', '[', 'D', ',', 'g', 'a', 't', 'e', ']', '#',
        's', 'i', 'd', 'e'],
    ['c', '4', '3', '-', 'r', '1', '-', 'w', 'i', 'n', '-', 'c', 'l', 'i', 'm', 'b', '[', 'i', 'n',
        ']', '#', 's', 'i', 'd', 'e'],
    ['c', '4', '3', '-', 'r', '1', '-', 'B', 'F'],
    ['c', '4', '3', '-', 'r', '1', '-', 'R', '5', '-', 'c', 'e', 'n', 't', 'r', 'e', '-', 'p', 'o',
        'r', 't', '['],
    ['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'R', '5', '-', 'a', 'p', 'e', 'x',
        '3', '9', ',']]

/-- Neither list is a prefix of the other. -/
def incomparable (q cs : List Char) : Bool := !(q.isPrefixOf cs) && !(cs.isPrefixOf q)

/-- The character-level content of `labelCheck`. -/
def Shape (s : String) : Prop :=
  (∃ p ∈ prefixes16, ∃ rest, s.toList = p ++ rest) ∧
    (s.toList.getLast? = some ']' ∨ s.toList.getLast? = some 'k') ∧
    (∀ q ∈ premiseStems, ¬ q <+: s.toList ∧ ¬ s.toList <+: q)

end Tile.Construction.Prefix.Q6ECodebook



end

-- source: Tile.Construction.Prefix.NorthStationHeads
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.NorthStationHeads

/-- The port words of the north17 base stations. -/
def portWords : List String :=
  ["lo", "ln", "bi", "cp", "branch", "q", "d", "sa", "store", "np", "even-jog", "even-drop",
   "odd-repair", "return"]

/-- The north17 base port head of the port word `w` at parity `p` in mode `m`. -/
def portHead (m : String) (p : Char) (w : String) : List Char :=
  "c43-r1-north[north17[base,".toList ++ w.toList ++
    ('[' :: p :: ',' :: p :: ':' :: 'k' :: (m.toList ++ ['.']))

/-- The north17 bridge head at parity `p` in mode `m`. -/
def bridgeHead (m : String) (p : Char) : List Char :=
  "c43-r1-north[north17[bridge,".toList ++ (p :: ',' :: p :: ':' :: 'k' :: (m.toList ++ ['.']))

/-- The fifteen north heads at parity `p` in mode `m`: the base ports, then the bridge. -/
def northHeads (m : String) (p : Char) : List (List Char) :=
  portWords.map (portHead m p) ++ [bridgeHead m p]

/-- The wrapper of a tail station label. -/
def wrap (h : List Char) : List Char := "z9-down[z9-down[".toList ++ h

/-- The thirteen fine odd Q6SER heads that are not north heads: the entry route, the guide entry,
edge and fork, the two reset-start keys, the double-store ports, the seal mark ports and the
backwrite ports. -/
def q6Tame : List String :=
  ["c43-r1-Q6SER[entry-route]",
   "c43-r1-guide-in[o,Q6SER.",
   "c43-r1-edge[guide,o,Q6SER.",
   "c43-r1-guide-fork[o,Q6SER.",
   "c43-r1-reset-start[o,Q6SER-complete]",
   "c43-r1-reset-start[o,dormant-Q6SER.",
   "c43-r1-Q6SER-double-in[o,Q6SER.",
   "c43-r1-Q6SER-double-out[o,Q6SER.",
   "c43-r1-edge[Q6SER,double-store,o,Q6SER.",
   "c43-r1-Q6SEAL-mark[c43-r1-guide-in[o,Q6SER.",
   "c43-r1-edge[Q6SEAL,mark,c43-r1-guide-in[o,Q6SER.",
   "c43-r1-Q6SER[backwrite,o,",
   "c43-r1-edge[Q6SER,backwrite,o,"]

/-- **The 43 fine odd Q6SER heads**, as character lists. -/
def oddHeadsL : List (List Char) :=
  northHeads "Q6SER" 'o' ++ (northHeads "Q6SER" 'o').map wrap ++ q6Tame.map String.toList

/-- The initials of the Q6SER state names other than `HEAD`. -/
def stateInitials : List Char := ['B', 'D', 'M', 'A', 'P', 'E']

/-- **The heads of the odd station labels other than the two `head` ports**, as character
lists. -/
def HrestL : List (List Char) :=
  (portWords.drop 2).map (portHead "Q6SER" 'o') ++ [bridgeHead "Q6SER" 'o'] ++
    stateInitials.map (fun c => portHead "Q6SER" 'o' "lo" ++ [c]) ++
    stateInitials.map (fun c => portHead "Q6SER" 'o' "ln" ++ [c]) ++
    [portHead "Q6SER" 'o' "ln" ++ "HEAD,1".toList] ++
    (northHeads "Q6SER" 'o').map wrap ++ q6Tame.tail.map String.toList

/-- The PROBE heads at parity `p` that are not north heads: the guide entry, edge and fork and
the three reset-start keys. -/
def probeTame (p : Char) : List (List Char) :=
  ["c43-r1-guide-in[".toList ++ (p :: ",PROBE6.".toList),
   "c43-r1-edge[guide,".toList ++ (p :: ",PROBE6.".toList),
   "c43-r1-guide-fork[".toList ++ (p :: ",PROBE6.".toList),
   "c43-r1-reset-start[".toList ++ (p :: ",continue]".toList),
   "c43-r1-reset-start[".toList ++ (p :: ",terminal]".toList),
   "c43-r1-reset-start[".toList ++ (p :: ",dormant-PROBE6.".toList)]

/-- **The 42 PROBE heads**, as character lists: parity `o`, then parity `e`. -/
def HProbeL : List (List Char) :=
  ['o', 'e'].flatMap fun p => northHeads "PROBE6" p ++ probeTame p

/-- `ℓ` begins with one of the character lists `HL`. -/
def HeadInL (HL : List (List Char)) (ℓ : String) : Prop := ∃ c ∈ HL, c <+: ℓ.toList

instance (HL : List (List Char)) (ℓ : String) : Decidable (HeadInL HL ℓ) := by
  unfold HeadInL
  infer_instance

end Tile.Construction.Prefix.NorthStationHeads



end

-- source: Tile.Construction.Prefix.ReturnSchedule
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ReturnSchedule

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

def BeforeReturn (q : Position 3) : Prop := q 0≤2 ∨ q 0=31

end Tile.Construction.Prefix.ReturnSchedule



end

-- source: Tile.Construction.Prefix.EvenTdnReset
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.EvenTdnReset

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

/-- `A` is a character prefix of `ℓ`. -/
def Starts (A ℓ : String) : Prop := A.toList <+: ℓ.toList

instance (A ℓ : String) : Decidable (Starts A ℓ) := by
  unfold Starts; infer_instance

end Tile.Construction.Prefix.EvenTdnReset



end

-- source: Tile.Construction.Prefix.ReturnLoTransition
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ReturnLoTransition

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

theorem separator_prefix_mem (n : Fin 6) :
    (separatorWord false).take n.val ∈ prefixes bodyWords := by
  apply Finset.mem_biUnion.mpr
  refine ⟨separatorWord false,by simp [bodyWords],?_⟩
  exact Finset.mem_image.mpr ⟨n.val,by simpa using n.isLt,rfl⟩

/-- The causal prefix immediately following the unique backwrite trigger. -/
def entryPrefix : Prefix bodyWords := ⟨[false,false,false],separator_prefix_mem ⟨3,by decide⟩⟩

end Tile.Construction.Prefix.ReturnLoTransition



end

-- source: Tile.Construction.Prefix.StockStates
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.StockStates

open Tile.Construction.Prefix.State

/-- Bijective base-2 code of a bit list. -/
def wcode : Word → Nat
  | [] => 0
  | b :: w => 2 * wcode w + (if b then 2 else 1)

/-- Inverse of `wcode` with fuel. -/
def wdec : Nat → Nat → Word
  | 0, _ => []
  | _ + 1, 0 => []
  | f + 1, c + 1 => (c % 2 == 1) :: wdec f (c / 2)

/-- The constructor of a state with its finite arguments. -/
inductive Kind where
  | head | bad | done | d0 | d1 | mark
  | a (i : Fin 15) (saved : Bool)
  | b (i : Fin 15)
  | body | probe | ending
  deriving DecidableEq, Fintype

def kindCode : Kind → Nat
  | .head => 0 | .bad => 1 | .done => 2 | .d0 => 3 | .d1 => 4 | .mark => 5
  | .a i saved => 6 + 2 * i.val + (if saved then 1 else 0)
  | .b i => 36 + i.val
  | .body => 51 | .probe => 52 | .ending => 53

def kindDec (n : Nat) : Option Kind :=
  if n = 0 then some .head else if n = 1 then some .bad else if n = 2 then some .done
  else if n = 3 then some .d0 else if n = 4 then some .d1 else if n = 5 then some .mark
  else if h : n < 36 then some (.a ⟨(n - 6) / 2, by omega⟩ ((n - 6) % 2 == 1))
  else if h : n < 51 then some (.b ⟨n - 36, by omega⟩)
  else if n = 51 then some .body else if n = 52 then some .probe
  else if n = 53 then some .ending else none

def kind : State → Kind
  | .head => .head | .bad => .bad | .done => .done
  | .d0 _ => .d0 | .d1 _ => .d1 | .mark _ => .mark
  | .a i saved _ => .a i saved | .b i _ => .b i
  | .body _ => .body | .probe _ => .probe | .ending _ => .ending

/-- The word of a state (empty for the three constant states). -/
def word : State → Word
  | .head => [] | .bad => [] | .done => []
  | .d0 p => p.1 | .d1 p => p.1 | .mark p => p.1
  | .a _ _ p => p.1 | .b _ p => p.1
  | .body p => p.1 | .probe p => p.1 | .ending p => p.1

/-- Build a prefix-carrying state from its word. -/
def mkP (words : Finset Word) (w : Word) (k : Prefix words → State) : Option State :=
  if h : w ∈ prefixes words then some (k ⟨w, h⟩) else none

/-- The state of a kind and a word. -/
def mk : Kind → Word → Option State
  | .head, _ => some .head | .bad, _ => some .bad | .done, _ => some .done
  | .d0, w => mkP directionWords w .d0
  | .d1, w => mkP directionWords w .d1
  | .mark, w => mkP separatorWords w .mark
  | .a i saved, w => mkP bitWords w (.a i saved)
  | .b i, w => mkP (counterWords i) w (.b i)
  | .body, w => mkP bodyWords w .body
  | .probe, w => mkP bitOrZeroSeparator w .probe
  | .ending, w => mkP endWords w .ending

/-- **State code**: kind and word. -/
def encS (s : State) : Nat := kindCode (kind s) * 63 + wcode (word s)

/-- State decoding, kept only if it re-encodes to `n`. -/
def decS (n : Nat) : Option State :=
  match (kindDec (n / 63)).bind fun k => mk k (wdec 5 (n % 63)) with
  | some s => if encS s = n then some s else none
  | none => none

/-- All states, in code order. -/
def allStates : List State := (List.range (54 * 63)).filterMap decS

end Tile.Construction.Prefix.StockStates



end

-- source: Tile.Construction.Prefix.StationTemplateAgreement
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.StationTemplateAgreement

noncomputable section

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Prefix.Transition

/-- All generated station geometries are indexed by seven source roles:
ordinary bit/output pairs, two tail bits, and the unique trigger. -/
def geometryClass (q : QState) (b : Bool) : Nat :=
  if qcls q b = 2 then 4
  else if qcls q b = 1 then if b then 6 else 5
  else if b then if (qdelta q b).1 then 1 else 2
  else if (qdelta q b).1 then 3 else 0

end

end Tile.Construction.Prefix.StationTemplateAgreement



end

-- source: Tile.Construction.Prefix.ReaderWord
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ReaderWord

open Tile.Construction.Prefix.Q6serGen

/-- The run of the Q6SER driver over a bit string: `(written bits, final state)`. -/
def qrun : QState → List Bool → List Bool × QState
  | s, [] => ([], s)
  | s, b :: w => ((qdelta s b).1 :: (qrun (qdelta s b).2 w).1, (qrun (qdelta s b).2 w).2)

/-- The symbol `BIT v = 000 0 v 0` of a digit. -/
def bitSym (v : Bool) : List Bool := [false, false, false, false, v, false]

/-- The separator `S m = 000 1 m 0`, marked when `m = true`. -/
def sepSym (m : Bool) : List Bool := [false, false, false, true, m, false]

/-- A counter as written in the word: its digit pairs `(pristine, working)`. -/
def pairsIn (c : List (Bool × Bool)) : List Bool :=
  c.flatMap fun p => bitSym p.1 ++ bitSym p.2

/-- The same counter restored: every working digit equal to its pristine digit. -/
def pairsOut (c : List (Bool × Bool)) : List Bool :=
  c.flatMap fun p => bitSym p.1 ++ bitSym p.1

/-- Counters `i+1, i+2, …` as written: marked separator, then digit pairs. -/
def fieldsIn (fs : List (Bool × List (Bool × Bool))) : List Bool :=
  fs.flatMap fun f => sepSym f.1 ++ pairsIn f.2

/-- The same counters restored, separators unmarked. -/
def fieldsOut (fs : List (Bool × List (Bool × Bool))) : List Bool :=
  fs.flatMap fun f => sepSym false ++ pairsOut f.2

end Tile.Construction.Prefix.ReaderWord



end

-- source: Tile.Construction.Prefix.EvenSealPrivateExclusion
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Q6EPrivateExclusion

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Odd.StationPrivateExclusion (QueryHead SpellingHead)

def evenSealCut : QueryHead → Nat
  | .oddSeal => 14 | _ => 11

def directEvenCut : QueryHead → Nat
  | .oddSeal => 11 | .directReturn => 26 | _ => 13

def prefixSep (pre : String) (cut : QueryHead → Nat) (q : QueryHead) : Bool :=
  decide (cut q < pre.toList.length ∧ cut q < q.text.toList.length ∧
    pre.toList[cut q]? ≠ q.text.toList[cut q]?)

end Tile.Construction.Prefix.Q6EPrivateExclusion



end

-- source: Tile.Construction.Prefix.PrefixLo3DRPRoleSeparation
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.PrefixLo3DRPRoleSeparation

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

open Tile.Construction.Prefix.State

/-- The namespace invariant is proved on source constructors, at every face. -/
def PrivateLabel (a : String) : Prop := a.toList[7]? ≠ some 'n'

def PrivateTile (t : PhysicalTile 3 String) : Prop :=
  ∀ d a, t d = some a → PrivateLabel a

def SourcePre (p a : String) : Prop := ∃ rest, a = p ++ rest

end Tile.Construction.Prefix.PrefixLo3DRPRoleSeparation



end

-- source: Tile.Construction.Prefix.ReaderTriggerWord
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ReaderTriggerWord

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Prefix.ReaderWord

/-- BODY symbols allowed by the Q6SER ABI.  A boundary has mark and dagger
bits; segment and direction symbols have one data bit; a flag has four. -/
inductive BodySymbol where
  | boundary (mark dagger : Bool)
  | segment (bit : Bool)
  | direction (bit : Bool)
  | flag (a b c d : Bool)
  deriving DecidableEq, Repr

/-- Direction symbol `D x = 0101x0`, used in both the header and BODY. -/
def dirSym (x : Bool) : List Bool := [false, true, false, true, x, false]

/-- End symbol `E = 001000`, terminating the probe tail. -/
def endSym : List Bool := [false, false, true, false, false, false]

/-- Six-bit encoding of one BODY symbol, with ABI field order preserved. -/
def bodySymbolBits : BodySymbol → List Bool
  | .boundary mark dagger => [false, false, true, true, mark, dagger]
  | .segment bit => [false, true, false, false, bit, false]
  | .direction bit => dirSym bit
  | .flag a b c d => [true, a, b, c, d, false]

/-- Concatenation of the six-bit encodings of an arbitrary BODY list. -/
def bodyBits (body : List BodySymbol) : List Bool := body.flatMap bodySymbolBits

/-- Probe digits, each encoded by the ABI's six-bit `BIT` symbol. -/
def probeBits (ds : List Bool) : List Bool := ds.flatMap bitSym

/-- The suffix after the tail-opening separator: probe digits, `S 0`, then `E`. -/
def probeTail (ds : List Bool) : List Bool := probeBits ds ++ sepSym false ++ endSym

/-- Leading bit and the two direction symbols that precede the counter block. -/
def header (d0 d1 : Bool) : List Bool := true :: (dirSym d0 ++ dirSym d1)

/-- Counter block with first separator mark `m`, first counter `c`, further
fields `fs`, and the unmarked separator that closes the block.  Headline
theorems require exactly fourteen further fields, hence fifteen counters. -/
def counterBlock (m : Bool) (c : List (Bool × Bool))
    (fs : List (Bool × List (Bool × Bool))) : List Bool :=
  sepSym m ++ pairsIn c ++ fieldsIn fs ++ sepSym false

/-- All bits before the tail-opening separator: header, counters and BODY. -/
def wordPrefix (d0 d1 m : Bool) (c : List (Bool × Bool))
    (fs : List (Bool × List (Bool × Bool))) (body : List BodySymbol) : List Bool :=
  header d0 d1 ++ counterBlock m c fs ++ bodyBits body

/-- Delivered word with its leading bit removed, matching the row producer's
`b :: w` interface.  The BODY and probe tail are separated by `S 0`. -/
def deliveredTail (d0 d1 m : Bool) (c : List (Bool × Bool))
    (fs : List (Bool × List (Bool × Bool))) (body : List BodySymbol)
    (ds : List Bool) : List Bool :=
  dirSym d0 ++ dirSym d1 ++ counterBlock m c fs ++ bodyBits body ++
    sepSym false ++ probeTail ds

/-- Complete delivered Q6SER input, including the leading `true` bit. -/
def deliveredWord (d0 d1 m : Bool) (c : List (Bool × Bool))
    (fs : List (Bool × List (Bool × Bool))) (body : List BodySymbol)
    (ds : List Bool) : List Bool :=
  true :: deliveredTail d0 d1 m c fs body ds

/-- Unread bits after the trigger at the third bit of the tail-opening `S 0`:
the separator's final three bits `100`, followed by the probe tail. -/
def triggerSuffix (ds : List Bool) : List Bool := [true, false, false] ++ probeTail ds

/-- Each probe digit contributes exactly six bits, independently of its value. -/
theorem probeBits_length (ds : List Bool) : (probeBits ds).length = 6 * ds.length := by
  induction ds with
  | nil => rfl
  | cons b ds ih =>
      change (bitSym b ++ probeBits ds).length = 6 * (ds.length + 1)
      simp only [List.length_append, bitSym, List.length_cons, List.length_nil, ih]
      omega

end Tile.Construction.Prefix.ReaderTriggerWord



end


