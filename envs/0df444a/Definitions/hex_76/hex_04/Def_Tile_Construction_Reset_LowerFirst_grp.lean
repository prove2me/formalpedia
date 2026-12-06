-- Prove2me | Definitions.hex_76.hex_04.Def_Tile_Construction_Reset_LowerFirst_grp
-- name    : Tile_Construction_Reset_LowerFirst_grp
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-23T02:32:33.851024+00:00
-- url     : https://prove2.me/theorems/7604e343-65a9-423d-af22-eee4687588a9
-- title:
--   Reset.LowerFirst and 2 more modules
-- statement:
--   Definition layer of 3 consecutive source modules of the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`, grouped into one file (each module in its own `section`, in import order): `Tile.Construction.Reset.West`, `Tile.Construction.Reset.LowerMiddle`, `Tile.Construction.Reset.LowerFirst`. It contains the definitions, structures and instances of these modules that the Theorem 1.3 nodes need, with the small lemmas those definitions depend on, copied verbatim (`private` dropped, tactic macros expanded).
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Reset/West.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Reset/LowerMiddle.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Reset/LowerFirst.lean

import Definitions.hex_dc.hex_3e.Def_Tile_Construction_Prefix_ReaderProbeReset
import Definitions.hex_d1.hex_c7.Def_Tile_Construction_FrameZero_String
import Definitions.hex_9c.hex_c0.Def_Tile_Construction_Chain_Chain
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
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Fin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Int
import Mathlib
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.EuclideanDomain.Defs
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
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
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk
import Mathlib.Computability.ContextFreeGrammar
import Mathlib.Computability.Partrec
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Countable.Basic
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Image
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
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Init
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.Int.SuccPred
import Mathlib.Data.List.Basic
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
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.BinaryRec
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.SuccPred
import Mathlib.Data.Option.Basic
import Mathlib.Data.Option.NAry
import Mathlib.Data.PNat.Basic
import Mathlib.Data.PNat.Notation
import Mathlib.Data.PNat.Xgcd
import Mathlib.Data.Quot
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Rel
import Mathlib.Data.SProd
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.BooleanAlgebra
import Mathlib.Data.Set.CoeSort
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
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
import Mathlib.Logic.Relation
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

-- source: Tile.Construction.Reset.West
section

set_option autoImplicit false

namespace Tile.Construction.Reset.West

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

noncomputable section

/-- Only the actual generation-parity conversion. -/
def parityBit : Tile.Construction.Prefix.Q6serGen.Parity → Bool
  | .even => false
  | .odd => true

theorem resetWest_length (p : Tile.Construction.Prefix.Q6serGen.Parity) :
    (Tile.Construction.Prefix.Q6serGen.resetWest p).length = 30 := by
  cases p <;> rfl

/-- An occurrence in the ORIGINAL numeric piece; no new row table. -/
def westEntry (p : Tile.Construction.Prefix.Q6serGen.Parity) (i : Fin 30) :
    Tile.Construction.Chain.Chain.Entry :=
  (Tile.Construction.Prefix.Q6serGen.resetWest p)[i.val]'(by
    rw [resetWest_length]
    exact i.isLt)

/-- The same occurrence index in the existing source path. -/
def westIndex (i : Fin 30) :
    Fin (Tile.Construction.Prefix.ProbeResetLN.points .west).length :=
  ⟨i.val, by
    simpa only [Tile.Construction.Prefix.ProbeResetLN.points,
      Tile.Construction.Prefix.Stitch.points, List.length_map, List.length_range]
      using i.isLt⟩

def westRole (p : Tile.Construction.Prefix.Q6serGen.Parity) (i : Fin 30) :
    Tile.Construction.Prefix.ProbeResetLN.Role :=
  .serial (parityBit p) .west (westIndex i)

/-- Decode and spell using the original numeric renderer. -/
noncomputable def renderEntry (e : Tile.Construction.Chain.Chain.Entry) : PhysicalMove 3 String :=
  ((Tile.Construction.Chain.Chain.dec e).1,
    GlueLift.liftTile Tile.Construction.FrameZero.String.labelName
        (Tile.Construction.Chain.Chain.dec e).2)

noncomputable abbrev rawWest (p : Tile.Construction.Prefix.Q6serGen.Parity) (i : Fin 30) :
    PhysicalTile 3 String :=
  (renderEntry (westEntry p i)).2

/-- Source geometry in the actual numeric column frame, translated by +31. -/
def sourceMove (p : Tile.Construction.Prefix.Q6serGen.Parity) (i : Fin 30) :
    PhysicalMove 3 String :=
  let q := (Tile.Construction.Prefix.ProbeResetLN.points .west)[(westIndex i).val]'
    (westIndex i).isLt
  (Position.translate (pos 31 0 0) (Tile.Construction.Chain.Chain.cellPos q),
    Tile.Construction.Prefix.ProbeResetLN.faces (westRole p i))

end

end Tile.Construction.Reset.West



end

-- source: Tile.Construction.Reset.LowerMiddle
section

set_option autoImplicit false

namespace Tile.Construction.Reset.LowerMiddle

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

noncomputable section

/-- The original generation parity, converted to the source Bool parity. -/
def parityBit : Tile.Construction.Prefix.Q6serGen.Parity → Bool
  | .even => false
  | .odd => true

theorem resetLowerMid_length (p : Tile.Construction.Prefix.Q6serGen.Parity) :
    (Tile.Construction.Prefix.Q6serGen.resetLowerMid p).length = 47 := by
  cases p <;> rfl

theorem sourceLowerMiddle_length :
    (Tile.Construction.Prefix.ProbeResetLN.points .lowerMiddle).length = 47 := by
  change (Tile.Construction.Prefix.Stitch.points .lowerMiddle).length = 47
  exact Tile.Construction.Prefix.Stitch.reset_path_lengths .lowerMiddle

/-- An occurrence in the original numeric list, with its original row number. -/
def lowerMiddleEntry (p : Tile.Construction.Prefix.Q6serGen.Parity) (i : Fin 47) :
    Tile.Construction.Chain.Chain.Entry :=
  (Tile.Construction.Prefix.Q6serGen.resetLowerMid p)[i.val]'(by
    rw [resetLowerMid_length]
    exact i.isLt)

/-- The identical occurrence number in the existing semantic source path. -/
def lowerMiddleIndex (i : Fin 47) :
    Fin (Tile.Construction.Prefix.ProbeResetLN.points .lowerMiddle).length :=
  ⟨i.val, by rw [sourceLowerMiddle_length]; exact i.isLt⟩

def lowerMiddleRole (p : Tile.Construction.Prefix.Q6serGen.Parity) (i : Fin 47) :
    Tile.Construction.Prefix.ProbeResetLN.Role :=
  .serial (parityBit p) .lowerMiddle (lowerMiddleIndex i)

/-- Original numeric decode, followed by the actual Z10B String dictionary. -/
noncomputable def renderEntry (e : Tile.Construction.Chain.Chain.Entry) : PhysicalMove 3 String :=
  ((Tile.Construction.Chain.Chain.dec e).1,
    GlueLift.liftTile Tile.Construction.FrameZero.String.labelName
        (Tile.Construction.Chain.Chain.dec e).2)

noncomputable abbrev rawLowerMiddle (p : Tile.Construction.Prefix.Q6serGen.Parity) (i : Fin 47) :
    PhysicalTile 3 String :=
  (renderEntry (lowerMiddleEntry p i)).2

/-- The existing source path in the numeric column frame; no geometry replacement. -/
def sourceMove (p : Tile.Construction.Prefix.Q6serGen.Parity) (i : Fin 47) :
    PhysicalMove 3 String :=
  let q := (Tile.Construction.Prefix.ProbeResetLN.points .lowerMiddle)[(lowerMiddleIndex i).val]'
    (lowerMiddleIndex i).isLt
  (Position.translate (pos 31 0 0) (Tile.Construction.Chain.Chain.cellPos q),
    Tile.Construction.Prefix.ProbeResetLN.faces (lowerMiddleRole p i))

end

end Tile.Construction.Reset.LowerMiddle



end

-- source: Tile.Construction.Reset.LowerFirst
section

set_option autoImplicit false

namespace Tile.Construction.Reset.LowerFirst

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

noncomputable section

/-- The original generation parity, converted to the source Bool parity. -/
def parityBit : Tile.Construction.Prefix.Q6serGen.Parity → Bool
  | .even => false
  | .odd => true

theorem resetLowerFirst_length (p : Tile.Construction.Prefix.Q6serGen.Parity) :
    (Tile.Construction.Prefix.Q6serGen.resetLowerFirst p).length = 47 := by
  cases p <;> rfl

theorem sourceLowerFirst_length :
    (Tile.Construction.Prefix.ProbeResetLN.points .lowerFirst).length = 47 := by
  change (Tile.Construction.Prefix.Stitch.points .lowerFirst).length = 47
  exact Tile.Construction.Prefix.Stitch.reset_path_lengths .lowerFirst

/-- An occurrence in the original numeric list, with its original row number. -/
def lowerFirstEntry (p : Tile.Construction.Prefix.Q6serGen.Parity) (i : Fin 47) :
    Tile.Construction.Chain.Chain.Entry :=
  (Tile.Construction.Prefix.Q6serGen.resetLowerFirst p)[i.val]'(by
    rw [resetLowerFirst_length]
    exact i.isLt)

/-- The identical occurrence number in the existing semantic source path. -/
def lowerFirstIndex (i : Fin 47) :
    Fin (Tile.Construction.Prefix.ProbeResetLN.points .lowerFirst).length :=
  ⟨i.val, by rw [sourceLowerFirst_length]; exact i.isLt⟩

def lowerFirstRole (p : Tile.Construction.Prefix.Q6serGen.Parity) (i : Fin 47) :
    Tile.Construction.Prefix.ProbeResetLN.Role :=
  .serial (parityBit p) .lowerFirst (lowerFirstIndex i)

/-- Original numeric decode, followed by the actual Z10B String dictionary. -/
noncomputable def renderEntry (e : Tile.Construction.Chain.Chain.Entry) : PhysicalMove 3 String :=
  ((Tile.Construction.Chain.Chain.dec e).1,
    GlueLift.liftTile Tile.Construction.FrameZero.String.labelName
        (Tile.Construction.Chain.Chain.dec e).2)

noncomputable abbrev rawLowerFirst (p : Tile.Construction.Prefix.Q6serGen.Parity) (i : Fin 47) :
    PhysicalTile 3 String :=
  (renderEntry (lowerFirstEntry p i)).2

/-- The existing source path in the numeric column frame; no geometry replacement. -/
def sourceMove (p : Tile.Construction.Prefix.Q6serGen.Parity) (i : Fin 47) :
    PhysicalMove 3 String :=
  let q := (Tile.Construction.Prefix.ProbeResetLN.points .lowerFirst)[(lowerFirstIndex i).val]'
    (lowerFirstIndex i).isLt
  (Position.translate (pos 31 0 0) (Tile.Construction.Chain.Chain.cellPos q),
    Tile.Construction.Prefix.ProbeResetLN.faces (lowerFirstRole p i))

end

end Tile.Construction.Reset.LowerFirst



end


