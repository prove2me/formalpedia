-- Prove2me | solution 2 for Tile.Construction.Prefix.EvenDoubleReturnReceivers.return_output_receiver
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-27T23:48:58.054812+00:00
-- url     : https://prove2.me/submissions/75b1d649-3cd5-4aee-ba5b-9fdb7eee3460

import Definitions.hex_f9.hex_83.Def_Tile_Construction_Prefix_PrefixeTypedEven
import Theorems.hex_f2.hex_51.Thm_Tile_Construction_Prefix_EvenStationOwnership_star_owned
import Theorems.hex_6f.hex_da.Thm_Tile_Construction_Prefix_EvenDoubleReturnReceivers_ReturnDirections_ordinal_edge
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
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.DeriveFintype
import Init.Core
import Init.Data.Repr
import Init.Data.String.Bootstrap
import Init.Data.String.Defs
import Init.Prelude
import Lean
import Mathlib.Data.List.Basic
import Mathlib.Tactic
import Mathlib.Data.List.Infix
import Std.Data.String.ToNat
import Init.Data.Char.Basic
import Init.Data.Option.Basic
import Init.Data.String.Basic
import Init.Data.String.Decode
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
import Init.Data.ToString.Basic
import Lean.Elab.Tactic
import Mathlib.Computability.Primrec.List
import Aesop.Search.Queue
import Aesop.Tree.UnsafeQueue
import Batteries.Data.Fin.Lemmas
import Batteries.Data.MLList.Basic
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
import Init.Data.Nat.Lemmas
import Init.Data.Nat.Log2
import Init.Data.Ord.Basic
import Init.Data.Ord.String
import Init.Data.Order.Factories
import Init.Data.Order.PackageFactories
import Init.Data.Rat.Basic
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Basic
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import Init.Data.String.Lemmas.Splits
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
import Init.System.IO
import Init.Tactics
import Init.Util
import Init.WF
import Init.WFExtrinsicFix
import Lean.Elab.DocString.Builtin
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
import Std.Http.Protocol.H1
import Std.Http.Test.Helpers
import Init.Data.Nat.ToString
import Init.Data.Option.Lemmas
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat
import Mathlib.Algebra.CharZero.Defs
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.constructorNameAsVariable false

-- source: Tile.Construction.Family.OwnedSplit (macro-body dependencies)
section

namespace Tile.Construction.Family.OwnedSplit

theorem toString_zero : toString (0 : Nat) = "0" := rfl

theorem toString_one : toString (1 : Nat) = "1" := rfl

end Tile.Construction.Family.OwnedSplit

end

-- source: Tile.Construction.Family.Inventory
section

set_option autoImplicit false

namespace Tile.Construction.Family

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

attribute [instance] Tile.Construction.Family.Family.fintype

namespace Family

variable {Label : Type} [DecidableEq Label]

theorem mem_fibre {F : Family Label} {e : Direction 3} {p : GluePort Label}
    {t : PhysicalTile 3 Label} :
    t ∈ F.fibre e p ↔ t ∈ F.stock ∧ t e = p :=
  Finset.mem_filter

set_option backward.isDefEq.respectTransparency false in
theorem stock_ofFinset (T : Finset (PhysicalTile 3 Label)) : (ofFinset T).stock = T := by
  ext t
  simp only [stock, ofFinset, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨s, hs⟩ => hs ▸ s.2, fun ht => ⟨⟨t, ht⟩, rfl⟩⟩

end Family

attribute [instance] Tile.Construction.Family.Inventory.fintype

end Tile.Construction.Family

namespace Tile.Construction.Family.Inventory

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

variable {Label : Type} [DecidableEq Label]

end Tile.Construction.Family.Inventory



end

-- source: Tile.Construction.Prefix.Index
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Index

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

variable {Label : Type} [DecidableEq Label]

attribute [instance] Recipe.finite

namespace Recipe

variable (R : Recipe Label)

@[simp] theorem family_stock : R.family.stock = R.stock :=
    Tile.Construction.Family.Family.stock_ofFinset R.stock

theorem mem_stock_iff {t : PhysicalTile 3 Label} :
    t ∈ R.stock ↔ ∃ r : R.RawIndex, R.faces r = t := by
  simp [stock]

end Recipe

end Tile.Construction.Prefix.Index



end

-- source: Tile.Construction.Family.OwnedFrameTurn
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFrame

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Frames.Frozen

theorem turnJ_opp (j : Fin 4) (e : Direction 3) : turnJ j e.opposite = (turnJ j e).opposite :=
  QuarterTurn.rotateDirection_opposite _ _

end Tile.Construction.Family.OwnedFrame



end

-- source: Tile.Construction.Family.OwnedSpellInjChars
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedSpellInjChars

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Spelling

theorem paritySpell_eq (p : Parity) : paritySpell p = String.ofList (parityChars p) := by
  cases p <;> rfl

theorem bitSpell_eq (b : Bool) : bitSpell b = String.ofList (boolChars b) := by
  cases b <;> rfl

theorem toString_eq (n : Nat) : toString n = String.ofList (natChars n) := (rfl)

theorem bitsCode_eq : ∀ w : List Bool, bitsCode w = String.ofList (bitsChars w)
  | [] => by rfl
  | false :: xs => by
      rewrite [bitsCode, bitsChars, String.ofList_append, bitsCode_eq xs]
      rfl
  | true :: xs => by
      rewrite [bitsCode, bitsChars, String.ofList_append, bitsCode_eq xs]
      rfl

theorem sourceName_eq (s : State) : sourceName s = String.ofList (nameChars s) := by
  cases s with
  | head => rfl
  | bad => rfl
  | done => rfl
  | d0 p =>
      change "Q6SER.D0.0.0.p" ++ bitsCode p.1 =
        String.ofList (['Q', '6', 'S', 'E', 'R', '.', 'D', '0', '.', '0', '.', '0', '.', 'p'] ++ bitsChars p.1)
      rewrite [String.ofList_append, bitsCode_eq]
      rfl
  | d1 p =>
      change "Q6SER.D1.0.0.p" ++ bitsCode p.1 =
        String.ofList (['Q', '6', 'S', 'E', 'R', '.', 'D', '1', '.', '0', '.', '0', '.', 'p'] ++ bitsChars p.1)
      rewrite [String.ofList_append, bitsCode_eq]
      rfl
  | mark p =>
      change "Q6SER.MARK.0.0.p" ++ bitsCode p.1 =
        String.ofList (['Q', '6', 'S', 'E', 'R', '.', 'M', 'A', 'R', 'K', '.', '0', '.', '0', '.', 'p'] ++ bitsChars p.1)
      rewrite [String.ofList_append, bitsCode_eq]
      rfl
  | a i saved p =>
      change "Q6SER.A." ++ toString (i.val + 1) ++ "." ++ bitSpell saved ++ ".p" ++
          bitsCode p.1 =
        String.ofList (['Q', '6', 'S', 'E', 'R', '.', 'A', '.'] ++ natChars (i.val + 1) ++ ['.'] ++
          boolChars saved ++ ['.', 'p'] ++ bitsChars p.1)
      repeat rewrite [String.ofList_append]
      rewrite [toString_eq, bitSpell_eq, bitsCode_eq]
      rfl
  | b i p =>
      change "Q6SER.B." ++ toString (i.val + 1) ++ ".0.p" ++ bitsCode p.1 =
        String.ofList (['Q', '6', 'S', 'E', 'R', '.', 'B', '.'] ++ natChars (i.val + 1) ++ ['.', '0', '.', 'p'] ++
          bitsChars p.1)
      repeat rewrite [String.ofList_append]
      rewrite [toString_eq, bitsCode_eq]
      rfl
  | body p =>
      change "Q6SER.BODY.15.0.p" ++ bitsCode p.1 =
        String.ofList (['Q', '6', 'S', 'E', 'R', '.', 'B', 'O', 'D', 'Y', '.', '1', '5', '.', '0', '.', 'p'] ++ bitsChars p.1)
      rewrite [String.ofList_append, bitsCode_eq]
      rfl
  | probe p =>
      change "Q6SER.P.15.0.p" ++ bitsCode p.1 =
        String.ofList (['Q', '6', 'S', 'E', 'R', '.', 'P', '.', '1', '5', '.', '0', '.', 'p'] ++ bitsChars p.1)
      rewrite [String.ofList_append, bitsCode_eq]
      rfl
  | ending p =>
      change "Q6SER.E.15.0.p" ++ bitsCode p.1 =
        String.ofList (['Q', '6', 'S', 'E', 'R', '.', 'E', '.', '1', '5', '.', '0', '.', 'p'] ++ bitsChars p.1)
      rewrite [String.ofList_append, bitsCode_eq]
      rfl

theorem stateSpell_eq (p : Parity) (s : State) :
    stateSpell p s = String.ofList (stateChars p s) := by
  unfold stateSpell stateChars
  rewrite [String.ofList_append, String.ofList_append, paritySpell_eq, sourceName_eq]
  rfl

theorem transitionSpell_eq (tr : Transition) :
    transitionSpell tr = String.ofList (transitionChars tr) := by
  unfold transitionSpell transitionChars
  ((
      
          ((repeat rewrite [String.ofList_append]);
           (repeat rewrite [paritySpell_eq]);
           (repeat rewrite [bitSpell_eq]);
           (repeat rewrite [stateSpell_eq]);
           (repeat rewrite [sourceName_eq]);
           (repeat rewrite [toString_eq]);
           rfl)))

theorem northPortSpell_eq (port : NorthPort) :
    northPortSpell port = String.ofList (northPortChars port) := by
  cases port with
  | store tr edge =>
      cases edge <;>
        (dsimp only [northPortSpell, northPortChars, northBase, northBaseChars, storeEdgeChars]
         repeat rewrite [String.ofList_append]
         rewrite [transitionSpell_eq]
         rfl)
  | bridge tr number outgoing =>
      cases outgoing <;>
        (dsimp only [northPortSpell, northPortChars]
         repeat rewrite [String.ofList_append]
         rewrite [transitionSpell_eq, toString_eq]
         rfl)
  | lo p s n =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | ln p s n =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | bi p s =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | cp p s =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | branch p s b =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | q p s b =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | d p s b =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | sa p s b =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | northPath tr edge =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      repeat rewrite [String.ofList_append]
      rewrite [transitionSpell_eq, toString_eq]
      rfl
  | evenJog tr edge =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      repeat rewrite [String.ofList_append]
      rewrite [transitionSpell_eq, toString_eq]
      rfl
  | evenDrop tr edge =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      repeat rewrite [String.ofList_append]
      rewrite [transitionSpell_eq, toString_eq]
      rfl
  | oddRepair tr edge =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      repeat rewrite [String.ofList_append]
      rewrite [transitionSpell_eq, toString_eq]
      rfl
  | returnPath tr edge =>
      dsimp only [northPortSpell, northPortChars, northBase, northBaseChars]
      repeat rewrite [String.ofList_append]
      rewrite [transitionSpell_eq, toString_eq]
      rfl

theorem guidePortSpell_eq (p : Parity) (s : State) (g : GuidePort) :
    guidePortSpell p s g = String.ofList (guidePortChars p s g) := by
  cases g with
  | entrance =>
      dsimp only [guidePortSpell, guidePortChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | edge i =>
      dsimp only [guidePortSpell, guidePortChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | fork =>
      dsimp only [guidePortSpell, guidePortChars]
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [stateSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))

theorem resetKeySpell_eq (k : ResetKey) :
    resetKeySpell k = String.ofList (resetKeyChars k) := by
  cases k with
  | complete => rfl
  | dormant s =>
      dsimp only [resetKeySpell, resetKeyChars]
      rewrite [String.ofList_append, sourceName_eq]
      rfl

/-- **The source spelling is `String.ofList` of its character form**, for every typed
station label. Symbolic: recursion on the `downDown` wrapper, constructor cases otherwise;
no label, state or index is enumerated. Each `change` exposes one branch of the recursive
`labelSpell` without generating its equation lemmas. -/
theorem labelSpell_eq : ∀ l : Label, labelSpell l = String.ofList (labelChars l)
  | .north g => northPortSpell_eq g
  | .downDown g => by
      change "z9-down[z9-down[" ++ labelSpell g ++ "]]" =
        String.ofList (['z', '9', '-', 'd', 'o', 'w', 'n', '[', 'z', '9', '-', 'd', 'o', 'w', 'n', '['] ++ labelChars g ++ [']', ']'])
      rewrite [String.ofList_append, String.ofList_append, labelSpell_eq g]
      rfl
  | .entryRoute => by rfl
  | .guide p s port => guidePortSpell_eq p s port
  | .resetStart p key => by
      change "c43-r1-reset-start[" ++ paritySpell p ++ "," ++ resetKeySpell key ++ "]" =
        String.ofList (['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 's', 't', 'a', 'r', 't', '['] ++ parityChars p ++ [','] ++
          resetKeyChars key ++ [']'])
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [guidePortSpell_eq]);
               (repeat rewrite [resetKeySpell_eq]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | .doubleIn p s b => by
      change "c43-r1-Q6SER-double-in[" ++ paritySpell p ++ "," ++ sourceName s ++ "," ++
          bitSpell b ++ "]" =
        String.ofList (['c', '4', '3', '-', 'r', '1', '-', 'Q', '6', 'S', 'E', 'R', '-', 'd', 'o', 'u', 'b', 'l', 'e', '-', 'i', 'n', '['] ++ parityChars p ++ [','] ++
          nameChars s ++ [','] ++ boolChars b ++ [']'])
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [guidePortSpell_eq]);
               (repeat rewrite [resetKeySpell_eq]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | .doubleOut p s b => by
      change "c43-r1-Q6SER-double-out[" ++ paritySpell p ++ "," ++ sourceName s ++ "," ++
          bitSpell b ++ "]" =
        String.ofList (['c', '4', '3', '-', 'r', '1', '-', 'Q', '6', 'S', 'E', 'R', '-', 'd', 'o', 'u', 'b', 'l', 'e', '-', 'o', 'u', 't', '['] ++ parityChars p ++ [','] ++
          nameChars s ++ [','] ++ boolChars b ++ [']'])
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [guidePortSpell_eq]);
               (repeat rewrite [resetKeySpell_eq]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | .doubleEdge p s b i => by
      change "c43-r1-edge[Q6SER,double-store," ++ paritySpell p ++ "," ++ sourceName s ++
          "," ++ bitSpell b ++ "," ++ toString i.val ++ "]" =
        String.ofList (['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'Q', '6', 'S', 'E', 'R', ',', 'd', 'o', 'u', 'b', 'l', 'e', '-', 's', 't', 'o', 'r', 'e', ','] ++ parityChars p ++
          [','] ++ nameChars s ++ [','] ++ boolChars b ++ [','] ++
          natChars i.val ++ [']'])
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [guidePortSpell_eq]);
               (repeat rewrite [resetKeySpell_eq]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | .markIn p s => by
      change "c43-r1-Q6SEAL-mark[" ++ guidePortSpell p s GuidePort.entrance ++ "]" =
        String.ofList (['c', '4', '3', '-', 'r', '1', '-', 'Q', '6', 'S', 'E', 'A', 'L', '-', 'm', 'a', 'r', 'k', '['] ++
          guidePortChars p s GuidePort.entrance ++ [']'])
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [guidePortSpell_eq]);
               (repeat rewrite [resetKeySpell_eq]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | .markEdge p s i => by
      change "c43-r1-edge[Q6SEAL,mark," ++ guidePortSpell p s GuidePort.entrance ++ "," ++
          toString i ++ "]" =
        String.ofList (['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'Q', '6', 'S', 'E', 'A', 'L', ',', 'm', 'a', 'r', 'k', ','] ++
          guidePortChars p s GuidePort.entrance ++ [','] ++ natChars i ++ [']'])
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [guidePortSpell_eq]);
               (repeat rewrite [resetKeySpell_eq]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | .backwriteIn => by rfl
  | .backwriteEdge i => by
      change "c43-r1-edge[Q6SER,backwrite,o," ++ toString i.val ++ "]" =
        String.ofList (['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'Q', '6', 'S', 'E', 'R', ',', 'b', 'a', 'c', 'k', 'w', 'r', 'i', 't', 'e', ',', 'o', ','] ++ natChars i.val ++
          [']'])
      ((
          
              ((repeat rewrite [String.ofList_append]);
               (repeat rewrite [guidePortSpell_eq]);
               (repeat rewrite [resetKeySpell_eq]);
               (repeat rewrite [paritySpell_eq]);
               (repeat rewrite [bitSpell_eq]);
               (repeat rewrite [sourceName_eq]);
               (repeat rewrite [toString_eq]);
               rfl)))
  | .backwriteResume => by rfl

end Tile.Construction.Family.OwnedSpellInjChars



end

-- source: Tile.Construction.Family.OwnedSpellInjFree
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedSpellInjFree

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Family.OwnedSpellInjChars

theorem free_of_all {a : List Char} (h : a.all fldB = true) : Free a :=
  fun c hc => List.all_eq_true.mp h c hc

theorem free_append {a b : List Char} (ha : Free a) (hb : Free b) : Free (a ++ b) :=
  fun c hc => (List.mem_append.mp hc).elim (ha c) (hb c)

theorem fld_of_digit {c : Char} (h : c.isDigit = true) : fldB c = true := by
  have h1 : c ≠ ',' := by rintro rfl; exact absurd h (by decide)
  have h2 : c ≠ ']' := by rintro rfl; exact absurd h (by decide)
  have h3 : c ≠ '@' := by rintro rfl; exact absurd h (by decide)
  simp [fldB, h1, h2, h3]

theorem digits_isDigit (n : Nat) : ∀ c ∈ natChars n, c.isDigit = true :=
  fun _ h => Nat.isDigit_of_mem_toDigits (by norm_num) (by norm_num) h

theorem free_nat (n : Nat) : Free (natChars n) :=
  fun c hc => fld_of_digit (digits_isDigit n c hc)

theorem free_bool (b : Bool) : Free (boolChars b) := by
  cases b <;> exact free_of_all (by decide)

theorem free_bits : ∀ w : List Bool, Free (bitsChars w)
  | [] => free_of_all (by decide)
  | false :: xs =>
      show Free (['0'] ++ bitsChars xs) from
        free_append (free_of_all (by decide)) (free_bits xs)
  | true :: xs =>
      show Free (['1'] ++ bitsChars xs) from
        free_append (free_of_all (by decide)) (free_bits xs)

/-- A source state name has no separator, bracket or `@`: literal stems, decimal counters
and bit words. -/
theorem free_name (s : State) : Free (nameChars s) := by
  cases s <;> dsimp only [nameChars] <;>
    repeat (first
      | exact free_bits _
      | exact free_nat _
      | exact free_bool _
      | apply free_append
      | exact free_of_all (by decide))

end Tile.Construction.Family.OwnedSpellInjFree



end

-- source: Tile.Construction.Prefix.PrefixeTypedEven
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.PrefixeTypedEven

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.PrefixeTypedOff

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn

open Tile.Construction.Prefix.Guide (guidePiece guideTile)

open Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Tail (markerPiece markerTile markerIncoming markerOutgoing)

open Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.Spelling

theorem pure_tile2 {d1 d2 : Direction 3} {g1 g2 : NorthPort} (h1 : NorthEven g1)
    (h2 : NorthEven g2) : PureE (tile2 d1 (.north g1) d2 (.north g2)) := by
  intro e l h
  simp only [tile2] at h
  split_ifs at h
  · cases h; exact ⟨_, rfl, h1⟩
  · cases h; exact ⟨_, rfl, h2⟩

theorem mem_ite_nil {α : Type} {c : Prop} [Decidable c] {x : α} {L : List α}
    (h : x ∈ if c then L else []) : x ∈ L := by
  split_ifs at h
  · exact h
  · cases h

/-- A pure tile is even. -/
theorem allEven_of_pure {t : PhysicalTile 3 Label} (ht : PureE t) : AllEven t := by
  intro e l h
  obtain ⟨g, rfl, hg⟩ := ht e l h
  exact hg

/-- The double `downlabel` wrapper of a raw north cell is even. -/
theorem allEven_wrap (s : State) {t : PhysicalTile 3 Label} (ht : PureE t) :
    AllEven (wrapNative s t) := by
  intro e l h
  by_cases hT : hasTail s = true
  · rw [wrapNative, if_pos hT] at h
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨g, rfl, hg⟩ := ht e x hx
    exact hg
  · rw [wrapNative, if_neg hT] at h
    obtain ⟨g, rfl, hg⟩ := ht e l h
    exact hg

theorem raw_pure (s : State) (b : Bool) (role : Role) : PureE (rawTile false s b role) := by
  intro e l h
  cases role <;> simp only [rawTile] at h <;> split_ifs at h <;> cases h <;>
    exact ⟨_, rfl, rfl⟩

/-- The patched even reader away from the initial LU cell: no entry route. -/
theorem patched_even (s : State) (b : Bool) (role : Role)
    (hc : ¬ (s = State.head ∧ role = Role.lu)) : AllEven (readerTile false s b role) := by
  intro e l h
  unfold Tile.Construction.Prefix.PrefixStructuralReader.readerTile at h
  split_ifs at h with h1 h2 h3
  · exfalso
    simp only [Bool.not_false, Bool.true_and, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq] at h2
    exact hc h2.1
  · obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨g, rfl, hg⟩ := raw_pure s b role e x hx
    exact hg
  · obtain ⟨g, rfl, hg⟩ := raw_pure s b role e l h
    exact hg

/-- The direct even reader (native initial LU, patched elsewhere). -/
theorem reader_even (s : State) (b : Bool) (role : Role) :
    AllEven (Tile.Construction.Prefix.EvenStation.reader s b role) := by
  by_cases hc : s = State.head ∧ role = Role.lu
  · rw [Tile.Construction.Prefix.EvenStation.reader, if_pos hc]
    exact allEven_of_pure (raw_pure s b role)
  · rw [Tile.Construction.Prefix.EvenStation.reader, if_neg hc]
    exact patched_even s b role hc

theorem northRun_pure (s : State) (b : Bool) (i : Fin (northRunCount b (step s b).1)) :
    PureE (northRunTile false s b i) := by
  intro e l h
  simp only [northRunTile, tile2] at h
  split_ifs at h <;> (((cases h <;> exact ⟨_, rfl, rfl⟩)))

theorem rawStore_pure (s : State) (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (hm : (q, t) ∈ rawStorePiece false s b) : PureE t := by
  have hh : ∀ a ∈ rawStorePiece false s b, PureE a.2 := by
    simp only [rawStorePiece, Bool.false_eq_true, ↓reduceIte, List.append_nil,
      evenTerminal, List.forall_mem_append, List.forall_mem_cons,
      List.forall_mem_nil, List.forall_mem_map, and_true]
    repeat' apply And.intro
    all_goals first
      | exact fun _ he => absurd he List.not_mem_nil
      | (intro i hi; exact northRun_pure s b i)
      | (intro e l hl
         try simp only [startTile, bridgeStartTile, northCornerTile,
           Bool.false_eq_true, ↓reduceIte, tile2] at hl
         split_ifs at hl <;> (((cases hl <;> exact ⟨_, rfl, rfl⟩))))
  exact hh (q, t) hm

theorem storeBridge_pure (s : State) (b : Bool) : PureE (storeBridge false s b).2 := by
  intro e l h
  simp only [storeBridge, tile2] at h
  split_ifs at h <;> (((cases h <;> exact ⟨_, rfl, rfl⟩)))

theorem shiftedStoreTile_pure (s : State) (b : Bool) (q : Position 3)
    {t : PhysicalTile 3 Label} (ht : PureE t) : PureE (shiftedStoreTile false s b q t) := by
  intro e l h
  simp only [shiftedStoreTile] at h
  split_ifs at h
  all_goals first
    | exact ht e l h
    | (((cases h <;> exact ⟨_, rfl, rfl⟩)))

theorem shiftedStore_pure (s : State) (b : Bool) :
    ∀ m ∈ shiftedStorePiece false s b, PureE m.2 := by
  intro m hm
  simp only [shiftedStorePiece, List.mem_flatMap] at hm
  obtain ⟨⟨q0, t0⟩, h0, hm⟩ := hm
  have ht0 : PureE t0 := rawStore_pure s b q0 t0 h0
  dsimp only at hm
  split_ifs at hm
  · rcases List.mem_cons.mp hm with rfl | hm
    · exact storeBridge_pure s b
    · rw [List.mem_singleton] at hm
      subst hm
      exact shiftedStoreTile_pure s b q0 ht0
  · rw [List.mem_singleton] at hm
    subst hm
    exact shiftedStoreTile_pure s b q0 ht0

theorem nativeStore_even (s : State) (b : Bool) (q : Position 3) {t : PhysicalTile 3 Label}
    (ht : PureE t) : AllEven (nativeStoreTile false s b q t) := by
  intro e l h
  simp only [nativeStoreTile] at h
  split_ifs at h
  all_goals first
    | exact allEven_wrap s ht e l h
    | ((
          (cases h <;> first
              | exact rfl
              | exact trivial)))

theorem double_even (s : State) (b : Bool) :
    ∀ m ∈ Tile.Construction.Prefix.EvenStation.doublePiece s b, AllEven m.2 := by
  intro m hm e l h
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hm
  replace h : Tile.Construction.Prefix.EvenStation.doubleTile s b i e = some l := h
  unfold Tile.Construction.Prefix.EvenStation.doubleTile at h
  split_ifs at h <;> ((
                         (cases h <;> first
                             | exact rfl
                             | exact trivial)))

theorem returnTile_pure (s : State) (b : Bool)
    (i : Fin (returnPoints false (step s b).1).length) : PureE (returnTile false s b i) := by
  intro e l h
  simp only [returnTile] at h
  split_ifs at h <;> (((cases h <;> exact ⟨_, rfl, rfl⟩)))

theorem shiftedReturnTile_pure (s : State) (b : Bool)
    (i : Fin (returnPoints false (step s b).1).length) :
    PureE (shiftedReturnTile false s b i) := by
  intro e l h
  simp only [shiftedReturnTile] at h
  split_ifs at h
  all_goals first
    | exact returnTile_pure s b i e l h
    | (((cases h <;> exact ⟨_, rfl, rfl⟩)))

theorem returnBridge_pure (s : State) (b : Bool) : PureE (returnBridge false s b).2 := by
  intro e l h
  simp only [returnBridge, tile2] at h
  split_ifs at h <;> (((cases h <;> exact ⟨_, rfl, rfl⟩)))

theorem shiftedReturn_pure (s : State) (b : Bool) :
    ∀ m ∈ shiftedReturnPiece false s b, PureE m.2 := by
  intro m hm
  simp only [shiftedReturnPiece, List.mem_flatMap] at hm
  obtain ⟨i, -, hm⟩ := hm
  split_ifs at hm
  · rcases List.mem_cons.mp hm with rfl | hm
    · exact shiftedReturnTile_pure s b i
    · rw [List.mem_singleton] at hm
      subst hm
      exact returnBridge_pure s b
  · rw [List.mem_singleton] at hm
    subst hm
    exact shiftedReturnTile_pure s b i

theorem nativeReturn_even (s : State) (b : Bool) (q : Position 3) {t : PhysicalTile 3 Label}
    (ht : PureE t) : AllEven (nativeReturnTile false s b q t) := by
  intro e l h
  simp only [nativeReturnTile] at h
  split_ifs at h
  all_goals first
    | exact allEven_wrap s ht e l h
    | ((
          (cases h <;> first
              | exact rfl
              | exact trivial)))

theorem loTail_pure (s : State) (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q, t) ∈ shiftedLoTail false s b) : PureE t := by
  simp only [shiftedLoTail, Bool.false_eq_true, ↓reduceIte, evenLoTail,
    List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    or_false, Prod.mk.injEq] at h
  rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
  all_goals exact pure_tile2 (by exact rfl) (by exact rfl)

theorem nativeLo_even (s : State) (b : Bool) (q : Position 3) {t : PhysicalTile 3 Label}
    (ht : PureE t) : AllEven (nativeLoTile false s b q t) := by
  intro e l h
  simp only [nativeLoTile] at h
  split_ifs at h
  all_goals first
    | exact allEven_wrap s ht e l h
    | ((
          (cases h <;> first
              | exact rfl
              | exact trivial)))

theorem marker_even (next : State) : ∀ m ∈ markerPiece false next, AllEven m.2 := by
  intro m hm e l h
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hm
  replace h : markerTile false next i e = some l := h
  simp only [markerTile, markerIncoming, markerOutgoing] at h
  split_ifs at h <;> ((
                         (cases h <;> first
                             | exact rfl
                             | exact trivial)))

theorem guide_even (next : State) : ∀ m ∈ guidePiece false next, AllEven m.2 := by
  intro m hm e l h
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hm
  replace h : guideTile false next i e = some l := h
  simp only [guideTile] at h
  split_ifs at h <;> ((
                         (cases h <;> first
                             | exact rfl
                             | exact trivial)))

theorem firstGuide_even (s : State) (b : Bool) (q : Position 3) {t : PhysicalTile 3 Label}
    (ht : AllEven t) : AllEven (firstGuideTile false s b q t) := by
  intro e l h
  simp only [firstGuideTile] at h
  split_ifs at h
  all_goals first
    | exact ht e l h
    | ((
          (cases h <;> first
              | exact rfl
              | exact trivial)))

theorem fork_even (s : State) (b : Bool) : AllEven (forkTile false s b) := by
  intro e l h
  simp only [forkTile] at h
  split_ifs at h <;> ((
                         (cases h <;> first
                             | exact rfl
                             | exact trivial)))

theorem native_even (s : State) (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q, t) ∈ Tile.Construction.Prefix.EvenStation.native s b) : AllEven t := by
  simp only [Tile.Construction.Prefix.EvenStation.native, List.mem_append] at h
  rcases h with (((h | h) | h) | h) | h
  · obtain ⟨r, -, he⟩ := List.mem_map.mp h
    cases he
    exact reader_even s b r
  · obtain ⟨⟨q0, t0⟩, hm, he⟩ := List.mem_map.mp h
    cases he
    exact nativeStore_even s b q0 (shiftedStore_pure s b _ hm)
  · exact double_even s b _ (mem_ite_nil h)
  · obtain ⟨⟨q0, t0⟩, hm, he⟩ := List.mem_map.mp h
    cases he
    exact nativeReturn_even s b q0 (shiftedReturn_pure s b _ hm)
  · obtain ⟨⟨q0, t0⟩, hm, he⟩ := List.mem_map.mp h
    cases he
    exact nativeLo_even s b q0 (loTail_pure s b q0 t0 hm)

/-- The three label shapes of the repaired even BACKWRITE detour.  The predicate is a variable,
so that the case dispatch compares label terms only and never unfolds a spelling. -/
theorem detour_cases (P : String → Prop) (hin : P Tile.Construction.Prefix.EvenStation.backwriteIn)
    (hres : P Tile.Construction.Prefix.EvenStation.backwriteResume)
    (hedge : ∀ k, P (Tile.Construction.Prefix.EvenStation.backwriteEdge k))
    (i : Fin Tile.Construction.Prefix.EvenStation.detour.length) (e : Direction 3)
    (ℓ : String) (h : Tile.Construction.Prefix.EvenStation.detourTile i e = some ℓ) : P ℓ := by
  unfold Tile.Construction.Prefix.EvenStation.detourTile at h
  split_ifs at h
  all_goals first
    | (cases h; done)
    | (have he := Option.some.inj h
       subst he
       first
         | exact hin
         | exact hres
         | exact hedge _)

end Tile.Construction.Prefix.PrefixeTypedEven



end

-- source: Tile.Construction.Family.OwnedSpellInjFields
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedSpellInjFields

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Family.OwnedSpellInjChars

open Tile.Construction.Family.OwnedSpellInjFree

/-- **Field separation.** Two `P`-lists, each followed by a character outside `P`, that give
the same list are equal, and so are the remainders. -/
theorem sep_gen {P : Char → Prop} {d d' : Char} {r r' : List Char}
    (hd : ¬ P d) (hd' : ¬ P d') :
    ∀ a a' : List Char, (∀ c ∈ a, P c) → (∀ c ∈ a', P c) →
      a ++ d :: r = a' ++ d' :: r' → a = a' ∧ d :: r = d' :: r' := by
  intro a
  induction a with
  | nil =>
      intro a' _ ha' h
      cases a' with
      | nil => exact ⟨rfl, h⟩
      | cons c a' =>
          have h : d :: r = c :: (a' ++ d' :: r') := h
          have h1 : d = c := (List.cons.inj h).1
          subst h1
          exact absurd (ha' _ (List.mem_cons.mpr (Or.inl rfl))) hd
  | cons c a ih =>
      intro a' ha ha' h
      cases a' with
      | nil =>
          have h : c :: (a ++ d :: r) = d' :: r' := h
          have h1 : c = d' := (List.cons.inj h).1
          subst h1
          exact absurd (ha _ (List.mem_cons.mpr (Or.inl rfl))) hd'
      | cons c' a' =>
          have h : c :: (a ++ d :: r) = c' :: (a' ++ d' :: r') := h
          obtain ⟨h1, h2⟩ := List.cons.inj h
          obtain ⟨h3, h4⟩ := ih a' (fun x hx => ha x (List.mem_cons.mpr (Or.inr hx)))
            (fun x hx => ha' x (List.mem_cons.mpr (Or.inr hx))) h2
          exact ⟨by rw [h1, h3], h4⟩

/-- Separation of a delimiter-free field from a following `,` or `]`. -/
theorem field_sep {a a' : List Char} {d : Char} {r r' : List Char}
    (ha : Free a) (ha' : Free a') (hd : fldB d = false)
    (h : a ++ d :: r = a' ++ d :: r') : a = a' ∧ r = r' := by
  obtain ⟨h1, h2⟩ := sep_gen (P := fun c => fldB c = true) (by simp [hd]) (by simp [hd])
    a a' ha ha' h
  exact ⟨h1, (List.cons.inj h2).2⟩

theorem toDigits_inj {i j : ℕ} (h : Nat.toDigits 10 i = Nat.toDigits 10 j) : i = j := by
  have h' : toString i = toString j := congrArg String.ofList h
  simpa using h'

theorem nat_sep {n n' : ℕ} {d : Char} {r r' : List Char} (hd : d.isDigit = false)
    (h : natChars n ++ d :: r = natChars n' ++ d :: r') : n = n' ∧ r = r' := by
  obtain ⟨h1, h2⟩ := sep_gen (P := fun c => c.isDigit = true) (by simp [hd]) (by simp [hd])
    _ _ (digits_isDigit n) (digits_isDigit n') h
  exact ⟨toDigits_inj h1, (List.cons.inj h2).2⟩

theorem parity_sep {p p' : Parity} {d : Char} {r r' : List Char}
    (h : parityChars p ++ d :: r = parityChars p' ++ d :: r') : p = p' ∧ r = r' := by
  cases p <;> cases p'
  · exact ⟨rfl, (List.cons.inj (List.append_cancel_left h)).2⟩
  · exact absurd (List.cons.inj (show 'e' :: d :: r = 'o' :: d :: r' from h)).1 (by decide)
  · exact absurd (List.cons.inj (show 'o' :: d :: r = 'e' :: d :: r' from h)).1 (by decide)
  · exact ⟨rfl, (List.cons.inj (List.append_cancel_left h)).2⟩

theorem bool_sep {b b' : Bool} {d : Char} {r r' : List Char}
    (h : boolChars b ++ d :: r = boolChars b' ++ d :: r') : b = b' ∧ r = r' := by
  cases b <;> cases b'
  · exact ⟨rfl, (List.cons.inj (List.append_cancel_left h)).2⟩
  · exact absurd (List.cons.inj (show '0' :: d :: r = '1' :: d :: r' from h)).1 (by decide)
  · exact absurd (List.cons.inj (show '1' :: d :: r = '0' :: d :: r' from h)).1 (by decide)
  · exact ⟨rfl, (List.cons.inj (List.append_cancel_left h)).2⟩

theorem dir_inj {b b' : Bool} {r r' : List Char}
    (h : dirChars b ++ r = dirChars b' ++ r') : b = b' := by
  cases b <;> cases b'
  · rfl
  · exact absurd (List.cons.inj (show 'i' :: 'n' :: r = 'o' :: 'u' :: 't' :: r' from h)).1
      (by decide)
  · exact absurd (List.cons.inj (show 'o' :: 'u' :: 't' :: r = 'i' :: 'n' :: r' from h)).1
      (by decide)
  · rfl

theorem bitsChars_inj : ∀ w w' : List Bool, bitsChars w = bitsChars w' → w = w'
  | [], [], _ => rfl
  | [], false :: ys, h => by
      have h : ([] : List Char) = '0' :: bitsChars ys := h
      cases h
  | [], true :: ys, h => by
      have h : ([] : List Char) = '1' :: bitsChars ys := h
      cases h
  | false :: xs, [], h => by
      have h : '0' :: bitsChars xs = ([] : List Char) := h
      cases h
  | true :: xs, [], h => by
      have h : '1' :: bitsChars xs = ([] : List Char) := h
      cases h
  | false :: xs, false :: ys, h => by
      have h : '0' :: bitsChars xs = '0' :: bitsChars ys := h
      rw [bitsChars_inj xs ys (List.cons.inj h).2]
  | true :: xs, true :: ys, h => by
      have h : '1' :: bitsChars xs = '1' :: bitsChars ys := h
      rw [bitsChars_inj xs ys (List.cons.inj h).2]
  | false :: xs, true :: ys, h =>
      absurd (List.cons.inj (show '0' :: bitsChars xs = '1' :: bitsChars ys from h)).1
        (by decide)
  | true :: xs, false :: ys, h =>
      absurd (List.cons.inj (show '1' :: bitsChars xs = '0' :: bitsChars ys from h)).1
        (by decide)

theorem nameKey_eq (s : State) : nameKey (nameChars s) = nameIdx s := by
  cases s <;> rfl

/-- **Source state names are injective.** -/
theorem name_inj {s s' : State} (h : nameChars s = nameChars s') : s = s' := by
  have hk := congrArg nameKey h
  rw [nameKey_eq, nameKey_eq] at hk
  cases s with
  | head =>
      cases s' <;> simp [nameIdx] at hk
      rfl
  | bad =>
      cases s' <;> simp [nameIdx] at hk
      rfl
  | done =>
      cases s' <;> simp [nameIdx] at hk
      rfl
  | d0 p =>
      cases s' <;> simp [nameIdx] at hk
      rename_i p'
      dsimp only [nameChars] at h
      exact congrArg State.d0 (Subtype.ext (bitsChars_inj _ _ (List.append_cancel_left h)))
  | d1 p =>
      cases s' <;> simp [nameIdx] at hk
      rename_i p'
      dsimp only [nameChars] at h
      exact congrArg State.d1 (Subtype.ext (bitsChars_inj _ _ (List.append_cancel_left h)))
  | mark p =>
      cases s' <;> simp [nameIdx] at hk
      rename_i p'
      dsimp only [nameChars] at h
      exact congrArg State.mark (Subtype.ext (bitsChars_inj _ _ (List.append_cancel_left h)))
  | a i saved p =>
      cases s' <;> simp [nameIdx] at hk
      rename_i i' saved' p'
      dsimp only [nameChars] at h
      simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
        true_and] at h
      obtain ⟨hi, h⟩ := nat_sep (by decide) h
      obtain ⟨hs, h⟩ := bool_sep h
      have hp := bitsChars_inj _ _ (List.cons.inj h).2
      obtain rfl : i = i' := Fin.ext (by omega)
      subst hs
      obtain rfl : p = p' := Subtype.ext hp
      rfl
  | b i p =>
      cases s' <;> simp [nameIdx] at hk
      rename_i i' p'
      dsimp only [nameChars] at h
      simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
        true_and] at h
      obtain ⟨hi, h⟩ := nat_sep (by decide) h
      simp only [List.cons.injEq, true_and] at h
      obtain rfl : i = i' := Fin.ext (by omega)
      exact congrArg (State.b i) (Subtype.ext (bitsChars_inj _ _ h))
  | body p =>
      cases s' <;> simp [nameIdx] at hk
      rename_i p'
      dsimp only [nameChars] at h
      exact congrArg State.body (Subtype.ext (bitsChars_inj _ _ (List.append_cancel_left h)))
  | probe p =>
      cases s' <;> simp [nameIdx] at hk
      rename_i p'
      dsimp only [nameChars] at h
      exact congrArg State.probe (Subtype.ext (bitsChars_inj _ _ (List.append_cancel_left h)))
  | ending p =>
      cases s' <;> simp [nameIdx] at hk
      rename_i p'
      dsimp only [nameChars] at h
      exact congrArg State.ending (Subtype.ext (bitsChars_inj _ _ (List.append_cancel_left h)))

theorem name_sep {s s' : State} {d : Char} {r r' : List Char} (hd : fldB d = false)
    (h : nameChars s ++ d :: r = nameChars s' ++ d :: r') : s = s' ∧ r = r' := by
  obtain ⟨h1, h2⟩ := field_sep (free_name s) (free_name s') hd h
  exact ⟨name_inj h1, h2⟩

theorem state_sep {p p' : Parity} {s s' : State} {d : Char} {r r' : List Char}
    (hd : fldB d = false)
    (h : stateChars p s ++ d :: r = stateChars p' s' ++ d :: r') :
    p = p' ∧ s = s' ∧ r = r' := by
  dsimp only [stateChars] at h
  simp only [List.append_assoc, List.cons_append, List.nil_append] at h
  obtain ⟨hp, h⟩ := parity_sep h
  obtain ⟨hs, h⟩ := name_sep hd (List.cons.inj h).2
  exact ⟨hp, hs, h⟩

/-- A transition key followed by `,` determines the transition. -/
theorem transition_sep {tr tr' : Transition} {r r' : List Char}
    (h : transitionChars tr ++ ',' :: r = transitionChars tr' ++ ',' :: r') :
    tr = tr' ∧ r = r' := by
  obtain ⟨p, c, rb, wb, n⟩ := tr
  obtain ⟨p', c', rb', wb', n'⟩ := tr'
  dsimp only [transitionChars] at h
  simp only [List.append_assoc, List.cons_append, List.nil_append] at h
  obtain ⟨hp, h⟩ := parity_sep h
  obtain ⟨-, hc, h⟩ := state_sep (by decide) h
  obtain ⟨hr, h⟩ := bool_sep h
  obtain ⟨hw, h⟩ := bool_sep h
  obtain ⟨-, hn, hfin⟩ := state_sep (by decide) h
  subst hp hc hr hw hn
  exact ⟨rfl, hfin⟩

theorem storeKey_eq (e : StoreEdge) (r : List Char) :
    storeKey (storeEdgeChars e ++ r) = storeIdx e := by
  cases e <;> rfl

theorem storeEdge_sep {e e' : StoreEdge} {r r' : List Char}
    (h : storeEdgeChars e ++ r = storeEdgeChars e' ++ r') : e = e' ∧ r = r' := by
  have hk := congrArg storeKey h
  rw [storeKey_eq, storeKey_eq] at hk
  cases e <;> cases e' <;> simp [storeIdx] at hk <;>
    exact ⟨rfl, List.append_cancel_left h⟩

theorem resetKeyKey_eq (k : ResetKey) (r : List Char) :
    resetKeyKey (resetKeyChars k ++ r) = resetKeyIdx k := by
  cases k <;> rfl

theorem resetKey_sep {k k' : ResetKey} {d : Char} {r r' : List Char} (hd : fldB d = false)
    (h : resetKeyChars k ++ d :: r = resetKeyChars k' ++ d :: r') : k = k' ∧ r = r' := by
  have hk := congrArg resetKeyKey h
  rw [resetKeyKey_eq, resetKeyKey_eq] at hk
  cases k with
  | complete =>
      cases k' <;> simp [resetKeyIdx] at hk
      exact ⟨rfl, (List.cons.inj (List.append_cancel_left h)).2⟩
  | dormant s =>
      cases k' <;> simp [resetKeyIdx] at hk
      rename_i s'
      dsimp only [resetKeyChars] at h
      simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and] at h
      obtain ⟨hs, h⟩ := name_sep hd h
      exact ⟨congrArg ResetKey.dormant hs, h⟩

end Tile.Construction.Family.OwnedSpellInjFields



end

-- source: Tile.Construction.Family.OwnedSpellInjNorth
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedSpellInjNorth

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Family.OwnedSpellInjChars

open Tile.Construction.Family.OwnedSpellInjFree

open Tile.Construction.Family.OwnedSpellInjFields

theorem northKey_eq (g : NorthPort) : northKey (northPortChars g) = northIdx g := by
  cases g <;> rfl

/-- **The north-port spelling is injective.** -/
theorem north_inj {g g' : NorthPort} (h : northPortChars g = northPortChars g') : g = g' := by
  have hk := congrArg northKey h
  rw [northKey_eq, northKey_eq] at hk
  cases g with
  | lo p s n =>
      cases g' <;> simp [northIdx] at hk
      rename_i p' s' n'
      ((
          
              (dsimp only [northPortChars, northBaseChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨-, hs, h⟩ := state_sep (by decide) h
      obtain ⟨hn, -⟩ := nat_sep (by decide) h
      subst hp hs hn
      rfl
  | ln p s n =>
      cases g' <;> simp [northIdx] at hk
      rename_i p' s' n'
      ((
          
              (dsimp only [northPortChars, northBaseChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨-, hs, h⟩ := state_sep (by decide) h
      obtain ⟨hn, -⟩ := nat_sep (by decide) h
      obtain rfl : n = n' := Fin.ext hn
      subst hp hs
      rfl
  | bi p s =>
      cases g' <;> simp [northIdx] at hk
      rename_i p' s'
      ((
          
              (dsimp only [northPortChars, northBaseChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨-, hs, -⟩ := state_sep (by decide) h
      subst hp hs
      rfl
  | cp p s =>
      cases g' <;> simp [northIdx] at hk
      rename_i p' s'
      ((
          
              (dsimp only [northPortChars, northBaseChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨-, hs, -⟩ := state_sep (by decide) h
      subst hp hs
      rfl
  | branch p s b =>
      cases g' <;> simp [northIdx] at hk
      rename_i p' s' b'
      ((
          
              (dsimp only [northPortChars, northBaseChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨-, hs, h⟩ := state_sep (by decide) h
      obtain ⟨hb, -⟩ := bool_sep h
      subst hp hs hb
      rfl
  | q p s b =>
      cases g' <;> simp [northIdx] at hk
      rename_i p' s' b'
      ((
          
              (dsimp only [northPortChars, northBaseChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨-, hs, h⟩ := state_sep (by decide) h
      obtain ⟨hb, -⟩ := bool_sep h
      subst hp hs hb
      rfl
  | d p s b =>
      cases g' <;> simp [northIdx] at hk
      rename_i p' s' b'
      ((
          
              (dsimp only [northPortChars, northBaseChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨-, hs, h⟩ := state_sep (by decide) h
      obtain ⟨hb, -⟩ := bool_sep h
      subst hp hs hb
      rfl
  | sa p s b =>
      cases g' <;> simp [northIdx] at hk
      rename_i p' s' b'
      ((
          
              (dsimp only [northPortChars, northBaseChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨-, hs, h⟩ := state_sep (by decide) h
      obtain ⟨hb, -⟩ := bool_sep h
      subst hp hs hb
      rfl
  | store tr edge =>
      cases g' <;> simp [northIdx] at hk
      rename_i tr' edge'
      ((
          
              (dsimp only [northPortChars, northBaseChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨ht, h⟩ := transition_sep h
      obtain ⟨he, -⟩ := storeEdge_sep h
      subst ht he
      rfl
  | northPath tr edge =>
      cases g' <;> simp [northIdx] at hk
      rename_i tr' edge'
      ((
          
              (dsimp only [northPortChars, northBaseChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨ht, h⟩ := transition_sep h
      obtain ⟨he, -⟩ := nat_sep (by decide) h
      subst ht he
      rfl
  | evenJog tr edge =>
      cases g' <;> simp [northIdx] at hk
      rename_i tr' edge'
      ((
          
              (dsimp only [northPortChars, northBaseChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨ht, h⟩ := transition_sep h
      obtain ⟨he, -⟩ := nat_sep (by decide) h
      obtain rfl : edge = edge' := Fin.ext he
      subst ht
      rfl
  | evenDrop tr edge =>
      cases g' <;> simp [northIdx] at hk
      rename_i tr' edge'
      ((
          
              (dsimp only [northPortChars, northBaseChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨ht, h⟩ := transition_sep h
      obtain ⟨he, -⟩ := nat_sep (by decide) h
      obtain rfl : edge = edge' := Fin.ext he
      subst ht
      rfl
  | oddRepair tr edge =>
      cases g' <;> simp [northIdx] at hk
      rename_i tr' edge'
      ((
          
              (dsimp only [northPortChars, northBaseChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨ht, h⟩ := transition_sep h
      obtain ⟨he, -⟩ := nat_sep (by decide) h
      subst ht he
      rfl
  | returnPath tr edge =>
      cases g' <;> simp [northIdx] at hk
      rename_i tr' edge'
      ((
          
              (dsimp only [northPortChars, northBaseChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨ht, h⟩ := transition_sep h
      obtain ⟨he, -⟩ := nat_sep (by decide) h
      subst ht he
      rfl
  | bridge tr number outgoing =>
      cases g' <;> simp [northIdx] at hk
      rename_i tr' number' outgoing'
      ((
          
              (dsimp only [northPortChars, northBaseChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨ht, h⟩ := transition_sep h
      obtain ⟨hn, h⟩ := nat_sep (by decide) h
      have ho := dir_inj h
      obtain rfl : number = number' := Fin.ext hn
      subst ht ho
      rfl

end Tile.Construction.Family.OwnedSpellInjNorth



end

-- source: Tile.Construction.Family.ProbeTailOwnStrings
section

set_option autoImplicit false

namespace Tile.Construction.Family.ProbeTailOwnStrings

open Tile.Construction.Frames.Frozen (label suffix)

open Tile.Construction.Prefix.EvenSourceLabels (Closed)

/-- A separating stem followed by anything is outside the namespace. -/
theorem not_headIn_of_sep {H : List String} {p rest : String} (hp : Sep p H) :
    ¬ HeadIn H (p ++ rest) := by
  rintro ⟨h, hh, hpre⟩
  obtain ⟨hD1, hD2⟩ := hp h hh
  rw [String.toList_append] at hpre
  have hp1 : p.toList <+: p.toList ++ rest.toList := List.prefix_append _ _
  rcases List.prefix_or_prefix_of_prefix hpre hp1 with h' | h'
  · exact hD2 h'
  · exact hD1 h'

end Tile.Construction.Family.ProbeTailOwnStrings



end

-- source: Tile.Construction.Family.OwnedFrame
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFrame

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

section Step

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

theorem symbolStep_ne_head
    (words : Finset Word) (options : List Word) (p : Prefix words)
    (b : Bool) (output : Word → Word)
    (continueState : Prefix words → State) (finishState : Word → State)
    (hc : ∀ q, continueState q ≠ .head)
    (hf : ∀ w, finishState w ≠ .head) :
    (symbolStep words options p b output continueState finishState).2 ≠ .head := by
  cases hh : (options.filter (fun w => p.1 ++ [b] <+: w)).head? with
  | none =>
    simp [symbolStep, hh]
  | some w =>
    by_cases hp : p.1 ++ [b] ∈ prefixes words
    · simpa [symbolStep, hh, hp] using hc ⟨p.1 ++ [b], hp⟩
    · simpa [symbolStep, hh, hp] using hf w

/-- **`head` has no predecessor** under the typed Q6SER transition. -/
theorem step_ne_head (s : State) (b : Bool) : (step s b).2 ≠ .head := by
  cases s
  case head => cases b <;> simp [step]
  case bad => simp [step]
  case done => simp [step]
  all_goals
    simp only [step]
    apply symbolStep_ne_head
    · intro q
      simp
    · intro w
      (try dsimp only)
      (try split_ifs) <;> simp

end Step

section Frames

open Tile.Construction.Frames.Frozen

end Frames

end Tile.Construction.Family.OwnedFrame



end

-- source: Tile.Construction.Family.OwnedCore
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedCore

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.ExemptWorld (OwnedX)

variable {La : Type} [DecidableEq La]

/-- `HeadIn` is preserved by appending (frame suffixes, side tags). -/
theorem HeadIn.append {H : List String} {ℓ : String} (h : HeadIn H ℓ) (x : String) :
    HeadIn H (ℓ ++ x) := by
  obtain ⟨p, hp, hpre⟩ := h
  exact ⟨p, hp, by rw [String.toList_append]; exact hpre.trans (List.prefix_append _ _)⟩

end Tile.Construction.Family.OwnedCore



end

-- source: Tile.Construction.Family.OwnedFamOddHeads
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFamOddHeads

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Spelling

/-- A closed label one of whose heads is found by evaluation. -/
theorem headIn_of_any {H : List String} {ℓ : String}
    (h : (H.any fun p => p.toList.isPrefixOf ℓ.toList) = true) : HeadIn H ℓ := by
  obtain ⟨p, hp, hpre⟩ := List.any_eq_true.mp h
  exact ⟨p, hp, List.isPrefixOf_iff_prefix.mp hpre⟩

/-- **Every Q6SER state name begins with `Q6SER.`.** -/
theorem sourceName_stem (s : State) : ∃ r, sourceName s = "Q6SER." ++ r := by
  have key : HeadIn ["Q6SER."] (sourceName s) := by
    cases s <;> simp only [sourceName, ← String.append_assoc, String.reduceAppend] <;> ((
                                                                                           repeat (first
                                                                                               | (exact headIn_of_any (by decide))
                                                                                               | apply HeadIn.append)))
  obtain ⟨p, hp, t, ht⟩ := key
  rcases List.mem_singleton.mp hp with rfl
  refine ⟨String.ofList t, ?_⟩
  calc sourceName s = String.ofList (sourceName s).toList := (String.ofList_toList).symm
    _ = String.ofList ("Q6SER.".toList ++ t) := by rw [ht]
    _ = String.ofList "Q6SER.".toList ++ String.ofList t := String.ofList_append
    _ = "Q6SER." ++ String.ofList t := by rw [String.ofList_toList]

end Tile.Construction.Family.OwnedFamOddHeads



end

-- source: Tile.Construction.Prefix.EvenStationHeads
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.EvenStationHeads

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamOddHeads (sourceName_stem)

open Tile.Construction.Prefix.PrefixeTypedEven

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Spelling

/-- **The literal list is the generated list.**  The grammar side is normalised by rewriting:
the character lists are concatenated (`List.cons_append`) and each is read back as a string
literal (`String.reduceOfList`); the literal side is only unfolded.  Nothing is decided. -/
theorem restE_chars : restE = restC.map String.ofList := by
  simp only [restE, restC, portsC, rolesC, northC, bridgeC, stateHeadsC, initialsC, wrapC, auxC,
    List.map_cons, List.map_nil, List.cons_append, List.nil_append, String.reduceOfList]

theorem ln0E_chars : ln0E = String.ofList ln0C := by rfl

theorem doneE_chars : doneE = String.ofList doneC := by rfl

theorem heads_chars : heads = headsChars.map String.ofList := by
  rw [heads, restE_chars, ln0E_chars, doneE_chars, headsChars, List.map_cons, List.map_cons]

theorem headIn_of_charsAny {H : List (List Char)} {ℓ : String}
    (h : (H.any fun c => c.isPrefixOf ℓ.toList) = true) : HeadIn (H.map String.ofList) ℓ := by
  obtain ⟨c, hc, hpre⟩ := List.any_eq_true.mp h
  refine ⟨String.ofList c, List.mem_map.mpr ⟨c, hc, rfl⟩, ?_⟩
  rw [String.toList_ofList]
  exact List.isPrefixOf_iff_prefix.mp hpre

/-- A label one of whose generated heads is found by evaluation lies under `heads`. -/
theorem evenNs_of_chars {ℓ : String} (h : (headsChars.any fun c => c.isPrefixOf ℓ.toList) = true) :
    EvenNs ℓ := by
  change HeadIn heads ℓ
  rw [heads_chars]
  exact headIn_of_charsAny h

/-- **An even north port is the launch port or is spelled under the station heads.** -/
theorem north_split (g : NorthPort) (h : NorthEven g) :
    (∃ n, g = .lo false .head n) ∨ EvenNs (northPortSpell g) := by
  cases g with
  | lo p s n =>
    dsimp only [NorthEven] at h
    subst h
    cases s with
    | head => exact Or.inl ⟨n, rfl⟩
    | _ =>
      right
      ((
          (dsimp only [labelSpell, northPortSpell, northBase, stateSpell, paritySpell,
              sourceName]
           simp only [Tile.Construction.Family.OwnedSplit.toString_zero, Tile.Construction.Family.OwnedSplit.toString_one, ↓reduceIte, Bool.false_eq_true,
             ← String.append_assoc, String.reduceAppend]
           (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenStationHeads Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads Tile.Construction.Family.OwnedSplit Tile.Construction.Prefix.PrefixeTypedEven Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Spelling in (
               repeat (first
                   | (exact evenNs_of_chars (by decide +kernel))
                   | apply HeadIn.append))))))
  | ln p s i =>
    dsimp only [NorthEven] at h
    subst h
    cases s with
    | head =>
      obtain ⟨iv, hi⟩ := i
      have hv : iv = 0 ∨ iv = 1 := by omega
      right
      rcases hv with rfl | rfl
      · ((
            (dsimp only [labelSpell, northPortSpell, northBase, stateSpell, paritySpell,
                sourceName]
             simp only [Tile.Construction.Family.OwnedSplit.toString_zero, Tile.Construction.Family.OwnedSplit.toString_one, ↓reduceIte, Bool.false_eq_true,
               ← String.append_assoc, String.reduceAppend]
             (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenStationHeads Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads Tile.Construction.Family.OwnedSplit Tile.Construction.Prefix.PrefixeTypedEven Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Spelling in (
                 repeat (first
                     | (exact evenNs_of_chars (by decide +kernel))
                     | apply HeadIn.append))))))
      · ((
            (dsimp only [labelSpell, northPortSpell, northBase, stateSpell, paritySpell,
                sourceName]
             simp only [Tile.Construction.Family.OwnedSplit.toString_zero, Tile.Construction.Family.OwnedSplit.toString_one, ↓reduceIte, Bool.false_eq_true,
               ← String.append_assoc, String.reduceAppend]
             (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenStationHeads Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads Tile.Construction.Family.OwnedSplit Tile.Construction.Prefix.PrefixeTypedEven Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Spelling in (
                 repeat (first
                     | (exact evenNs_of_chars (by decide +kernel))
                     | apply HeadIn.append))))))
    | _ =>
      right
      ((
          (dsimp only [labelSpell, northPortSpell, northBase, stateSpell, paritySpell,
              sourceName]
           simp only [Tile.Construction.Family.OwnedSplit.toString_zero, Tile.Construction.Family.OwnedSplit.toString_one, ↓reduceIte, Bool.false_eq_true,
             ← String.append_assoc, String.reduceAppend]
           (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenStationHeads Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads Tile.Construction.Family.OwnedSplit Tile.Construction.Prefix.PrefixeTypedEven Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Spelling in (
               repeat (first
                   | (exact evenNs_of_chars (by decide +kernel))
                   | apply HeadIn.append))))))
  | bi p s | cp p s | branch p s b | q p s b | d p s b | sa p s b =>
    dsimp only [NorthEven] at h
    subst h
    obtain ⟨r, hr⟩ := sourceName_stem s
    right
    ((
        (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell,
            paritySpell, guidePortSpell, resetKeySpell]
         simp only [hr, ↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
           String.reduceAppend]
         (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenStationHeads Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads Tile.Construction.Family.OwnedSplit Tile.Construction.Prefix.PrefixeTypedEven Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Spelling in (
             repeat (first
                 | (exact evenNs_of_chars (by decide +kernel))
                 | apply HeadIn.append))))))
  | store tr e | northPath tr e | evenJog tr e | evenDrop tr e | oddRepair tr e
    | returnPath tr e | bridge tr e o =>
    obtain ⟨p, c, rb, wb, n⟩ := tr
    dsimp only [NorthEven] at h
    subst h
    obtain ⟨r, hr⟩ := sourceName_stem c
    right
    ((
        (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell,
            paritySpell, guidePortSpell, resetKeySpell]
         simp only [hr, ↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
           String.reduceAppend]
         (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenStationHeads Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads Tile.Construction.Family.OwnedSplit Tile.Construction.Prefix.PrefixeTypedEven Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Spelling in (
             repeat (first
                 | (exact evenNs_of_chars (by decide +kernel))
                 | apply HeadIn.append))))))

/-- The wrapped even north ports are spelled under the wrapped station heads. -/
theorem wrapped_ns (g : NorthPort) (h : NorthEven g) :
    EvenNs (labelSpell (.downDown (.north g))) := by
  cases g with
  | lo p s n | ln p s n | bi p s | cp p s | branch p s b | q p s b | d p s b | sa p s b =>
    dsimp only [NorthEven] at h
    subst h
    obtain ⟨r, hr⟩ := sourceName_stem s
    ((
        (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell,
            paritySpell, guidePortSpell, resetKeySpell]
         simp only [hr, ↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
           String.reduceAppend]
         (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenStationHeads Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads Tile.Construction.Family.OwnedSplit Tile.Construction.Prefix.PrefixeTypedEven Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Spelling in (
             repeat (first
                 | (exact evenNs_of_chars (by decide +kernel))
                 | apply HeadIn.append))))))
  | store tr e | northPath tr e | evenJog tr e | evenDrop tr e | oddRepair tr e
    | returnPath tr e | bridge tr e o =>
    obtain ⟨p, c, rb, wb, n⟩ := tr
    dsimp only [NorthEven] at h
    subst h
    obtain ⟨r, hr⟩ := sourceName_stem c
    ((
        (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell,
            paritySpell, guidePortSpell, resetKeySpell]
         simp only [hr, ↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
           String.reduceAppend]
         (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenStationHeads Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads Tile.Construction.Family.OwnedSplit Tile.Construction.Prefix.PrefixeTypedEven Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Spelling in (
             repeat (first
                 | (exact evenNs_of_chars (by decide +kernel))
                 | apply HeadIn.append))))))

theorem backwriteIn_found :
    (headsChars.any fun c => c.isPrefixOf Tile.Construction.Prefix.EvenStation.backwriteIn.toList) =
        true := by
  decide +kernel

theorem backwriteResume_found :
    (headsChars.any fun c =>
      c.isPrefixOf Tile.Construction.Prefix.EvenStation.backwriteResume.toList) = true := by
  decide +kernel

theorem backwriteEdge_found :
    (headsChars.any fun c => c.isPrefixOf "c43-r1-edge[Q6SER,backwrite,e,".toList) = true := by
  decide +kernel

theorem complete_found :
    (headsChars.any fun c =>
      c.isPrefixOf (labelSpell (.resetStart false .complete)).toList) = true := by
  decide +kernel

theorem backwriteIn_ns : EvenNs Tile.Construction.Prefix.EvenStation.backwriteIn :=
  evenNs_of_chars backwriteIn_found

theorem backwriteResume_ns : EvenNs Tile.Construction.Prefix.EvenStation.backwriteResume :=
  evenNs_of_chars backwriteResume_found

theorem backwriteEdge_ns (k : Nat) : EvenNs (Tile.Construction.Prefix.EvenStation.backwriteEdge
    k) := by
  dsimp only [Tile.Construction.Prefix.EvenStation.backwriteEdge]
  exact ((evenNs_of_chars backwriteEdge_found).append _).append _

/-- **The even spelling of an even typed label is the launch port or lies under the station
heads.** -/
theorem evenSpell_split (l : Label) (h : EvenL l) :
    (∃ n, l = .north (.lo false .head n)) ∨ EvenNs (Tile.Construction.Prefix.EvenStation.evenSpell
        l) := by
  cases l with
  | north g =>
    rcases north_split g h with ⟨n, rfl⟩ | h'
    · exact Or.inl ⟨n, rfl⟩
    · exact Or.inr h'
  | downDown g =>
    right
    cases g with
    | north g' => exact wrapped_ns g' h
    | _ => exact False.elim h
  | entryRoute => exact False.elim h
  | guide p s port =>
    replace h : p = false := h
    subst h
    right
    obtain ⟨r, hr⟩ := sourceName_stem s
    cases port
    · change EvenNs (labelSpell (.guide false s .entrance))
      ((
          (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell,
              paritySpell, guidePortSpell, resetKeySpell]
           simp only [hr, ↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
             String.reduceAppend]
           (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenStationHeads Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads Tile.Construction.Family.OwnedSplit Tile.Construction.Prefix.PrefixeTypedEven Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Spelling in (
               repeat (first
                   | (exact evenNs_of_chars (by decide +kernel))
                   | apply HeadIn.append))))))
    · rename_i i
      change EvenNs (labelSpell (.guide false s (.edge i)))
      ((
          (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell,
              paritySpell, guidePortSpell, resetKeySpell]
           simp only [hr, ↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
             String.reduceAppend]
           (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenStationHeads Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads Tile.Construction.Family.OwnedSplit Tile.Construction.Prefix.PrefixeTypedEven Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Spelling in (
               repeat (first
                   | (exact evenNs_of_chars (by decide +kernel))
                   | apply HeadIn.append))))))
    · change EvenNs (labelSpell (.guide false s .fork))
      ((
          (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell,
              paritySpell, guidePortSpell, resetKeySpell]
           simp only [hr, ↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
             String.reduceAppend]
           (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenStationHeads Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads Tile.Construction.Family.OwnedSplit Tile.Construction.Prefix.PrefixeTypedEven Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Spelling in (
               repeat (first
                   | (exact evenNs_of_chars (by decide +kernel))
                   | apply HeadIn.append))))))
  | resetStart p key =>
    replace h : p = false := h
    subst h
    right
    cases key with
    | complete =>
      change EvenNs (labelSpell (.resetStart false .complete))
      exact evenNs_of_chars complete_found
    | dormant s =>
      obtain ⟨r, hr⟩ := sourceName_stem s
      change EvenNs (labelSpell (.resetStart false (.dormant s)))
      ((
          (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell,
              paritySpell, guidePortSpell, resetKeySpell]
           simp only [hr, ↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
             String.reduceAppend]
           (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenStationHeads Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads Tile.Construction.Family.OwnedSplit Tile.Construction.Prefix.PrefixeTypedEven Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Spelling in (
               repeat (first
                   | (exact evenNs_of_chars (by decide +kernel))
                   | apply HeadIn.append))))))
  | doubleIn p s b =>
    replace h : p = false := h
    subst h
    right
    obtain ⟨r, hr⟩ := sourceName_stem s
    change EvenNs (labelSpell (.doubleIn false s b))
    ((
        (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell,
            paritySpell, guidePortSpell, resetKeySpell]
         simp only [hr, ↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
           String.reduceAppend]
         (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenStationHeads Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads Tile.Construction.Family.OwnedSplit Tile.Construction.Prefix.PrefixeTypedEven Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Spelling in (
             repeat (first
                 | (exact evenNs_of_chars (by decide +kernel))
                 | apply HeadIn.append))))))
  | doubleOut p s b =>
    replace h : p = false := h
    subst h
    right
    obtain ⟨r, hr⟩ := sourceName_stem s
    change EvenNs (labelSpell (.doubleOut false s b))
    ((
        (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell,
            paritySpell, guidePortSpell, resetKeySpell]
         simp only [hr, ↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
           String.reduceAppend]
         (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenStationHeads Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads Tile.Construction.Family.OwnedSplit Tile.Construction.Prefix.PrefixeTypedEven Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Spelling in (
             repeat (first
                 | (exact evenNs_of_chars (by decide +kernel))
                 | apply HeadIn.append))))))
  | doubleEdge p s b i =>
    replace h : p = false := h
    subst h
    right
    obtain ⟨r, hr⟩ := sourceName_stem s
    change EvenNs (labelSpell (.doubleEdge false s b i))
    ((
        (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell,
            paritySpell, guidePortSpell, resetKeySpell]
         simp only [hr, ↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
           String.reduceAppend]
         (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenStationHeads Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads Tile.Construction.Family.OwnedSplit Tile.Construction.Prefix.PrefixeTypedEven Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Spelling in (
             repeat (first
                 | (exact evenNs_of_chars (by decide +kernel))
                 | apply HeadIn.append))))))
  | markIn p s =>
    replace h : p = false := h
    subst h
    right
    obtain ⟨r, hr⟩ := sourceName_stem s
    change EvenNs (labelSpell (.markIn false s))
    ((
        (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell,
            paritySpell, guidePortSpell, resetKeySpell]
         simp only [hr, ↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
           String.reduceAppend]
         (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenStationHeads Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads Tile.Construction.Family.OwnedSplit Tile.Construction.Prefix.PrefixeTypedEven Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Spelling in (
             repeat (first
                 | (exact evenNs_of_chars (by decide +kernel))
                 | apply HeadIn.append))))))
  | markEdge p s i =>
    replace h : p = false := h
    subst h
    right
    obtain ⟨r, hr⟩ := sourceName_stem s
    change EvenNs (labelSpell (.markEdge false s i))
    ((
        (dsimp only [labelSpell, northPortSpell, northBase, transitionSpell, stateSpell,
            paritySpell, guidePortSpell, resetKeySpell]
         simp only [hr, ↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
           String.reduceAppend]
         (open Tile Tile.Construction Tile.Construction.Prefix Tile.Construction.Prefix.EvenStationHeads Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads Tile.Construction.Family.OwnedSplit Tile.Construction.Prefix.PrefixeTypedEven Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Spelling in (
             repeat (first
                 | (exact evenNs_of_chars (by decide +kernel))
                 | apply HeadIn.append))))))
  | backwriteIn => exact Or.inr backwriteIn_ns
  | backwriteEdge i => exact False.elim h
  | backwriteResume => exact Or.inr backwriteResume_ns

/-- **A label predicate closed over the even typed spellings and the three detour labels
holds on every face label of every even station piece.** -/
theorem stationPiece_cases (P : String → Prop)
    (htyped : ∀ l : Label, EvenL l → P (Tile.Construction.Prefix.EvenStation.evenSpell l))
    (hin : P Tile.Construction.Prefix.EvenStation.backwriteIn)
    (hres : P Tile.Construction.Prefix.EvenStation.backwriteResume)
    (hedge : ∀ k, P (Tile.Construction.Prefix.EvenStation.backwriteEdge k))
    (s : State) (b : Bool) (q : Position 3) (t : PhysicalTile 3 String)
    (hm : (q, t) ∈ Tile.Construction.Prefix.EvenStation.stationPiece s b)
    (e : Direction 3) (ℓ : String) (h : t e = some ℓ) : P ℓ := by
  have hsp : ∀ {t0 : PhysicalTile 3 Label}, AllEven t0 →
      Tile.Construction.Prefix.EvenStation.spellTile t0 e = some ℓ → P ℓ := by
    intro t0 ht0 hs
    obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp hs
    exact htyped l (ht0 e l hl)
  simp only [Tile.Construction.Prefix.EvenStation.stationPiece, List.mem_append] at hm
  rcases hm with (hm | hm) | hm
  · obtain ⟨⟨q0, t0⟩, hsource, he⟩ := List.mem_map.mp hm
    cases he
    refine hsp ?_ h
    rcases List.mem_append.mp hsource with hn | hn
    · exact native_even s b q0 t0 hn
    · exact marker_even _ _ (mem_ite_nil hn)
  · obtain ⟨i, -, he⟩ := List.mem_map.mp (mem_ite_nil hm)
    cases he
    exact detour_cases P hin hres hedge i e ℓ h
  · obtain ⟨⟨q0, t0⟩, hsource, he⟩ := List.mem_map.mp hm
    cases he
    refine hsp ?_ h
    rcases List.mem_append.mp hsource with hg | hf
    · unfold Tile.Construction.Prefix.Station.patchedGuidePiece at hg
      obtain ⟨⟨q1, t1⟩, hm1, he⟩ := List.mem_map.mp hg
      cases he
      exact firstGuide_even s b _ (guide_even _ _ hm1)
    · rw [List.mem_singleton] at hf
      cases hf
      exact fork_even s b

/-- The same for the stock of the even station family. -/
theorem station_cases (P : String → Prop)
    (htyped : ∀ l : Label, EvenL l → P (Tile.Construction.Prefix.EvenStation.evenSpell l))
    (hin : P Tile.Construction.Prefix.EvenStation.backwriteIn)
    (hres : P Tile.Construction.Prefix.EvenStation.backwriteResume)
    (hedge : ∀ k, P (Tile.Construction.Prefix.EvenStation.backwriteEdge k))
    (t : PhysicalTile 3 String) (ht : t ∈ Tile.Construction.Prefix.EvenStation.family.stock)
    (e : Direction 3) (ℓ : String) (h : t e = some ℓ) : P ℓ := by
  change t ∈ Tile.Construction.Prefix.EvenStation.recipe.family.stock at ht
  rw [Tile.Construction.Prefix.Index.Recipe.family_stock,
    Tile.Construction.Prefix.Index.Recipe.mem_stock_iff] at ht
  obtain ⟨i, rfl⟩ := ht
  let cell := (Tile.Construction.Prefix.EvenStation.stationPiece i.1.1 i.1.2)[i.2.val]
  have hm : cell ∈ Tile.Construction.Prefix.EvenStation.stationPiece i.1.1 i.1.2 :=
    List.getElem_mem i.2.isLt
  exact stationPiece_cases P htyped hin hres hedge i.1.1 i.1.2 cell.1 cell.2 hm e ℓ h

/-- **Every face label of an even station tile is the launch port `lo e head n` or lies under
the station heads.** -/
theorem station_label (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Prefix.EvenStation.family.stock) (e : Direction 3) (ℓ : String)
    (h : t e = some ℓ) :
    (∃ n, ℓ = labelSpell (.north (.lo false .head n))) ∨ EvenNs ℓ := by
  refine station_cases
    (fun ℓ => (∃ n, ℓ = labelSpell (.north (.lo false .head n))) ∨ EvenNs ℓ)
    ?_ (Or.inr backwriteIn_ns) (Or.inr backwriteResume_ns)
    (fun k => Or.inr (backwriteEdge_ns k)) t ht e ℓ h
  intro l hl
  rcases evenSpell_split l hl with ⟨n, rfl⟩ | h'
  · exact Or.inl ⟨n, rfl⟩
  · exact Or.inr h'

end Tile.Construction.Prefix.EvenStationHeads



end

-- source: Tile.Construction.Family.OwnedSpellInj
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedSpellInj

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Spelling

open Tile.Construction.Family.OwnedSpellInjChars

open Tile.Construction.Family.OwnedSpellInjFree

open Tile.Construction.Family.OwnedSpellInjFields

open Tile.Construction.Family.OwnedSpellInjNorth

theorem guideKey_eq (p : Parity) (s : State) (port : GuidePort) :
    guideKey (guidePortChars p s port) = guideIdx port := by
  cases port <;> rfl

theorem guide_inj {p p' : Parity} {s s' : State} {port port' : GuidePort}
    (h : guidePortChars p s port = guidePortChars p' s' port') :
    p = p' ∧ s = s' ∧ port = port' := by
  have hk := congrArg guideKey h
  rw [guideKey_eq, guideKey_eq] at hk
  cases port with
  | entrance =>
      cases port' <;> simp [guideIdx] at hk
      ((
          
              (dsimp only [labelChars, guidePortChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨hs, -⟩ := name_sep (by decide) h
      exact ⟨hp, hs, rfl⟩
  | edge i =>
      cases port' <;> simp [guideIdx] at hk
      rename_i i'
      ((
          
              (dsimp only [labelChars, guidePortChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨hs, h⟩ := name_sep (by decide) h
      obtain ⟨hi, -⟩ := nat_sep (by decide) h
      exact ⟨hp, hs, congrArg GuidePort.edge (Fin.ext hi)⟩
  | fork =>
      cases port' <;> simp [guideIdx] at hk
      ((
          
              (dsimp only [labelChars, guidePortChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨hs, -⟩ := name_sep (by decide) h
      exact ⟨hp, hs, rfl⟩

theorem labelKey_eq (l : Label) : labelKey (labelChars l) = labelIdx l := by
  cases l with
  | north g => cases g <;> rfl
  | guide p s port => cases port <;> rfl
  | _ => rfl

theorem labelIdx_of_eq {l l' : Label} (h : labelChars l = labelChars l') :
    labelIdx l = labelIdx l' := by
  have hk := congrArg labelKey h
  rwa [labelKey_eq, labelKey_eq] at hk

/-- **The character grammar of the station labels is injective.** -/
theorem labelChars_inj : ∀ l l' : Label, labelChars l = labelChars l' → l = l' := by
  intro l
  induction l with
  | north g =>
      intro l' h
      have hk := labelIdx_of_eq h
      cases l' <;> simp [labelIdx] at hk
      rename_i g'
      exact congrArg Label.north (north_inj (show northPortChars g = northPortChars g' from h))
  | downDown g ih =>
      intro l' h
      have hk := labelIdx_of_eq h
      cases l' <;> simp [labelIdx] at hk
      rename_i g'
      have h : ['z', '9', '-', 'd', 'o', 'w', 'n', '[', 'z', '9', '-', 'd', 'o', 'w', 'n', '['] ++ labelChars g ++ [']', ']'] =
          ['z', '9', '-', 'd', 'o', 'w', 'n', '[', 'z', '9', '-', 'd', 'o', 'w', 'n', '['] ++ labelChars g' ++ [']', ']'] := h
      exact congrArg Label.downDown
        (ih g' (List.append_cancel_left (List.append_cancel_right h)))
  | entryRoute  =>
      intro l' h
      have hk := labelIdx_of_eq h
      cases l' <;> simp [labelIdx] at hk
      rfl
  | guide p s port =>
      intro l' h
      have hk := labelIdx_of_eq h
      cases l' <;> simp [labelIdx] at hk
      rename_i p' s' port'
      obtain ⟨hp, hs, hq⟩ := guide_inj
        (show guidePortChars p s port = guidePortChars p' s' port' from h)
      subst hp hs hq
      rfl
  | resetStart p key =>
      intro l' h
      have hk := labelIdx_of_eq h
      cases l' <;> simp [labelIdx] at hk
      rename_i p' key'
      ((
          
              (dsimp only [labelChars, guidePortChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨hq, -⟩ := resetKey_sep (by decide) h
      subst hp hq
      rfl
  | doubleIn p s b =>
      intro l' h
      have hk := labelIdx_of_eq h
      cases l' <;> simp [labelIdx] at hk
      rename_i p' s' b'
      ((
          
              (dsimp only [labelChars, guidePortChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨hs, h⟩ := name_sep (by decide) h
      obtain ⟨hb, -⟩ := bool_sep h
      subst hp hs hb
      rfl
  | doubleOut p s b =>
      intro l' h
      have hk := labelIdx_of_eq h
      cases l' <;> simp [labelIdx] at hk
      rename_i p' s' b'
      ((
          
              (dsimp only [labelChars, guidePortChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨hs, h⟩ := name_sep (by decide) h
      obtain ⟨hb, -⟩ := bool_sep h
      subst hp hs hb
      rfl
  | doubleEdge p s b i =>
      intro l' h
      have hk := labelIdx_of_eq h
      cases l' <;> simp [labelIdx] at hk
      rename_i p' s' b' i'
      ((
          
              (dsimp only [labelChars, guidePortChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨hs, h⟩ := name_sep (by decide) h
      obtain ⟨hb, h⟩ := bool_sep h
      obtain ⟨hi, -⟩ := nat_sep (by decide) h
      obtain rfl : i = i' := Fin.ext hi
      subst hp hs hb
      rfl
  | markIn p s =>
      intro l' h
      have hk := labelIdx_of_eq h
      cases l' <;> simp [labelIdx] at hk
      rename_i p' s'
      ((
          
              (dsimp only [labelChars, guidePortChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨hs, -⟩ := name_sep (by decide) h
      subst hp hs
      rfl
  | markEdge p s i =>
      intro l' h
      have hk := labelIdx_of_eq h
      cases l' <;> simp [labelIdx] at hk
      rename_i p' s' i'
      ((
          
              (dsimp only [labelChars, guidePortChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hp, h⟩ := parity_sep h
      obtain ⟨hs, h⟩ := name_sep (by decide) h
      obtain ⟨hi, -⟩ := nat_sep (by decide) (List.cons.inj h).2
      subst hp hs hi
      rfl
  | backwriteIn  =>
      intro l' h
      have hk := labelIdx_of_eq h
      cases l' <;> simp [labelIdx] at hk
      rfl
  | backwriteEdge i =>
      intro l' h
      have hk := labelIdx_of_eq h
      cases l' <;> simp [labelIdx] at hk
      rename_i i'
      ((
          
              (dsimp only [labelChars, guidePortChars] at h
               simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
                 true_and] at h)))
      obtain ⟨hi, -⟩ := nat_sep (by decide) h
      exact congrArg Label.backwriteEdge (Fin.ext hi)
  | backwriteResume  =>
      intro l' h
      have hk := labelIdx_of_eq h
      cases l' <;> simp [labelIdx] at hk
      rfl

/-- **The string spelling of the typed Q6SER station labels is injective.** -/
theorem labelSpell_injective : Function.Injective labelSpell := by
  intro l l' h
  have h2 := congrArg String.toList h
  rewrite [labelSpell_eq l, labelSpell_eq l', String.toList_ofList, String.toList_ofList] at h2
  exact labelChars_inj l l' h2

end Tile.Construction.Family.OwnedSpellInj



end

-- source: Tile.Construction.Prefix.EvenRoute
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.EvenRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.StationShift Tile.Construction.Prefix.Tail

open Tile.Construction.Prefix.Spelling

open Tile.Construction.Prefix.EvenStation

theorem cell_eq (s : State) (b : Bool) (k : ℕ) (hk : k < (route s b).length) :
    cell s b k = (route s b)[k] := by
  unfold cell
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  rfl

/-- **Indexing law**: occurrence `segStart X + i` of the route is cell `i` of segment `X`. -/
theorem cell_seg (s : State) (b : Bool) (X : Seg) (i : ℕ) (hi : i < (seg s b X).length) :
    cell s b (segStart s b X + i) = (seg s b X)[i] := by
  unfold cell segStart
  rw [route_split s b X, List.append_assoc, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
  rfl

theorem mem_family_iff (x : PhysicalTile 3 String) :
    x ∈ family.stock ↔ ∃ (s : State) (b : Bool) (j : ℕ) (hj : j < (route s b).length),
      ((route s b)[j]).2 = x := by
  change x ∈ recipe.family.stock ↔ _
  rw [Tile.Construction.Prefix.Index.Recipe.family_stock,
      Tile.Construction.Prefix.Index.Recipe.mem_stock_iff]
  constructor
  · rintro ⟨⟨⟨s, b⟩, j⟩, rfl⟩
    exact ⟨s, b, j.val, j.isLt, rfl⟩
  · rintro ⟨s, b, j, hj, rfl⟩
    exact ⟨⟨⟨s, b⟩, ⟨j, hj⟩⟩, rfl⟩

theorem mem_family_iff_cell (x : PhysicalTile 3 String) :
    x ∈ family.stock ↔ ∃ (s : State) (b : Bool) (j : ℕ), j < (route s b).length ∧
      (cell s b j).2 = x := by
  rw [mem_family_iff]
  constructor
  · rintro ⟨s, b, j, hj, rfl⟩
    exact ⟨s, b, j, hj, by rw [cell_eq s b j hj]⟩
  · rintro ⟨s, b, j, hj, rfl⟩
    exact ⟨s, b, j, hj, by rw [cell_eq s b j hj]⟩

theorem cell_mem (s : State) (b : Bool) (k : ℕ) (hk : k < (route s b).length) :
    (cell s b k).2 ∈ family.stock :=
  (mem_family_iff_cell _).mpr ⟨s, b, k, hk, rfl⟩

theorem spellTile_face (t : PhysicalTile 3 Label) (d : Direction 3) :
    spellTile t d = (t d).map evenSpell := rfl

/-- `evenSpell` is `labelSpell` except at the two even-private detour ports. -/
theorem evenSpell_cases (l : Label) :
    evenSpell l = labelSpell l ∨ (l = .backwriteIn ∧ evenSpell l = backwriteIn) ∨
      (l = .backwriteResume ∧ evenSpell l = backwriteResume) := by
  cases l <;> simp [evenSpell]

theorem backwriteIn_ofList : backwriteIn = String.ofList backwriteInC := rfl

theorem backwriteResume_ofList : backwriteResume = String.ofList backwriteResumeC := rfl

theorem chars_of_spell_eq (l : Label) (cs : List Char)
    (h : labelSpell l = String.ofList cs) : Tile.Construction.Family.OwnedSpellInjChars.labelChars
        l = cs := by
  have h2 := congrArg String.toList h
  rwa [Tile.Construction.Family.OwnedSpellInjChars.labelSpell_eq, String.toList_ofList,
      String.toList_ofList] at h2

theorem idx_of_spell_eq (l : Label) (cs : List Char)
    (h : labelSpell l = String.ofList cs) :
    Tile.Construction.Family.OwnedSpellInj.labelIdx l =
        Tile.Construction.Family.OwnedSpellInj.labelKey cs := by
  rw [← Tile.Construction.Family.OwnedSpellInj.labelKey_eq, chars_of_spell_eq l cs h]

/-- No typed station label spells the even-private BACKWRITE entry. -/
theorem labelSpell_ne_backwriteIn (l : Label) : labelSpell l ≠ backwriteIn := by
  intro h
  rw [backwriteIn_ofList] at h
  have hk := idx_of_spell_eq l _ h
  have hv : Tile.Construction.Family.OwnedSpellInj.labelKey backwriteInC = 10 := by decide
  rw [hv] at hk
  cases l <;> simp [Tile.Construction.Family.OwnedSpellInj.labelIdx] at hk
  exact absurd (chars_of_spell_eq _ _ h) (by decide)

/-- No typed station label spells the even-private BACKWRITE resume. -/
theorem labelSpell_ne_backwriteResume (l : Label) : labelSpell l ≠ backwriteResume := by
  intro h
  rw [backwriteResume_ofList] at h
  have hk := idx_of_spell_eq l _ h
  have hv : Tile.Construction.Family.OwnedSpellInj.labelKey backwriteResumeC = 12 := by decide
  rw [hv] at hk
  cases l <;> simp [Tile.Construction.Family.OwnedSpellInj.labelIdx] at hk
  exact absurd (chars_of_spell_eq _ _ h) (by decide)

theorem backwriteIn_ne_resume : backwriteIn ≠ backwriteResume := by
  intro h
  rw [backwriteIn_ofList, backwriteResume_ofList] at h
  have h2 := congrArg String.toList h
  rw [String.toList_ofList, String.toList_ofList] at h2
  exact absurd h2 (by decide)

/-- **The even spelling of typed station labels is injective.** -/
theorem evenSpell_injective : Function.Injective evenSpell := by
  intro l l' h
  rcases evenSpell_cases l with hl | ⟨rfl, hl⟩ | ⟨rfl, hl⟩ <;>
    rcases evenSpell_cases l' with hl' | ⟨rfl, hl'⟩ | ⟨rfl, hl'⟩
  · exact Tile.Construction.Family.OwnedSpellInj.labelSpell_injective (hl.symm.trans (h.trans hl'))
  · exact absurd (hl.symm.trans (h.trans hl')) (labelSpell_ne_backwriteIn l)
  · exact absurd (hl.symm.trans (h.trans hl')) (labelSpell_ne_backwriteResume l)
  · exact absurd (hl'.symm.trans (h.symm.trans hl)) (labelSpell_ne_backwriteIn l')
  · rfl
  · exact absurd (hl.symm.trans (h.trans hl')) backwriteIn_ne_resume
  · exact absurd (hl'.symm.trans (h.symm.trans hl)) (labelSpell_ne_backwriteResume l')
  · exact absurd (hl'.symm.trans (h.symm.trans hl)) backwriteIn_ne_resume
  · rfl

/-- A spelled typed tile carries the even spelling of `l` on `d` exactly when the typed
tile carries `l` there. -/
theorem spell_face_iff (t : PhysicalTile 3 Label) (d : Direction 3) (l : Label) :
    spellTile t d = some (evenSpell l) ↔ t d = some l := by
  rw [spellTile_face]
  constructor
  · intro h
    obtain ⟨l', hl', he⟩ := Option.map_eq_some_iff.mp h
    rw [hl', evenSpell_injective he]
  · intro h
    rw [h]
    rfl

/-- Every face label of a detour tile is the entry port, the resume port, or an edge. -/
theorem detour_face (i : Fin detour.length) (d : Direction 3) (L : String)
    (h : detourTile i d = some L) :
    L = backwriteIn ∨ L = backwriteResume ∨ ∃ j, L = backwriteEdge j := by
  unfold detourTile at h
  split_ifs at h <;> cases h <;> first
    | exact Or.inl rfl
    | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inr ⟨_, rfl⟩)

end Tile.Construction.Prefix.EvenRoute



end

-- source: Tile.Construction.Prefix.EvenStoreStart
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.EvenStoreStart

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station (wrapNative storeSite nativeStoreTile nativeReturnTile nativeLoTile firstGuideTile patchedGuidePiece forkTile)

open Tile.Construction.Prefix.Guide (guideTile guidePiece)

open Tile.Construction.Prefix.EvenStation (reader native evenSpell spellTile family doubleTile doublePiece detour detourTile detourPiece backwriteIn backwriteResume backwriteEdge)

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Prefix.Spelling (labelSpell)

theorem rawStore_eq (s : State) (b : Bool) :
    rawStorePiece false s b = rawFront s b ++ rawRun s b ++ evenTerminal false s b := by
  simp [rawStorePiece,rawFront,rawRun,storeX,List.append_assoc]

theorem evenEdge_spell (n : Nat) : backwriteEdge n = String.ofList (evenEdgeChars n) := by
  change "c43-r1-edge[Q6SER,backwrite,e," ++ toString n ++ "]" =
    String.ofList (['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'Q', '6', 'S', 'E', 'R', ',', 'b', 'a', 'c', 'k', 'w', 'r', 'i', 't', 'e', ',', 'e', ','] ++
      Tile.Construction.Family.OwnedSpellInjChars.natChars n ++ [']'])
  rewrite [String.ofList_append,String.ofList_append,
      Tile.Construction.Family.OwnedSpellInjChars.toString_eq]
  rfl

theorem evenEdge_key (n : Nat) : Tile.Construction.Family.OwnedSpellInj.labelKey (evenEdgeChars n) =
    11 := by
  rfl

end Tile.Construction.Prefix.EvenStoreStart



end

-- source: Tile.Construction.Prefix.EvenStoreReceivers
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station (wrapNative storeSite nativeStoreTile nativeReturnTile)

open Tile.Construction.Prefix.EvenStation (evenSpell spellTile)

open Tile.Construction.Prefix.EvenRoute

theorem source_bounds (b w : Bool) :
    12 ≤ northRunCount b w ∧
    sourceStartY b + (northRunCount b w : Int) + 1 = sourceStoreY w ∧
    sourceStartY b < sourceStoreY w - 1 := by
  cases b <;> cases w <;> decide

theorem pos_eq_iff (x y z x' y' z' : Int) :
    pos x y z = pos x' y' z' ↔ x=x' ∧ y=y' ∧ z=z' := by
  constructor
  · intro h
    exact ⟨by simpa [pos] using congrFun h 0,
      by simpa [pos] using congrFun h 1,
      by simpa [pos] using congrFun h 2⟩
  · rintro ⟨rfl,rfl,rfl⟩; rfl

theorem northShift_pos (y x a z : Int) :
    northShift y (pos x a z) = pos x (a + if y≤a then 1 else 0) z := rfl

theorem wrap_pair (s : State) (d e : Direction 3) (l m : Label) :
    wrapNative s (tile2 d l e m) = tile2 d (wrapped s l) e (wrapped s m) := by
  funext f
  cases h : hasTail s <;> by_cases hd : f=d <;> by_cases he : f=e <;>
    simp [wrapNative,wrapped,h,tile2,hd,he] <;> split_ifs <;> rfl

theorem native_away (s : State) (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (hq : q ≠ storeSite s b) : nativeStoreTile false s b q t = wrapNative s t := by
  funext e
  simp [nativeStoreTile,hq]

theorem native_flatMap (s : State) (b : Bool) :
    (shiftedStorePiece false s b).map (fun (q,t) =>
      (q,nativeStoreTile false s b q t)) =
      (rawStorePiece false s b).flatMap (liftRaw s b) := by
  have generic {α β γ : Type} (l : List α) (f : α → List β) (g : β → γ) :
      (l.flatMap f).map g = l.flatMap (fun a => (f a).map g) := by
    induction l with
    | nil => rfl
    | cons a l ih => simp only [List.flatMap_cons,List.map_append,ih]
  rw [shiftedStorePiece,generic]
  apply congrArg (fun f => (rawStorePiece false s b).flatMap f)
  funext a
  rcases a with ⟨q,t⟩
  simp only [liftRaw,storeX,Bool.false_eq_true,if_false,height]
  by_cases hq : q=pos 0 (sourceStoreY (step s b).1) 2 <;>
    simp only [hq,if_true,if_false,List.map_cons,List.map_nil]

theorem lift_front (s : State) (b : Bool) :
    (Tile.Construction.Prefix.EvenStoreStart.rawFront s b).flatMap (liftRaw s b) =
      [move s b .start,move s b .up,move s b .corner] := by
  have h := source_bounds b (step s b).1
  have low : ¬ height s b ≤ sourceStartY b := by dsimp [height]; omega
  have ne : sourceStartY b ≠ height s b := by dsimp [height]; omega
  have ne' : sourceStartY b ≠ height s b-1 := by dsimp [height]; omega
  have patched (z : Int) (t : PhysicalTile 3 Label) :
      shiftedStoreTile false s b (pos 0 (sourceStartY b) z) t = t := by
    funext e
    simp [shiftedStoreTile,storeX,pos_eq_iff,ne,ne']
  have native (z : Int) (t : PhysicalTile 3 Label) :
      nativeStoreTile false s b (pos 0 (sourceStartY b) z) t = wrapNative s t := by
    apply native_away
    simp [storeSite,pos_eq_iff]
  simp only [Tile.Construction.Prefix.EvenStoreStart.rawFront,List.flatMap_cons,List.flatMap_nil,
    liftRaw,northShift_pos,if_neg low,add_zero,patched,native,
    show ¬pos 0 (sourceStartY b) 0=pos 0 (height s b) 2 by simp [pos_eq_iff],
    show ¬pos 0 (sourceStartY b) 1=pos 0 (height s b) 2 by simp [pos_eq_iff],
    show ¬pos 0 (sourceStartY b) 2=pos 0 (height s b) 2 by simp [pos_eq_iff,ne],
    if_false,List.singleton_append,List.cons_append,List.nil_append]
  simp only [startTile,Bool.false_eq_true,if_false,bridgeStartTile,northCornerTile,
    wrap_pair,move,position,tile,input,output,inputPort,query]

theorem lift_run (s : State) (b : Bool) (j : Fin (count s b)) :
    liftRaw s b (pos 0 (sourceStartY b+1+(j.val:Int)) 2,northRunTile false s b j) =
      [move s b (.run j.val)] := by
  have h := source_bounds b (step s b).1
  have low : sourceStartY b+1+(j.val:Int) < height s b := by
    have hj := j.isLt
    dsimp [height,count] at *
    omega
  have below : sourceStartY b+1+(j.val:Int)=height s b-1 ↔ j.val+1=count s b := by
    dsimp [height,count] at *
    omega
  have shift : northShift (height s b) (pos 0 (sourceStartY b+1+(j.val:Int)) 2) =
      pos 0 (sourceStartY b+1+(j.val:Int)) 2 := by
    simp [northShift_pos,not_le_of_gt low]
  have native (t : PhysicalTile 3 Label) :
      nativeStoreTile false s b (pos 0 (sourceStartY b+1+(j.val:Int)) 2) t =
        wrapNative s t := by
    apply native_away
    simp [storeSite,pos_eq_iff]
  have shiftTile :
      shiftedStoreTile false s b (pos 0 (sourceStartY b+1+(j.val:Int)) 2)
        (northRunTile false s b j) =
      tile2 ym (.north (.northPath (trans s b) j.val)) yp
        (if j.val+1<count s b then .north (.northPath (trans s b) (j.val+1))
          else .north (.bridge (trans s b) 0 false)) := by
    funext e
    by_cases hj : j.val+1<count s b
    · have hn : j.val+1≠count s b := by omega
      simp [shiftedStoreTile,storeX,pos_eq_iff,below,ne_of_lt low,hn,
        northRunTile,tile2,hj]
    · have heq : j.val+1=count s b := by have := j.isLt; omega
      by_cases he : e=yp
      · subst e
        simp [shiftedStoreTile,storeX,pos_eq_iff,below,heq,tile2,hj,yp,ym]
      · simp [shiftedStoreTile,storeX,pos_eq_iff,below,ne_of_lt low,he,
          northRunTile,tile2,hj]
  simp only [liftRaw,shift,shiftTile,native,
    show ¬pos 0 (sourceStartY b+1+(j.val:Int)) 2=pos 0 (height s b) 2 by
      simp [pos_eq_iff,ne_of_lt low],if_false]
  rw [wrap_pair]
  by_cases hj : j.val+1<count s b <;>
    simp [move,position,tile,input,output,inputPort,query,hj]

theorem lift_terminal (s : State) (b : Bool) :
    (evenTerminal false s b).flatMap (liftRaw s b) =
      [move s b .bridge,move s b .turn,move s b .jog,
       move s b .dropTop,move s b .drop,move s b .last] := by
  have shift (x z : Int) : northShift (height s b) (pos x (height s b) z) =
      pos x (height s b+1) z := by simp [northShift_pos]
  have away (x z : Int) (t : PhysicalTile 3 Label)
      (h : ¬(x=2 ∧ z=0)) :
      nativeStoreTile false s b (pos x (height s b+1) z) t=wrapNative s t := by
    apply native_away
    simpa [storeSite,pos_eq_iff] using h
  have bridgeNative : nativeStoreTile false s b (storeBridge false s b).1
      (storeBridge false s b).2=wrapNative s (storeBridge false s b).2 := by
    apply native_away
    simp [storeBridge,storeSite,storeX,pos_eq_iff]
  have shiftTile (x z : Int) (t : PhysicalTile 3 Label) :
      shiftedStoreTile false s b (pos x (height s b) z) t =
        fun e => if x=0 ∧ z=2 ∧ e=ym then
          some (.north (.bridge (trans s b) 0 true)) else t e := by
    funext e
    have hy : height s b≠height s b-1 := by omega
    simp [shiftedStoreTile,storeX,pos_eq_iff,hy,and_assoc,trans]
  have lastNative :
      nativeStoreTile false s b (pos 2 (height s b+1) 0)
        (tile2 zp (.north (.evenDrop (trans s b) 1)) xp
          (.north (.returnPath (trans s b) 0))) = tile s b .last := by
    funext e
    cases ht : hasTail s <;> by_cases hz : e=zp <;> by_cases hx : e=xp <;>
      by_cases hm : e=zm <;>
      simp_all [nativeStoreTile,storeSite,wrapNative,wrapped,tile,tile2,
        input,output,inputPort,query,ht,xp,zp,zm]
  simp only [evenTerminal,List.flatMap_cons,List.flatMap_nil,liftRaw,shift,
    shiftTile,storeX,bridgeNative]
  simp only [pos_eq_iff]
  simp only [show (0:Int)≠2 by decide,show (1:Int)≠0 by decide,
    show (1:Int)≠2 by decide,show (2:Int)≠0 by decide,
    and_self,true_and,and_true,false_and,and_false,if_true,if_false,
    List.cons_append,List.nil_append]
  have no00 : ¬((0:Int)=2 ∧ (2:Int)=0) := by decide
  have no12 : ¬((1:Int)=2 ∧ (2:Int)=0) := by decide
  have no22 : ¬((2:Int)=2 ∧ (2:Int)=0) := by decide
  have no21 : ¬((2:Int)=2 ∧ (1:Int)=0) := by decide
  have away02 := fun t => away 0 2 t no00
  have away12 := fun t => away 1 2 t no12
  have away22 := fun t => away 2 2 t no22
  have away21 := fun t => away 2 1 t no21
  simp only [away02,away12,away22,away21]
  have first : (fun e => if e=ym then some (.north (.bridge (trans s b) 0 true))
      else tile2 ym (.north (.northPath (trans s b) (count s b))) xp
        (.north (.evenJog (trans s b) 0)) e) =
      tile2 ym (.north (.bridge (trans s b) 0 true)) xp
        (.north (.evenJog (trans s b) 0)) := by
    funext e; simp only [tile2]; split_ifs <;> rfl
  rw [first,lastNative]
  simp [storeBridge,wrap_pair,move,position,tile,input,output,inputPort,query,storeX]

theorem store_source (s : State) (b : Bool) :
    (shiftedStorePiece false s b).map (fun (q,t) =>
      (q,nativeStoreTile false s b q t)) = (roles s b).map (move s b) := by
  rw [native_flatMap,Tile.Construction.Prefix.EvenStoreStart.rawStore_eq]
  simp only [List.flatMap_append,lift_front,lift_terminal]
  have run : (Tile.Construction.Prefix.EvenStoreStart.rawRun s b).flatMap (liftRaw s b) =
      (List.finRange (count s b)).map (fun j => move s b (.run j.val)) := by
    change ((List.finRange (count s b)).map _).flatMap _ = _
    rw [List.flatMap_map]
    have hf : (fun j : Fin (count s b) => liftRaw s b
        (pos 0 (sourceStartY b+1+(j.val:Int)) 2,northRunTile false s b j)) =
        fun j => [move s b (.run j.val)] := by funext j; exact lift_run s b j
    rw [hf]
    have singleton_map {α β : Type} (l : List α) (f : α → β) :
        (l.flatMap fun x => [f x]) = l.map f := by
      induction l with
      | nil => rfl
      | cons a l ih => simp only [List.flatMap_cons,List.map_cons,List.singleton_append,ih]
    exact singleton_map _ _
  rw [run]
  simp [roles,List.map_append,List.map_map]

end Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry

namespace Tile.Construction.Prefix.EvenStoreReceivers.NativeFibre

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station (wrapNative nativeStoreTile nativeReturnTile nativeLoTile firstGuideTile patchedGuidePiece forkTile)

open Tile.Construction.Prefix.EvenStation (reader native spellTile evenSpell family)

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry

theorem roles_valid (s : State) (b : Bool) (r : StoreRole) (h : r ∈ roles s b) :
    Valid s b r := by
  simp only [roles,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with (h | h) | h
  · rcases h with rfl | rfl | rfl <;> trivial
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    exact j.isLt
  · rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> trivial

theorem store_source_cases (s : State) (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ (shiftedStorePiece false s b).map (fun (q,t) =>
      (q,nativeStoreTile false s b q t))) :
    ∃ r, Valid s b r ∧ t=tile s b r := by
  rw [store_source] at h
  obtain ⟨r,hr,he⟩ := List.mem_map.mp h
  exact ⟨r,roles_valid s b r hr,(congrArg Prod.snd he).symm⟩

end Tile.Construction.Prefix.EvenStoreReceivers.NativeFibre

namespace Tile.Construction.Prefix.EvenStoreReceivers

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.EvenStation (spellTile evenSpell)

open Tile.Construction.Prefix.EvenRoute Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry

open Tile.Construction.Prefix.EvenStoreReceivers.NativeFibre

open Tile.Construction.Prefix.Spelling

open Tile.Construction.Family.OwnedFrame (turnJ turnJ_opp)

open Tile.Construction.Family.ProbeTailOwnStrings (HeadIn Sep not_headIn_of_sep)

open Tile.Construction.Prefix.EvenStationHeads (EvenNs doneE)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

/-- Prefix propagation through a right append (no string evaluation). -/
theorem pre_app {p s : String} (x : String) : (∃ r, s = p ++ r) → ∃ r, s ++ x = p ++ r
  | ⟨r, hr⟩ => ⟨r ++ x, by subst hr; exact String.append_assoc⟩

theorem self_pre (s : String) : ∃ r, s = s ++ r := ⟨"", String.append_empty.symm⟩

theorem base_lit : ∃ r, "c43-r1-north[north17[base," = "c43-r1-north[" ++ r :=
  ⟨"north17[base,", by decide⟩

theorem bridge_lit : ∃ r, "c43-r1-north[north17[bridge," = "c43-r1-north[" ++ r :=
  ⟨"north17[bridge,", by decide⟩

theorem north_prefix (g : NorthPort) :
    ∃ suffix, northPortSpell g="c43-r1-north["++suffix := by
  cases g with
  | bridge tr number outgoing =>
    exact pre_app _ (pre_app _ (pre_app _ (pre_app _ (pre_app _ (pre_app _ bridge_lit)))))
  | _ => exact pre_app _ (pre_app _ base_lit)

end Tile.Construction.Prefix.EvenStoreReceivers



end

-- source: Tile.Construction.Prefix.EvenDoubleReturnReceivers
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.EvenDoubleReturnReceivers.NativeDouble

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station (wrapNative nativeStoreTile nativeReturnTile nativeLoTile firstGuideTile patchedGuidePiece forkTile)

open Tile.Construction.Prefix.EvenStation (doublePoint doublePoints doubleTile doublePiece reader native spellTile evenSpell family)

open Tile.Construction.Prefix.EvenRoute

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

end Tile.Construction.Prefix.EvenDoubleReturnReceivers.NativeDouble

set_option autoImplicit false

namespace Tile.Construction.Prefix.EvenDoubleReturnReceivers.NativeDouble

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station (wrapNative nativeStoreTile nativeReturnTile nativeLoTile firstGuideTile patchedGuidePiece forkTile)

open Tile.Construction.Prefix.EvenStation (doublePoint doublePoints doubleTile doublePiece reader native spellTile evenSpell family)

open Tile.Construction.Prefix.EvenRoute

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

end Tile.Construction.Prefix.EvenDoubleReturnReceivers.NativeDouble

namespace Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnSource

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.EvenStation (spellTile evenSpell)

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry (height wrapped)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

theorem returnPoints_cons (w : Bool) :
    returnPoints false w = (3,sourceStoreY w,0) :: tailPoints w := by
  cases w <;> simp [returnPoints,evenReturnPoints,tailPoints]

/-- No point after the source head is translated to the native return site. -/
theorem tail_not_start (w : Bool) (p : Pt) (hp : p ∈ tailPoints w) :
    northShift (sourceStoreY w) (pos p.1 p.2.1 p.2.2) ≠
      pos 3 (sourceStoreY w+1) 0 := by
  intro he
  have hx := congrArg (fun q : Position 3 => q 0) he
  have hy := congrArg (fun q : Position 3 => q 1) he
  have hz := congrArg (fun q : Position 3 => q 2) he
  simp only [tailPoints,List.mem_append,or_assoc] at hp
  rcases hp with hr | ht | hd | hb
  · cases w with
    | false => simp at hr
    | true =>
      simp only [if_true,List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl | rfl <;>
        norm_num [sourceStoreY,northShift,pos, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hy
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl | rfl <;> norm_num [northShift,pos, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hz
  · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hd
    norm_num [northShift,pos, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hz
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · norm_num [northShift,pos, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hz
    · norm_num [northShift,pos, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hz
    · cases w <;> norm_num [sourceStoreY,northShift,pos, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hy
    · norm_num [northShift,pos, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hx

/-- Only source index zero can occupy the native return entrance. -/
theorem return_first_index (w : Bool) (i : Fin (returnPoints false w).length)
    (hq : northShift (sourceStoreY w)
      (pos (returnPoint false w i).1 (returnPoint false w i).2.1
        (returnPoint false w i).2.2) = pos 3 (sourceStoreY w+1) 0) :
    i.val=0 := by
  rcases i with ⟨i,hi⟩
  cases i with
  | zero => rfl
  | succ n =>
    have hn : n < (tailPoints w).length := by
      simpa only [returnPoints_cons,List.length_cons,Nat.succ_lt_succ_iff] using hi
    have he : returnPoint false w ⟨n+1,hi⟩ = (tailPoints w)[n] := by
      simp only [returnPoint,returnPoints_cons,List.getElem_cons_succ]
    rw [he] at hq
    exact (tail_not_start w _ (List.getElem_mem hn) hq).elim

theorem map_flatMap {α β γ : Type} (xs : List α)
    (f : α → List β) (g : β → γ) :
    (xs.flatMap f).map g = xs.flatMap (fun x => (f x).map g) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.flatMap_cons,List.map_append,ih]

/-- Exact source equality, including the bridge's conditional placement. -/
theorem return_source (s : State) (b : Bool) :
    nativeSource s b = (roles s b).map (roleMove s b) := by
  unfold nativeSource shiftedReturnPiece roles
  rw [map_flatMap,map_flatMap]
  apply congrArg (fun f =>
    (List.finRange (returnPoints false (step s b).1).length).flatMap f)
  funext i
  cases hc : crossesDown false (step s b).1 i <;>
    simp only [roleBlock,hc,Bool.false_eq_true,if_true,if_false,
      List.map_cons,List.map_nil,roleMove,bridgeMove,pathMove,
      Tile.Construction.Prefix.EvenStoreReceivers.NativeFibre.returnMove,height]

theorem return_segment (s : State) (b : Bool) :
    seg s b .ret = (roles s b).map (fun r => spellMove (roleMove s b r)) := by
  change (nativeSource s b).map spellMove = _
  rw [return_source,List.map_map]
  rfl

theorem return_length_roles (s : State) (b : Bool) :
    (seg s b .ret).length = (roles s b).length := by
  rw [return_segment,List.length_map]

/-- Every original RETURN ordinal is identified with its exact source role.
No alternate schedule, postulated receiver, or generated stock is substituted. -/
theorem cell_ordinal (s : State) (b : Bool) (j : Nat)
    (hj : j < (seg s b .ret).length) :
    cell s b (segStart s b .ret+j) =
      spellMove (roleMove s b ((roles s b)[j]'(by
        simpa only [return_length_roles] using hj))) := by
  have hj' : j < (roles s b).length := by
    simpa only [return_length_roles] using hj
  have he : (seg s b .ret)[j]?=
      some (spellMove (roleMove s b ((roles s b)[j]'hj'))) := by
    simp only [return_segment,List.getElem?_map,
      List.getElem?_eq_getElem hj',Option.map_some]
  rw [List.getElem?_eq_getElem hj] at he
  exact (cell_seg s b .ret j hj).trans (Option.some.inj he)

theorem path_role_mem (s : State) (b : Bool) (i : PathIndex s b) :
    ReturnRole.path i ∈ roles s b := by
  apply List.mem_flatMap.mpr
  refine ⟨i,by simp,?_⟩
  cases hc : crossesDown false (step s b).1 i <;> simp [roleBlock,hc]

/-- Native wrapping cannot turn a different raw north label into the queried
north label.  The two entrance edits have different constructors. -/
theorem raw_of_native (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (d : Direction 3) (n : NorthPort)
    (hf : nativeReturnTile false s b q t d=some (wrapped s (.north n))) :
    t d=some (.north n) := by
  by_cases hs : hasTail s=true
  · unfold nativeReturnTile at hf
    split_ifs at hf <;>
      cases ht : t d <;> simp_all [wrapNative,wrapped]
  · simpa [nativeReturnTile,wrapNative,wrapped,hs] using hf

theorem crossed_index (w : Bool) (i : Fin (returnPoints false w).length)
    (hc : crossesIn false w i=true) : i.val=if w then 8 else 4 := by
  have hh : (returnPoint false w i).2.1=sourceStoreY w-1 ∧
      (predecessor false w i).2.1=sourceStoreY w := by
    simpa only [crossesIn,decide_eq_true_eq] using hc
  exact below_index w i hh.1

theorem returnPoints_suffix (w : Bool) :
    returnPoints false w = stemPoints w ++ [(3,1,0),(4,1,0)] := by
  simp only [returnPoints_sections,stemPoints,lowPoints,List.append_assoc,
    List.cons_append,List.nil_append]

theorem last_point (w : Bool) (i : Fin (returnPoints false w).length)
    (hl : i.val+1=(returnPoints false w).length) :
    returnPoint false w i=(4,1,0) := by
  have hlen : (returnPoints false w).length=(stemPoints w).length+2 := by
    rw [returnPoints_suffix]
    simp only [List.length_append,List.length_cons,List.length_nil]
  have hv : i.val=(stemPoints w).length+1 := by omega
  have he : (returnPoints false w)[i.val]?=some ((4 : Int),(1 : Int),(0 : Int)) := by
    rw [hv,returnPoints_suffix,List.getElem?_append_right (by omega)]
    simp only [show (stemPoints w).length+1-(stemPoints w).length=1 by omega]
    rfl
  rw [List.getElem?_eq_getElem i.isLt] at he
  exact Option.some.inj he

theorem last_successor (w : Bool) (i : Fin (returnPoints false w).length)
    (hl : i.val+1=(returnPoints false w).length) : successor false w i=(5,1,0) := by
  have hn : ¬ i.val+1<(returnPoints false w).length := by omega
  simp only [successor,dif_neg hn,Bool.false_eq_true,if_false]

theorem last_predecessor (w : Bool) (i : Fin (returnPoints false w).length)
    (hl : i.val+1=(returnPoints false w).length) : predecessor false w i=(3,1,0) := by
  have hlen : (returnPoints false w).length=(stemPoints w).length+2 := by
    rw [returnPoints_suffix]
    simp only [List.length_append,List.length_cons,List.length_nil]
  have hv : i.val=(stemPoints w).length+1 := by omega
  have hz : i.val≠0 := by omega
  have hp : i.val-1<(returnPoints false w).length := by omega
  have he : (returnPoints false w)[i.val-1]?=some ((3 : Int),(1 : Int),(0 : Int)) := by
    rw [show i.val-1=(stemPoints w).length by omega,
      returnPoints_suffix,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
    rfl
  rw [List.getElem?_eq_getElem hp] at he
  simpa only [predecessor,if_neg hz,returnPoint] using Option.some.inj he

/-- Exact raw last RETURN direction, used in the LO receiver exclusion. -/
theorem last_direction (w : Bool) (i : Fin (returnPoints false w).length)
    (hl : i.val+1=(returnPoints false w).length) :
    toward (returnPoint false w i) (successor false w i)=xp := by
  rw [last_point w i hl,last_successor w i hl]
  simp [toward]

theorem last_crossesDown (w : Bool) (i : Fin (returnPoints false w).length)
    (hl : i.val+1=(returnPoints false w).length) : crossesDown false w i=false := by
  simp only [crossesDown,last_point w i hl,last_successor w i hl]
  cases w <;> norm_num [sourceStoreY]

theorem last_crossesIn (w : Bool) (i : Fin (returnPoints false w).length)
    (hl : i.val+1=(returnPoints false w).length) : crossesIn false w i=false := by
  simp only [crossesIn,last_point w i hl,last_predecessor w i hl]
  cases w <;> norm_num [sourceStoreY]

theorem last_shifted_tile (s : State) (b : Bool) (i : PathIndex s b)
    (hl : i.val+1=(returnPoints false (step s b).1).length) :
    shiftedReturnTile false s b i =
      tile2 xm (.north (.returnPath (transition false s b) i.val))
        xp (.north (.lo false (step s b).2 0)) := by
  have hn : ¬ i.val+1<(returnPoints false (step s b).1).length := by omega
  funext d
  simp [shiftedReturnTile,last_crossesDown _ i hl,last_crossesIn _ i hl,
    returnTile,last_point _ i hl,last_predecessor _ i hl,last_successor _ i hl,
    hn,toward,tile2]

theorem low_shift (w : Bool) (x z : Int) :
    northShift (sourceStoreY w) (pos x 1 z)=pos x 1 z := by
  cases w <;> simp [northShift,sourceStoreY,pos]

theorem native_return_away (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (hq : q≠returnSite s b) :
    nativeReturnTile false s b q t=wrapNative s t := by
  funext d
  simp [nativeReturnTile,hq]

theorem last_tile (s : State) (b : Bool) (i : PathIndex s b)
    (hl : i.val+1=(returnPoints false (step s b).1).length) :
    (pathMove s b i).2=
      tile2 xm (wrapped s (.north (.returnPath (transition false s b) i.val)))
        xp (wrapped s (.north (.lo false (step s b).2 0))) := by
  have hq : pos 4 1 0 ≠ returnSite s b := by
    intro he
    have hx := congrArg (fun q : Position 3 => q 0) he
    norm_num [returnSite,pos, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hx
  simp only [pathMove,Tile.Construction.Prefix.EvenStoreReceivers.NativeFibre.returnMove,
    last_point _ i hl,height,low_shift,native_return_away s b _ _ hq,
    last_shifted_tile s b i hl,Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.wrap_pair]

theorem loFirst_input (s : State) (b : Bool) :
    (loFirst s b).2 xm=some (wrapped s (.north (.lo false (step s b).2 0))) := by
  simp [loFirst,tile2]

theorem last_output (s : State) (b : Bool) (i : PathIndex s b)
    (hl : i.val+1=(returnPoints false (step s b).1).length) :
    (pathMove s b i).2 xp=some (wrapped s (.north (.lo false (step s b).2 0))) := by
  rw [last_tile s b i hl]
  simp [tile2,xp,xm]

theorem crossesIn_next (w : Bool) (i : Fin (returnPoints false w).length)
    (hc : crossesDown false w i=true)
    (hn : i.val+1<(returnPoints false w).length) :
    crossesIn false w ⟨i.val+1,hn⟩=true := by
  have hv := crossing_index w i hc
  cases w with
  | false =>
    rcases i with ⟨n,hi⟩
    change n=3 at hv
    subst n
    rfl
  | true =>
    rcases i with ⟨n,hi⟩
    change n=7 at hv
    subst n
    rfl

theorem bridge_tile (s : State) (b : Bool) :
    (bridgeMove s b).2=
      tile2 yp (wrapped s (.north (.bridge (transition false s b) 1 false)))
        ym (wrapped s (.north (.bridge (transition false s b) 1 true))) := by
  have hq : (returnBridge false s b).1≠returnSite s b := by
    intro he
    have hz := congrArg (fun q : Position 3 => q 2) he
    norm_num [returnBridge,returnSite,pos, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hz
  change nativeReturnTile false s b (returnBridge false s b).1
    (returnBridge false s b).2=_
  rw [native_return_away s b _ _ hq]
  change wrapNative s
    (tile2 yp (.north (.bridge (transition false s b) 1 false))
      ym (.north (.bridge (transition false s b) 1 true)))=_
  exact Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.wrap_pair s yp ym _ _

theorem index_of_mem {α : Type} (xs : List α) (a : α) (ha : a ∈ xs) :
    ∃ j, j < xs.length ∧ xs[j]?=some a := by
  revert ha
  induction xs with
  | nil => intro ha; simp at ha
  | cons x xs ih =>
    intro ha
    rcases List.mem_cons.mp ha with he | hm
    · subst x
      exact ⟨0,by simp,rfl⟩
    · obtain ⟨j,hj,he⟩ := ih hm
      exact ⟨j+1,by simpa using Nat.succ_lt_succ hj,by
        simpa only [List.getElem?_cons_succ] using he⟩

/-- Every source role carries a tile of the unchanged even station family. -/
theorem role_mem (s : State) (b : Bool) (r : ReturnRole s b) (hr : r ∈ roles s b) :
    spellTile (roleMove s b r).2 ∈ Tile.Construction.Prefix.EvenStation.family.stock := by
  obtain ⟨j,hj,he⟩ := index_of_mem (roles s b) r hr
  have hj' : j < (seg s b .ret).length := by
    simpa only [return_length_roles] using hj
  rw [List.getElem?_eq_getElem hj] at he
  have hc := cell_ordinal s b j hj'
  rw [Option.some.inj he] at hc
  have hm := cell_mem s b (segStart s b .ret+j) (segStart_le s b .ret j hj')
  rw [hc] at hm
  exact hm

theorem bridge_role_mem (s : State) (b : Bool) (i : PathIndex s b)
    (hc : crossesDown false (step s b).1 i=true) :
    ReturnRole.bridge ∈ roles s b := by
  apply List.mem_flatMap.mpr
  refine ⟨i,by simp,?_⟩
  simp [roleBlock,hc]

end Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnSource

namespace Tile.Construction.Prefix.EvenDoubleReturnReceivers

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.EvenStation (spellTile evenSpell)

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry

open Tile.Construction.Family.OwnedFrame (turnJ)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

end Tile.Construction.Prefix.EvenDoubleReturnReceivers

namespace Tile.Construction.Prefix.EvenDoubleReturnReceivers.Transfer

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.EvenStation (spellTile evenSpell)

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry (wrapped)

open Tile.Construction.Prefix.EvenStoreReceivers (pre_app self_pre north_prefix)

open Tile.Construction.Family.OwnedFrame (turnJ turnJ_opp)

open Tile.Construction.Family.ProbeTailOwnStrings (HeadIn not_headIn_of_sep)

open Tile.Construction.Prefix.EvenStationHeads (EvenNs doneE)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

theorem not_launch (s : State) (b : Bool) (p : Port) (n : Nat) :
    label s b p ≠ .north (.lo false .head n) := by
  cases p with
  | doubleEdge i => intro h; cases h
  | doubleOut => intro h; cases h
  | ret i =>
      cases hs : hasTail s <;> simp [label, wrapped, hs]
  | bridge outgoing =>
      cases hs : hasTail s <;> simp [label, wrapped, hs]
  | lo =>
      cases hs : hasTail s <;>
        simp [label, wrapped, hs, Tile.Construction.Family.OwnedFrame.step_ne_head s b]

theorem not_head (s : State) (b : Bool) (p : Port) :
    evenSpell (label s b p) ≠ Tile.Construction.Orientation.Heads.outputLabel false := by
  intro he
  have typed : label s b p = .north (.ln false .head 0) := evenSpell_injective he
  cases p with
  | doubleEdge i => cases typed
  | doubleOut => cases typed
  | ret i =>
      cases hs : hasTail s <;> simp [label, wrapped, hs] at typed
  | bridge outgoing =>
      cases hs : hasTail s <;> simp [label, wrapped, hs] at typed
  | lo =>
      cases hs : hasTail s <;> simp [label, wrapped, hs] at typed

/-- Typed constructors avoid dynamic string reduction at the spelling boundary. -/
theorem port_spells (s : State) (b : Bool) (p : Port) :
    evenSpell (label s b p)=Tile.Construction.Prefix.Spelling.labelSpell (label s b p) := by
  cases p with
  | doubleEdge i => rfl
  | doubleOut => rfl
  | ret i =>
    cases ht : hasTail s <;>
      simp only [label,wrapped,ht,Bool.false_eq_true,if_false,if_true] <;> rfl
  | bridge outgoing =>
    cases ht : hasTail s <;>
      simp only [label,wrapped,ht,Bool.false_eq_true,if_false,if_true] <;> rfl
  | lo =>
    cases ht : hasTail s <;>
      simp only [label,wrapped,ht,Bool.false_eq_true,if_false,if_true] <;> rfl

/-- A four-prefix grammar, propagated only through append associativity. -/
theorem «prefix» (s : State) (b : Bool) (p : Port) :
    (∃ r, evenSpell (label s b p) = "c43-r1-edge[Q6SER,double-store," ++ r) ∨
    (∃ r, evenSpell (label s b p) = "c43-r1-Q6SER-double-out[" ++ r) ∨
    (∃ r, evenSpell (label s b p) = "c43-r1-north[" ++ r) ∨
    (∃ r, evenSpell (label s b p) = "z9-down[z9-down[" ++ r) := by
  rw [port_spells]
  cases p with
  | doubleEdge i =>
      left
      exact pre_app _ (pre_app _ (pre_app _ (pre_app _ (pre_app _ (pre_app _
        (pre_app _ (pre_app _ (self_pre "c43-r1-edge[Q6SER,double-store,"))))))))
  | doubleOut =>
      right; left
      exact pre_app _ (pre_app _ (pre_app _ (pre_app _ (pre_app _ (pre_app _
        (self_pre "c43-r1-Q6SER-double-out["))))))
  | ret i =>
      cases hs : hasTail s with
      | false =>
          right; right; left
          simp only [label,wrapped,hs,Bool.false_eq_true,if_false]
          exact north_prefix (.returnPath (transition false s b) i)
      | true =>
          right; right; right
          simp only [label,wrapped,hs,if_true]
          exact ⟨Tile.Construction.Prefix.Spelling.northPortSpell
            (.returnPath (transition false s b) i) ++ "]]",String.append_assoc⟩
  | bridge outgoing =>
      cases hs : hasTail s with
      | false =>
          right; right; left
          simp only [label,wrapped,hs,Bool.false_eq_true,if_false]
          exact north_prefix (.bridge (transition false s b) 1 outgoing)
      | true =>
          right; right; right
          simp only [label,wrapped,hs,if_true]
          exact ⟨Tile.Construction.Prefix.Spelling.northPortSpell
            (.bridge (transition false s b) 1 outgoing) ++ "]]",String.append_assoc⟩
  | lo =>
      cases hs : hasTail s with
      | false =>
          right; right; left
          simp only [label,wrapped,hs,Bool.false_eq_true,if_false]
          exact north_prefix (.lo false (step s b).2 0)
      | true =>
          right; right; right
          simp only [label,wrapped,hs,if_true]
          exact ⟨Tile.Construction.Prefix.Spelling.northPortSpell (.lo false (step s b).2 0) ++
              "]]",
            String.append_assoc⟩

theorem not_done (s : State) (b : Bool) (p : Port) :
    ¬ HeadIn [doneE] (evenSpell (label s b p)) := by
  rcases «prefix» s b p with ⟨suffix, he⟩ | ⟨suffix, he⟩ | ⟨suffix, he⟩ | ⟨suffix, he⟩
  all_goals rw [he]
  all_goals exact not_headIn_of_sep (by dsimp only [doneE]; decide)

/-- Namespace facts are derived from an actual original source face. -/
theorem evenNs (s : State) (b : Bool) (p : Port)
    (t : PhysicalTile 3 String) (ht : t ∈ Tile.Construction.Prefix.EvenStation.family.stock)
    (d : Direction 3) (hf : t d = some (evenSpell (label s b p))) :
    EvenNs (evenSpell (label s b p)) := by
  rcases Tile.Construction.Prefix.EvenStationHeads.station_label t ht d _ hf with ⟨n, he⟩ | hns
  · exact (not_launch s b p n (evenSpell_injective he)).elim
  · exact hns

/-- Shared lift. Concrete segment theorems discharge the family premise internally. -/
theorem receiver (turn : Fin 4) (s : State) (b : Bool) (p : Port)
    (t next : PhysicalTile 3 String) (d : Direction 3)
    (ht : t ∈ Tile.Construction.Prefix.EvenStation.family.stock)
    (hs : t d = some (evenSpell (label s b p)))
    (hfamily : ∀ y ∈ Tile.Construction.Prefix.EvenStation.family.stock,
      y d.opposite = some (evenSpell (label s b p)) → y = next)
    (u : PhysicalTile 3 String)
    (hu : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (hf : u (turnJ turn d).opposite =
      some (Tile.Construction.Frames.Frozen.label turn (evenSpell (label s b p)))) :
    u = Tile.Construction.Frames.Frozen.tile turn next := by
  have hf' : u (turnJ turn d.opposite) =
      some (Tile.Construction.Frames.Frozen.label turn (evenSpell (label s b p))) := by
    simpa only [turnJ_opp] using hf
  rcases Tile.Construction.Prefix.EvenStationOwnership.star_owned turn t ht d _ hs
    (evenNs s b p t ht d hs) d.opposite u hu hf' with
    ⟨y, hy, he⟩ | ⟨hdone, _⟩ | ⟨_, _, hhead⟩
  · obtain ⟨hmem, hface⟩ := Tile.Construction.Family.Family.mem_fibre.mp hy
    exact he.trans (congrArg (Tile.Construction.Frames.Frozen.tile turn) (hfamily y hmem hface))
  · exact (not_done s b p hdone).elim
  · exact (not_head s b p hhead).elim

end Tile.Construction.Prefix.EvenDoubleReturnReceivers.Transfer

namespace Tile.Construction.Prefix.EvenDoubleReturnReceivers.NativeTailReturn

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station (wrapNative nativeReturnTile nativeLoTile returnSite firstGuideTile patchedGuidePiece forkTile)

open Tile.Construction.Prefix.EvenStation (spellTile evenSpell family)

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

end Tile.Construction.Prefix.EvenDoubleReturnReceivers.NativeTailReturn

namespace Tile.Construction.Prefix.EvenDoubleReturnReceivers

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.EvenStation (spellTile evenSpell doubleTile)

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Family.OwnedFrame (turnJ turnJ_opp)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

end Tile.Construction.Prefix.EvenDoubleReturnReceivers

namespace Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnFibre

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station (wrapNative nativeReturnTile nativeLoTile firstGuideTile patchedGuidePiece forkTile)

open Tile.Construction.Prefix.EvenStation (reader native spellTile evenSpell family)

open Tile.Construction.Prefix.EvenRoute

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

theorem internalLabel_key (s : State) (b : Bool) (k : Port) :
    internalKey (internalLabel s b k)=some (false,s,b,k) := by
  cases k <;> unfold internalLabel <;> split_ifs <;> rfl

theorem no_internal_contra (s : State) (b : Bool) (k : Port)
    (t : PhysicalTile 3 Label) (d : Direction 3) (hn : NoInternal t)
    (hf : t d=some (internalLabel s b k)) : False := by
  have h := hn d
  rw [hf,Option.bind_some,internalLabel_key] at h
  cases h

theorem downDown_none (l : Label) (h : internalKey l=none) :
    internalKey (.downDown l)=none := by
  cases l <;> simp_all [internalKey]

theorem wrap_noInternal (s : State) (t : PhysicalTile 3 Label) (h : NoInternal t) :
    NoInternal (wrapNative s t) := by
  intro d
  unfold wrapNative
  split_ifs
  · cases ht : t d with
    | none => simp [ht]
    | some l =>
      have hl := h d
      simp only [ht,Option.bind_some] at hl
      simpa only [ht,Option.map_some,Option.bind_some] using downDown_none l hl
  · exact h d

theorem rawReader_noInternal (s : State) (b : Bool) (r : Role) :
    NoInternal (rawTile false s b r) := by
  intro d
  cases r <;> dsimp only [rawTile] <;> split_ifs <;> rfl

theorem readerTile_noInternal (s : State) (b : Bool) (r : Role) :
    NoInternal (readerTile false s b r) := by
  intro d
  have hr := rawReader_noInternal s b r d
  have hm : ((rawTile false s b r d).map Label.downDown).bind internalKey=none := by
    cases ht : rawTile false s b r d with
    | none => simp [ht]
    | some l =>
      simp only [ht,Option.bind_some] at hr
      simpa only [ht,Option.map_some,Option.bind_some] using downDown_none l hr
  unfold readerTile
  split_ifs <;> first | exact hr | exact hm | rfl

theorem reader_noInternal (s : State) (b : Bool) (r : Role) :
    NoInternal (reader s b r) := by
  unfold Tile.Construction.Prefix.EvenStation.reader
  split_ifs
  · exact rawReader_noInternal s b r
  · exact readerTile_noInternal s b r

/-- Use the accepted original STORE role model, including its two exit cases. -/
theorem store_input_noInternal (s : State) (b : Bool)
    (r : Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.StoreRole) :
    internalKey (Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.inputPort s b
        r)=none := by
  cases r <;> simp only [Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.inputPort,
    Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.wrapped]
  all_goals split_ifs <;> rfl

theorem store_query_noInternal (s : State) (b : Bool)
    (r : Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.StoreRole) :
    internalKey (Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.query s b r)=none := by
  cases r <;> simp only [Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.query,
    Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.inputPort,
    Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.wrapped]
  all_goals split_ifs <;> rfl

theorem store_role_noInternal (s : State) (b : Bool)
    (r : Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.StoreRole) :
    NoInternal (Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.tile s b r) := by
  intro d
  unfold Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.tile tile2
  split_ifs
  · exact store_input_noInternal s b r
  · exact store_query_noInternal s b r
  · rfl

theorem double_noInternal (s : State) (b : Bool) (i : Fin 28) :
    NoInternal (Tile.Construction.Prefix.EvenStation.doubleTile s b i) := by
  intro d
  unfold Tile.Construction.Prefix.EvenStation.doubleTile
  split_ifs <;> rfl

theorem nativeLo_noInternal (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (ht : NoInternal t) :
    NoInternal (nativeLoTile false s b q t) := by
  intro d
  unfold nativeLoTile
  split_ifs <;> first | rfl | exact wrap_noInternal s t ht d

theorem lo_noInternal (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (hm : (q,t) ∈ shiftedLoTail false s b) :
    NoInternal (nativeLoTile false s b q t) := by
  apply nativeLo_noInternal
  simp only [shiftedLoTail,Bool.false_eq_true,if_false,evenLoTail,List.map_cons,
    List.map_nil,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hm
  rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    intro d <;> simp only [tile2] <;> split_ifs <;> rfl

theorem marker_noInternal (s : State) (i : Fin 90) :
    NoInternal (Tile.Construction.Prefix.Tail.markerTile false s i) := by
  intro d
  unfold Tile.Construction.Prefix.Tail.markerTile Tile.Construction.Prefix.Tail.markerIncoming
      Tile.Construction.Prefix.Tail.markerOutgoing
  split_ifs <;> rfl

theorem guide_noInternal (s : State) (b : Bool) (q : Position 3) (i : Fin 63) :
    NoInternal (firstGuideTile false s b q (Tile.Construction.Prefix.Guide.guideTile false
        (step s b).2 i)) := by
  intro d
  unfold firstGuideTile Tile.Construction.Prefix.Guide.guideTile
  split_ifs <;> rfl

theorem fork_noInternal (s : State) (b : Bool) : NoInternal (forkTile false s b) := by
  intro d
  unfold forkTile
  split_ifs <;> rfl

/-- Every typed native source either is an original RETURN occurrence or
has no internal return key. In particular no STORE source is enumerated. -/
theorem native_source_cases (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (hm : (q,t) ∈ native s b) :
    ReturnOccurrence s b q t ∨ NoInternal t := by
  simp only [Tile.Construction.Prefix.EvenStation.native,List.mem_append,or_assoc] at hm
  rcases hm with hr | hs | hd | ht | hl
  · right
    obtain ⟨r,hr,he⟩ := List.mem_map.mp hr
    cases he
    exact reader_noInternal s b r
  · right
    obtain ⟨r,hr,rfl⟩ := Tile.Construction.Prefix.EvenStoreReceivers.NativeFibre.store_source_cases
        s b q t hs
    exact store_role_noInternal s b r
  · right
    split_ifs at hd
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp hd
      cases he
      exact double_noInternal s b i
    · simp at hd
  · left
    obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp ht
    cases he
    exact ⟨t0,hm,rfl⟩
  · right
    obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp hl
    cases he
    exact lo_noInternal s b q0 t0 hm

theorem downDown_key (l : Label) :
    internalKey (.downDown l)=internalKey l ∨ internalKey (.downDown l)=none := by
  cases l <;> simp [internalKey]

theorem wrap_range (s : State) (b : Bool) (t : PhysicalTile 3 Label)
    (h : ∀ d,FromState s b ((t d).bind internalKey)) :
    ∀ d,FromState s b (((wrapNative s t) d).bind internalKey) := by
  intro d
  unfold wrapNative
  split_ifs
  · cases ht : t d with
    | none =>
      simp only [ht,Option.map_none,Option.bind_none]
      exact Or.inl rfl
    | some l =>
      simp only [ht,Option.map_some,Option.bind_some]
      have hr := h d
      simp only [ht,Option.bind_some] at hr
      rcases downDown_key l with he | he
      · simpa only [Option.map_some,Option.bind_some,he] using hr
      · exact Or.inl he
  · exact h d

theorem nativeReturn_range (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : ∀ d,FromState s b ((t d).bind internalKey)) :
    ∀ d,FromState s b (((nativeReturnTile false s b q t) d).bind internalKey) := by
  intro d
  unfold nativeReturnTile
  split_ifs <;> first | exact Or.inl rfl | exact wrap_range s b t h d

theorem northPath_range (s : State) (b : Bool) (n : Nat) :
    FromState s b (internalKey (.north (.returnPath (transition false s b) n))) := by
  cases n with
  | zero => exact Or.inl rfl
  | succ n => exact Or.inr ⟨.path n,rfl⟩

theorem shiftedReturn_range (s : State) (b : Bool)
    (i : Fin (returnPoints false (step s b).1).length) :
    ∀ d,FromState s b (((shiftedReturnTile false s b i) d).bind internalKey) := by
  intro d
  dsimp only [shiftedReturnTile,returnTile]
  split_ifs <;> first
    | exact northPath_range s b i.val
    | exact northPath_range s b (i.val+1)
    | exact Or.inl rfl
    | exact Or.inr ⟨.bridge false,rfl⟩
    | exact Or.inr ⟨.bridge true,rfl⟩

theorem returnBridge_range (s : State) (b : Bool) :
    ∀ d,FromState s b (((returnBridge false s b).2 d).bind internalKey) := by
  intro d
  dsimp only [returnBridge,tile2]
  split_ifs <;> first
    | exact Or.inl rfl
    | exact Or.inr ⟨.bridge false,rfl⟩
    | exact Or.inr ⟨.bridge true,rfl⟩

theorem returnSource_range (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : (q,t) ∈ shiftedReturnPiece false s b) :
    ∀ d,FromState s b (((nativeReturnTile false s b q t) d).bind internalKey) := by
  apply nativeReturn_range
  obtain ⟨i,hi,hm⟩ := List.mem_flatMap.mp h
  dsimp only at hm
  split_ifs at hm <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  · rcases hm with hm | hm
    · cases hm; exact shiftedReturn_range s b i
    · cases hm; exact returnBridge_range s b
  · cases hm; exact shiftedReturn_range s b i

/-- A typed internal face determines the authentic original source state/bit. -/
theorem occurrence_state (s s' : State) (b b' : Bool) (k : Port)
    (q : Position 3) (t : PhysicalTile 3 Label) (hr : ReturnOccurrence s' b' q t)
    (d : Direction 3) (hf : t d=some (internalLabel s b k)) : s'=s ∧ b'=b := by
  obtain ⟨t0,hm,he⟩ := hr
  rw [←he] at hf
  have hk := returnSource_range s' b' q t0 hm d
  rw [hf] at hk
  change FromState s' b' (internalKey (internalLabel s b k)) at hk
  rw [internalLabel_key] at hk
  rcases hk with hk | ⟨k',hk⟩
  · cases hk
  · have heq := Option.some.inj hk
    exact ⟨(congrArg (fun v : Bool × State × Bool × Port => v.2.1) heq).symm,
      (congrArg (fun v : Bool × State × Bool × Port => v.2.2.1) heq).symm⟩

theorem internalLabel_spells (s : State) (b : Bool) (k : Port) :
    evenSpell (internalLabel s b k)=Tile.Construction.Prefix.Spelling.labelSpell
        (internalLabel s b k) := by
  cases k <;> unfold internalLabel <;> split_ifs <;> rfl

theorem internalLabel_idx (s : State) (b : Bool) (k : Port) :
    Tile.Construction.Family.OwnedSpellInj.labelIdx (internalLabel s b k)=0 ∨
    Tile.Construction.Family.OwnedSpellInj.labelIdx (internalLabel s b k)=1 := by
  cases
      k <;> unfold
              internalLabel <;> split_ifs <;> simp [Tile.Construction.Family.OwnedSpellInj.labelIdx]

/-- The detour has private spellings: entry, resume or edge constructor 11.
Use fixed-position character keys, never recursive String computation. -/
theorem detour_no_internal (s : State) (b : Bool) (k : Port)
    (i : Fin Tile.Construction.Prefix.EvenStation.detour.length) (d : Direction 3) :
    Tile.Construction.Prefix.EvenStation.detourTile i d ≠
        some (evenSpell (internalLabel s b k)) := by
  intro hf
  rcases detour_face i d _ hf with he | he | ⟨n,he⟩
  · rw [internalLabel_spells] at he
    exact labelSpell_ne_backwriteIn _ he
  · rw [internalLabel_spells] at he
    exact labelSpell_ne_backwriteResume _ he
  · rw [internalLabel_spells,Tile.Construction.Prefix.EvenStoreStart.evenEdge_spell] at he
    have hc := congrArg String.toList he
    rw [Tile.Construction.Family.OwnedSpellInjChars.labelSpell_eq,String.toList_ofList,
        String.toList_ofList] at hc
    have hk := congrArg Tile.Construction.Family.OwnedSpellInj.labelKey hc
    rw [Tile.Construction.Family.OwnedSpellInj.labelKey_eq,
        Tile.Construction.Prefix.EvenStoreStart.evenEdge_key] at hk
    rcases internalLabel_idx s b k with h | h <;> omega

/-- Original native occurrence behind an internal face in one actual even station. -/
theorem station_internal_source (s s' : State) (b b' : Bool) (k : Port)
    (m : PhysicalMove 3 String) (hm : m ∈ Tile.Construction.Prefix.EvenStation.stationPiece s' b')
    (d : Direction 3) (hf : m.2 d=some (evenSpell (internalLabel s b k))) :
    ∃ (q : Position 3) (u : PhysicalTile 3 Label),
      ReturnOccurrence s' b' q u ∧ spellTile u=m.2 ∧ u d=some (internalLabel s b k) := by
  simp only [Tile.Construction.Prefix.EvenStation.stationPiece,List.mem_append,or_assoc] at hm
  rcases hm with hn | hd | hg
  · obtain ⟨⟨q,t⟩,hm,he⟩ := List.mem_map.mp hn
    cases he
    have typed := (spell_face_iff t _ _).mp hf
    rcases List.mem_append.mp hm with hn | hmark
    · rcases native_source_cases s' b' q t hn with hr | hn
      · exact ⟨q,t,hr,rfl,typed⟩
      · exact (no_internal_contra s b k t d hn typed).elim
    · split_ifs at hmark
      · obtain ⟨i,hi,he⟩ := List.mem_map.mp hmark
        cases he
        exact (no_internal_contra s b k _ d (marker_noInternal (step s' b').2 i) typed).elim
      · simp at hmark
  · split_ifs at hd
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp hd
      cases he
      exact (detour_no_internal s b k i d hf).elim
    · simp at hd
  · obtain ⟨⟨q,t⟩,hm,he⟩ := List.mem_map.mp hg
    cases he
    have typed := (spell_face_iff t _ _).mp hf
    rcases List.mem_append.mp hm with hg | hfork
    · obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp hg
      obtain ⟨i,hi,he0⟩ := List.mem_map.mp hm
      cases he0; cases he
      exact (no_internal_contra s b k _ d (guide_noInternal s' b' _ i) typed).elim
    · have he := congrArg Prod.snd (List.mem_singleton.mp hfork)
      dsimp only at he
      rw [he] at typed
      exact (no_internal_contra s b k _ d (fork_noInternal s' b') typed).elim

/-- Exact original RETURN source, with the query's original state and bit,
inside the actual even station stock. No source census or replacement model. -/
theorem family_internal_source_state (s : State) (b : Bool) (k : Port)
    (t : PhysicalTile 3 String) (ht : t ∈ family.stock)
    (d : Direction 3) (hf : t d=some (evenSpell (internalLabel s b k))) :
    ∃ (q : Position 3) (u : PhysicalTile 3 Label),
      (q,u) ∈ shiftedReturnPiece false s b ∧
      t=spellTile (nativeReturnTile false s b q u) := by
  obtain ⟨s',b',j,hj,rfl⟩ := (mem_family_iff t).mp ht
  obtain ⟨q,u,hr,he,hu⟩ := station_internal_source s s' b b' k _ (List.getElem_mem hj) d hf
  obtain ⟨hs,hb⟩ := occurrence_state s s' b b' k q u hr d hu
  subst s'; subst b'
  obtain ⟨u0,hm,hpatch⟩ := hr
  exact ⟨q,u0,hm,he.symm.trans (congrArg spellTile hpatch.symm)⟩

/-- The native patch can remove an entrance or add doubleOut, but cannot
create a wrapped north label. Recover its exact unwrapped original face. -/
theorem raw_of_native (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (d : Direction 3) (n : NorthPort)
    (h : nativeReturnTile false s b q t d =
      some (Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.wrapped s (.north n))) :
    t d=some (.north n) := by
  exact Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnSource.raw_of_native s b q t d n h

end Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnFibre

namespace Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnFibre

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.EvenStation (spellTile evenSpell family)

open Tile.Construction.Prefix.EvenRoute

open ReturnSource

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

/-- An internal path label has only its original receiving source index and
its predecessor's emitting face.  Bridge replacement creates no path label. -/
theorem path_occurrence (s : State) (b : Bool) (k : Nat) (i : PathIndex s b)
    (d : Direction 3)
    (hf : (pathMove s b i).2 d=some (internalLabel s b (.path k))) :
    (i.val=k+1 ∧ d=toward (returnPoint false (step s b).1 i)
      (predecessor false (step s b).1 i)) ∨
    (i.val=k ∧ d=toward (returnPoint false (step s b).1 i)
      (successor false (step s b).1 i)) := by
  have hr := raw_of_native s b _ _ d
    (.returnPath (transition false s b) (k+1)) hf
  dsimp only [shiftedReturnTile,returnTile] at hr
  split_ifs at hr <;> simp_all

theorem bridge_no_path (s : State) (b : Bool) (k : Nat) (d : Direction 3) :
    (bridgeMove s b).2 d ≠ some (internalLabel s b (.path k)) := by
  intro hf
  have hr := raw_of_native s b _ _ d
    (.returnPath (transition false s b) (k+1)) hf
  dsimp only [returnBridge,tile2] at hr
  split_ifs at hr <;> simp_all

/-- Every family receiver of an internal RETURN label is an authentic source
path cell or the authentic inserted bridge of the query's own state and bit. -/
theorem family_internal_cells (s : State) (b : Bool) (k : Port)
    (t : PhysicalTile 3 String) (ht : t ∈ family.stock)
    (d : Direction 3) (hf : t d=some (evenSpell (internalLabel s b k))) :
    (∃ i : PathIndex s b,t=spellTile (pathMove s b i).2) ∨
      t=spellTile (bridgeMove s b).2 := by
  obtain ⟨q,u,hm,he⟩ := family_internal_source_state s b k t ht d hf
  obtain ⟨i,hi,hm⟩ := List.mem_flatMap.mp hm
  dsimp only at hm
  split_ifs at hm <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  · rcases hm with hm | hm
    · cases hm
      exact Or.inl ⟨i,he⟩
    · cases hm
      exact Or.inr he
  · cases hm
    exact Or.inl ⟨i,he⟩

theorem family_path_source (s : State) (b : Bool) (k : Nat)
    (t : PhysicalTile 3 String) (ht : t ∈ family.stock)
    (d : Direction 3) (hf : t d=some (evenSpell (internalLabel s b (.path k)))) :
    ∃ i : PathIndex s b,t=spellTile (pathMove s b i).2 := by
  rcases family_internal_cells s b (.path k) t ht d hf with hp | hb
  · exact hp
  · rw [hb] at hf
    exact (bridge_no_path s b k d ((spell_face_iff _ _ _).mp hf)).elim

/-- Family-wide uniqueness at every ordinary raw RETURN edge.
The reversed-face requirement removes the emitting predecessor. -/
theorem family_path_unique (s : State) (b : Bool) (i : PathIndex s b)
    (hn : i.val+1<(returnPoints false (step s b).1).length)
    (t : PhysicalTile 3 String) (ht : t ∈ family.stock)
    (hf : t (toward (returnPoint false (step s b).1 i)
        (successor false (step s b).1 i)).opposite=
      some (evenSpell (internalLabel s b (.path i.val)))) :
    t=spellTile (pathMove s b ⟨i.val+1,hn⟩).2 := by
  obtain ⟨j,hj⟩ := family_path_source s b i.val t ht _ hf
  rw [hj] at hf
  have htyped := (spell_face_iff _ _ _).mp hf
  rcases path_occurrence s b i.val j _ htyped with ⟨hv,hd⟩ | ⟨hv,hd⟩
  · have he : j=⟨i.val+1,hn⟩ := Fin.ext hv
    cases he
    exact hj
  · have he : j=i := Fin.ext hv
    subst j
    exact (Direction.opposite_ne_self _ hd).elim

theorem path_bridge_occurrence (s : State) (b : Bool) (v : Bool)
    (i : PathIndex s b) (d : Direction 3)
    (hf : (pathMove s b i).2 d=some (internalLabel s b (.bridge v))) :
    if v then crossesIn false (step s b).1 i=true ∧ d=yp
    else crossesDown false (step s b).1 i=true ∧ d=ym := by
  have hr := raw_of_native s b _ _ d (.bridge (transition false s b) 1 v) hf
  cases v <;> dsimp only [shiftedReturnTile,returnTile] at hr <;>
    split_ifs at hr <;> simp_all

theorem bridge_occurrence (s : State) (b : Bool) (v : Bool) (d : Direction 3)
    (hf : (bridgeMove s b).2 d=some (internalLabel s b (.bridge v))) :
    d=if v then ym else yp := by
  have hr := raw_of_native s b _ _ d (.bridge (transition false s b) 1 v) hf
  cases v <;> dsimp only [returnBridge,tile2] at hr <;>
    split_ifs at hr <;> simp_all

/-- The bridge-in port has one receiver over the complete original even stock. -/
theorem family_bridge_in_unique (s : State) (b : Bool)
    (t : PhysicalTile 3 String) (ht : t ∈ family.stock)
    (hf : t yp=some (evenSpell (internalLabel s b (.bridge false)))) :
    t=spellTile (bridgeMove s b).2 := by
  rcases family_internal_cells s b (.bridge false) t ht yp hf with ⟨j,hj⟩ | hb
  · rw [hj] at hf
    have hh := path_bridge_occurrence s b false j yp ((spell_face_iff _ _ _).mp hf)
    have hne : yp≠ym := by decide
    exact (hne hh.2).elim
  · exact hb

/-- The bridge-out port has the original next raw index as its unique receiver.
The source crossing indices are proved by arithmetic range isolation. -/
theorem family_bridge_out_unique (s : State) (b : Bool) (i : PathIndex s b)
    (hc : crossesDown false (step s b).1 i=true)
    (hn : i.val+1<(returnPoints false (step s b).1).length)
    (t : PhysicalTile 3 String) (ht : t ∈ family.stock)
    (hf : t yp=some (evenSpell (internalLabel s b (.bridge true)))) :
    t=spellTile (pathMove s b ⟨i.val+1,hn⟩).2 := by
  rcases family_internal_cells s b (.bridge true) t ht yp hf with ⟨j,hj⟩ | hb
  · rw [hj] at hf
    have hh := path_bridge_occurrence s b true j yp ((spell_face_iff _ _ _).mp hf)
    have hi := crossing_index (step s b).1 i hc
    have hjv := crossed_index (step s b).1 j hh.1
    have he : j=⟨i.val+1,hn⟩ := by
      apply Fin.ext
      change j.val=i.val+1
      by_cases hw : (step s b).1=true
      · simp only [hw,if_true] at hi hjv
        omega
      · simp only [hw,Bool.false_eq_true,if_false] at hi hjv
        omega
    cases he
    exact hj
  · rw [hb] at hf
    have hd := bridge_occurrence s b true yp ((spell_face_iff _ _ _).mp hf)
    have hne : yp≠ym := by decide
    exact (hne hd).elim

/-- The native entrance patch does not touch either north/south side face. -/
theorem nativeReturn_side (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (d : Direction 3) (hx : d≠xm) (hz : d≠zm) :
    nativeReturnTile false s b q t d=
      (t d).map (Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.wrapped s) := by
  cases hs : hasTail s <;> cases ht : t d <;>
    simp [nativeReturnTile,wrapNative,
      Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.wrapped,hs,ht,hx,hz]

theorem path_bridge_output (s : State) (b : Bool) (i : PathIndex s b)
    (hc : crossesDown false (step s b).1 i=true) :
    (pathMove s b i).2 ym=some (internalLabel s b (.bridge false)) := by
  change nativeReturnTile false s b _ (shiftedReturnTile false s b i) ym=_
  rw [nativeReturn_side s b _ _ ym (by decide) (by decide)]
  have he : shiftedReturnTile false s b i ym=
      some (.north (.bridge (transition false s b) 1 false)) := by
    simp [shiftedReturnTile,hc]
  rw [he]
  rfl

theorem path_bridge_input (s : State) (b : Bool) (i : PathIndex s b)
    (hc : crossesIn false (step s b).1 i=true) :
    (pathMove s b i).2 yp=some (internalLabel s b (.bridge true)) := by
  change nativeReturnTile false s b _ (shiftedReturnTile false s b i) yp=_
  rw [nativeReturn_side s b _ _ yp (by decide) (by decide)]
  have he : shiftedReturnTile false s b i yp=
      some (.north (.bridge (transition false s b) 1 true)) := by
    simp [shiftedReturnTile,hc,yp,ym]
  rw [he]
  rfl

theorem bridge_input (s : State) (b : Bool) :
    (bridgeMove s b).2 yp=some (internalLabel s b (.bridge false)) := by
  rw [bridge_tile]
  simp only [tile2,if_pos rfl]
  rfl

theorem bridge_output (s : State) (b : Bool) :
    (bridgeMove s b).2 ym=some (internalLabel s b (.bridge true)) := by
  rw [bridge_tile]
  simp only [tile2,show ym≠yp from by decide,if_false,if_pos rfl]
  rfl

theorem family_bridge_in_fibre (s : State) (b : Bool) (i : PathIndex s b)
    (hc : crossesDown false (step s b).1 i=true) :
    family.fibre yp (some (evenSpell (internalLabel s b (.bridge false))))=
      {spellTile (bridgeMove s b).2} := by
  ext t
  simp only [Tile.Construction.Family.Family.mem_fibre,Finset.mem_singleton]
  constructor
  · rintro ⟨ht,hf⟩
    exact family_bridge_in_unique s b t ht hf
  · rintro rfl
    exact ⟨role_mem s b .bridge (bridge_role_mem s b i hc),
      (spell_face_iff _ _ _).mpr (bridge_input s b)⟩

theorem family_bridge_out_fibre (s : State) (b : Bool) (i : PathIndex s b)
    (hc : crossesDown false (step s b).1 i=true)
    (hn : i.val+1<(returnPoints false (step s b).1).length) :
    family.fibre yp (some (evenSpell (internalLabel s b (.bridge true))))=
      {spellTile (pathMove s b ⟨i.val+1,hn⟩).2} := by
  ext t
  simp only [Tile.Construction.Family.Family.mem_fibre,Finset.mem_singleton]
  constructor
  · rintro ⟨ht,hf⟩
    exact family_bridge_out_unique s b i hc hn t ht hf
  · rintro rfl
    exact ⟨role_mem s b (.path ⟨i.val+1,hn⟩) (path_role_mem s b _),
      (spell_face_iff _ _ _).mpr (path_bridge_input s b _
        (crossesIn_next (step s b).1 i hc hn))⟩

end Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnFibre

namespace Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnLoFibre

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station (wrapNative nativeReturnTile nativeLoTile firstGuideTile patchedGuidePiece forkTile)

open Tile.Construction.Prefix.EvenStation (reader native spellTile evenSpell family)

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry (wrapped)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

theorem query_key (s : State) (b : Bool) :
    loKey (queryLabel s b)=some (hasTail s,(step s b).2) := by
  cases ht : hasTail s <;> simp [queryLabel,wrapped,ht,loKey,northLoKey]

theorem loFirst_input (s : State) (b : Bool) :
    (loFirst s b).2 xm=some (queryLabel s b) := by
  simp [loFirst,tile2]

/-- The input determines the whole first LO tile, even when source states
share a successor. No original-state injectivity is assumed here. -/
theorem loFirst_eq_of_query (s s' : State) (b b' : Bool)
    (he : queryLabel s' b'=queryLabel s b) : (loFirst s' b').2=(loFirst s b).2 := by
  have hk := congrArg loKey he
  rw [query_key,query_key] at hk
  have heq := Option.some.inj hk
  have ht : hasTail s'=hasTail s := congrArg (fun x : Bool × State => x.1) heq
  have hn := congrArg (fun x : Bool × State => x.2) heq
  change (step s' b').2=(step s b).2 at hn
  simp only [loFirst,queryLabel,wrapped,ht,hn]

theorem no_lo_contra (s : State) (b : Bool) (t : PhysicalTile 3 Label)
    (d : Direction 3) (hn : (t d).bind loKey=none)
    (hf : t d=some (queryLabel s b)) : False := by
  rw [hf,Option.bind_some,query_key] at hn
  cases hn

theorem downDown_none (l : Label) (h : loKey l=none) :
    loKey (.downDown l)=none := by
  cases l <;> try rfl
  rename_i n
  cases hn : northLoKey n <;> simp_all [loKey]

theorem wrap_none (s : State) (t : PhysicalTile 3 Label) (d : Direction 3)
    (h : (t d).bind loKey=none) : (wrapNative s t d).bind loKey=none := by
  unfold wrapNative
  split_ifs
  · cases ht : t d with
    | none => simp [ht]
    | some l =>
      simp only [ht,Option.bind_some] at h
      simpa only [ht,Option.map_some,Option.bind_some] using downDown_none l h
  · exact h

theorem wrap_noLo (s : State) (t : PhysicalTile 3 Label) (h : NoLo t) :
    NoLo (wrapNative s t) := by intro d; exact wrap_none s t d (h d)

theorem rawReader_noLo (s : State) (b : Bool) (r : Role) :
    NoLo (rawTile false s b r) := by
  intro d
  cases r <;> dsimp only [rawTile] <;> split_ifs <;> rfl

theorem readerTile_noLo (s : State) (b : Bool) (r : Role) :
    NoLo (readerTile false s b r) := by
  intro d
  have hr := rawReader_noLo s b r d
  have hm : ((rawTile false s b r d).map Label.downDown).bind loKey=none := by
    cases ht : rawTile false s b r d with
    | none => simp [ht]
    | some l =>
      simp only [ht,Option.bind_some] at hr
      simpa only [ht,Option.map_some,Option.bind_some] using downDown_none l hr
  unfold readerTile
  split_ifs <;> first | exact hr | exact hm | rfl

theorem reader_noLo (s : State) (b : Bool) (r : Role) : NoLo (reader s b r) := by
  unfold Tile.Construction.Prefix.EvenStation.reader
  split_ifs
  · exact rawReader_noLo s b r
  · exact readerTile_noLo s b r

theorem store_input_noLo (s : State) (b : Bool)
    (r : Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.StoreRole) :
    loKey (Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.inputPort s b r)=none := by
  cases r <;> simp only [Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.inputPort,
      wrapped]
  all_goals split_ifs <;> rfl

theorem store_query_noLo (s : State) (b : Bool)
    (r : Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.StoreRole) :
    loKey (Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.query s b r)=none := by
  cases r <;> simp only [Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.query,
    Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.inputPort,wrapped]
  all_goals split_ifs <;> rfl

theorem store_role_noLo (s : State) (b : Bool)
    (r : Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.StoreRole) :
    NoLo (Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.tile s b r) := by
  intro d
  unfold Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.tile tile2
  split_ifs
  · exact store_input_noLo s b r
  · exact store_query_noLo s b r
  · rfl

theorem double_noLo (s : State) (b : Bool) (i : Fin 28) :
    NoLo (Tile.Construction.Prefix.EvenStation.doubleTile s b i) := by
  intro d
  unfold Tile.Construction.Prefix.EvenStation.doubleTile
  split_ifs <;> rfl

theorem nativeLo_noLo (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (ht : NoLo t) :
    NoLo (nativeLoTile false s b q t) := by
  intro d
  unfold nativeLoTile
  split_ifs <;> first | rfl | exact wrap_noLo s t ht d

theorem marker_noLo (s : State) (i : Fin 90) :
    NoLo (Tile.Construction.Prefix.Tail.markerTile false s i) := by
  intro d
  unfold Tile.Construction.Prefix.Tail.markerTile Tile.Construction.Prefix.Tail.markerIncoming
      Tile.Construction.Prefix.Tail.markerOutgoing
  split_ifs <;> rfl

theorem guide_noLo (s : State) (b : Bool) (q : Position 3) (i : Fin 63) :
    NoLo (firstGuideTile false s b q (Tile.Construction.Prefix.Guide.guideTile false (step s b).2
        i)) := by
  intro d
  unfold firstGuideTile Tile.Construction.Prefix.Guide.guideTile
  split_ifs <;> rfl

theorem fork_noLo (s : State) (b : Bool) : NoLo (forkTile false s b) := by
  intro d
  unfold forkTile
  split_ifs <;> rfl

/-- The last RETURN output points east, so it cannot receive its own LO0
output on the west-facing receiving face. All other return labels are paths. -/
theorem returnTile_xm_noLo (s : State) (b : Bool)
    (i : Fin (returnPoints false (step s b).1).length) :
    (returnTile false s b i xm).bind loKey=none := by
  dsimp only [returnTile]
  by_cases hi : xm=toward (returnPoint false (step s b).1 i) (predecessor false (step s b).1 i)
  · simp only [if_pos hi] <;> rfl
  · simp only [if_neg hi]
    by_cases ho : xm=toward (returnPoint false (step s b).1 i) (successor false (step s b).1 i)
    · simp only [if_pos ho]
      by_cases hn : i.val+1<(returnPoints false (step s b).1).length
      · simp only [if_pos hn] <;> rfl
      · have he : i.val+1=(returnPoints false (step s b).1).length := by
          have hb := i.isLt
          omega
        have hd := Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnSource.last_direction
            (step s b).1 i he
        exact ((show xm≠xp by decide) (ho.trans hd)).elim
    · simp only [if_neg ho] <;> rfl

theorem shiftedReturn_xm_noLo (s : State) (b : Bool)
    (i : Fin (returnPoints false (step s b).1).length) :
    (shiftedReturnTile false s b i xm).bind loKey=none := by
  simp only [shiftedReturnTile,show ¬xm=ym from by decide,
    show ¬xm=yp from by decide,and_false,if_false]
  exact returnTile_xm_noLo s b i

theorem nativeReturn_xm_noLo (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : (t xm).bind loKey=none) :
    (nativeReturnTile false s b q t xm).bind loKey=none := by
  unfold nativeReturnTile
  split_ifs <;> first | rfl | exact wrap_none s t xm h

theorem returnSource_xm_noLo (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : (q,t) ∈ shiftedReturnPiece false s b) :
    (nativeReturnTile false s b q t xm).bind loKey=none := by
  apply nativeReturn_xm_noLo
  obtain ⟨i,hi,hm⟩ := List.mem_flatMap.mp h
  dsimp only at hm
  split_ifs at hm <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  · rcases hm with hm | hm
    · cases hm; exact shiftedReturn_xm_noLo s b i
    · cases hm; rfl
  · cases hm; exact shiftedReturn_xm_noLo s b i

/-- The first actual even LO source lies below the north shift and outside
the native LO3 patch. Its original tile is exactly the canonical pair. -/
theorem nativeLo_first (s : State) (b : Bool) :
    nativeLoTile false s b
      (northShift (sourceStoreY (step s b).1) (pos 5 1 0))
      (tile2 xm (.north (.lo false (step s b).2 0))
        xp (.north (.lo false (step s b).2 1))) = (loFirst s b).2 := by
  have hs : northShift (sourceStoreY (step s b).1) (pos 5 1 0)=pos 5 1 0 := by
    cases hw : (step s b).1 <;> rfl
  have hq : pos 5 1 0 ≠ pos 7 1 0 := by
    intro he
    have hc := congrFun he 0
    norm_num [pos, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hc
  rw [hs]
  have away (t : PhysicalTile 3 Label) :
      nativeLoTile false s b (pos 5 1 0) t=wrapNative s t := by
    funext d
    simp [nativeLoTile,hq]
  rw [away,Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.wrap_pair]
  rfl

theorem lo_source_cases (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (hm : (q,t) ∈ shiftedLoTail false s b) :
    nativeLoTile false s b q t=(loFirst s b).2 ∨
      NoLo (nativeLoTile false s b q t) := by
  simp only [shiftedLoTail,Bool.false_eq_true,if_false,evenLoTail,List.map_cons,
    List.map_nil,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hm
  rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact Or.inl (nativeLo_first s b)
  · right
    apply nativeLo_noLo
    intro d
    simp only [tile2]
    split_ifs <;> rfl
  · right
    apply nativeLo_noLo
    intro d
    simp only [tile2]
    split_ifs <;> rfl

/-- Original-source case split. The weaker second branch is deliberately
restricted to xm because RETURN exposes LO0 on its output face xp. -/
theorem native_source_cases (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (hm : (q,t) ∈ native s b) :
    t=(loFirst s b).2 ∨ (t xm).bind loKey=none := by
  simp only [Tile.Construction.Prefix.EvenStation.native,List.mem_append,or_assoc] at hm
  rcases hm with hr | hs | hd | ht | hl
  · right
    obtain ⟨r,hr,he⟩ := List.mem_map.mp hr
    cases he
    exact reader_noLo s b r xm
  · right
    obtain ⟨r,hr,rfl⟩ := Tile.Construction.Prefix.EvenStoreReceivers.NativeFibre.store_source_cases
        s b q t hs
    exact store_role_noLo s b r xm
  · right
    split_ifs at hd
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp hd
      cases he
      exact double_noLo s b i xm
    · simp at hd
  · right
    obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp ht
    cases he
    exact returnSource_xm_noLo s b q0 t0 hm
  · obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp hl
    cases he
    rcases lo_source_cases s b q0 t0 hm with he | hn
    · exact Or.inl he
    · exact Or.inr (hn xm)

theorem query_spells (s : State) (b : Bool) :
    evenSpell (queryLabel s b)=Tile.Construction.Prefix.Spelling.labelSpell (queryLabel s b) := by
  unfold queryLabel wrapped
  split_ifs <;> rfl

theorem query_idx (s : State) (b : Bool) :
    Tile.Construction.Family.OwnedSpellInj.labelIdx (queryLabel s b)=0 ∨
    Tile.Construction.Family.OwnedSpellInj.labelIdx (queryLabel s b)=1 := by
  unfold queryLabel wrapped
  split_ifs <;> simp [Tile.Construction.Family.OwnedSpellInj.labelIdx]

theorem detour_no_query (s : State) (b : Bool)
    (i : Fin Tile.Construction.Prefix.EvenStation.detour.length) :
    Tile.Construction.Prefix.EvenStation.detourTile i xm ≠ some (evenSpell (queryLabel s b)) := by
  intro hf
  rcases detour_face i xm _ hf with he | he | ⟨n,he⟩
  · rw [query_spells] at he
    exact labelSpell_ne_backwriteIn _ he
  · rw [query_spells] at he
    exact labelSpell_ne_backwriteResume _ he
  · rw [query_spells,Tile.Construction.Prefix.EvenStoreStart.evenEdge_spell] at he
    have hc := congrArg String.toList he
    rw [Tile.Construction.Family.OwnedSpellInjChars.labelSpell_eq,String.toList_ofList,
        String.toList_ofList] at hc
    have hk := congrArg Tile.Construction.Family.OwnedSpellInj.labelKey hc
    rw [Tile.Construction.Family.OwnedSpellInj.labelKey_eq,
        Tile.Construction.Prefix.EvenStoreStart.evenEdge_key] at hk
    rcases query_idx s b with h | h <;> omega

theorem native_lo_unique (s s' : State) (b b' : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (hm : (q,t) ∈ native s' b')
    (hf : t xm=some (queryLabel s b)) : t=(loFirst s b).2 := by
  rcases native_source_cases s' b' q t hm with he | hn
  · rw [he,loFirst_input] at hf
    exact he.trans (loFirst_eq_of_query s s' b b' (Option.some.inj hf))
  · exact (no_lo_contra s b t xm hn hf).elim

theorem station_lo_unique (s s' : State) (b b' : Bool)
    (m : PhysicalMove 3 String) (hm : m ∈ Tile.Construction.Prefix.EvenStation.stationPiece s' b')
    (hf : m.2 xm=some (evenSpell (queryLabel s b))) :
    m.2=spellTile (loFirst s b).2 := by
  simp only [Tile.Construction.Prefix.EvenStation.stationPiece,List.mem_append,or_assoc] at hm
  rcases hm with hn | hd | hg
  · obtain ⟨⟨q,t⟩,hm,he⟩ := List.mem_map.mp hn
    cases he
    have typed := (spell_face_iff t _ _).mp hf
    rcases List.mem_append.mp hm with hn | hmark
    · exact congrArg spellTile (native_lo_unique s s' b b' q t hn typed)
    · split_ifs at hmark
      · obtain ⟨i,hi,he⟩ := List.mem_map.mp hmark
        cases he
        exact (no_lo_contra s b _ xm (marker_noLo (step s' b').2 i xm) typed).elim
      · simp at hmark
  · split_ifs at hd
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp hd
      cases he
      exact (detour_no_query s b i hf).elim
    · simp at hd
  · obtain ⟨⟨q,t⟩,hm,he⟩ := List.mem_map.mp hg
    cases he
    have typed := (spell_face_iff t _ _).mp hf
    rcases List.mem_append.mp hm with hg | hfork
    · obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp hg
      obtain ⟨i,hi,he0⟩ := List.mem_map.mp hm
      cases he0; cases he
      exact (no_lo_contra s b _ xm (guide_noLo s' b' _ i xm) typed).elim
    · have he := congrArg Prod.snd (List.mem_singleton.mp hfork)
      dsimp only at he
      rw [he] at typed
      exact (no_lo_contra s b _ xm (fork_noLo s' b' xm) typed).elim

/-- Every even-stock receiver of the original RETURN→LO0 output is the
actual first LO tile. Wrapper and successor are recovered from the label. -/
theorem family_lo_unique (s : State) (b : Bool) (t : PhysicalTile 3 String)
    (ht : t ∈ family.stock)
    (hf : t xm=some (evenSpell (wrapped s (.north (.lo false (step s b).2 0))))) :
    t=spellTile (loFirst s b).2 := by
  obtain ⟨s',b',j,hj,rfl⟩ := (mem_family_iff t).mp ht
  exact station_lo_unique s s' b b' _ (List.getElem_mem hj) hf

end Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnLoFibre

namespace Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnExit

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.EvenStation (spellTile evenSpell)

open Tile.Construction.Prefix.EvenRoute

open ReturnSource

open Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry (height wrapped pos_eq_iff)

/-- The original shifted/native LO list begins at x=5 with both original labels. -/
theorem native_lo_prefix (s : State) (b : Bool) :
    ∃ rest,(shiftedLoTail false s b).map (fun (q,t) =>
      (q,nativeLoTile false s b q t))=loFirst s b::rest := by
  have firstAway : nativeLoTile false s b (pos 5 1 0)
      (tile2 xm (.north (.lo false (step s b).2 0))
        xp (.north (.lo false (step s b).2 1)))=
      wrapNative s (tile2 xm (.north (.lo false (step s b).2 0))
        xp (.north (.lo false (step s b).2 1))) := by
    funext d
    simp [nativeLoTile,pos_eq_iff]
  simp only [shiftedLoTail,Bool.false_eq_true,if_false,evenLoTail,List.map_cons,
    List.map_nil,low_shift,firstAway,
        Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry.wrap_pair]
  exact ⟨_,rfl⟩

/-- The actual route suffix after RETURN starts with the original native LO head. -/
theorem after_return_prefix (s : State) (b : Bool) :
    ∃ rest,after s b .ret=spellMove (loFirst s b)::rest := by
  obtain ⟨rest,he⟩ := native_lo_prefix s b
  simp only [after,seg,spellMoves,he,List.map_cons,List.cons_append]
  exact ⟨_,rfl⟩

/-- The exact source cell after the full original RETURN segment. -/
theorem cell_after_return (s : State) (b : Bool) :
    cell s b (segStart s b .ret+(seg s b .ret).length)=spellMove (loFirst s b) := by
  obtain ⟨rest,he⟩ := after_return_prefix s b
  unfold cell segStart
  rw [route_split s b .ret,he,List.getD_eq_getElem?_getD,List.append_assoc,
    List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
    List.getElem?_append_right (Nat.le_refl _),Nat.sub_self,List.getElem?_cons_zero] <;> rfl

theorem after_return_bound (s : State) (b : Bool) :
    segStart s b .ret+(seg s b .ret).length<(route s b).length := by
  obtain ⟨rest,he⟩ := after_return_prefix s b
  rw [route_split s b .ret,he]
  simp only [List.length_append,List.length_cons,segStart]
  omega

end Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnExit

namespace Tile.Construction.Prefix.EvenDoubleReturnReceivers

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.EvenStation (spellTile evenSpell)

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Family.OwnedFrame (turnJ turnJ_opp)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

end Tile.Construction.Prefix.EvenDoubleReturnReceivers

namespace Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnOrdinary

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.EvenStation (spellTile evenSpell)

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry (height wrapped)

open ReturnSource

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

theorem length_eq (w : Bool) : (returnPoints false w).length=rise w+25 := by
  cases w <;> simp [returnPoints,evenReturnPoints,rise]

theorem prefix_length_eq (w : Bool) : (prefixPoints w).length=rise w+4 := by
  cases w <;> simp [prefixPoints,rise]

/-- Only the short literal corner blocks are split. The seventeen-cell
straight section is handled by its arbitrary source range index. -/
theorem point_eq (w : Bool) (i : Fin (returnPoints false w).length) :
    returnPoint false w i=point w i.val := by
  rcases i with ⟨n,hn⟩
  apply Option.some.inj
  change some ((returnPoints false w)[n]'hn)=some (point w n)
  rw [← List.getElem?_eq_getElem hn,returnPoints_sections_nat,List.append_assoc]
  by_cases hp : n<(prefixPoints w).length
  · rw [List.getElem?_append_left hp,List.getElem?_eq_getElem hp]
    apply congrArg some
    cases w with
    | false =>
      have hc : n=0 ∨ n=1 ∨ n=2 ∨ n=3 := by
        simp only [prefix_length_eq,rise,Bool.false_eq_true,if_false] at hp
        omega
      rcases hc with rfl | rfl | rfl | rfl <;>
        simp [prefixPoints,point,rise,sourceStoreY]
    | true =>
      have hc : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 := by
        simp only [prefix_length_eq,rise,if_true] at hp
        omega
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [prefixPoints,point,rise,sourceStoreY]
  · rw [List.getElem?_append_right (Nat.le_of_not_gt hp)]
    by_cases hm : n-(prefixPoints w).length<17
    · have hm' : n-(prefixPoints w).length <
          ((List.range 17).map (fun (k : Nat) => ((3:Int),17-(k:Int),(3:Int)))).length := by
        simpa only [List.length_map,List.length_range] using hm
      rw [List.getElem?_append_left hm',List.getElem?_eq_getElem hm']
      apply congrArg some
      simp only [List.getElem_map,List.getElem_range,prefix_length_eq]
      have hlo : rise w+4≤n := by rw [prefix_length_eq] at hp; omega
      have hhi : n≤rise w+20 := by rw [prefix_length_eq] at hm; omega
      have h0 : ¬n≤rise w := by omega
      have h1 : ¬n≤rise w+3 := by omega
      simp only [point,h0,h1,hhi,if_false,if_true]
      apply Prod.ext
      · rfl
      · apply Prod.ext
        · dsimp only
          omega
        · rfl
    · have hm' : ((List.range 17).map
          (fun (k : Nat) => ((3:Int),17-(k:Int),(3:Int)))).length ≤ n-(prefixPoints w).length := by
        simpa only [List.length_map,List.length_range] using Nat.le_of_not_gt hm
      rw [List.getElem?_append_right hm']
      simp only [List.length_map,List.length_range,prefix_length_eq]
      have hlo : rise w+21≤n := by rw [prefix_length_eq] at hp hm; omega
      have hhi : n<rise w+25 := by simpa only [length_eq] using hn
      have hc : n=rise w+21 ∨ n=rise w+22 ∨ n=rise w+23 ∨ n=rise w+24 := by omega
      rcases hc with rfl | rfl | rfl | rfl <;>
        cases w <;> simp [lowPoints,point,rise,sourceStoreY]

/-- Raw source successor and predecessor use the very same original indices. -/
theorem predecessor_next (w : Bool) (i : Fin (returnPoints false w).length)
    (hn : i.val+1<(returnPoints false w).length) :
    predecessor false w ⟨i.val+1,hn⟩=returnPoint false w i := by
  simp only [predecessor,Nat.add_eq_zero_iff,one_ne_zero,and_false,if_false]
  congr 1

/-- The two raw faces on an ordinary edge are genuinely opposite. -/
theorem raw_direction_opposite (w : Bool) (i : Fin (returnPoints false w).length)
    (hn : i.val+1<(returnPoints false w).length) :
    (toward (returnPoint false w i) (successor false w i)).opposite=
      toward (returnPoint false w ⟨i.val+1,hn⟩)
        (predecessor false w ⟨i.val+1,hn⟩) := by
  rw [predecessor_next w i hn]
  simp only [successor,dif_pos hn,point_eq,Fin.val_mk]
  have hb : i.val<rise w+24 := by have hlen := length_eq w; omega
  have hy : sourceStoreY w+(rise w:Int)=18 := by cases w <;> simp [sourceStoreY,rise]
  unfold point
  split_ifs <;> try omega
  all_goals simp only [toward]
  all_goals split_ifs <;>
    simp [xp,xm,yp,ym,zp,zm,Direction.opposite,AxisSign.opposite] <;> omega

/-- No ordinary edge arrives through the bridge's replaced input. -/
theorem successor_not_crossed (w : Bool) (i : Fin (returnPoints false w).length)
    (hn : i.val+1<(returnPoints false w).length) (hc : crossesDown false w i=false) :
    crossesIn false w ⟨i.val+1,hn⟩=false := by
  simpa only [crossesIn,crossesDown,successor,dif_pos hn,predecessor_next w i hn,
    and_comm] using hc

/-- The outgoing bridge edit never removes its own cell's original input. -/
theorem crossing_input_ne (w : Bool) (i : Fin (returnPoints false w).length)
    (hc : crossesDown false w i=true) :
    toward (returnPoint false w i) (predecessor false w i) ≠ ym := by
  have hv := crossing_index w i hc
  rcases i with ⟨n,hn⟩
  cases w <;> simp only [Bool.false_eq_true,if_false,if_true] at hv
  · subst n
    simp [predecessor,point_eq,point,rise,toward,sourceStoreY,ym,zm,yp]
  · subst n
    simp [predecessor,point_eq,point,rise,toward,sourceStoreY,ym,yp,zm]

theorem shifted_input (s : State) (b : Bool) (i : PathIndex s b)
    (hc : crossesIn false (step s b).1 i=false) :
    shiftedReturnTile false s b i
      (toward (returnPoint false (step s b).1 i) (predecessor false (step s b).1 i))=
      some (.north (.returnPath (transition false s b) i.val)) := by
  have hout : ¬(crossesDown false (step s b).1 i=true ∧
      toward (returnPoint false (step s b).1 i) (predecessor false (step s b).1 i)=ym) := by
    rintro ⟨hd,he⟩
    exact crossing_input_ne _ i hd he
  simp [shiftedReturnTile,hout,hc,returnTile]

/-- The entire native patch is inactive away from source index zero. -/
theorem native_path_away (s : State) (b : Bool) (i : PathIndex s b) (hi : i.val≠0) :
    (pathMove s b i).2=wrapNative s (shiftedReturnTile false s b i) := by
  apply native_return_away
  intro hq
  exact hi (return_first_index (step s b).1 i hq)

/-- The actual next native RETURN tile accepts every ordinary internal path port. -/
theorem ordinary_edge_input (s : State) (b : Bool) (i : PathIndex s b)
    (hn : i.val+1<(returnPoints false (step s b).1).length)
    (hc : crossesDown false (step s b).1 i=false) :
    (pathMove s b ⟨i.val+1,hn⟩).2
      (toward (returnPoint false (step s b).1 i) (successor false (step s b).1 i)).opposite=
      some (wrapped s (.north (.returnPath (transition false s b) (i.val+1)))) := by
  rw [raw_direction_opposite _ i hn,native_path_away s b ⟨i.val+1,hn⟩ (by change i.val+1≠0; omega)]
  have hf := shifted_input s b ⟨i.val+1,hn⟩ (successor_not_crossed _ i hn hc)
  cases ht : hasTail s <;> simp [wrapNative,wrapped,ht,hf]

theorem raw_first_input (w : Bool) (i : Fin (returnPoints false w).length) (hi : i.val=0) :
    toward (returnPoint false w i) (predecessor false w i)=xm := by
  simp [predecessor,point_eq,point,hi,toward]

/-- Classify a single internal edge before comparing the two incident faces.
This keeps proof search to two adjacent points rather than three points at once. -/
theorem raw_out_internal (w : Bool) (i : Fin (returnPoints false w).length)
    (hn : i.val+1<(returnPoints false w).length) :
    toward (returnPoint false w i) (successor false w i)=rawOut w i.val := by
  have hb : i.val<rise w+24 := by have hlen := length_eq w; omega
  have hy : sourceStoreY w+(rise w:Int)=18 := by cases w <;> simp [sourceStoreY,rise]
  rw [successor,dif_pos hn]
  simp only [point_eq,Fin.val_mk]
  -- Select both point branches with explicit facts before exposing toward.
  -- Only the three junctions need separate cases within an outgoing band.
  by_cases h0 : i.val<rise w
  · have hp0 : i.val≤rise w := by omega
    have hq0 : i.val+1≤rise w := by omega
    simp only [rawOut,if_pos h0]
    simp only [point,if_pos hp0,if_pos hq0] <;>
      simp only [toward] <;> split_ifs <;> (first | rfl | omega)
  by_cases h1 : i.val<rise w+3
  · simp only [rawOut,if_neg h0,if_pos h1]
    have hq0 : ¬i.val+1≤rise w := by omega
    have hq1 : i.val+1≤rise w+3 := by omega
    by_cases he : i.val=rise w
    · have hp0 : i.val≤rise w := by omega
      simp only [point,if_pos hp0,if_neg hq0,if_pos hq1] <;>
        simp only [toward] <;> split_ifs <;> (first | rfl | omega)
    · have hp0 : ¬i.val≤rise w := by omega
      have hp1 : i.val≤rise w+3 := by omega
      simp only [point,if_neg hp0,if_pos hp1,if_neg hq0,if_pos hq1] <;>
        simp only [toward] <;> split_ifs <;> (first | rfl | omega)
  by_cases h2 : i.val<rise w+20
  · simp only [rawOut,if_neg h0,if_neg h1,if_pos h2]
    have hp0 : ¬i.val≤rise w := by omega
    have hq0 : ¬i.val+1≤rise w := by omega
    have hq1 : ¬i.val+1≤rise w+3 := by omega
    have hq2 : i.val+1≤rise w+20 := by omega
    by_cases he : i.val=rise w+3
    · have hp1 : i.val≤rise w+3 := by omega
      simp only [point,if_neg hp0,if_pos hp1,
        if_neg hq0,if_neg hq1,if_pos hq2] <;>
        simp only [toward] <;> split_ifs <;> (first | rfl | omega)
    · have hp1 : ¬i.val≤rise w+3 := by omega
      have hp2 : i.val≤rise w+20 := by omega
      simp only [point,if_neg hp0,if_neg hp1,if_pos hp2,
        if_neg hq0,if_neg hq1,if_pos hq2] <;>
        simp only [toward] <;> split_ifs <;> (first | rfl | omega)
  by_cases h3 : i.val<rise w+23
  · simp only [rawOut,if_neg h0,if_neg h1,if_neg h2,if_pos h3]
    have hp0 : ¬i.val≤rise w := by omega
    have hp1 : ¬i.val≤rise w+3 := by omega
    have hq0 : ¬i.val+1≤rise w := by omega
    have hq1 : ¬i.val+1≤rise w+3 := by omega
    have hq2 : ¬i.val+1≤rise w+20 := by omega
    have hq3 : i.val+1≤rise w+23 := by omega
    by_cases he : i.val=rise w+20
    · have hp2 : i.val≤rise w+20 := by omega
      simp only [point,if_neg hp0,if_neg hp1,if_pos hp2,
        if_neg hq0,if_neg hq1,if_neg hq2,if_pos hq3] <;>
        simp only [toward] <;> split_ifs <;> (first | rfl | omega)
    · have hp2 : ¬i.val≤rise w+20 := by omega
      have hp3 : i.val≤rise w+23 := by omega
      simp only [point,if_neg hp0,if_neg hp1,if_neg hp2,if_pos hp3,
        if_neg hq0,if_neg hq1,if_neg hq2,if_pos hq3] <;>
        simp only [toward] <;> split_ifs <;> (first | rfl | omega)
  · simp only [rawOut,if_neg h0,if_neg h1,if_neg h2,if_neg h3]
    have hp0 : ¬i.val≤rise w := by omega
    have hp1 : ¬i.val≤rise w+3 := by omega
    have hp2 : ¬i.val≤rise w+20 := by omega
    have hp3 : i.val≤rise w+23 := by omega
    have hq0 : ¬i.val+1≤rise w := by omega
    have hq1 : ¬i.val+1≤rise w+3 := by omega
    have hq2 : ¬i.val+1≤rise w+20 := by omega
    have hq3 : ¬i.val+1≤rise w+23 := by omega
    simp only [point,if_neg hp0,if_neg hp1,if_neg hp2,if_pos hp3,
      if_neg hq0,if_neg hq1,if_neg hq2,if_neg hq3] <;>
      simp only [toward] <;> split_ifs <;> (first | rfl | omega)

/-- Consecutive source bands never make an immediate reversal. -/
theorem rawOut_previous_ne (w : Bool) (n : Nat) (hn : 0<n) :
    (rawOut w (n-1)).opposite ≠ rawOut w n := by
  unfold rawOut
  split_ifs <;>
    simp [xp,xm,yp,ym,zp,zm,Direction.opposite,AxisSign.opposite] <;> omega

theorem raw_turns (w : Bool) (i : Fin (returnPoints false w).length) :
    toward (returnPoint false w i) (predecessor false w i) ≠
      toward (returnPoint false w i) (successor false w i) := by
  by_cases hz : i.val=0
  · rw [raw_first_input w i hz]
    have hn : i.val+1<(returnPoints false w).length := by
      have hlen := length_eq w
      omega
    rw [raw_out_internal w i hn]
    cases w <;> simp [rawOut,rise,hz,xm,yp,zp]
  by_cases hn : i.val+1<(returnPoints false w).length
  · have hp : i.val-1<(returnPoints false w).length := by have hi := i.isLt; omega
    let j : Fin (returnPoints false w).length := ⟨i.val-1,hp⟩
    have hj : j.val+1<(returnPoints false w).length := by
      dsimp only [j]
      have hi := i.isLt
      omega
    have hij : (⟨j.val+1,hj⟩ : Fin (returnPoints false w).length)=i := by
      apply Fin.ext
      dsimp only [j]
      omega
    have hreverse := raw_direction_opposite w j hj
    rw [hij,raw_out_internal w j hj] at hreverse
    rw [←hreverse,raw_out_internal w i hn]
    exact rawOut_previous_ne w i.val (by omega)
  · have hl : i.val+1=(returnPoints false w).length := by have hi := i.isLt; omega
    rw [last_point w i hl,last_predecessor w i hl,last_successor w i hl]
    simp [toward,xp,xm]

theorem crossed_output_ne (w : Bool) (i : Fin (returnPoints false w).length)
    (hc : crossesIn false w i=true) :
    toward (returnPoint false w i) (successor false w i) ≠ yp := by
  have hv := crossed_index w i hc
  rcases i with ⟨n,hn⟩
  cases w <;> simp only [Bool.false_eq_true,if_false,if_true] at hv
  · subst n
    simp [successor,point_eq,point,rise,length_eq,toward,sourceStoreY,ym,yp]
  · subst n
    simp [successor,point_eq,point,rise,length_eq,toward,sourceStoreY,ym,yp]

theorem first_output_safe (w : Bool) (i : Fin (returnPoints false w).length) (hz : i.val=0) :
    toward (returnPoint false w i) (successor false w i) ≠ xm ∧
    toward (returnPoint false w i) (successor false w i) ≠ zm := by
  have hn : i.val+1<(returnPoints false w).length := by
    have hlen := length_eq w
    omega
  rw [raw_out_internal w i hn]
  cases w <;> simp [rawOut,rise,hz,xm,yp,zm,zp]

/-- The actual ordinary emitting tile retains the exact wrapped raw path label. -/
theorem ordinary_edge_output (s : State) (b : Bool) (i : PathIndex s b)
    (hn : i.val+1<(returnPoints false (step s b).1).length)
    (hc : crossesDown false (step s b).1 i=false) :
    (pathMove s b i).2
      (toward (returnPoint false (step s b).1 i) (successor false (step s b).1 i))=
      some (wrapped s (.north (.returnPath (transition false s b) (i.val+1)))) := by
  let d := toward (returnPoint false (step s b).1 i) (successor false (step s b).1 i)
  have hi : ¬(crossesIn false (step s b).1 i=true ∧ d=yp) := by
    rintro ⟨h,he⟩
    exact crossed_output_ne _ i h he
  have hraw : returnTile false s b i d=
      some (.north (.returnPath (transition false s b) (i.val+1))) := by
    simp [d,returnTile,Ne.symm (raw_turns _ i),hn]
  have hshift : shiftedReturnTile false s b i d=
      some (.north (.returnPath (transition false s b) (i.val+1))) := by
    simp only [shiftedReturnTile,hc,Bool.false_eq_true,false_and,if_false,hi,hraw]
  let q := (pathMove s b i).1
  have htile : (pathMove s b i).2=nativeReturnTile false s b q (shiftedReturnTile false s b i) :=
      rfl
  have hnative : nativeReturnTile false s b q (shiftedReturnTile false s b i) d=
      wrapNative s (shiftedReturnTile false s b i) d := by
    by_cases hq : q=returnSite s b
    · have hz := return_first_index (step s b).1 i hq
      have hd := first_output_safe _ i hz
      simp [nativeReturnTile,hq,show d≠xm from hd.1,show d≠zm from hd.2]
    · simp [nativeReturnTile,hq]
  change (pathMove s b i).2 d=_
  rw [htile,hnative]
  cases ht : hasTail s <;> simp [wrapNative,wrapped,ht,hshift]

end Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnOrdinary

namespace Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnFibre

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.EvenStation (spellTile evenSpell family)

open Tile.Construction.Prefix.EvenRoute ReturnSource

open Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry (wrapped)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

/-- Exact ordinary-edge fibre in the complete original even family.
Both singleton membership and the target's actual opposite input are proved. -/
theorem family_path_fibre (s : State) (b : Bool) (i : PathIndex s b)
    (hn : i.val+1<(returnPoints false (step s b).1).length)
    (hc : crossesDown false (step s b).1 i=false) :
    family.fibre (toward (returnPoint false (step s b).1 i)
        (successor false (step s b).1 i)).opposite
      (some (evenSpell (internalLabel s b (.path i.val))))=
      {spellTile (pathMove s b ⟨i.val+1,hn⟩).2} := by
  ext t
  simp only [Tile.Construction.Family.Family.mem_fibre,Finset.mem_singleton]
  constructor
  · rintro ⟨ht,hf⟩
    exact family_path_unique s b i hn t ht hf
  · rintro rfl
    exact ⟨role_mem s b (.path ⟨i.val+1,hn⟩) (path_role_mem s b _),
      (spell_face_iff _ _ _).mpr (ReturnOrdinary.ordinary_edge_input s b i hn hc)⟩

/-- Exact final-edge fibre, with the real LO head taken from the route suffix. -/
theorem family_lo_fibre (s : State) (b : Bool) :
    family.fibre xm (some (evenSpell (wrapped s (.north (.lo false (step s b).2 0)))))=
      {spellTile (loFirst s b).2} := by
  ext t
  simp only [Tile.Construction.Family.Family.mem_fibre,Finset.mem_singleton]
  constructor
  · rintro ⟨ht,hf⟩
    exact ReturnLoFibre.family_lo_unique s b t ht hf
  · rintro rfl
    have hm := cell_mem s b (segStart s b .ret+(seg s b .ret).length)
      (ReturnExit.after_return_bound s b)
    rw [ReturnExit.cell_after_return] at hm
    exact
        ⟨hm,
        (spell_face_iff _ _ _).mpr
        (Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnSource.loFirst_input s b)⟩

end Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnFibre

namespace Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnEdges

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.EvenStation (spellTile evenSpell family)

open Tile.Construction.Prefix.EvenRoute ReturnSource

open Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry (wrapped)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

theorem edge_fibre (s : State) (b : Bool) (e : Edge s b) :
    family.fibre (out s b e).opposite (some (evenSpell (port s b e)))=
      {spellTile (next s b e).2} := by
  cases e with
  | ordinary i hn hc => exact ReturnFibre.family_path_fibre s b i hn hc
  | intoBridge i hc => exact ReturnFibre.family_bridge_in_fibre s b i hc
  | outOfBridge i hc => exact ReturnFibre.family_bridge_out_fibre s b i hc _
  | toLo i hl => exact ReturnFibre.family_lo_fibre s b

/-- Every semantic source edge has the exact original output port. -/
theorem edge_output (s : State) (b : Bool) (e : Edge s b) :
    (current s b e).2 (out s b e)=some (port s b e) := by
  cases e with
  | ordinary i hn hc => exact ReturnOrdinary.ordinary_edge_output s b i hn hc
  | intoBridge i hc => exact ReturnFibre.path_bridge_output s b i hc
  | outOfBridge i hc => exact ReturnFibre.bridge_output s b
  | toLo i hl => exact last_output s b i hl

end Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnEdges

namespace Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnChronology

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.EvenRoute ReturnSource ReturnEdges

end Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnChronology

namespace Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnDirections

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.EvenStation (spellTile evenSpell)

open Tile.Construction.Prefix.EvenRoute ReturnSource ReturnEdges

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

end Tile.Construction.Prefix.EvenDoubleReturnReceivers.ReturnDirections

namespace Tile.Construction.Prefix.EvenDoubleReturnReceivers

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.EvenStation (spellTile evenSpell)

open Tile.Construction.Prefix.EvenRoute ReturnSource ReturnEdges

open Tile.Construction.Family.OwnedFrame (turnJ turnJ_opp)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

theorem returnTransferPort_label (s : State) (b : Bool) (e : Edge s b) :
    Transfer.label s b (returnTransferPort s b e)=port s b e := by
  cases e <;> rfl

/-- Every original RETURN output has its exact chronological whole-star receiver. -/
theorem return_output_receiver_proof (turn : Fin 4) (s : State) (b : Bool)
    (i : Nat) (hi : i<(seg s b .ret).length)
    (u : PhysicalTile 3 String)
    (hu : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (hf : u (turnJ turn (outDir s b (segStart s b .ret+i))).opposite=
      ((cell s b (segStart s b .ret+i)).2
        (outDir s b (segStart s b .ret+i))).map (Tile.Construction.Frames.Frozen.label turn)) :
    u=Tile.Construction.Frames.Frozen.tile turn (cell s b (segStart s b .ret+i+1)).2 := by
  obtain ⟨e,hcurrent,hnext,hout,_⟩ := ReturnDirections.ordinal_edge s b i hi
  have hmem : spellTile (current s b e).2 ∈ Tile.Construction.Prefix.EvenStation.family.stock := by
    have hm := cell_mem s b (segStart s b .ret+i) (segStart_le s b .ret i hi)
    rw [hcurrent] at hm
    exact hm
  have hface : (cell s b (segStart s b .ret+i)).2
      (outDir s b (segStart s b .ret+i))=some (evenSpell (port s b e)) := by
    rw [hout,hcurrent]
    exact (spell_face_iff _ _ _).mpr (edge_output s b e)
  have hf' : u (turnJ turn (out s b e)).opposite=
      some (Tile.Construction.Frames.Frozen.label turn (evenSpell (port s b e))) := by
    rw [hface,Option.map_some,hout] at hf
    exact hf
  rw [hnext]
  apply Transfer.receiver turn s b (returnTransferPort s b e)
    (spellTile (current s b e).2) (spellTile (next s b e).2) (out s b e) hmem
  · rw [returnTransferPort_label]
    exact (spell_face_iff _ _ _).mpr (edge_output s b e)
  · intro y hy hreceiver
    rw [returnTransferPort_label] at hreceiver
    have hm : y ∈ Tile.Construction.Prefix.EvenStation.family.fibre (out s b e).opposite
        (some (evenSpell (port s b e))) := Tile.Construction.Family.Family.mem_fibre.mpr
            ⟨hy,hreceiver⟩
    rw [edge_fibre s b e] at hm
    exact Finset.mem_singleton.mp hm
  · exact hu
  · rw [returnTransferPort_label]
    exact hf'

end Tile.Construction.Prefix.EvenDoubleReturnReceivers



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Prefix in
open Tile.Construction.Prefix.EvenDoubleReturnReceivers in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Prefix.State in
open Tile.Construction.Prefix.Transition in
open Tile.Construction.Prefix.PrefixStructuralReader in
open Tile.Construction.Prefix.Store in
open Tile.Construction.Prefix.NativeReturn in
open Tile.Construction.Prefix.StationShift in
open Tile.Construction.Prefix.Station (wrapNative nativeStoreTile nativeReturnTile nativeLoTile firstGuideTile patchedGuidePiece forkTile) in
open Tile.Construction.Prefix.EvenStation (doublePoint doublePoints doubleTile doublePiece reader native spellTile evenSpell family) in
open Tile.Construction.Prefix.EvenRoute in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Prefix.State in
open Tile.Construction.Prefix.Transition in
open Tile.Construction.Prefix.PrefixStructuralReader in
open Tile.Construction.Prefix.Store in
open Tile.Construction.Prefix.NativeReturn in
open Tile.Construction.Prefix.StationShift in
open Tile.Construction.Prefix.Station (wrapNative nativeStoreTile nativeReturnTile nativeLoTile firstGuideTile patchedGuidePiece forkTile) in
open Tile.Construction.Prefix.EvenStation (doublePoint doublePoints doubleTile doublePiece reader native spellTile evenSpell family) in
open Tile.Construction.Prefix.EvenRoute in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Prefix.State in
open Tile.Construction.Prefix.Transition in
open Tile.Construction.Prefix.PrefixStructuralReader in
open Tile.Construction.Prefix.Store in
open Tile.Construction.Prefix.NativeReturn in
open Tile.Construction.Prefix.StationShift in
open Tile.Construction.Prefix.Station in
open Tile.Construction.Prefix.EvenStation (spellTile evenSpell) in
open Tile.Construction.Prefix.EvenRoute in
open Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry (height wrapped) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Prefix.State in
open Tile.Construction.Prefix.Transition in
open Tile.Construction.Prefix.PrefixStructuralReader in
open Tile.Construction.Prefix.EvenStation (spellTile evenSpell) in
open Tile.Construction.Prefix.EvenRoute in
open Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry in
open Tile.Construction.Family.OwnedFrame (turnJ) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Prefix.State in
open Tile.Construction.Prefix.Transition in
open Tile.Construction.Prefix.PrefixStructuralReader in
open Tile.Construction.Prefix.EvenStation (spellTile evenSpell) in
open Tile.Construction.Prefix.EvenRoute in
open Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry (wrapped) in
open Tile.Construction.Family.OwnedFrame (turnJ) in
open Tile.Construction.Family.ProbeTailOwnStrings (HeadIn) in
open Tile.Construction.Prefix.EvenStationHeads (EvenNs doneE) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Prefix.State in
open Tile.Construction.Prefix.Transition in
open Tile.Construction.Prefix.PrefixStructuralReader in
open Tile.Construction.Prefix.Store in
open Tile.Construction.Prefix.NativeReturn in
open Tile.Construction.Prefix.StationShift in
open Tile.Construction.Prefix.Station (wrapNative nativeReturnTile nativeLoTile returnSite firstGuideTile patchedGuidePiece forkTile) in
open Tile.Construction.Prefix.EvenStation (spellTile evenSpell family) in
open Tile.Construction.Prefix.EvenRoute in
open Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Prefix.State in
open Tile.Construction.Prefix.Transition in
open Tile.Construction.Prefix.PrefixStructuralReader in
open Tile.Construction.Prefix.EvenStation (spellTile evenSpell doubleTile) in
open Tile.Construction.Prefix.EvenRoute in
open Tile.Construction.Family.OwnedFrame (turnJ) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Prefix.State in
open Tile.Construction.Prefix.Transition in
open Tile.Construction.Prefix.PrefixStructuralReader in
open Tile.Construction.Prefix.Store in
open Tile.Construction.Prefix.NativeReturn in
open Tile.Construction.Prefix.StationShift in
open Tile.Construction.Prefix.Station (wrapNative nativeReturnTile nativeLoTile firstGuideTile patchedGuidePiece forkTile) in
open Tile.Construction.Prefix.EvenStation (reader native spellTile evenSpell family) in
open Tile.Construction.Prefix.EvenRoute in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Prefix.State in
open Tile.Construction.Prefix.Transition in
open Tile.Construction.Prefix.PrefixStructuralReader in
open Tile.Construction.Prefix.Store in
open Tile.Construction.Prefix.NativeReturn in
open Tile.Construction.Prefix.StationShift in
open Tile.Construction.Prefix.Station in
open Tile.Construction.Prefix.EvenStation (spellTile evenSpell family) in
open Tile.Construction.Prefix.EvenRoute in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Prefix.State in
open Tile.Construction.Prefix.Transition in
open Tile.Construction.Prefix.PrefixStructuralReader in
open Tile.Construction.Prefix.Store in
open Tile.Construction.Prefix.NativeReturn in
open Tile.Construction.Prefix.StationShift in
open Tile.Construction.Prefix.Station (wrapNative nativeReturnTile nativeLoTile firstGuideTile patchedGuidePiece forkTile) in
open Tile.Construction.Prefix.EvenStation (reader native spellTile evenSpell family) in
open Tile.Construction.Prefix.EvenRoute in
open Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry (wrapped) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Prefix.State in
open Tile.Construction.Prefix.Transition in
open Tile.Construction.Prefix.PrefixStructuralReader in
open Tile.Construction.Prefix.Store in
open Tile.Construction.Prefix.NativeReturn in
open Tile.Construction.Prefix.StationShift in
open Tile.Construction.Prefix.Station in
open Tile.Construction.Prefix.EvenStation (spellTile evenSpell) in
open Tile.Construction.Prefix.EvenRoute in
open Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry (height wrapped) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Prefix.State in
open Tile.Construction.Prefix.Transition in
open Tile.Construction.Prefix.PrefixStructuralReader in
open Tile.Construction.Prefix.EvenStation (spellTile evenSpell) in
open Tile.Construction.Prefix.EvenRoute in
open Tile.Construction.Family.OwnedFrame (turnJ) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Prefix.State in
open Tile.Construction.Prefix.Transition in
open Tile.Construction.Prefix.PrefixStructuralReader in
open Tile.Construction.Prefix.Store in
open Tile.Construction.Prefix.NativeReturn in
open Tile.Construction.Prefix.StationShift in
open Tile.Construction.Prefix.Station in
open Tile.Construction.Prefix.EvenStation (spellTile evenSpell) in
open Tile.Construction.Prefix.EvenRoute in
open Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry (height wrapped) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Prefix.State in
open Tile.Construction.Prefix.Transition in
open Tile.Construction.Prefix.PrefixStructuralReader in
open Tile.Construction.Prefix.NativeReturn in
open Tile.Construction.Prefix.StationShift in
open Tile.Construction.Prefix.EvenStation (spellTile evenSpell family) in
open Tile.Construction.Prefix.EvenRoute in
open Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry (wrapped) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Prefix.State in
open Tile.Construction.Prefix.Transition in
open Tile.Construction.Prefix.PrefixStructuralReader in
open Tile.Construction.Prefix.NativeReturn in
open Tile.Construction.Prefix.StationShift in
open Tile.Construction.Prefix.EvenStation (spellTile evenSpell family) in
open Tile.Construction.Prefix.EvenRoute in
open Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry (wrapped) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Prefix.State in
open Tile.Construction.Prefix.Transition in
open Tile.Construction.Prefix.PrefixStructuralReader in
open Tile.Construction.Prefix.NativeReturn in
open Tile.Construction.Prefix.StationShift in
open Tile.Construction.Prefix.EvenRoute in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Prefix.State in
open Tile.Construction.Prefix.Transition in
open Tile.Construction.Prefix.PrefixStructuralReader in
open Tile.Construction.Prefix.NativeReturn in
open Tile.Construction.Prefix.StationShift in
open Tile.Construction.Prefix.EvenStation (spellTile evenSpell) in
open Tile.Construction.Prefix.EvenRoute in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Prefix.State in
open Tile.Construction.Prefix.Transition in
open Tile.Construction.Prefix.PrefixStructuralReader in
open Tile.Construction.Prefix.EvenStation (spellTile evenSpell) in
open Tile.Construction.Prefix.EvenRoute in
open Tile.Construction.Family.OwnedFrame (turnJ) in
theorem solution :
    ∀ (turn : Fin 4) (s : State) (b : Bool)
    (i : Nat) (hi : i<(seg s b .ret).length)
    (u : PhysicalTile 3 String)
    (hu : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (hf : u (turnJ turn (outDir s b (segStart s b .ret+i))).opposite=
      ((cell s b (segStart s b .ret+i)).2
        (outDir s b (segStart s b .ret+i))).map (Tile.Construction.Frames.Frozen.label turn)),
    u=Tile.Construction.Frames.Frozen.tile turn (cell s b (segStart s b .ret+i+1)).2 :=
  @Tile.Construction.Prefix.EvenDoubleReturnReceivers.return_output_receiver_proof
end
