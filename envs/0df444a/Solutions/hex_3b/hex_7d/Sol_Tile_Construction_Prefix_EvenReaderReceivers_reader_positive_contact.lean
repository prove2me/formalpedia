-- Prove2me | solution 1 for Tile.Construction.Prefix.EvenReaderReceivers.reader_positive_contact
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-27T21:48:07.816391+00:00
-- url     : https://prove2.me/submissions/4da9e147-df77-4b6d-adec-5f179b16ce5f

import Theorems.hex_f2.hex_51.Thm_Tile_Construction_Prefix_EvenStationOwnership_star_owned
import Definitions.hex_f9.hex_83.Def_Tile_Construction_Prefix_PrefixeTypedEven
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
import Lean.Elab.Tactic.Omega
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.SplitIfs
import Mathlib.Data.Finset.Fold
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Multiset.Fold
import Mathlib.Logic.Nonempty
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.Nat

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

theorem tile_face (j : Fin 4) (t : PhysicalTile 3 String) (e : Direction 3) :
    tile j t (turnJ j e) = (t e).map (label j) := by
  change (t ((turnJ j).symm ((turnJ j) e))).map (label j) = _
  rw [Equiv.symm_apply_apply]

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

-- source: Tile.Construction.Orientation.Projection
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.Projection

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Platform.Construction.simulator

/-- Positive R5 contact carries one common, nonblank physical label. -/
theorem positive_faces (u v : PhysicalTile 3 String) (e : Direction 3)
    (h : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw u v e) :
    ∃ label : String, u e = some label ∧ v e.opposite = some label := by
  change 0 < Tile.Construction.Platform.TileNumbering.glue.bond (u e) (v e.opposite) at h
  obtain ⟨label,hu,hv,_⟩ := (GluePhysics.bond_pos_iff _ _ _).mp h
  exact ⟨label,hu,hv⟩

section Projection

variable {Source : Type}
    (sourceTile : Source → Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Tile)
  (sourcePred : Source → Direction 3)

end Projection

end Tile.Construction.Orientation.Projection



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

/-- **Indexing law**: occurrence `segStart X + i` of the route is cell `i` of segment `X`. -/
theorem cell_seg (s : State) (b : Bool) (X : Seg) (i : ℕ) (hi : i < (seg s b X).length) :
    cell s b (segStart s b X + i) = (seg s b X)[i] := by
  unfold cell segStart
  rw [route_split s b X, List.append_assoc, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
  rfl

theorem nbr_dir_inj {p : Position 3} {d d' : Direction 3} (h : nbr p d = nbr p d') : d = d' := by
  apply Direction.step_injective
  have h' : d.step + p = d'.step + p := h
  exact add_right_cancel h'

theorem outDir_eq {s : State} {b : Bool} {k : ℕ} {d : Direction 3}
    (h : nbr (cell s b k).1 d = (cell s b (k + 1)).1) : outDir s b k = d := by
  unfold outDir
  rw [dif_pos ⟨d, h⟩]
  exact nbr_dir_inj ((Classical.choose_spec (⟨d, h⟩ : ∃ d, nbr (cell s b k).1 d =
    (cell s b (k + 1)).1)).trans h.symm)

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

theorem spellTile_blank (t : PhysicalTile 3 Label) (d : Direction 3) :
    spellTile t d = none ↔ t d = none := by
  rw [spellTile_face]
  simp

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

-- source: Tile.Construction.Prefix.EvenReaderRoute
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.EvenReaderRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Store Tile.Construction.Prefix.NativeReturn

open Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station Tile.Construction.Prefix.Guide

open Tile.Construction.Prefix.EvenStation (reader spellTile evenSpell)

open Tile.Construction.Prefix.ReaderSchedule (Edge sourceRole targetRole out)

noncomputable section

theorem readerQuery_key (s : State) (b : Bool) (k : Edge) :
    readerKey (readerQuery s b k) = some (readerPort s b k) := by
  cases k <;> unfold readerQuery <;> split_ifs <;> rfl

theorem readerQuery_spell (s : State) (b : Bool) (k : Edge) :
    evenSpell (readerQuery s b k) =
      Tile.Construction.Prefix.Spelling.labelSpell (readerQuery s b k) := by
  unfold readerQuery
  split_ifs <;> rfl

theorem reader_normal (s : State) (b : Bool) (r : Role)
    (d : Direction 3) :
    reader s b r d =
      if hasTail s && !(r == .lu && d = zm) then
        (rawTile false s b r d).map Label.downDown
      else rawTile false s b r d := by
  by_cases hh : s = .head
  · subst s
    by_cases hr : r = .lu
    · subst r
      simp [Tile.Construction.Prefix.EvenStation.reader, readerTile, hasTail]
    · simp [Tile.Construction.Prefix.EvenStation.reader, readerTile, hasTail, hr]
  · simp [Tile.Construction.Prefix.EvenStation.reader, readerTile, hh]

theorem reader_key_raw (s : State) (b : Bool) (r : Role)
    (d : Direction 3) :
    (reader s b r d).bind readerKey =
      (rawTile false s b r d).bind readerKey := by
  rw [reader_normal]
  split_ifs
  · cases h : rawTile false s b r d <;> simp [h, readerKey]
  · rfl

theorem reader_output_typed (s : State) (b : Bool) (k : Edge) :
    reader s b (sourceRole k) (out b k) = some (readerQuery s b k) := by
  rw [reader_normal]
  cases k <;> cases b <;> by_cases ht : hasTail s = true <;>
    simp [readerQuery, readerPort, sourceRole, out, rawTile, ht,
      xm, xp, ym, yp, zm, zp]

theorem reader_input_typed (s : State) (b : Bool) (k : Edge) :
    reader s b (targetRole k) (out b k).opposite =
      some (readerQuery s b k) := by
  rw [reader_normal]
  cases k <;> cases b <;> by_cases ht : hasTail s = true <;>
    simp [readerQuery, readerPort, targetRole, out, rawTile, ht,
      xm, xp, ym, yp, zm, zp, Direction.opposite, AxisSign.opposite]

/-- Explicit query identity for the ACTUAL original even source output. -/
theorem reader_output (s : State) (b : Bool) (k : Edge) :
    spellTile (reader s b (sourceRole k)) (out b k) =
      some (evenSpell (readerQuery s b k)) :=
  (Tile.Construction.Prefix.EvenRoute.spell_face_iff _ _ _).mpr
    (reader_output_typed s b k)

theorem reader_input (s : State) (b : Bool) (k : Edge) :
    spellTile (reader s b (targetRole k)) (out b k).opposite =
      some (evenSpell (readerQuery s b k)) :=
  (Tile.Construction.Prefix.EvenRoute.spell_face_iff _ _ _).mpr
    (reader_input_typed s b k)

theorem raw_key_of_face
    (s s' : State) (b b' : Bool) (k : Edge) (r : Role)
    (d : Direction 3)
    (hf : reader s' b' r d = some (readerQuery s b k)) :
    (rawTile false s' b' r d).bind readerKey =
      some (readerPort s b k) := by
  have hk := congrArg (fun v : Option Label => v.bind readerKey) hf
  rw [reader_key_raw] at hk
  simpa only [Option.bind_some, readerQuery_key] using hk

theorem ln0_typed_unique (s s' : State) (b b' : Bool) (r : Role)
    (hf : reader s' b' r xm = some (readerQuery s b .lu)) :
    reader s' b' r = reader s b .ln := by
  have hk := raw_key_of_face s s' b b' .lu r xm hf
  cases r <;> cases b' <;>
    simp [rawTile, readerKey, northKey, readerPort,
      xm, xp, ym, yp, zm, zp] at hk
  all_goals subst s'; rfl

theorem ln1_typed_unique (s s' : State) (b b' : Bool) (r : Role)
    (hf : reader s' b' r xm = some (readerQuery s b .ln)) :
    reader s' b' r = reader s b .pb := by
  have hk := raw_key_of_face s s' b b' .ln r xm hf
  cases r <;> cases b' <;>
    simp [rawTile, readerKey, northKey, readerPort,
      xm, xp, ym, yp, zm, zp] at hk
  all_goals subst s'; rfl

theorem bi_typed_unique (s s' : State) (b b' : Bool) (r : Role)
    (hf : reader s' b' r zp = some (readerQuery s b .pb)) :
    reader s' b' r = reader s b .bl := by
  have hk := raw_key_of_face s s' b b' .pb r zp hf
  cases r <;> cases b' <;>
    simp [rawTile, readerKey, northKey, readerPort,
      xm, xp, ym, yp, zm, zp] at hk
  all_goals subst s'; rfl

theorem cp_typed_unique (s s' : State) (b b' : Bool) (r : Role)
    (hf : reader s' b' r xm = some (readerQuery s b .bl)) :
    reader s' b' r = reader s b .en := by
  have hk := raw_key_of_face s s' b b' .bl r xm hf
  cases r <;> cases b' <;>
    simp [rawTile, readerKey, northKey, readerPort,
      xm, xp, ym, yp, zm, zp] at hk
  all_goals subst s'; rfl

theorem branch_typed_unique (s s' : State) (b b' : Bool) (r : Role)
    (hf : reader s' b' r (if b then ym else yp) =
      some (readerQuery s b .en)) :
    reader s' b' r = reader s b .branch := by
  have hk := raw_key_of_face s s' b b' .en r
    (if b then ym else yp) hf
  cases r <;> cases b' <;> cases b <;>
    simp [rawTile, readerKey, northKey, readerPort,
      xm, xp, ym, yp, zm, zp] at hk
  all_goals subst s'; rfl

theorem q_typed_unique (s s' : State) (b b' : Bool) (r : Role)
    (hf : reader s' b' r xp = some (readerQuery s b .branch)) :
    reader s' b' r = reader s b .branchBack := by
  have hk := raw_key_of_face s s' b b' .branch r xp hf
  cases r <;> cases b' <;> cases b <;>
    simp [rawTile, readerKey, northKey, readerPort,
      xm, xp, ym, yp, zm, zp] at hk
  all_goals subst s'; rfl

theorem d_typed_unique (s s' : State) (b b' : Bool) (r : Role)
    (hf : reader s' b' r (if b then ym else yp) =
      some (readerQuery s b .back)) :
    reader s' b' r = reader s b .branchLow := by
  have hk := raw_key_of_face s s' b b' .back r
    (if b then ym else yp) hf
  cases r <;> cases b' <;> cases b <;>
    simp [rawTile, readerKey, northKey, readerPort,
      xm, xp, ym, yp, zm, zp] at hk
  all_goals subst s'; rfl

theorem reader_typed_unique
    (s s' : State) (b b' : Bool) (k : Edge) (r : Role)
    (hf : reader s' b' r (out b k).opposite =
      some (readerQuery s b k)) :
    reader s' b' r = reader s b (targetRole k) := by
  cases k with
  | lu => exact ln0_typed_unique s s' b b' r hf
  | ln => exact ln1_typed_unique s s' b b' r hf
  | pb => exact bi_typed_unique s s' b b' r hf
  | bl => exact cp_typed_unique s s' b b' r hf
  | en =>
    cases b <;> exact branch_typed_unique s s' _ b' r hf
  | branch => exact q_typed_unique s s' b b' r hf
  | back =>
    cases b <;> exact d_typed_unique s s' _ b' r hf

theorem tile2_noKey (A B : Direction 3) (l r : Label)
    (hl : readerKey l = none) (hr : readerKey r = none) :
    NoReaderKey (tile2 A l B r) := by
  intro d
  unfold tile2
  split_ifs
  · exact hl
  · exact hr
  · rfl

theorem wrap_noKey (s : State) (t : PhysicalTile 3 Label)
    (ht : NoReaderKey t) : NoReaderKey (wrapNative s t) := by
  intro d
  unfold wrapNative
  split_ifs
  · cases h : t d <;> simpa [h, readerKey] using ht d
  · exact ht d

theorem rawStore_noKey (s : State) (b : Bool) :
    ∀ m ∈ rawStorePiece false s b, NoReaderKey m.2 := by
  intro m hm
  simp only [rawStorePiece, Bool.false_eq_true, ↓reduceIte,
    List.append_nil, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false] at hm
  rcases hm with (hstart | hrun) | hterminal
  · rcases hstart with rfl | rfl | rfl
    all_goals exact tile2_noKey _ _ _ _ rfl rfl
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hrun
    exact tile2_noKey _ _ _ _ rfl rfl
  · simp only [evenTerminal, List.mem_cons,
      List.not_mem_nil, or_false] at hterminal
    rcases hterminal with rfl | rfl | rfl | rfl | rfl
    all_goals exact tile2_noKey _ _ _ _ rfl rfl

theorem shiftedStoreTile_noKey (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (ht : NoReaderKey t) :
    NoReaderKey (shiftedStoreTile false s b q t) := by
  intro d
  unfold shiftedStoreTile
  split_ifs <;> first | rfl | exact ht d

theorem shiftedStore_noKey (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (hm : (q,t) ∈ shiftedStorePiece false s b) : NoReaderKey t := by
  unfold shiftedStorePiece at hm
  obtain ⟨⟨q0,t0⟩, hraw, hchoice⟩ := List.mem_flatMap.mp hm
  have ht0 := rawStore_noKey s b (q0,t0) hraw
  dsimp only at hchoice
  split_ifs at hchoice
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hchoice
    rcases hchoice with he | he
    · simp only [storeBridge, Prod.mk.injEq] at he
      obtain ⟨rfl,rfl⟩ := he
      exact tile2_noKey _ _ _ _ rfl rfl
    · simp only [Prod.mk.injEq] at he
      obtain ⟨rfl,rfl⟩ := he
      exact shiftedStoreTile_noKey s b q0 t0 ht0
  · have he := List.mem_singleton.mp hchoice
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl,rfl⟩ := he
    exact shiftedStoreTile_noKey s b q0 t0 ht0

theorem nativeStore_noKey (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (ht : NoReaderKey t) :
    NoReaderKey (nativeStoreTile false s b q t) := by
  intro d
  unfold nativeStoreTile
  split_ifs <;> first | rfl | exact wrap_noKey s t ht d

theorem double_noKey (s : State) (b : Bool) (i : Fin 28) :
    NoReaderKey (Tile.Construction.Prefix.EvenStation.doubleTile s b i) := by
  intro d
  unfold Tile.Construction.Prefix.EvenStation.doubleTile
  split_ifs <;> rfl

theorem returnTile_noKey (s : State) (b : Bool)
    (i : Fin (returnPoints false (step s b).1).length) :
    NoReaderKey (shiftedReturnTile false s b i) := by
  intro d
  unfold shiftedReturnTile returnTile
  split_ifs <;> rfl

theorem shiftedReturn_noKey (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (hm : (q,t) ∈ shiftedReturnPiece false s b) : NoReaderKey t := by
  unfold shiftedReturnPiece at hm
  obtain ⟨i, hi, hchoice⟩ := List.mem_flatMap.mp hm
  dsimp only at hchoice
  split_ifs at hchoice
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hchoice
    rcases hchoice with he | he
    · simp only [Prod.mk.injEq] at he
      obtain ⟨rfl,rfl⟩ := he
      exact returnTile_noKey s b i
    · simp only [returnBridge, Prod.mk.injEq] at he
      obtain ⟨rfl,rfl⟩ := he
      exact tile2_noKey _ _ _ _ rfl rfl
  · have he := List.mem_singleton.mp hchoice
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl,rfl⟩ := he
    exact returnTile_noKey s b i

theorem nativeReturn_noKey (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (ht : NoReaderKey t) :
    NoReaderKey (nativeReturnTile false s b q t) := by
  intro d
  unfold nativeReturnTile
  split_ifs <;> first | rfl | exact wrap_noKey s t ht d

theorem shiftedLo_noKey (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (hm : (q,t) ∈ shiftedLoTail false s b) : NoReaderKey t := by
  simp only [shiftedLoTail, Bool.false_eq_true, ↓reduceIte, evenLoTail,
    List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    or_false, Prod.mk.injEq] at hm
  rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  all_goals exact tile2_noKey _ _ _ _ rfl rfl

theorem nativeLo_noKey (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label) (ht : NoReaderKey t) :
    NoReaderKey (nativeLoTile false s b q t) := by
  intro d
  unfold nativeLoTile
  split_ifs <;> first | rfl | exact wrap_noKey s t ht d

theorem marker_noKey (next : State) (i : Fin 90) :
    NoReaderKey (Tile.Construction.Prefix.Tail.markerTile false next i) := by
  intro d
  unfold Tile.Construction.Prefix.Tail.markerTile Tile.Construction.Prefix.Tail.markerIncoming
    Tile.Construction.Prefix.Tail.markerOutgoing
  split_ifs <;> rfl

theorem guide_noKey (s : State) (b : Bool)
    (q : Position 3) (i : Fin 63) :
    NoReaderKey (firstGuideTile false s b q
      (guideTile false (step s b).2 i)) := by
  intro d
  unfold firstGuideTile guideTile
  split_ifs <;> rfl

theorem fork_noKey (s : State) (b : Bool) :
    NoReaderKey (forkTile false s b) := by
  intro d
  unfold forkTile
  split_ifs <;> rfl

theorem prefix_ne (a c : String) (i : Nat)
    (ha : i < a.toList.length) (hc : i < c.toList.length)
    (hne : a.toList[i]? ≠ c.toList[i]?) (x y : String) :
    a ++ x ≠ c ++ y := by
  intro h
  apply hne
  have hi := congrArg (fun z : String => z.toList[i]?) h
  simpa only [String.toList_append,
    List.getElem?_append_left ha, List.getElem?_append_left hc] using hi

theorem readerQuery_prefix (s : State) (b : Bool) (k : Edge) :
    (∃ suffix, evenSpell (readerQuery s b k) =
      "c43-r1-north[north17[base," ++ suffix) ∨
    (∃ suffix, evenSpell (readerQuery s b k) =
      "z9-down[z9-down[" ++ suffix) := by
  simp only [readerQuery_spell]
  unfold readerQuery
  split_ifs
  · dsimp only [Tile.Construction.Prefix.Spelling.labelSpell]
    right
    refine ⟨Tile.Construction.Prefix.Spelling.northPortSpell (readerPort s b k) ++ "]]", ?_⟩
    simp only [String.append_assoc]
  · cases k <;>
      dsimp only [readerPort, Tile.Construction.Prefix.Spelling.labelSpell,
        Tile.Construction.Prefix.Spelling.northPortSpell,
            Tile.Construction.Prefix.Spelling.northBase]
    all_goals
      left
      simp only [String.append_assoc]
      exact ⟨_,rfl⟩

theorem readerQuery_ne_detourEdge
    (s : State) (b : Bool) (k : Edge) (j : Nat) :
    evenSpell (readerQuery s b k) ≠ Tile.Construction.Prefix.EvenStation.backwriteEdge j := by
  dsimp only [Tile.Construction.Prefix.EvenStation.backwriteEdge]
  rcases readerQuery_prefix s b k with ⟨suffix,hs⟩ | ⟨suffix,hs⟩
  · rw [hs]
    simpa only [String.append_assoc] using
      (prefix_ne "c43-r1-north[north17[base," "c43-r1-edge[Q6SER,backwrite,e," 7
        (by decide) (by decide) (by decide) suffix (toString j ++ "]"))
  · rw [hs]
    simpa only [String.append_assoc] using
      (prefix_ne "z9-down[z9-down[" "c43-r1-edge[Q6SER,backwrite,e," 0
        (by decide) (by decide) (by decide) suffix (toString j ++ "]"))

theorem spelled_rejects (t : PhysicalTile 3 Label)
    (ht : NoReaderKey t) : RejectsQueries (spellTile t) := by
  intro s b k d hf
  have htyped := (Tile.Construction.Prefix.EvenRoute.spell_face_iff t d
    (readerQuery s b k)).mp hf
  have hn := ht d
  rw [htyped, Option.bind_some, readerQuery_key] at hn
  cases hn

theorem detour_rejects (i : Fin Tile.Construction.Prefix.EvenStation.detour.length) :
    RejectsQueries (Tile.Construction.Prefix.EvenStation.detourTile i) := by
  intro s b k d hf
  rcases Tile.Construction.Prefix.EvenRoute.detour_face i d _ hf with
    h | h | ⟨j,h⟩
  · exact Tile.Construction.Prefix.EvenRoute.labelSpell_ne_backwriteIn _
      ((readerQuery_spell s b k).symm.trans h)
  · exact Tile.Construction.Prefix.EvenRoute.labelSpell_ne_backwriteResume _
      ((readerQuery_spell s b k).symm.trans h)
  · exact readerQuery_ne_detourEdge s b k j h

theorem spellMoves_rejects
    (xs : List (Position 3 × PhysicalTile 3 Label))
    (hx : ∀ m ∈ xs, NoReaderKey m.2) :
    ∀ m ∈ Tile.Construction.Prefix.EvenRoute.spellMoves xs, RejectsQueries m.2 := by
  intro m hm
  unfold Tile.Construction.Prefix.EvenRoute.spellMoves at hm
  obtain ⟨⟨q,t⟩, ht, rfl⟩ := List.mem_map.mp hm
  exact spelled_rejects t (hx (q,t) ht)

theorem nonreader_seg_rejects (s : State) (b : Bool)
    (X : Tile.Construction.Prefix.EvenRoute.Seg) (hX : X ≠ .reader) :
    ∀ m ∈ Tile.Construction.Prefix.EvenRoute.seg s b X, RejectsQueries m.2 := by
  cases X with
  | reader => exact False.elim (hX rfl)
  | store =>
    unfold Tile.Construction.Prefix.EvenRoute.seg
    apply spellMoves_rejects
    intro m hm
    obtain ⟨⟨q,t⟩, ht, rfl⟩ := List.mem_map.mp hm
    exact nativeStore_noKey s b q t (shiftedStore_noKey s b q t ht)
  | double =>
    unfold Tile.Construction.Prefix.EvenRoute.seg
    apply spellMoves_rejects
    intro m hm
    split_ifs at hm
    · unfold Tile.Construction.Prefix.EvenStation.doublePiece at hm
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hm
      exact double_noKey s b i
    · simp at hm
  | ret =>
    unfold Tile.Construction.Prefix.EvenRoute.seg
    apply spellMoves_rejects
    intro m hm
    obtain ⟨⟨q,t⟩, ht, rfl⟩ := List.mem_map.mp hm
    exact nativeReturn_noKey s b q t (shiftedReturn_noKey s b q t ht)
  | lo =>
    unfold Tile.Construction.Prefix.EvenRoute.seg
    apply spellMoves_rejects
    intro m hm
    obtain ⟨⟨q,t⟩, ht, rfl⟩ := List.mem_map.mp hm
    exact nativeLo_noKey s b q t (shiftedLo_noKey s b q t ht)
  | marker =>
    unfold Tile.Construction.Prefix.EvenRoute.seg
    apply spellMoves_rejects
    intro m hm
    split_ifs at hm
    · unfold Tile.Construction.Prefix.Tail.markerPiece at hm
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hm
      exact marker_noKey (step s b).2 i
    · simp at hm
  | detour =>
    intro m hm
    change m ∈ (if isTrigger s b then Tile.Construction.Prefix.EvenStation.detourPiece else [])
        at hm
    split_ifs at hm
    · unfold Tile.Construction.Prefix.EvenStation.detourPiece at hm
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hm
      exact detour_rejects i
    · simp at hm
  | guide =>
    unfold Tile.Construction.Prefix.EvenRoute.seg
    apply spellMoves_rejects
    intro m hm
    unfold patchedGuidePiece at hm
    obtain ⟨⟨q,t⟩, ht, rfl⟩ := List.mem_map.mp hm
    unfold guidePiece at ht
    obtain ⟨i, hi, he⟩ := List.mem_map.mp ht
    cases he
    exact guide_noKey s b _ i
  | fork =>
    unfold Tile.Construction.Prefix.EvenRoute.seg
    apply spellMoves_rejects
    intro m hm
    have he := List.mem_singleton.mp hm
    subst m
    exact fork_noKey s b

theorem route_reader_or_rejects (s : State) (b : Bool)
    (m : PhysicalMove 3 String) (hm : m ∈ Tile.Construction.Prefix.EvenRoute.route s b) :
    (∃ r : Role, m.2 = spellTile (reader s b r)) ∨ RejectsQueries m.2 := by
  rw [Tile.Construction.Prefix.EvenRoute.route_eq] at hm
  simp only [List.mem_append] at hm
  rcases hm with (((((((hm | hm) | hm) | hm) | hm) | hm) | hm) | hm) | hm
  · simp only [Tile.Construction.Prefix.EvenRoute.seg,
      Tile.Construction.Prefix.EvenRoute.spellMoves, List.map_map] at hm
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hm
    exact Or.inl ⟨r,rfl⟩
  · exact Or.inr (nonreader_seg_rejects s b .store (by intro h; cases h) m hm)
  · exact Or.inr (nonreader_seg_rejects s b .double (by intro h; cases h) m hm)
  · exact Or.inr (nonreader_seg_rejects s b .ret (by intro h; cases h) m hm)
  · exact Or.inr (nonreader_seg_rejects s b .lo (by intro h; cases h) m hm)
  · exact Or.inr (nonreader_seg_rejects s b .marker (by intro h; cases h) m hm)
  · exact Or.inr (nonreader_seg_rejects s b .detour (by intro h; cases h) m hm)
  · exact Or.inr (nonreader_seg_rejects s b .guide (by intro h; cases h) m hm)
  · exact Or.inr (nonreader_seg_rejects s b .fork (by intro h; cases h) m hm)

theorem family_query_unique (s : State) (b : Bool) (k : Edge)
    (x : PhysicalTile 3 String)
    (hx : x ∈ Tile.Construction.Prefix.EvenStation.family.stock)
    (hf : x (out b k).opposite = some (evenSpell (readerQuery s b k))) :
    x = spellTile (reader s b (targetRole k)) := by
  obtain ⟨s',b',j,hj,he⟩ := (Tile.Construction.Prefix.EvenRoute.mem_family_iff x).mp hx
  have hm : (Tile.Construction.Prefix.EvenRoute.route s' b')[j] ∈
      Tile.Construction.Prefix.EvenRoute.route s' b' := List.getElem_mem hj
  have hf0 : ((Tile.Construction.Prefix.EvenRoute.route s' b')[j]).2 (out b k).opposite =
      some (evenSpell (readerQuery s b k)) := by
    rw [he]
    exact hf
  rcases route_reader_or_rejects s' b' _ hm with ⟨r,hr⟩ | hn
  · have hf1 : spellTile (reader s' b' r) (out b k).opposite =
        some (evenSpell (readerQuery s b k)) := by
      rw [← hr]
      exact hf0
    have htyped := (Tile.Construction.Prefix.EvenRoute.spell_face_iff
      (reader s' b' r) (out b k).opposite (readerQuery s b k)).mp hf1
    have ht := reader_typed_unique s s' b b' k r htyped
    exact he.symm.trans (hr.trans (congrArg spellTile ht))
  · exact False.elim (hn s b k (out b k).opposite hf0)

theorem reader_mem (s : State) (b : Bool) (r : Role) :
    spellTile (reader s b r) ∈ Tile.Construction.Prefix.EvenStation.family.stock := by
  have hr : r ∈ Tile.Construction.Prefix.EvenRoute.readerRoles := by
    cases r <;> simp [Tile.Construction.Prefix.EvenRoute.readerRoles]
  have hseg : (readerPos b r, spellTile (reader s b r)) ∈
      Tile.Construction.Prefix.EvenRoute.seg s b .reader := by
    simp only [Tile.Construction.Prefix.EvenRoute.seg,
      Tile.Construction.Prefix.EvenRoute.spellMoves, List.map_map]
    exact List.mem_map.mpr ⟨r,hr,rfl⟩
  have hroute : (readerPos b r, spellTile (reader s b r)) ∈
      Tile.Construction.Prefix.EvenRoute.route s b := by
    rw [Tile.Construction.Prefix.EvenRoute.route_split s b .reader]
    simp only [Tile.Construction.Prefix.EvenRoute.before, List.nil_append]
    exact List.mem_append_left _ hseg
  obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp hroute
  exact (Tile.Construction.Prefix.EvenRoute.mem_family_iff _).mpr
    ⟨s,b,j,hj,congrArg Prod.snd he⟩

/-- Equivalent explicit-Some form; the query/output identity is reader_output. -/
theorem reader_query_fibre (s : State) (b : Bool) (k : Edge) :
    Tile.Construction.Prefix.EvenStation.family.fibre (out b k).opposite
      (some (evenSpell (readerQuery s b k))) =
      {spellTile (reader s b (targetRole k))} := by
  classical
  ext x
  simp only [Tile.Construction.Family.Family.mem_fibre, Finset.mem_singleton]
  constructor
  · rintro ⟨hx,hf⟩
    exact family_query_unique s b k x hx hf
  · rintro rfl
    exact ⟨reader_mem s b (targetRole k), reader_input s b k⟩

end

end Tile.Construction.Prefix.EvenReaderRoute



end

-- source: Tile.Construction.Prefix.EvenReaderGeometry
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.EvenReaderGeometry

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Prefix.ReaderSchedule (Edge sourceRole targetRole ordinal out)

/-- Exact original reader entry at every one of its eight ordinals. -/
theorem reader_cell (s : State) (b : Bool) (i : Fin 8) :
    cell s b i.val =
      (readerPos b (readerRoles[i.val]),
        Tile.Construction.Prefix.EvenStation.spellTile
          (Tile.Construction.Prefix.EvenStation.reader s b (readerRoles[i.val]))) := by
  have bound : i.val < (seg s b .reader).length := by
    simpa only [seg, spellMoves, List.length_map, readerRoles, List.length_cons,
      List.length_nil] using i.isLt
  have entry := cell_seg s b .reader i.val bound
  simpa only [segStart, before, List.length_nil, Nat.zero_add, seg, spellMoves,
    List.getElem_map] using entry

theorem source_ordinal (k : Edge) : ordinal k < 8 := by cases k <;> decide

theorem next_ordinal (k : Edge) : ordinal k + 1 < 8 := by cases k <;> decide

/-- The source edge's current cell is the same full emitted reader move. -/
theorem reader_current (s : State) (b : Bool) (k : Edge) :
    cell s b (ordinal k) =
      (readerPos b (sourceRole k), Tile.Construction.Prefix.EvenStation.spellTile
        (Tile.Construction.Prefix.EvenStation.reader s b (sourceRole k))) := by
  have entry := reader_cell s b ⟨ordinal k, source_ordinal k⟩
  cases k <;> exact entry

/-- The next cell is the original chronological reader successor. -/
theorem reader_next (s : State) (b : Bool) (k : Edge) :
    cell s b (ordinal k + 1) =
      (readerPos b (targetRole k), Tile.Construction.Prefix.EvenStation.spellTile
        (Tile.Construction.Prefix.EvenStation.reader s b (targetRole k))) := by
  have entry := reader_cell s b ⟨ordinal k + 1, next_ordinal k⟩
  cases k <;> exact entry

/-- The reader's source positions step along the reader's own output faces. -/
theorem readerPos_step (b : Bool) (k : Edge) :
    nbr (readerPos b (sourceRole k)) (out b k) = readerPos b (targetRole k) := by
  cases k <;> cases b <;> decide

/-- Source constructor geometry, independent of semantic-state enumeration. -/
theorem reader_step (s : State) (b : Bool) (k : Edge) :
    nbr (cell s b (ordinal k)).1 (out b k) = (cell s b (ordinal k + 1)).1 := by
  rw [reader_current, reader_next]
  exact readerPos_step b k

/-- The interface's geometrically chosen output is the original source output. -/
theorem reader_outDir (s : State) (b : Bool) (k : Edge) :
    outDir s b (ordinal k) = out b k := outDir_eq (reader_step s b k)

/-- The chronological input is induced by the actual preceding reader edge. -/
theorem reader_inDir (s : State) (b : Bool) (k : Edge) :
    inDir s b (ordinal k) = readerInput b k := by
  cases k with
  | lu => rfl
  | ln =>
    change (outDir s b (ordinal .lu)).opposite = xm
    rw [reader_outDir]
    rfl
  | pb =>
    change (outDir s b (ordinal .ln)).opposite = xm
    rw [reader_outDir]
    rfl
  | bl =>
    change (outDir s b (ordinal .pb)).opposite = zp
    rw [reader_outDir]
    rfl
  | en =>
    change (outDir s b (ordinal .bl)).opposite = xm
    rw [reader_outDir]
    rfl
  | branch =>
    change (outDir s b (ordinal .en)).opposite = (if b then ym else yp)
    rw [reader_outDir]
    cases b <;> rfl
  | back =>
    change (outDir s b (ordinal .branch)).opposite = xp
    rw [reader_outDir]
    rfl

/-- Restoring the actual HEAD LU removes the artificial entry patch; every
nonblank face of an actual even reader was present in its original raw tile. -/
theorem reader_raw (s : State) (b : Bool) (r : Role) (d : Direction 3)
    (face : Tile.Construction.Prefix.EvenStation.reader s b r d ≠ none) :
    rawTile false s b r d ≠ none := by
  intro blank
  apply face
  by_cases head : s = .head <;> by_cases lu : r = .lu <;>
    simp_all [Tile.Construction.Prefix.EvenStation.reader, readerTile]

/-- The full spelled source move has exactly the designated support, retaining
EN's second read branch as the explicit exception. -/
theorem reader_support (s : State) (b : Bool) (k : Edge) :
    Support s b (ordinal k) := by
  intro d face
  rw [reader_current] at face
  have typed : Tile.Construction.Prefix.EvenStation.reader s b (sourceRole k) d ≠ none :=
    (spellTile_blank _ _).not.mp face
  have raw := reader_raw s b (sourceRole k) d typed
  rw [reader_inDir, reader_outDir]
  by_contra outside
  push Not at outside
  apply raw
  cases k <;> cases b <;>
    simp_all [sourceRole, ordinal, readerInput, out, enOther, rawTile]

end Tile.Construction.Prefix.EvenReaderGeometry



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

theorem startPort_key (s : State) (b : Bool) : saKey (startPort s b) = some (s,b) := by
  unfold startPort
  split_ifs <;> rfl

theorem startPort_spell (s : State) (b : Bool) :
    evenSpell (startPort s b) = labelSpell (startPort s b) := by
  unfold startPort
  split_ifs <;> rfl

theorem noSA_contra {t : PhysicalTile 3 Label} {e : Direction 3}
    (s : State) (b : Bool) (hn : (t e).bind saKey = none)
    (hf : t e = some (startPort s b)) : False := by
  rw [hf, Option.bind_some, startPort_key] at hn
  cases hn

theorem wrap_key (s : State) (t : PhysicalTile 3 Label) (e : Direction 3) :
    (wrapNative s t e).bind saKey = (t e).bind saKey := by
  unfold wrapNative
  split_ifs
  · cases h : t e <;> simp [h,saKey]
  · rfl

theorem wrap_noSA (s : State) (t : PhysicalTile 3 Label) (h : NoSA t) :
    NoSA (wrapNative s t) := by
  intro e
  rw [wrap_key]
  exact h e

theorem reader_xp_noSA (s : State) (b : Bool) (r : Role) :
    (reader s b r xp).bind saKey = none := by
  cases r <;> cases b <;> by_cases hh : s = .head <;>
    by_cases ht : hasTail s = true <;>
    simp_all [Tile.Construction.Prefix.EvenStation.reader,readerTile,rawTile,saKey,hh,ht,
      xp,xm,yp,ym,zp,zm]

theorem return_noSA (s : State) (b : Bool)
    (i : Fin (returnPoints false (step s b).1).length) :
    NoSA (shiftedReturnTile false s b i) := by
  intro e
  unfold shiftedReturnTile returnTile
  split_ifs <;> rfl

theorem nativeReturn_noSA (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : NoSA t) :
    NoSA (nativeReturnTile false s b q t) := by
  intro e
  unfold nativeReturnTile
  split_ifs <;> first | rfl | exact wrap_noSA s t h e

theorem shiftedReturn_noSA (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : (q,t) ∈ shiftedReturnPiece false s b) :
    NoSA (nativeReturnTile false s b q t) := by
  apply nativeReturn_noSA
  obtain ⟨i,hi,h⟩ := List.mem_flatMap.mp h
  dsimp only at h
  split_ifs at h <;>
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  · rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact return_noSA s b i
    · intro e
      simp only [returnBridge,tile2]
      split_ifs <;> rfl
  · rcases h with ⟨rfl,rfl⟩
    exact return_noSA s b i

theorem nativeLo_noSA (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : NoSA t) :
    NoSA (nativeLoTile false s b q t) := by
  intro e
  unfold nativeLoTile
  split_ifs <;> first | rfl | exact wrap_noSA s t h e

theorem shiftedLo_noSA (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : (q,t) ∈ shiftedLoTail false s b) :
    NoSA (nativeLoTile false s b q t) := by
  apply nativeLo_noSA
  simp only [shiftedLoTail, Bool.false_eq_true, if_false, evenLoTail,
    List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false,
    Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    intro e <;> simp only [tile2] <;> split_ifs <;> rfl

theorem double_noSA (s : State) (b : Bool) (i : Fin 28) : NoSA (doubleTile s b i) := by
  intro e
  unfold Tile.Construction.Prefix.EvenStation.doubleTile
  split_ifs <;> rfl

theorem marker_noSA (s : State) (i : Fin 90) :
    NoSA (Tile.Construction.Prefix.Tail.markerTile false s i) := by
  intro e
  unfold Tile.Construction.Prefix.Tail.markerTile Tile.Construction.Prefix.Tail.markerIncoming
    Tile.Construction.Prefix.Tail.markerOutgoing
  split_ifs <;> rfl

theorem marker_source_noSA (s : State) (q : Position 3) (t : PhysicalTile 3 Label)
    (h : (q,t) ∈ Tile.Construction.Prefix.Tail.markerPiece false s) : NoSA t := by
  obtain ⟨i,hi,he⟩ := List.mem_map.mp h
  have ht := congrArg Prod.snd he
  dsimp only at ht
  rw [← ht]
  exact marker_noSA s i

theorem guide_noSA (s : State) (b : Bool) (q : Position 3) (i : Fin 63) :
    NoSA (firstGuideTile false s b q (guideTile false (step s b).2 i)) := by
  intro e
  unfold firstGuideTile guideTile
  split_ifs <;> rfl

theorem guide_source_noSA (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : (q,t) ∈ patchedGuidePiece false s b) : NoSA t := by
  obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp h
  obtain ⟨i,hi,he0⟩ := List.mem_map.mp hm
  cases he0
  cases he
  exact guide_noSA s b _ i

theorem fork_noSA (s : State) (b : Bool) : NoSA (forkTile false s b) := by
  intro e
  unfold forkTile
  split_ifs <;> rfl

/-- Only the actual store summand can have SA on xp. -/
theorem native_cases (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (h : (q,t) ∈ native s b) :
    StoreOccurrence s b q t ∨ (t xp).bind saKey = none := by
  simp only [Tile.Construction.Prefix.EvenStation.native,List.mem_append,or_assoc] at h
  rcases h with hr | hs | hd | ht | hl
  · right
    obtain ⟨r,hr,he⟩ := List.mem_map.mp hr
    have he' := congrArg Prod.snd he
    dsimp only at he'
    rw [← he']
    exact reader_xp_noSA s b r
  · exact Or.inl (List.mem_map.mp hs)
  · right
    split_ifs at hd
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp hd
      have he' := congrArg Prod.snd he
      dsimp only at he'
      rw [← he']
      exact double_noSA s b i xp
    · simp at hd
  · right
    obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp ht
    cases he
    exact shiftedReturn_noSA s b q0 t0 hm xp
  · right
    obtain ⟨⟨q0,t0⟩,hm,he⟩ := List.mem_map.mp hl
    cases he
    exact shiftedLo_noSA s b q0 t0 hm xp

theorem rawStore_eq (s : State) (b : Bool) :
    rawStorePiece false s b = rawFront s b ++ rawRun s b ++ evenTerminal false s b := by
  simp [rawStorePiece,rawFront,rawRun,storeX,List.append_assoc]

theorem raw_sa_inverse (s s' : State) (b b' : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (hr : (q,t) ∈ rawStorePiece false s' b')
    (hk : (t xp).bind saKey = some (s,b)) :
    s'=s ∧ b'=b ∧ q=pos 0 (sourceStartY b) 0 ∧ t=startTile false s b := by
  rw [rawStore_eq] at hr
  simp only [List.mem_append,or_assoc] at hr
  rcases hr with hf | hn | ht
  · simp only [rawFront,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hf
    rcases hf with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · change some (s',b') = some (s,b) at hk
      have hs := congrArg Prod.fst (Option.some.inj hk)
      have hb := congrArg Prod.snd (Option.some.inj hk)
      dsimp only at hs hb
      subst s'; subst b'
      exact ⟨rfl,rfl,rfl,rfl⟩
    · simp [bridgeStartTile,tile2,saKey,xp,zm,zp] at hk
    · simp [northCornerTile,tile2,saKey,xp,zm,yp] at hk
  · obtain ⟨i,hi,he⟩ := List.mem_map.mp hn
    have he' := congrArg Prod.snd he
    dsimp only at he'
    rw [← he'] at hk
    simp [northRunTile,tile2,saKey,xp,ym,yp] at hk
  · simp only [evenTerminal,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at ht
    rcases ht with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      simp [tile2,saKey,xp,xm,ym,yp,zm,zp] at hk

theorem native_xp_key (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (v : State × Bool)
    (h : (nativeStoreTile false s b q t xp).bind saKey = some v) :
    (t xp).bind saKey = some v := by
  unfold nativeStoreTile at h
  split_ifs at h <;> first
    | (solve | simpa only [wrap_key] using h)
    | (solve | simp [saKey] at h)

theorem shifted_xp (s : State) (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label) :
    shiftedStoreTile false s b q t xp = t xp := by
  simp [shiftedStoreTile,xp,yp,ym]

theorem normal_start_unique (s s' : State) (b b' : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (hr : (q,t) ∈ rawStorePiece false s' b')
    (hk : (t xp).bind saKey = some (s,b)) :
    nativeStoreTile false s' b' (northShift (sourceStoreY (step s' b').1) q)
      (shiftedStoreTile false s' b' q t) = (startCell s b).2 := by
  obtain ⟨hs,hb,hq,ht⟩ := raw_sa_inverse s s' b b' q t hr hk
  subst s'; subst b'; subst q; subst t
  rfl

theorem store_start_unique (s s' : State) (b b' : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (hr : StoreOccurrence s' b' q t)
    (hf : t xp = some (startPort s b)) : t = (startCell s b).2 := by
  obtain ⟨⟨q1,t1⟩,hm,he⟩ := hr
  cases he
  have hk := congrArg (fun v : Option Label => v.bind saKey) hf
  simp only [Option.bind_some,startPort_key] at hk
  have hk1 := native_xp_key s' b' q1 t1 (s,b) hk
  obtain ⟨⟨q0,t0⟩,hraw,hmap⟩ := List.mem_flatMap.mp hm
  dsimp only at hmap
  split_ifs at hmap <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hmap
  · rcases hmap with hmap | hmap
    · cases hmap
      simp [storeBridge,tile2,xp,ym,yp] at hk1
    · cases hmap
      rw [shifted_xp] at hk1
      exact normal_start_unique s s' b b' q0 t0 hraw hk1
  · cases hmap
    rw [shifted_xp] at hk1
    exact normal_start_unique s s' b b' q0 t0 hraw hk1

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

theorem sa_ne_evenEdge (s : State) (b : Bool) (n : Nat) :
    labelSpell (startPort s b) ≠ backwriteEdge n := by
  intro he
  rw [evenEdge_spell] at he
  have hc := congrArg String.toList he
  rw [Tile.Construction.Family.OwnedSpellInjChars.labelSpell_eq,String.toList_ofList,
      String.toList_ofList] at hc
  have hk := congrArg Tile.Construction.Family.OwnedSpellInj.labelKey hc
  rw [Tile.Construction.Family.OwnedSpellInj.labelKey_eq,evenEdge_key] at hk
  cases ht : hasTail s <;> simp [startPort,ht,Tile.Construction.Family.OwnedSpellInj.labelIdx] at hk

theorem detour_noSA (s : State) (b : Bool) (i : Fin detour.length) (e : Direction 3) :
    detourTile i e ≠ some (evenSpell (startPort s b)) := by
  intro hf
  have h := detour_face i e (evenSpell (startPort s b)) hf
  rw [startPort_spell] at h
  rcases h with h | h | ⟨n,h⟩
  · exact labelSpell_ne_backwriteIn _ h
  · exact labelSpell_ne_backwriteResume _ h
  · exact sa_ne_evenEdge s b n h

/-- Inverse over the entire original source list, including detour and fork. -/
theorem station_start_unique (s s' : State) (b b' : Bool)
    (m : PhysicalMove 3 String)
    (hm : m ∈ Tile.Construction.Prefix.EvenStation.stationPiece s' b')
    (hf : m.2 xp = some (evenSpell (startPort s b))) :
    m.2 = spellTile (startCell s b).2 := by
  simp only [Tile.Construction.Prefix.EvenStation.stationPiece,List.mem_append,or_assoc] at hm
  rcases hm with hn | hd | hg
  · obtain ⟨⟨q,t⟩,hm,he⟩ := List.mem_map.mp hn
    cases he
    have ht := (spell_face_iff t xp (startPort s b)).mp hf
    rcases List.mem_append.mp hm with hn | hm
    · rcases native_cases s' b' q t hn with hs | hnone
      · exact congrArg spellTile (store_start_unique s s' b b' q t hs ht)
      · exact (noSA_contra s b hnone ht).elim
    · split_ifs at hm
      · exact (noSA_contra s b (marker_source_noSA (step s' b').2 q t hm xp) ht).elim
      · simp at hm
  · split_ifs at hd
    · obtain ⟨i,hi,he⟩ := List.mem_map.mp hd
      cases he
      exact (detour_noSA s b i xp hf).elim
    · simp at hd
  · obtain ⟨⟨q,t⟩,hm,he⟩ := List.mem_map.mp hg
    cases he
    have ht := (spell_face_iff t xp (startPort s b)).mp hf
    rcases List.mem_append.mp hm with hg | hf0
    · exact (noSA_contra s b (guide_source_noSA s' b' q t hg xp) ht).elim
    · have he := congrArg Prod.snd (List.mem_singleton.mp hf0)
      dsimp only at he
      rw [he] at ht
      exact (noSA_contra s b (fork_noSA s' b' xp) ht).elim

theorem family_start_unique (s : State) (b : Bool) (t : PhysicalTile 3 String)
    (ht : t ∈ family.stock) (hf : t xp = some (evenSpell (startPort s b))) :
    t = spellTile (startCell s b).2 := by
  obtain ⟨s',b',j,hj,rfl⟩ := (mem_family_iff t).mp ht
  exact station_start_unique s s' b b' _ (List.getElem_mem hj) hf

theorem start_below (b w : Bool) : sourceStartY b < sourceStoreY w := by
  cases b <;> cases w <;> decide

theorem start_ne_shift_site (b : Bool) (z : Int) :
    pos 0 (sourceStartY b) 0 ≠ pos (storeX false) z 2 := by
  intro h
  have hz := congrArg (fun q : Position 3 => q 2) h
  change (0 : Int) = 2 at hz
  omega

theorem startCell_position (s : State) (b : Bool) :
    (startCell s b).1 = pos 0 (sourceStartY b) 0 := by
  change pos 0 (sourceStartY b +
    if sourceStoreY (step s b).1 ≤ sourceStartY b then 1 else 0) 0 = _
  simp only [if_neg (not_le_of_gt (start_below b (step s b).1)), add_zero]

theorem rawStore_prefix (s : State) (b : Bool) :
    ∃ rest, rawStorePiece false s b =
      (pos 0 (sourceStartY b) 0, startTile false s b) :: rest := by
  refine ⟨[(pos 0 (sourceStartY b) 1, bridgeStartTile false s b),
    (pos 0 (sourceStartY b) 2, northCornerTile false s b)] ++
      rawRun s b ++ evenTerminal false s b, ?_⟩
  exact rawStore_eq s b

theorem store_prefix (s : State) (b : Bool) :
    ∃ rest, seg s b .store =
      ((startCell s b).1, spellTile (startCell s b).2) :: rest := by
  obtain ⟨rawRest, hr⟩ := rawStore_prefix s b
  have shifted_prefix : ∃ rest, shiftedStorePiece false s b =
      (northShift (sourceStoreY (step s b).1) (pos 0 (sourceStartY b) 0),
        shiftedStoreTile false s b (pos 0 (sourceStartY b) 0)
          (startTile false s b)) :: rest := by
    dsimp only [shiftedStorePiece]
    rw [hr, List.flatMap_cons]
    dsimp only
    rw [if_neg (start_ne_shift_site b (sourceStoreY (step s b).1))]
    exact ⟨_, rfl⟩
  obtain ⟨rest, hrest⟩ := shifted_prefix
  refine ⟨spellMoves (rest.map (fun (q, t) =>
    (q, nativeStoreTile false s b q t))), ?_⟩
  simp only [seg, spellMoves, hrest, List.map_cons, startCell]

theorem store_nonempty (s : State) (b : Bool) :
    0 < (seg s b .store).length := by
  obtain ⟨rest, hr⟩ := store_prefix s b
  rw [hr]
  exact Nat.zero_lt_succ _

theorem store_start_index (s : State) (b : Bool) :
    segStart s b .store = 8 := by
  simp [segStart, before, seg, spellMoves, readerRoles]

theorem store_cell (s : State) (b : Bool) :
    cell s b 8 = ((startCell s b).1, spellTile (startCell s b).2) := by
  obtain ⟨rest, hr⟩ := store_prefix s b
  have h := cell_seg s b .store 0 (store_nonempty s b)
  rw [store_start_index, Nat.add_zero] at h
  simpa only [hr, List.getElem_cons_zero] using h

theorem branchLow_cell (s : State) (b : Bool) :
    cell s b 7 = (readerPos b .branchLow,
      spellTile (reader s b .branchLow)) :=
  Tile.Construction.Prefix.EvenReaderGeometry.reader_next s b .back

theorem branchLow_output (s : State) (b : Bool) :
    reader s b .branchLow xm = some (startPort s b) := by
  cases b <;> cases ht : hasTail s <;>
    simp [Tile.Construction.Prefix.EvenStation.reader, readerTile, rawTile,
      startPort, ht, xm, xp, ym, yp, zm, zp]

/-- The low branch cell steps west onto the store start, for either read bit. -/
theorem branchLow_pos_step (b : Bool) :
    nbr (readerPos b .branchLow) xm = pos 0 (sourceStartY b) 0 := by
  cases b <;> decide

theorem branchLow_step (s : State) (b : Bool) :
    nbr (cell s b 7).1 xm = (cell s b 8).1 := by
  rw [branchLow_cell, store_cell, startCell_position]
  exact branchLow_pos_step b

theorem branchLow_outDir (s : State) (b : Bool) :
    outDir s b 7 = xm := outDir_eq (branchLow_step s b)

theorem branchLow_inDir (s : State) (b : Bool) :
    inDir s b 7 = (if b then ym else yp) := by
  change (outDir s b (Tile.Construction.Prefix.ReaderSchedule.ordinal .back)).opposite = _
  rw [Tile.Construction.Prefix.EvenReaderGeometry.reader_outDir]
  cases b <;> rfl

theorem branchLow_Support (s : State) (b : Bool) :
    Support s b 7 := by
  intro d face
  rw [branchLow_cell] at face
  have typed : reader s b .branchLow d ≠ none :=
    (spellTile_blank _ _).not.mp face
  have raw := Tile.Construction.Prefix.EvenReaderGeometry.reader_raw s b .branchLow d typed
  rw [branchLow_inDir, branchLow_outDir]
  by_cases hi : d = (if b then ym else yp)
  · exact Or.inl hi
  by_cases ho : d = xm
  · exact Or.inr (Or.inl ho)
  exfalso
  apply raw
  simp only [rawTile, if_neg hi, if_neg ho]

end Tile.Construction.Prefix.EvenStoreStart



end

-- source: Tile.Construction.Prefix.EvenReaderContact
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.EvenReaderContact

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.EvenStation (reader spellTile evenSpell)

open Tile.Construction.Prefix.ReaderSchedule (Edge sourceRole targetRole ordinal out)

open Tile.Construction.Prefix.EvenReaderRoute

open Tile.Construction.Prefix.EvenReaderGeometry

open Tile.Construction.Family.OwnedFrame (turnJ turnJ_opp tile_face)

open Tile.Construction.Family.ProbeTailOwnStrings (HeadIn Sep not_headIn_of_sep)

open Tile.Construction.Prefix.EvenStationHeads (EvenNs doneE)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

/-- Every internal reader query is in the even station namespace. -/
theorem query_evenNs (s : State) (b : Bool) (k : Edge) :
    EvenNs (evenSpell (readerQuery s b k)) := by
  rcases Tile.Construction.Prefix.EvenStationHeads.station_label _ (reader_mem s b (sourceRole k))
    (out b k) _ (reader_output s b k) with ⟨n, h⟩ | h
  · have typed : readerQuery s b k = .north (.lo false .head n) :=
      Tile.Construction.Prefix.EvenRoute.evenSpell_injective h
    cases tail : hasTail s <;> cases k <;>
      simp [readerQuery, readerPort, tail] at typed
  · exact h

/-- No internal reader output is the terminal fork's reset namespace. -/
theorem query_not_done (s : State) (b : Bool) (k : Edge) :
    ¬ HeadIn [doneE] (evenSpell (readerQuery s b k)) := by
  rcases readerQuery_prefix s b k with ⟨suffix, h⟩ | ⟨suffix, h⟩
  · rw [h]
    exact not_headIn_of_sep (by dsimp only [doneE]; decide)
  · rw [h]
    exact not_headIn_of_sep (by dsimp only [doneE]; decide)

/-- The ordinary HEAD's LN0 alternative cannot receive an internal reader output
on the queried opposite face. The only geometric candidate emits Q, not LN0. -/
theorem query_not_head (s : State) (b : Bool) (k : Edge)
    (hd : (out b k).opposite = xp)
    (hl : evenSpell (readerQuery s b k) = Tile.Construction.Orientation.Heads.outputLabel false) :
    False := by
  have hk : k = .branch := by
    cases k <;> cases b <;> first
      | rfl
      | exact absurd hd (by decide)
  subst k
  have typed : readerQuery s b .branch = .north (.ln false .head 0) :=
    Tile.Construction.Prefix.EvenRoute.evenSpell_injective hl
  cases tail : hasTail s <;> simp [readerQuery, readerPort, tail] at typed

/-- The whole repaired stock has exactly the actual next reader as the receiver
of an internal reader output, in the same installed frame. -/
theorem output_receiver (turn : Fin 4) (s : State) (b : Bool) (k : Edge)
    (u : PhysicalTile 3 String)
        (hu : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (hf : u (turnJ turn (out b k)).opposite =
      some (Tile.Construction.Frames.Frozen.label turn (evenSpell (readerQuery s b k)))) :
    u = frameReader turn s b (targetRole k) := by
  have hf' : u (turnJ turn (out b k).opposite) =
      some (Tile.Construction.Frames.Frozen.label turn (evenSpell (readerQuery s b k))) := by
    simpa only [turnJ_opp] using hf
  rcases Tile.Construction.Prefix.EvenStationOwnership.star_owned turn _
    (reader_mem s b (sourceRole k)) (out b k) _ (reader_output s b k)
    (query_evenNs s b k) (out b k).opposite u hu hf' with
    ⟨y, hy, he⟩ | ⟨hdone, _⟩ | ⟨_, hd, hl⟩
  · rw [reader_query_fibre, Finset.mem_singleton] at hy
    exact he.trans (congrArg (Tile.Construction.Frames.Frozen.tile turn) hy)
  · exact (query_not_done s b k hdone).elim
  · have hd' : (out b k).opposite = xp := (turnJ turn).injective hd
    exact (query_not_head s b k hd' hl).elim

theorem output_contact (turn : Fin 4) (s : State) (b : Bool) (k : Edge)
    (u : PhysicalTile 3 String)
        (hu : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (hp : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
      (frameReader turn s b (sourceRole k)) u (turnJ turn (out b k))) :
    u = frameReader turn s b (targetRole k) := by
  obtain ⟨l, hs, hf⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _ _ hp
  have source : frameReader turn s b (sourceRole k) (turnJ turn (out b k)) =
      some (Tile.Construction.Frames.Frozen.label turn (evenSpell (readerQuery s b k))) := by
    rw [frameReader, tile_face, reader_output]
    rfl
  have eq := Option.some.inj (hs.symm.trans source)
  apply output_receiver turn s b k u hu
  exact hf.trans (congrArg some eq)

/-- EN's complete original tile is independent of the selected read bit. -/
theorem en_bit_independent (s : State) (b : Bool) :
    reader s b .en = reader s (!b) .en := by
  funext d
  simp [Tile.Construction.Prefix.EvenStation.reader, readerTile, rawTile]

theorem child_input (s : State) (b : Bool) (k : Edge) :
    Tile.Construction.Prefix.EvenRoute.inDir s b (ordinal k + 1) = (out b k).opposite := by
  change (Tile.Construction.Prefix.EvenRoute.outDir s b (ordinal k)).opposite = _
  rw [reader_outDir]

/-- Actual whole-U* outgoing contact of each original internal even reader.
The two children retain the exact original chronological input, and the
alternate-bit child is permitted only at EN. No receiver premise is carried. -/
theorem positive_contact (turn : Fin 4) (s : State) (b : Bool) (k : Edge)
    (u : PhysicalTile 3 String) (e : Direction 3)
    (hu : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (hp : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
      (frameReader turn s b (sourceRole k)) u e) :
    e = turnJ turn (Tile.Construction.Prefix.EvenRoute.inDir s b (ordinal k)) ∨
    (u = Tile.Construction.Frames.Frozen.tile turn (Tile.Construction.Prefix.EvenRoute.cell s b
        (ordinal k + 1)).2 ∧
      e.opposite = turnJ turn (Tile.Construction.Prefix.EvenRoute.inDir s b (ordinal k + 1))) ∨
    (k = .en ∧
      u = Tile.Construction.Frames.Frozen.tile turn (Tile.Construction.Prefix.EvenRoute.cell s (!b)
          (ordinal k + 1)).2 ∧
      e.opposite = turnJ turn (Tile.Construction.Prefix.EvenRoute.inDir s (!b)
          (ordinal k + 1))) := by
  obtain ⟨d, rfl⟩ : ∃ d, e = turnJ turn d :=
    ⟨(turnJ turn).symm e, by simp⟩
  obtain ⟨l, hs, _⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _ _ hp
  have raw : spellTile (reader s b (sourceRole k)) d ≠ none := by
    intro hn
    rw [frameReader, tile_face, hn] at hs
    cases hs
  have face : (Tile.Construction.Prefix.EvenRoute.cell s b (ordinal k)).2 d ≠ none := by
    rw [reader_current]
    exact raw
  rcases reader_support s b k d face with hi | ho | ⟨hk, hd⟩
  · exact Or.inl (congrArg (turnJ turn) hi)
  · rw [reader_outDir] at ho
    subst d
    right; left
    constructor
    · rw [reader_next]
      exact output_contact turn s b k u hu hp
    · rw [child_input, turnJ_opp]
  · have ke : k = .en := by cases k <;> simp_all [ordinal]
    subst k
    have alternate : d = out (!b) .en := by cases b <;> exact hd
    rw [alternate] at hp ⊢
    have same : frameReader turn s b (sourceRole .en) =
        frameReader turn s (!b) (sourceRole .en) :=
      congrArg (fun t => Tile.Construction.Frames.Frozen.tile turn (spellTile t))
          (en_bit_independent s b)
    rw [same] at hp
    right; right
    refine ⟨rfl, ?_, ?_⟩
    · rw [reader_next]
      exact output_contact turn s (!b) .en u hu hp
    · rw [child_input, turnJ_opp]

end Tile.Construction.Prefix.EvenReaderContact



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

end Tile.Construction.Prefix.EvenStoreReceivers.NativeFibre

namespace Tile.Construction.Prefix.EvenStoreReceivers

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.EvenStation (spellTile evenSpell)

open Tile.Construction.Prefix.EvenRoute Tile.Construction.Prefix.EvenStoreReceivers.NativeGeometry

open Tile.Construction.Prefix.EvenStoreReceivers.NativeFibre

open Tile.Construction.Prefix.Spelling

open Tile.Construction.Family.OwnedFrame (turnJ turnJ_opp tile_face)

open Tile.Construction.Family.ProbeTailOwnStrings (HeadIn Sep not_headIn_of_sep)

open Tile.Construction.Prefix.EvenStationHeads (EvenNs doneE)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

/-- Prefix propagation through a right append (no string evaluation). -/
theorem pre_app {p s : String} (x : String) : (∃ r, s = p ++ r) → ∃ r, s ++ x = p ++ r
  | ⟨r, hr⟩ => ⟨r ++ x, by subst hr; exact String.append_assoc⟩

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

-- source: Tile.Construction.Prefix.EvenReaderReceivers
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.EvenReaderReceivers

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.EvenStation (reader spellTile evenSpell)

open Tile.Construction.Prefix.ReaderSchedule (Edge sourceRole targetRole ordinal out)

open Tile.Construction.Prefix.EvenRoute Tile.Construction.Prefix.EvenReaderRoute

open Tile.Construction.Prefix.EvenReaderGeometry

open Tile.Construction.Prefix.EvenStoreStart (saKey startPort startPort_key startPort_spell branchLow_output family_start_unique store_cell branchLow_cell branchLow_outDir branchLow_Support)

open Tile.Construction.Prefix.Spelling (northPortSpell)

open Tile.Construction.Family.OwnedFrame (turnJ turnJ_opp tile_face)

open Tile.Construction.Family.ProbeTailOwnStrings (HeadIn Sep not_headIn_of_sep)

open Tile.Construction.Prefix.EvenStationHeads (EvenNs doneE)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

theorem branchLow_spelled_output (s : State) (b : Bool) :
    spellTile (reader s b .branchLow) xm = some (evenSpell (startPort s b)) :=
  (spell_face_iff _ _ _).mpr (branchLow_output s b)

theorem startPort_evenNs (s : State) (b : Bool) :
    EvenNs (evenSpell (startPort s b)) := by
  rcases Tile.Construction.Prefix.EvenStationHeads.station_label _
    (reader_mem s b .branchLow) xm _ (branchLow_spelled_output s b)
    with ⟨n, he⟩ | hns
  · have typed : startPort s b = .north (.lo false .head n) :=
      evenSpell_injective he
    have hk := congrArg saKey typed
    rw [startPort_key] at hk
    cases hk
  · exact hns

/-- Only a literal-prefix certificate is decided. No dynamic String is simplified. -/
theorem startPort_prefix (s : State) (b : Bool) :
    (∃ suffix, evenSpell (startPort s b) = "c43-r1-north[" ++ suffix) ∨
    (∃ suffix, evenSpell (startPort s b) = "z9-down[z9-down[" ++ suffix) := by
  rw [startPort_spell]
  unfold startPort
  split_ifs
  · exact Or.inr ⟨northPortSpell (.sa false s b) ++ "]]", String.append_assoc⟩
  · exact Or.inl (Tile.Construction.Prefix.EvenStoreReceivers.north_prefix (.sa false s b))

theorem startPort_not_done (s : State) (b : Bool) :
    ¬ HeadIn [doneE] (evenSpell (startPort s b)) := by
  rcases startPort_prefix s b with ⟨suffix, he⟩ | ⟨suffix, he⟩
  all_goals rw [he]
  all_goals exact not_headIn_of_sep (by dsimp only [doneE]; decide)

/-- The ordinary HEAD candidate has the correct xp face but the wrong label.
An SA key survives the actual tail wrapper; LN0 has no SA key. -/
theorem startPort_not_head (s : State) (b : Bool) :
    evenSpell (startPort s b) ≠ Tile.Construction.Orientation.Heads.outputLabel false := by
  intro he
  have typed : startPort s b = .north (.ln false .head 0) :=
    evenSpell_injective he
  have hk := congrArg saKey typed
  rw [startPort_key] at hk
  cases hk

/-- Whole-star receiver of the original branchLow SA face. -/
theorem branchLow_output_receiver (turn : Fin 4) (s : State) (b : Bool)
    (u : PhysicalTile 3 String)
    (hu : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (hf : u (turnJ turn xm).opposite =
      some (Tile.Construction.Frames.Frozen.label turn (evenSpell (startPort s b)))) :
    u = Tile.Construction.Frames.Frozen.tile turn (cell s b 8).2 := by
  have hf' : u (turnJ turn xm.opposite) =
      some (Tile.Construction.Frames.Frozen.label turn (evenSpell (startPort s b))) := by
    simpa only [turnJ_opp] using hf
  rcases Tile.Construction.Prefix.EvenStationOwnership.star_owned turn _
    (reader_mem s b .branchLow) xm _ (branchLow_spelled_output s b)
    (startPort_evenNs s b) xp u hu hf' with
    ⟨y, hy, he⟩ | ⟨hdone, _⟩ | ⟨_, _, hhead⟩
  · obtain ⟨hm, hyf⟩ := Tile.Construction.Family.Family.mem_fibre.mp hy
    rw [store_cell]
    exact he.trans (congrArg (Tile.Construction.Frames.Frozen.tile turn)
      (family_start_unique s b y hm hyf))
  · exact (startPort_not_done s b hdone).elim
  · exact (startPort_not_head s b hhead).elim

/-- Every positive whole-star contact of occurrence 7 is its original input
or its exact original STORE successor, on that successor's original input. -/
theorem branchLow_positive_contact (turn : Fin 4) (s : State) (b : Bool)
    (u : PhysicalTile 3 String) (e : Direction 3)
    (hu : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (hp : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
      (Tile.Construction.Frames.Frozen.tile turn (cell s b 7).2) u e) :
    e = turnJ turn (inDir s b 7) ∨
    (u = Tile.Construction.Frames.Frozen.tile turn (cell s b 8).2 ∧
      e.opposite = turnJ turn (inDir s b 8)) := by
  obtain ⟨d, rfl⟩ : ∃ d, e = turnJ turn d :=
    ⟨(turnJ turn).symm e, by simp⟩
  obtain ⟨l, hs, hf⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _ _ hp
  have face : (cell s b 7).2 d ≠ none := by
    intro hn
    rw [tile_face, hn] at hs
    cases hs
  rcases branchLow_Support s b d face with hi | ho | ⟨hbad, _⟩
  · exact Or.inl (congrArg (turnJ turn) hi)
  · rw [branchLow_outDir] at ho
    subst d
    have source : Tile.Construction.Frames.Frozen.tile turn (cell s b 7).2 (turnJ turn xm) =
        some (Tile.Construction.Frames.Frozen.label turn (evenSpell (startPort s b))) := by
      rw [tile_face, branchLow_cell]
      change (spellTile (reader s b .branchLow) xm).map (Tile.Construction.Frames.Frozen.label
          turn) = _
      exact congrArg (Option.map (Tile.Construction.Frames.Frozen.label turn))
        (branchLow_spelled_output s b)
    have labelEq := Option.some.inj (hs.symm.trans source)
    refine Or.inr ⟨branchLow_output_receiver turn s b u hu
      (hf.trans (congrArg some labelEq)), ?_⟩
    change (turnJ turn xm).opposite = turnJ turn (outDir s b 7).opposite
    rw [branchLow_outDir, turnJ_opp]
  · omega

/-- The reader is the unchanged eight-cell prefix of the original source. -/
theorem reader_length (s : State) (b : Bool) :
    (seg s b .reader).length = 8 := by
  simp only [seg, spellMoves, List.length_map, readerRoles,
    List.length_cons, List.length_nil]

theorem reader_start_index (s : State) (b : Bool) :
    segStart s b .reader = 0 := by
  simp only [segStart, before, List.length_nil]

theorem internal_edge_of_ordinal (i : Nat) (hi : i < 7) :
    ∃ k : Edge, ordinal k = i := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
  rcases h with h | h | h | h | h | h | h
  · exact ⟨.lu, h.symm⟩
  · exact ⟨.ln, h.symm⟩
  · exact ⟨.pb, h.symm⟩
  · exact ⟨.bl, h.symm⟩
  · exact ⟨.en, h.symm⟩
  · exact ⟨.branch, h.symm⟩
  · exact ⟨.back, h.symm⟩

/-- Full positive-contact classification, retaining EN's other output bit.
The source and both possible receivers are the original full physical tiles. -/
theorem reader_positive_contact_cases
    (turn : Fin 4) (s : State) (b : Bool) (i : Nat)
    (hi : i < (seg s b .reader).length)
    (u : PhysicalTile 3 String) (e : Direction 3)
    (hu : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (hp : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
      (Tile.Construction.Frames.Frozen.tile turn (cell s b (segStart s b .reader + i)).2) u e) :
    e = turnJ turn (inDir s b (segStart s b .reader + i)) ∨
    (u = Tile.Construction.Frames.Frozen.tile turn (cell s b (segStart s b .reader + i + 1)).2 ∧
      e.opposite = turnJ turn (inDir s b (segStart s b .reader + i + 1))) ∨
    (i = 4 ∧
      u = Tile.Construction.Frames.Frozen.tile turn (cell s (!b)
          (segStart s (!b) .reader + i + 1)).2 ∧
      e.opposite = turnJ turn (inDir s (!b) (segStart s (!b) .reader + i + 1))) := by
  rw [reader_length] at hi
  simp only [reader_start_index, Nat.zero_add] at hp ⊢
  by_cases hinternal : i < 7
  · obtain ⟨k, hk⟩ := internal_edge_of_ordinal i hinternal
    rw [← hk] at hp ⊢
    rw [reader_current] at hp
    have hp' : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
        (Tile.Construction.Prefix.EvenReaderContact.frameReader turn s b (sourceRole k)) u e := hp
    rcases Tile.Construction.Prefix.EvenReaderContact.positive_contact turn s b k u e hu hp' with
      hin | hnext | ⟨hken, halt⟩
    · exact Or.inl hin
    · exact Or.inr (Or.inl hnext)
    · subst k
      exact Or.inr (Or.inr ⟨rfl, halt⟩)
  · have he : i = 7 := by omega
    subst i
    rcases branchLow_positive_contact turn s b u e hu hp with hin | hnext
    · exact Or.inl hin
    · exact Or.inr (Or.inl hnext)

/-- STORE-shaped input-or-exact-child contract with the actual output bit
recorded explicitly. A different bit is possible only at original EN index 4. -/
theorem reader_positive_contact_proof
    (turn : Fin 4) (s : State) (b : Bool) (i : Nat)
    (hi : i < (seg s b .reader).length)
    (u : PhysicalTile 3 String) (e : Direction 3)
    (hu : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (hp : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
      (Tile.Construction.Frames.Frozen.tile turn (cell s b (segStart s b .reader + i)).2) u e) :
    e = turnJ turn (inDir s b (segStart s b .reader + i)) ∨
    ∃ outputBit : Bool, (outputBit = b ∨ i = 4) ∧
      u = Tile.Construction.Frames.Frozen.tile turn
        (cell s outputBit (segStart s outputBit .reader + i + 1)).2 ∧
      e.opposite = turnJ turn
        (inDir s outputBit (segStart s outputBit .reader + i + 1)) := by
  rcases reader_positive_contact_cases turn s b i hi u e hu hp with
    hin | hnext | ⟨hen, halt⟩
  · exact Or.inl hin
  · exact Or.inr ⟨b, Or.inl rfl, hnext⟩
  · exact Or.inr ⟨!b, Or.inr hen, halt⟩

end Tile.Construction.Prefix.EvenReaderReceivers



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Prefix in
open Tile.Construction.Prefix.EvenReaderReceivers in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Prefix.State in
open Tile.Construction.Prefix.Transition in
open Tile.Construction.Prefix.PrefixStructuralReader in
open Tile.Construction.Prefix.EvenStation (reader spellTile evenSpell) in
open Tile.Construction.Prefix.ReaderSchedule (Edge sourceRole targetRole ordinal out) in
open Tile.Construction.Prefix.EvenRoute in
open Tile.Construction.Prefix.EvenReaderGeometry in
open Tile.Construction.Prefix.EvenStoreStart (saKey startPort) in
open Tile.Construction.Prefix.Spelling (northPortSpell) in
open Tile.Construction.Family.OwnedFrame (turnJ) in
open Tile.Construction.Family.ProbeTailOwnStrings (HeadIn Sep) in
open Tile.Construction.Prefix.EvenStationHeads (EvenNs doneE) in
theorem solution :
    ∀ (turn : Fin 4) (s : State) (b : Bool) (i : Nat)
    (hi : i < (seg s b .reader).length)
    (u : PhysicalTile 3 String) (e : Direction 3)
    (hu : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (hp : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
      (Tile.Construction.Frames.Frozen.tile turn (cell s b (segStart s b .reader + i)).2) u e),
    e = turnJ turn (inDir s b (segStart s b .reader + i)) ∨
    ∃ outputBit : Bool, (outputBit = b ∨ i = 4) ∧
      u = Tile.Construction.Frames.Frozen.tile turn
        (cell s outputBit (segStart s outputBit .reader + i + 1)).2 ∧
      e.opposite = turnJ turn
        (inDir s outputBit (segStart s outputBit .reader + i + 1)) :=
  @Tile.Construction.Prefix.EvenReaderReceivers.reader_positive_contact_proof
end
