-- Prove2me | solution 1 for Tile.Construction.Head.OwnershipOdd.owned_z10b
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-27T21:15:22.179985+00:00
-- url     : https://prove2.me/submissions/7cae2787-48be-42ca-a366-7cee6d4407ce

import Definitions.hex_89.hex_1d.Def_Tile_Construction_Head_EvenOutRegistration_grp
import Theorems.hex_a1.hex_6e.Thm_Tile_Construction_FrameZero_ReaderDrop_old_fibre_empty_of_disjoint
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Infix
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
import Init.Data.Repr
import Init.Data.String.Bootstrap
import Init.Data.String.Defs
import Init.Prelude
import Lean
import Mathlib.Tactic
import Init.Core
import Init.Data.ByteArray.Basic
import Init.Data.ByteArray.Bootstrap
import Init.Data.Char.Basic
import Init.Data.Fin.Basic
import Init.Data.Fin.Fold
import Init.Data.Function
import Init.Data.List.Attach
import Init.Data.List.Basic
import Init.Data.List.FinRange
import Init.Data.List.OfFn
import Init.Data.List.Perm
import Init.Data.List.Sublist
import Init.Data.Nat.Bitwise.Basic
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
import Init.Data.Zero
import Init.GetElem
import Init.PropLemmas
import Init.WF
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.List.Defs
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Dedup
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Multiset.FinsetOps
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Multiset.Range
import Mathlib.Data.Multiset.Sum
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Data.SProd
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Function.Defs
import Mathlib.Computability.Primrec.List
import Std.Data.String.ToNat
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
import Init.Data.Cast
import Init.Data.Fin.Lemmas
import Init.Data.Int.Basic
import Init.Data.Int.DivMod.Basic
import Init.Data.Iterators.Basic
import Init.Data.Iterators.Consumers.Collect
import Init.Data.Iterators.Consumers.Loop
import Init.Data.Iterators.Consumers.Monadic.Collect
import Init.Data.Iterators.Consumers.Monadic.Loop
import Init.Data.Iterators.Lemmas.Consumers.Loop
import Init.Data.List.BasicAux
import Init.Data.List.Lemmas
import Init.Data.List.Sort.Basic
import Init.Data.List.Zip
import Init.Data.Nat.Basic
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
import Init.Ext
import Init.Omega.Coeffs
import Init.Omega.Constraint
import Init.Omega.IntList
import Init.Omega.LinearCombo
import Init.SizeOf
import Init.System.IO
import Init.Tactics
import Init.Util
import Init.WFExtrinsicFix
import Lean.Elab.DocString.Builtin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Fin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Int
import Mathlib
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.EuclideanDomain.Defs
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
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
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Init
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.Int.SuccPred
import Mathlib.Data.List.Chain
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Monad
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sort
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Multiset.Pi
import Mathlib.Data.Multiset.Sort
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
import Mathlib.Data.Set.BooleanAlgebra
import Mathlib.Data.Set.CoeSort
import Mathlib.Data.Set.Operations
import Mathlib.Data.String.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Logic.Basic
import Mathlib.Logic.ExistsUnique
import Mathlib.Logic.Function.Basic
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
import Lean.Elab.Tactic
import Init.Data.Nat.ToString
import Init.Data.Option.Lemmas
import Lean.Elab.Tactic.Omega
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Tactic.Tauto

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Family.OwnedSplit (macro-body dependencies)
section

namespace Tile.Construction.Family.OwnedSplit

theorem toString_zero : toString (0 : Nat) = "0" := rfl

theorem toString_one : toString (1 : Nat) = "1" := rfl

end Tile.Construction.Family.OwnedSplit

end

-- source: Tile.Construction.Prefix.NorthStationHeads
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.NorthStationHeads

/-- The character list of a head of `H` is in `HL`. -/
theorem mem_of_map {H : List String} {HL : List (List Char)} (hH : H.map String.toList = HL)
    {s : String} (hs : s ∈ H) : s.toList ∈ HL := by
  rw [← hH]
  exact List.mem_map.mpr ⟨s, hs, rfl⟩

/-- A label under a head of the string list `H` (the unfolded
`Tile.Construction.Family.OwnedCore.HeadIn H ℓ`) is under a character list of `HL`. -/
theorem headInL_of_mem {H : List String} {HL : List (List Char)}
    (hH : H.map String.toList = HL) {ℓ : String} (h : ∃ s ∈ H, s.toList <+: ℓ.toList) :
    HeadInL HL ℓ := by
  obtain ⟨s, hs, hp⟩ := h
  exact ⟨s.toList, mem_of_map hH hs, hp⟩

/-- A stem prefix-incomparable with every character list of `HL` is prefix-incomparable with
every head of `H` (the unfolded `Tile.Construction.Family.OwnedCore.Sep p H`). -/
theorem sep_of_charSep {H : List String} {HL : List (List Char)}
    (hH : H.map String.toList = HL) {p : String}
    (h : ∀ c ∈ HL, ¬ p.toList <+: c ∧ ¬ c <+: p.toList) :
    ∀ s ∈ H, ¬ p.toList <+: s.toList ∧ ¬ s.toList <+: p.toList :=
  fun _ hs => h _ (mem_of_map hH hs)

/-- The strings of character lists have those character lists. -/
theorem map_toList_ofList : ∀ L : List (List Char), (L.map String.ofList).map String.toList = L
  | [] => rfl
  | c :: L => by rw [List.map_cons, List.map_cons, String.toList_ofList, map_toList_ofList L]

/-- Two string lists with the same character lists are equal. -/
theorem eq_of_map_toList {H H' : List String} {HL : List (List Char)}
    (hH : H.map String.toList = HL) (hH' : H'.map String.toList = HL) : H = H' :=
  List.map_injective_iff.mpr (fun _ _ h => String.toList_injective h)
    (hH.trans hH'.symm)

end Tile.Construction.Prefix.NorthStationHeads



end

-- source: Tile.Construction.Family.Inventory
section

set_option autoImplicit false

namespace Tile.Construction.Family

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

attribute [instance] Tile.Construction.Family.Family.fintype

namespace Family

variable {Label : Type} [DecidableEq Label]

theorem gen_mem_stock (F : Family Label) (i : F.Index) : F.gen i ∈ F.stock :=
  mem_stock.2 ⟨i, rfl⟩

theorem mem_fibre {F : Family Label} {e : Direction 3} {p : GluePort Label}
    {t : PhysicalTile 3 Label} :
    t ∈ F.fibre e p ↔ t ∈ F.stock ∧ t e = p :=
  Finset.mem_filter

set_option backward.isDefEq.respectTransparency false in
theorem stock_ofFinset (T : Finset (PhysicalTile 3 Label)) : (ofFinset T).stock = T := by
  ext t
  simp only [stock, ofFinset, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨s, hs⟩ => hs ▸ s.2, fun ht => ⟨⟨t, ht⟩, rfl⟩⟩

theorem stock_ofList (l : List (PhysicalTile 3 Label)) : (ofList l).stock = l.toFinset :=
  stock_ofFinset _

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

theorem mem_stock_iff {t : PhysicalTile 3 Label} :
    t ∈ R.stock ↔ ∃ r : R.RawIndex, R.faces r = t := by
  simp [stock]

theorem gen_surjective (i : R.Index) : ∃ r : R.RawIndex, R.faces r = R.gen i :=
  R.mem_stock_iff.mp i.2

end Recipe

end Tile.Construction.Prefix.Index



end

-- source: Tile.Construction.Labels.LegSource
section

set_option autoImplicit false

namespace Tile.Construction.Labels.LegSource

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- Every live constructor face has a label from the finite source grammar. -/
theorem tile_face (r : Role) (e : Direction 3) (s : String)
    (h : tile r e = some s) : ∃ l : Label, s = spell l := by
  unfold tile Tile.Construction.Family.FamiliesSmall.mk at h
  split_ifs at h <;>
    obtain ⟨l,_,hl⟩ := Option.map_eq_some_iff.mp h <;> exact ⟨l,hl.symm⟩

end Tile.Construction.Labels.LegSource



end

-- source: Tile.Construction.Family.OwnedFrameTurn
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFrame

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Frames.Frozen

theorem tile_face (j : Fin 4) (t : PhysicalTile 3 String) (e : Direction 3) :
    tile j t (turnJ j e) = (t e).map (label j) := by
  change (t ((turnJ j).symm ((turnJ j) e))).map (label j) = _
  rw [Equiv.symm_apply_apply]

end Tile.Construction.Family.OwnedFrame



end

-- source: Tile.Construction.Passes.Lift.SpellChars
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.SpellChars

open Tile.Construction.Prefix.State (bitsCode)

open Tile.Construction.Prefix.ProbeState

open Tile.Construction.Prefix.ProbeReader

theorem boolCode_eq (b : Bool) : boolCode b = String.ofList (boolChars b) := by
  cases b <;> rfl

theorem bitSpell_eq (b : Bool) : bitSpell b = String.ofList (boolChars b) := by
  cases b <;> rfl

theorem paritySpell_eq (p : Parity) : paritySpell p = String.ofList (parityChars p) := by
  cases p <;> rfl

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
  | start p =>
      change "PROBE6.S.b1.seen0.p" ++ bitsCode p.1 = String.ofList
          (['P', 'R', 'O', 'B', 'E', '6', '.', 'S', '.', 'b', '1', '.', 's', 'e', 'e', 'n', '0', '.', 'p'] ++ bitsChars p.1)
      rewrite [String.ofList_append, bitsCode_eq]
      rfl
  | digits0 p =>
      change "PROBE6.P.b1.seen0.p" ++ bitsCode p.1 = String.ofList
          (['P', 'R', 'O', 'B', 'E', '6', '.', 'P', '.', 'b', '1', '.', 's', 'e', 'e', 'n', '0', '.', 'p'] ++ bitsChars p.1)
      rewrite [String.ofList_append, bitsCode_eq]
      rfl
  | digits1 borrow p =>
      change "PROBE6.P.b" ++ boolCode borrow ++ ".seen1.p" ++ bitsCode p.1 =
          String.ofList (['P', 'R', 'O', 'B', 'E', '6', '.', 'P', '.', 'b'] ++ boolChars borrow ++ ['.', 's', 'e', 'e', 'n', '1', '.', 'p'] ++
          bitsChars p.1)
      rewrite [String.ofList_append, String.ofList_append,
        String.ofList_append, bitsCode_eq, boolCode_eq]
      rfl
  | ending borrow p =>
      change "PROBE6.E.b" ++ boolCode borrow ++ ".seen1.p" ++ bitsCode p.1 =
          String.ofList (['P', 'R', 'O', 'B', 'E', '6', '.', 'E', '.', 'b'] ++ boolChars borrow ++ ['.', 's', 'e', 'e', 'n', '1', '.', 'p'] ++
          bitsChars p.1)
      rewrite [String.ofList_append, String.ofList_append,
        String.ofList_append, bitsCode_eq, boolCode_eq]
      rfl
  | done borrow =>
      change "PROBE6.DONE.b" ++ boolCode borrow ++ ".seen1.p" =
          String.ofList (['P', 'R', 'O', 'B', 'E', '6', '.', 'D', 'O', 'N', 'E', '.', 'b'] ++ boolChars borrow ++ ['.', 's', 'e', 'e', 'n', '1', '.', 'p'])
      rewrite [String.ofList_append, String.ofList_append, boolCode_eq]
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
  | continueKey => rfl
  | terminalKey => rfl
  | dormant s =>
      dsimp only [resetKeySpell, resetKeyChars]
      rewrite [String.ofList_append, sourceName_eq]
      rfl

/-- **The source spelling is `String.ofList` of its character form**, for every typed
label. Symbolic: no label, state or index is enumerated beyond constructor cases. -/
theorem labelSpell_eq (l : Label) : labelSpell l = String.ofList (labelChars l) := by
  cases l with
  | north port => exact northPortSpell_eq port
  | guide p s port => exact guidePortSpell_eq p s port
  | resetStart p key =>
      dsimp only [labelSpell, labelChars]
      rewrite [String.ofList_append, String.ofList_append,
        String.ofList_append, String.ofList_append, paritySpell_eq, resetKeySpell_eq]
      rfl

end Tile.Construction.Passes.Lift.SpellChars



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

theorem free_parity (p : Parity) : Free (parityChars p) := by
  cases p <;> exact free_of_all (by decide)

theorem free_bool (b : Bool) : Free (boolChars b) := by
  cases b <;> exact free_of_all (by decide)

theorem free_dir (b : Bool) : Free (dirChars b) := by
  cases b <;> exact free_of_all (by decide)

theorem free_storeEdge (e : StoreEdge) : Free (storeEdgeChars e) := by
  cases e <;> exact free_of_all (by decide)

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

theorem free_state (p : Parity) (s : State) : Free (stateChars p s) :=
  show Free (parityChars p ++ [':', 'k'] ++ nameChars s) from
    free_append (free_append (free_parity p) (free_of_all (by decide))) (free_name s)

end Tile.Construction.Family.OwnedSpellInjFree



end

-- source: Tile.Construction.Prefix.Decrement
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.Decrement

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Spelling

/-- The direct-even repair and odd reader both retain the raw HEAD interfaces. -/
theorem reader_eq_raw (p b : Bool) : reader p b = rawTile p .head b .lu := by
  funext e
  cases p <;> simp [reader, Tile.Construction.Prefix.EvenStation.reader, readerTile,
    Tile.Construction.Prefix.Transition.hasTail]

end Tile.Construction.Prefix.Decrement



end

-- source: Tile.Construction.FrameZero.Seed
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.Seed

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- Exact source-role membership for Z10B support. -/
theorem mem_support_stock (t : PhysicalTile 3 String) :
    t ∈ legSupportFamily.stock ↔
      ∃ r ∈ Tile.Construction.Labels.LegSource.roles,
        keepSupport r = true ∧ Tile.Construction.Labels.LegSource.tile r = t := by
  rw [legSupportFamily, Tile.Construction.Family.Family.stock_ofList]
  simp only [List.mem_toFinset, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨r, ⟨hr, hk⟩, ht⟩
    exact ⟨r, hr, hk, ht⟩
  · rintro ⟨r, hr, hk, ht⟩
    exact ⟨r, ⟨hr, hk⟩, ht⟩

/-- The source seed block is exactly the union of its four named roles. -/
theorem family_stock : family.stock =
    legSupportFamily.stock ∪ controllerFamily.stock ∪
      predecessorFamily.stock ∪ rootFamily.stock := by
  simp [family, Tile.Construction.Family.Family.stock_union]

theorem mem_predecessor_stock (t : PhysicalTile 3 String) :
    t ∈ predecessorFamily.stock ↔ t = predecessorTile := by
  rw [predecessorFamily, Tile.Construction.Family.Family.stock_ofList]
  simp

theorem mem_root_stock (t : PhysicalTile 3 String) :
    t ∈ rootFamily.stock ↔ t = rootTile := by
  rw [rootFamily, Tile.Construction.Family.Family.stock_ofList]
  simp

end Tile.Construction.FrameZero.Seed



end

-- source: Tile.Construction.FrameZero.DropFamily
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.Drop

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.DropSource

/-- Exact whole-tile provenance from an occurrence list. -/
theorem mem_occurrence_stock (out : List TileAt) (t : PhysicalTile 3 String) :
    t ∈ (occurrenceFamily out).stock ↔ ∃ q, (q,t) ∈ out := by
  rw [Tile.Construction.Family.Family.mem_stock]
  change (∃ i : Fin out.length, (out[i]).2 = t) ↔ ∃ q, (q,t) ∈ out
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨(out[i]).1, ?_⟩
    have hm := List.getElem_mem i.isLt
    have hp : out[i] = ((out[i]).1,t) := Prod.ext rfl hi
    rw [← hp]
    exact hm
  · rintro ⟨q, hq⟩
    obtain ⟨i, hi, ht⟩ := List.getElem_of_mem hq
    exact ⟨⟨i,hi⟩, congrArg Prod.snd ht⟩

theorem mem_private_stock (t : PhysicalTile 3 String) :
    t ∈ privateFamily.stock ↔ ∃ q, (q,t) ∈ privateTiles := mem_occurrence_stock _ _

end Tile.Construction.FrameZero.Drop



end

-- source: Tile.Construction.FrameZero.ReaderDrop
section

set_option autoImplicit false

set_option linter.unnecessarySimpa false

set_option linter.unusedSimpArgs false

namespace Tile.Construction.FrameZero.ReaderDrop

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.DropSource Tile.Construction.Prefix.State

open Tile.Construction.Prefix.Spelling Tile.Construction.Prefix.ReaderRoute

/-- The private source writer excludes any query distinct from its preserved
launch and its outer namespace. This only inverts the private label map. -/
theorem private_fibre_empty_of_disjoint (query : String) (e : Direction 3)
    (hlaunch : Tile.Construction.Labels.DRPString.portLabel ≠ query)
    (hprivate : ∀ g, "DRP7_Q6SER_PRIVATE:" ++ g ≠ query) :
    Tile.Construction.FrameZero.Drop.privateFamily.fibre e (some query) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨hs, hf⟩ := Tile.Construction.Family.Family.mem_fibre.mp ht
  obtain ⟨q, hq⟩ := (Tile.Construction.FrameZero.Drop.mem_private_stock t).mp hs
  obtain ⟨u, _, hu⟩ := List.mem_map.mp hq
  cases hu
  change (u.2 e).map (fun l => if l = Tile.Construction.Labels.DRPString.portLabel then l
    else "DRP7_Q6SER_PRIVATE:" ++ l) = some query at hf
  obtain ⟨g, _, hg⟩ := Option.map_eq_some_iff.mp hf
  split_ifs at hg with he
  · exact hlaunch (he ▸ hg)
  · exact hprivate g hg

end Tile.Construction.FrameZero.ReaderDrop



end

-- source: Tile.Construction.Family.ExemptWorld
section

set_option autoImplicit false

namespace Tile.Construction.Family.ExemptWorld

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Native.RotatedRef

open Tile.Construction.Passes.Lift.SpellFaithful

open Tile.Construction.Passes.Delay.SpellFaithful2

open Tile.Construction.Probe.SpellFaithful3

section Local

variable {La Lb : Type} [DecidableEq La] [DecidableEq Lb]

end Local

section Native

open Tile.Construction.Platform (TileNumbering.platform TileNumbering.tileIndex)

open Tile.Construction.Model.Witness (R5CodeData)

open Tile.Simulation (CanonicalTargetCode)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code hcode)

variable {La : Type} [DecidableEq La]

/-- **Installed family stock**: the image of the v7g family stock under `seamRepairAll`. -/
theorem mem_installed_family_iff (k : Tile.Construction.Labels.Inventory.r5Inventory.Fam)
    (x : PhysicalTile 3 String) :
    x ∈ (Tile.Construction.Platform.TileNumbering.installedInventory.family k).stock ↔
      ∃ y ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family k).stock,
        Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll y = x := by
  change x ∈ ((Tile.Construction.Labels.Inventory.r5Inventory.family k).map
    Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll).stock ↔ _
  rw [Tile.Construction.Family.Family.stock_map, Finset.mem_image]

/-- **An installed family tile is a surviving v7g tile of the same family, or the seam key that
replaced an old fork of that family.** -/
theorem mem_installed_family_cases {k : Tile.Construction.Labels.Inventory.r5Inventory.Fam}
    {x : PhysicalTile 3 String}
    (hx : x ∈ (Tile.Construction.Platform.TileNumbering.installedInventory.family k).stock) :
    (x ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family k).stock ∧
        ¬ Tile.Construction.Prefix.ProbeTailForkReplacementDesign.Delete6 x) ∨
      ∃ j p, j ≠ 2 ∧ x = Tile.Construction.FrameZero.ApexSeamRepair.seamFork j p ∧
        Tile.Construction.Prefix.ProbeTailForkReplacementDesign.oldFork j p ∈
          (Tile.Construction.Labels.Inventory.r5Inventory.family k).stock := by
  obtain ⟨y, hy, rfl⟩ := (mem_installed_family_iff k x).1 hx
  by_cases hd : Tile.Construction.Prefix.ProbeTailForkReplacementDesign.Delete6 y
  · obtain ⟨j, p, hj, rfl⟩ := (Tile.Construction.FrameZero.ApexSeamRepair.delete6_iff y).1 hd
    exact Or.inr ⟨j, p, hj, Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll_oldFork j p,
        hy⟩
  · rw [Tile.Construction.FrameZero.ApexSeamRepair.seamRepairAll_of_not_delete6 y hd]
    exact Or.inl ⟨hy, hd⟩

open Tile.Construction.Passes.Tdn.StructJ (globSys t0Tile entsN tag)

open Tile.Construction.Passes.Tdn.RouteJ (routeSys mem_stockR)

end Native

end Tile.Construction.Family.ExemptWorld



end

-- source: Tile.Construction.Family.OwnedCore
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedCore

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.ExemptWorld (OwnedX)

variable {La : Type} [DecidableEq La]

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

theorem StemIn.append {P : List String} {ℓ : String} (h : StemIn P ℓ) (x : String) :
    StemIn P (ℓ ++ x) := by
  obtain ⟨p, hp, rest, rfl⟩ := h
  exact ⟨p, hp, rest ++ x, String.append_assoc ..⟩

/-- A label with a stem separating from `H` is outside the namespace of `H`. -/
theorem not_headIn_of_stemIn {H P : List String} (hsep : ∀ p ∈ P, Sep p H) {ℓ : String}
    (h : StemIn P ℓ) : ¬ HeadIn H ℓ := by
  obtain ⟨p, hp, rest, rfl⟩ := h
  exact not_headIn_of_sep (hsep p hp)

/-- `HeadIn` is preserved by appending (frame suffixes, side tags). -/
theorem HeadIn.append {H : List String} {ℓ : String} (h : HeadIn H ℓ) (x : String) :
    HeadIn H (ℓ ++ x) := by
  obtain ⟨p, hp, hpre⟩ := h
  exact ⟨p, hp, by rw [String.toList_append]; exact hpre.trans (List.prefix_append _ _)⟩

end Tile.Construction.Family.OwnedCore



end

-- source: Tile.Construction.Family.OwnedFamHeads
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFamHeads

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.OwnedCore

/-- A label with a literal prefix `p ∈ P` has a stem of `P`. -/
theorem stemIn_of_prefix {p : String} {P : List String} {ℓ : String} (hp : p ∈ P)
    (h : p.toList <+: ℓ.toList) : StemIn P ℓ := by
  obtain ⟨t, ht⟩ := h
  refine ⟨p, hp, String.ofList t, ?_⟩
  calc ℓ = String.ofList ℓ.toList := (String.ofList_toList).symm
    _ = String.ofList (p.toList ++ t) := by rw [ht]
    _ = String.ofList p.toList ++ String.ofList t := String.ofList_append
    _ = p ++ String.ofList t := by rw [String.ofList_toList]

/-- A smaller head set has a smaller namespace. -/
theorem headIn_mono {H H' : List String} {ℓ : String} (h : HeadIn H ℓ) (hs : ∀ p ∈ H, p ∈ H') :
    HeadIn H' ℓ := by
  obtain ⟨p, hp, hpre⟩ := h
  exact ⟨p, hs p hp, hpre⟩

variable {La : Type} [DecidableEq La]

end Tile.Construction.Family.OwnedFamHeads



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

end Tile.Construction.Family.OwnedFamOddHeads



end

-- source: Tile.Construction.Family.OwnedBaseAtWalk
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedBaseAtWalk

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamOddHeads

/-- The character lists of `H` are the grammar heads. -/
theorem H_toList : H.map String.toList = Tile.Construction.Prefix.NorthStationHeads.oddHeadsL :=
  Tile.Construction.Prefix.NorthStationHeads.map_toList_ofList _

/-- Every stem of `P` is prefix-incomparable with every grammar head (closed literals). -/
theorem P_charSep : ∀ p ∈ P, ∀ c ∈ Tile.Construction.Prefix.NorthStationHeads.oddHeadsL,
    ¬ p.toList <+: c ∧ ¬ c <+: p.toList := by
  decide +kernel

/-- Every stem of `P` is prefix-incomparable with every head of `H`. -/
theorem P_sep : ∀ p ∈ P, Sep p H := fun p hp =>
  Tile.Construction.Prefix.NorthStationHeads.sep_of_charSep H_toList (P_charSep p hp)

theorem ok_of_stem {ℓ : String} (h : StemIn P ℓ) : Ok ℓ :=
  fun hh => absurd hh (not_headIn_of_stemIn P_sep h)

theorem ok_of_noat {ℓ : String} (h : NoAt ℓ) : Ok ℓ := fun _ => h

theorem noAt_append {a b : String} (ha : NoAt a) (hb : NoAt b) : NoAt (a ++ b) := by
  unfold NoAt at *
  rw [String.toList_append]
  exact fun hm => (List.mem_append.mp hm).elim ha hb

theorem noAt_lit {a : String} (h : '@' ∉ a.toList) : NoAt a := h

theorem noAt_ite {c : Prop} [Decidable c] {a b : String} (ha : NoAt a) (hb : NoAt b) :
    NoAt (if c then a else b) := by
  split_ifs
  · exact ha
  · exact hb

/-- A decimal numeral has no `@`. -/
theorem noAt_nat (n : Nat) : NoAt (toString n) := by
  unfold NoAt
  rw [Tile.Construction.Passes.Lift.SpellChars.toString_eq, String.toList_ofList]
  intro h
  exact absurd (Nat.isDigit_of_mem_toDigits (by norm_num) (by norm_num) h) (by decide)

/-- A closed label one of whose stems is found by evaluation. -/
theorem stemIn_of_any {Q : List String} {ℓ : String}
    (h : (Q.any fun p => p.toList.isPrefixOf ℓ.toList) = true) : StemIn Q ℓ := by
  obtain ⟨p, hp, hpre⟩ := List.any_eq_true.mp h
  exact stemIn_of_prefix hp (List.isPrefixOf_iff_prefix.mp hpre)

section Probe

open Tile.Construction.Prefix.State (bitsCode)

open Tile.Construction.Prefix.ProbeState

open Tile.Construction.Prefix.ProbeReader

open Tile.Construction.Passes.Lift.SpellChars

theorem na_append {a b : List Char} (ha : NA a) (hb : NA b) : NA (a ++ b) :=
  fun hm => (List.mem_append.mp hm).elim ha hb

theorem na_lit {a : List Char} (h : a.all (fun c => c != '@') = true) : NA a :=
  fun hm => absurd (List.all_eq_true.mp h '@' hm) (by decide)

theorem na_ite {c : Prop} [Decidable c] {a b : List Char} (ha : NA a) (hb : NA b) :
    NA (if c then a else b) := by
  split_ifs
  · exact ha
  · exact hb

theorem na_nat (n : Nat) : NA (natChars n) :=
  fun h => absurd (Nat.isDigit_of_mem_toDigits (by norm_num) (by norm_num) h) (by decide)

theorem na_bool (b : Bool) : NA (boolChars b) := by
  cases b <;> exact na_lit (by decide)

theorem na_parity (p : Parity) : NA (parityChars p) := by
  cases p <;> exact na_lit (by decide)

theorem na_bits : ∀ w : List Bool, NA (bitsChars w)
  | [] => na_lit (by decide)
  | false :: xs =>
      show NA (['0'] ++ bitsChars xs) from na_append (na_lit (by decide)) (na_bits xs)
  | true :: xs =>
      show NA (['1'] ++ bitsChars xs) from na_append (na_lit (by decide)) (na_bits xs)

theorem na_storeEdge (e : StoreEdge) : NA (storeEdgeChars e) := by
  cases e <;> exact na_lit (by decide)

theorem na_name (s : State) : NA (nameChars s) := by
  cases s <;> dsimp only [nameChars] <;> ((
                                             repeat (first
                                                 | (with_reducible exact na_parity _)
                                                 | (with_reducible exact na_bool _)
                                                 | (with_reducible exact na_nat _)
                                                 | (with_reducible exact na_bits _)
                                                 | (with_reducible exact na_storeEdge _)
                                                 | with_reducible apply na_append
                                                 | (exact na_lit (by decide)))))

theorem na_state (p : Parity) (s : State) : NA (stateChars p s) :=
  na_append (na_append (na_parity p) (na_lit (by decide))) (na_name s)

theorem na_transition (tr : Transition) : NA (transitionChars tr) := by
  unfold transitionChars
  repeat (first
    | (with_reducible exact na_state _ _)
    | (with_reducible exact na_parity _)
    | (with_reducible exact na_bool _)
    | with_reducible apply na_append
    | (exact na_lit (by decide)))

theorem na_north (g : NorthPort) : NA (northPortChars g) := by
  cases g <;> dsimp only [northPortChars, northBaseChars] <;> ((
                                                                  repeat (first
                                                                      | (with_reducible exact na_transition _)
                                                                      | (with_reducible exact na_state _ _)
                                                                      | (with_reducible exact na_name _)
                                                                      | (with_reducible exact na_parity _)
                                                                      | (with_reducible exact na_bool _)
                                                                      | (with_reducible exact na_nat _)
                                                                      | (with_reducible exact na_storeEdge _)
                                                                      | with_reducible apply na_append
                                                                      | (with_reducible apply na_ite)
                                                                      | (exact na_lit (by decide)))))

theorem na_guide (p : Parity) (s : State) (port : GuidePort) :
    NA (guidePortChars p s port) := by
  cases port <;> dsimp only [guidePortChars] <;> ((
                                                     repeat (first
                                                         | (with_reducible exact na_transition _)
                                                         | (with_reducible exact na_state _ _)
                                                         | (with_reducible exact na_name _)
                                                         | (with_reducible exact na_parity _)
                                                         | (with_reducible exact na_bool _)
                                                         | (with_reducible exact na_nat _)
                                                         | (with_reducible exact na_storeEdge _)
                                                         | with_reducible apply na_append
                                                         | (with_reducible apply na_ite)
                                                         | (exact na_lit (by decide)))))

theorem na_resetKey (k : ResetKey) : NA (resetKeyChars k) := by
  cases k <;> dsimp only [resetKeyChars] <;> ((
                                                 repeat (first
                                                     | (with_reducible exact na_transition _)
                                                     | (with_reducible exact na_state _ _)
                                                     | (with_reducible exact na_name _)
                                                     | (with_reducible exact na_parity _)
                                                     | (with_reducible exact na_bool _)
                                                     | (with_reducible exact na_nat _)
                                                     | (with_reducible exact na_storeEdge _)
                                                     | with_reducible apply na_append
                                                     | (with_reducible apply na_ite)
                                                     | (exact na_lit (by decide)))))

theorem na_label (l : Label) : NA (labelChars l) := by
  cases l with
  | north g => exact na_north g
  | guide p s port => exact na_guide p s port
  | resetStart p key =>
    dsimp only [labelChars]
    repeat (first
      | (with_reducible exact na_resetKey _)
      | (with_reducible exact na_parity _)
      | with_reducible apply na_append
      | (exact na_lit (by decide)))

/-- **No PROBE station label spelling contains `@`.** -/
theorem probe_noat (l : Label) : NoAt (labelSpell l) := by
  unfold NoAt
  rewrite [labelSpell_eq, String.toList_ofList]
  exact na_label l

theorem noAt_parity (p : Parity) : NoAt (paritySpell p) := by
  cases p
  · exact noAt_lit (by decide)
  · exact noAt_lit (by decide)

end Probe

theorem faceOk_union {F G : Family String} (hF : FaceOk F) (hG : FaceOk G) :
    FaceOk (F.union G) := by
  intro i e l h
  cases i with
  | inl i => exact hF i e l h
  | inr i => exact hG i e l h

theorem faceOk_of_stock {F : Family String}
    (h : ∀ t ∈ F.stock, ∀ (e : Direction 3) (l : String), t e = some l → Ok l) :
    FaceOk F := by
  intro i e l hl
  exact h _ (Tile.Construction.Family.Family.gen_mem_stock F i) e l hl

/-- Every LEG source port spells in `c43-word-`. -/
theorem leg_ok (l : Tile.Construction.Labels.LegSource.Label) :
    Ok (Tile.Construction.Labels.LegSource.spell l) := by
  cases
      l <;> (try (rename_i b; cases
              b)) <;> dsimp only [Tile.Construction.Labels.LegSource.spell] <;> ((
                                                                                    first
                                                                                        | (apply ok_of_stem
                                                                                           (try simp only [Bool.false_eq_true, ↓reduceIte, ← String.append_assoc,
                                                                                             String.reduceAppend])
                                                                                           (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedBaseAtWalk Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace Tile.Construction.Labels.Inventory Tile.Checker.TreeStock Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads in (
                                                                                     repeat (first
                                                                                         | with_reducible apply StemIn.append
                                                                                         | (exact stemIn_of_any (by decide)))))
                                                                                           done)
                                                                                        | (apply ok_of_noat
                                                                                           (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedBaseAtWalk Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace Tile.Construction.Labels.Inventory Tile.Checker.TreeStock Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads in (
                                                                                     repeat (first
                                                                                         | (with_reducible exact probe_noat _)
                                                                                         | (with_reducible exact noAt_parity _)
                                                                                         | (with_reducible exact noAt_nat _)
                                                                                         | with_reducible apply noAt_append
                                                                                         | (with_reducible apply noAt_ite)
                                                                                         | (exact noAt_lit (by decide)))))
                                                                                           done)))

/-- The private root glue begins `DRP7_Q6SER_PRIVATE:`. -/
theorem root_ok : Ok Tile.Construction.FrameZero.Seed.privateRootGlue := by
  dsimp only [Tile.Construction.FrameZero.Seed.privateRootGlue]
  ((
      first
          | (apply ok_of_stem
             (try simp only [Bool.false_eq_true, ↓reduceIte, ← String.append_assoc,
               String.reduceAppend])
             (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedBaseAtWalk Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace Tile.Construction.Labels.Inventory Tile.Checker.TreeStock Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads in (
       repeat (first
           | with_reducible apply StemIn.append
           | (exact stemIn_of_any (by decide)))))
             done)
          | (apply ok_of_noat
             (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedBaseAtWalk Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace Tile.Construction.Labels.Inventory Tile.Checker.TreeStock Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads in (
       repeat (first
           | (with_reducible exact probe_noat _)
           | (with_reducible exact noAt_parity _)
           | (with_reducible exact noAt_nat _)
           | with_reducible apply noAt_append
           | (with_reducible apply noAt_ite)
           | (exact noAt_lit (by decide)))))
             done)))

/-- **Seed block.** -/
theorem seed_ok : FaceOk Tile.Construction.FrameZero.Seed.family := by
  apply faceOk_of_stock
  intro τ ht e l hl
  have hleg (r : Tile.Construction.Labels.LegSource.Role)
      (h : Tile.Construction.Labels.LegSource.tile r e = some l) :
      Ok l := by
    obtain ⟨m, rfl⟩ := Tile.Construction.Labels.LegSource.tile_face r e _ h
    exact leg_ok m
  rw [Tile.Construction.FrameZero.Seed.family_stock] at ht
  simp only [Finset.mem_union] at ht
  rcases ht with ((hs | hc) | hp) | hr
  · obtain ⟨r, _, _, rfl⟩ := (Tile.Construction.FrameZero.Seed.mem_support_stock τ).mp hs
    exact hleg r hl
  · rw [Tile.Construction.FrameZero.Seed.controllerFamily,
      Tile.Construction.Family.Family.stock_ofList] at hc
    simp only [List.mem_toFinset, List.mem_map] at hc
    obtain ⟨r, _, rfl⟩ := hc
    exact hleg r hl
  · rw [Tile.Construction.FrameZero.Seed.mem_predecessor_stock] at hp
    subst τ
    rcases e with ⟨axis, sign⟩
    fin_cases axis <;> cases sign <;>
      simp [Tile.Construction.FrameZero.Seed.predecessorTile,
          Tile.Construction.Family.FamiliesSmall.mk, xm, xp, ym, yp, zm] at hl
    all_goals (subst hl; exact leg_ok .predecessor)
  · rw [Tile.Construction.FrameZero.Seed.mem_root_stock] at hr
    subst τ
    rcases e with ⟨axis, sign⟩
    fin_cases axis <;> cases sign <;>
      simp [Tile.Construction.FrameZero.Seed.rootTile, Tile.Construction.Family.FamiliesSmall.mk,
          xm, xp, ym, yp, zm] at hl
    all_goals (subst hl; exact root_ok)

section Drop

open Tile.Construction.Prefix.DropSource

/-- The DROP7 relabel: `c43-r1-DRP7:…` or `DRP7:…`. -/
theorem prefix_ok (g : String) : Ok (prefixLabel "DRP7" g) := by
  unfold prefixLabel
  split_ifs
  · ((
        first
            | (apply ok_of_stem
               (try simp only [Bool.false_eq_true, ↓reduceIte, ← String.append_assoc,
                 String.reduceAppend])
               (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedBaseAtWalk Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace Tile.Construction.Labels.Inventory Tile.Checker.TreeStock Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads in (
         repeat (first
             | with_reducible apply StemIn.append
             | (exact stemIn_of_any (by decide)))))
               done)
            | (apply ok_of_noat
               (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedBaseAtWalk Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace Tile.Construction.Labels.Inventory Tile.Checker.TreeStock Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads in (
         repeat (first
             | (with_reducible exact probe_noat _)
             | (with_reducible exact noAt_parity _)
             | (with_reducible exact noAt_nat _)
             | with_reducible apply noAt_append
             | (with_reducible apply noAt_ite)
             | (exact noAt_lit (by decide)))))
               done)))
  · ((
        first
            | (apply ok_of_stem
               (try simp only [Bool.false_eq_true, ↓reduceIte, ← String.append_assoc,
                 String.reduceAppend])
               (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedBaseAtWalk Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace Tile.Construction.Labels.Inventory Tile.Checker.TreeStock Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads in (
         repeat (first
             | with_reducible apply StemIn.append
             | (exact stemIn_of_any (by decide)))))
               done)
            | (apply ok_of_noat
               (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedBaseAtWalk Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace Tile.Construction.Labels.Inventory Tile.Checker.TreeStock Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads in (
         repeat (first
             | (with_reducible exact probe_noat _)
             | (with_reducible exact noAt_parity _)
             | (with_reducible exact noAt_nat _)
             | with_reducible apply noAt_append
             | (with_reducible apply noAt_ite)
             | (exact noAt_lit (by decide)))))
               done)))

theorem bridge_ok (g : String) (k : Nat) : Ok (bridgeLabel g k) := by
  dsimp only [bridgeLabel]
  ((
      first
          | (apply ok_of_stem
             (try simp only [Bool.false_eq_true, ↓reduceIte, ← String.append_assoc,
               String.reduceAppend])
             (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedBaseAtWalk Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace Tile.Construction.Labels.Inventory Tile.Checker.TreeStock Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads in (
       repeat (first
           | with_reducible apply StemIn.append
           | (exact stemIn_of_any (by decide)))))
             done)
          | (apply ok_of_noat
             (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedBaseAtWalk Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace Tile.Construction.Labels.Inventory Tile.Checker.TreeStock Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads in (
       repeat (first
           | (with_reducible exact probe_noat _)
           | (with_reducible exact noAt_parity _)
           | (with_reducible exact noAt_nat _)
           | with_reducible apply noAt_append
           | (with_reducible apply noAt_ite)
           | (exact noAt_lit (by decide)))))
             done)))

theorem oldLaunch_ok : Ok (Tile.Construction.Labels.DRPString.oldLaunch false) := by
  simp only [Tile.Construction.Labels.DRPString.oldLaunch, Bool.false_eq_true, ↓reduceIte]
  ((
      first
          | (apply ok_of_stem
             (try simp only [Bool.false_eq_true, ↓reduceIte, ← String.append_assoc,
               String.reduceAppend])
             (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedBaseAtWalk Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace Tile.Construction.Labels.Inventory Tile.Checker.TreeStock Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads in (
       repeat (first
           | with_reducible apply StemIn.append
           | (exact stemIn_of_any (by decide)))))
             done)
          | (apply ok_of_noat
             (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedBaseAtWalk Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace Tile.Construction.Labels.Inventory Tile.Checker.TreeStock Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads in (
       repeat (first
           | (with_reducible exact probe_noat _)
           | (with_reducible exact noAt_parity _)
           | (with_reducible exact noAt_nat _)
           | with_reducible apply noAt_append
           | (with_reducible apply noAt_ite)
           | (exact noAt_lit (by decide)))))
             done)))

/-- The private port label is under `H`; it is a closed literal without `@`. -/
theorem portLabel_ok : Ok Tile.Construction.Labels.DRPString.portLabel := by
  dsimp only [Tile.Construction.Labels.DRPString.portLabel]
  exact ok_of_noat (noAt_lit (by decide))

theorem private_prefix_ok (g : String) : Ok ("DRP7_Q6SER_PRIVATE:" ++ g) := by
  ((
      first
          | (apply ok_of_stem
             (try simp only [Bool.false_eq_true, ↓reduceIte, ← String.append_assoc,
               String.reduceAppend])
             (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedBaseAtWalk Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace Tile.Construction.Labels.Inventory Tile.Checker.TreeStock Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads in (
       repeat (first
           | with_reducible apply StemIn.append
           | (exact stemIn_of_any (by decide)))))
             done)
          | (apply ok_of_noat
             (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedBaseAtWalk Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace Tile.Construction.Labels.Inventory Tile.Checker.TreeStock Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads in (
       repeat (first
           | (with_reducible exact probe_noat _)
           | (with_reducible exact noAt_parity _)
           | (with_reducible exact noAt_nat _)
           | with_reducible apply noAt_append
           | (with_reducible apply noAt_ite)
           | (exact noAt_lit (by decide)))))
             done)))

/-- **Old DROP7 writer**, read off the source fibre lemma. -/
theorem old_ok : FaceOk Tile.Construction.FrameZero.Drop.oldFamily := by
  apply faceOk_of_stock
  intro τ hτ e l hl
  by_contra hn
  have hm : τ ∈ Tile.Construction.FrameZero.Drop.oldFamily.fibre e (some l) :=
    Tile.Construction.Family.Family.mem_fibre.mpr ⟨hτ, hl⟩
  rw [Tile.Construction.FrameZero.ReaderDrop.old_fibre_empty_of_disjoint l e
    (fun g hg => hn (hg ▸ prefix_ok g))
    (fun g k hg => hn (hg ▸ bridge_ok g k))
    (fun hg => hn (hg ▸ oldLaunch_ok))] at hm
  exact Finset.notMem_empty _ hm

/-- **Private DROP7 writer**, by the same fibre argument. -/
theorem private_ok : FaceOk Tile.Construction.FrameZero.Drop.privateFamily := by
  apply faceOk_of_stock
  intro τ hτ e l hl
  by_contra hn
  have hm : τ ∈ Tile.Construction.FrameZero.Drop.privateFamily.fibre e (some l) :=
    Tile.Construction.Family.Family.mem_fibre.mpr ⟨hτ, hl⟩
  rw [Tile.Construction.FrameZero.ReaderDrop.private_fibre_empty_of_disjoint l e
    (fun hg => hn (hg ▸ portLabel_ok))
    (fun g hg => hn (hg ▸ private_prefix_ok g))] at hm
  exact Finset.notMem_empty _ hm

/-- **DROP block.** -/
theorem drop_ok : FaceOk Tile.Construction.FrameZero.Drop.family :=
  faceOk_union old_ok private_ok

end Drop

theorem reset_namespace_ok (l : String) :
    Ok (Tile.Construction.Prefix.WorkingReset.namespaceReset l) := by
  dsimp only [Tile.Construction.Prefix.WorkingReset.namespaceReset]
  ((
      first
          | (apply ok_of_stem
             (try simp only [Bool.false_eq_true, ↓reduceIte, ← String.append_assoc,
               String.reduceAppend])
             (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedBaseAtWalk Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace Tile.Construction.Labels.Inventory Tile.Checker.TreeStock Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads in (
       repeat (first
           | with_reducible apply StemIn.append
           | (exact stemIn_of_any (by decide)))))
             done)
          | (apply ok_of_noat
             (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedBaseAtWalk Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace Tile.Construction.Labels.Inventory Tile.Checker.TreeStock Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads in (
       repeat (first
           | (with_reducible exact probe_noat _)
           | (with_reducible exact noAt_parity _)
           | (with_reducible exact noAt_nat _)
           | with_reducible apply noAt_append
           | (with_reducible apply noAt_ite)
           | (exact noAt_lit (by decide)))))
             done)))

/-- The tail entry is the reset entry `c43-r1-reset-start[o,Q6SER-complete]`, under `H`: a
closed literal without `@`. The other first labels are in the working-reset namespace. -/
theorem reset_first_ok (a : Tile.Construction.Prefix.Stitch.ResetPhase) :
    Ok (Tile.Construction.Prefix.WorkingReset.firstLabel a) := by
  cases a <;> dsimp only [Tile.Construction.Prefix.WorkingReset.firstLabel,
    Tile.Construction.Prefix.WorkingReset.resetEntry,
        Tile.Construction.Prefix.WorkingReset.namespaceReset] <;> ((
                                                                      first
                                                                          | (apply ok_of_stem
                                                                             (try simp only [Bool.false_eq_true, ↓reduceIte, ← String.append_assoc,
                                                                               String.reduceAppend])
                                                                             (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedBaseAtWalk Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace Tile.Construction.Labels.Inventory Tile.Checker.TreeStock Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads in (
                                                                       repeat (first
                                                                           | with_reducible apply StemIn.append
                                                                           | (exact stemIn_of_any (by decide)))))
                                                                             done)
                                                                          | (apply ok_of_noat
                                                                             (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedBaseAtWalk Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace Tile.Construction.Labels.Inventory Tile.Checker.TreeStock Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads in (
                                                                       repeat (first
                                                                           | (with_reducible exact probe_noat _)
                                                                           | (with_reducible exact noAt_parity _)
                                                                           | (with_reducible exact noAt_nat _)
                                                                           | with_reducible apply noAt_append
                                                                           | (with_reducible apply noAt_ite)
                                                                           | (exact noAt_lit (by decide)))))
                                                                             done)))

theorem reset_final_ok (a : Tile.Construction.Prefix.Stitch.ResetPhase) :
    Ok (Tile.Construction.Prefix.WorkingReset.finalLabel a) := by
  cases a <;> dsimp only [Tile.Construction.Prefix.WorkingReset.finalLabel,
    Tile.Construction.Prefix.WorkingReset.returnEntry,
        Tile.Construction.Prefix.WorkingReset.namespaceReset] <;> ((
                                                                      first
                                                                          | (apply ok_of_stem
                                                                             (try simp only [Bool.false_eq_true, ↓reduceIte, ← String.append_assoc,
                                                                               String.reduceAppend])
                                                                             (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedBaseAtWalk Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace Tile.Construction.Labels.Inventory Tile.Checker.TreeStock Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads in (
                                                                       repeat (first
                                                                           | with_reducible apply StemIn.append
                                                                           | (exact stemIn_of_any (by decide)))))
                                                                             done)
                                                                          | (apply ok_of_noat
                                                                             (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedBaseAtWalk Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace Tile.Construction.Labels.Inventory Tile.Checker.TreeStock Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads in (
                                                                       repeat (first
                                                                           | (with_reducible exact probe_noat _)
                                                                           | (with_reducible exact noAt_parity _)
                                                                           | (with_reducible exact noAt_nat _)
                                                                           | with_reducible apply noAt_append
                                                                           | (with_reducible apply noAt_ite)
                                                                           | (exact noAt_lit (by decide)))))
                                                                             done)))

theorem reset_edge_ok (a : Tile.Construction.Prefix.Stitch.ResetPhase) (k : Nat) :
    Ok (Tile.Construction.Prefix.WorkingReset.edge a k) := by
  dsimp only [Tile.Construction.Prefix.WorkingReset.edge,
      Tile.Construction.Prefix.WorkingReset.namespaceReset]
  ((
      first
          | (apply ok_of_stem
             (try simp only [Bool.false_eq_true, ↓reduceIte, ← String.append_assoc,
               String.reduceAppend])
             (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedBaseAtWalk Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace Tile.Construction.Labels.Inventory Tile.Checker.TreeStock Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads in (
       repeat (first
           | with_reducible apply StemIn.append
           | (exact stemIn_of_any (by decide)))))
             done)
          | (apply ok_of_noat
             (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedBaseAtWalk Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace Tile.Construction.Labels.Inventory Tile.Checker.TreeStock Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads in (
       repeat (first
           | (with_reducible exact probe_noat _)
           | (with_reducible exact noAt_parity _)
           | (with_reducible exact noAt_nat _)
           | with_reducible apply noAt_append
           | (with_reducible apply noAt_ite)
           | (exact noAt_lit (by decide)))))
             done)))

/-- Every working-reset role face. -/
theorem reset_role_ok (r : Tile.Construction.Prefix.WorkingReset.ResetRole) (e : Direction 3)
    (l : String) (h : Tile.Construction.Prefix.WorkingReset.faces r e = some l) : Ok l := by
  cases r with
  | inl pi =>
    obtain ⟨a, i⟩ := pi
    simp only [Tile.Construction.Prefix.WorkingReset.faces,
        Tile.Construction.Prefix.WorkingReset.resetTile] at h
    split_ifs at h <;> simp only [Option.some.injEq] at h
    all_goals subst h
    all_goals first
      | with_reducible exact reset_first_ok _
      | with_reducible exact reset_final_ok _
      | with_reducible exact reset_edge_ok _ _
  | inr b =>
    cases b <;>
      simp only [Tile.Construction.Prefix.WorkingReset.faces,
          Tile.Construction.Prefix.WorkingReset.resetFork,
        Bool.false_eq_true, ↓reduceIte] at h <;>
      split_ifs at h <;> simp only [Option.some.injEq] at h
    all_goals subst h
    all_goals first
      | with_reducible exact reset_first_ok _
      | with_reducible exact reset_namespace_ok _

theorem return_port_ok (a : Tile.Construction.Prefix.Return.Port) :
    Ok (Tile.Construction.Prefix.Return.spell a) := by
  cases a <;> dsimp only [Tile.Construction.Prefix.Return.spell,
                  Tile.Construction.Prefix.Return.lab] <;> ((
                                                               first
                                                                   | (apply ok_of_stem
                                                                      (try simp only [Bool.false_eq_true, ↓reduceIte, ← String.append_assoc,
                                                                        String.reduceAppend])
                                                                      (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedBaseAtWalk Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace Tile.Construction.Labels.Inventory Tile.Checker.TreeStock Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads in (
                                                                repeat (first
                                                                    | with_reducible apply StemIn.append
                                                                    | (exact stemIn_of_any (by decide)))))
                                                                      done)
                                                                   | (apply ok_of_noat
                                                                      (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedBaseAtWalk Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace Tile.Construction.Labels.Inventory Tile.Checker.TreeStock Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads in (
                                                                repeat (first
                                                                    | (with_reducible exact probe_noat _)
                                                                    | (with_reducible exact noAt_parity _)
                                                                    | (with_reducible exact noAt_nat _)
                                                                    | with_reducible apply noAt_append
                                                                    | (with_reducible apply noAt_ite)
                                                                    | (exact noAt_lit (by decide)))))
                                                                      done)))

theorem noAt_phaseStem (p : Bool) (ph : Tile.Construction.Prefix.ProbeResetLN.Phase) :
    NoAt (Tile.Construction.Prefix.ProbeResetLN.phaseStem p ph) := by
  cases ph <;> dsimp only [Tile.Construction.Prefix.ProbeResetLN.phaseStem] <;> ((
                                                                                    repeat (first
                                                                                        | (with_reducible exact probe_noat _)
                                                                                        | (with_reducible exact noAt_parity _)
                                                                                        | (with_reducible exact noAt_nat _)
                                                                                        | with_reducible apply noAt_append
                                                                                        | (with_reducible apply noAt_ite)
                                                                                        | (exact noAt_lit (by decide)))))

/-- The PROBE reset ports: append trees of closed literals, the parity letter and a decimal
numeral, or the PROBE launch label; none contains `@`. -/
theorem probe_reset_port_noat (a : Tile.Construction.Prefix.ProbeResetLN.Port) :
    NoAt (Tile.Construction.Prefix.ProbeResetLN.spell a) := by
  cases a with
  | launch b => exact probe_noat (.north (.lo (!b) .head 3))
  | edge p ph i =>
    dsimp only [Tile.Construction.Prefix.ProbeResetLN.spell]
    exact noAt_append (noAt_append (noAt_append (noAt_append (noAt_lit (by decide))
      (noAt_phaseStem p ph)) (noAt_lit (by decide))) (noAt_nat i)) (noAt_lit (by decide))
  | _ => dsimp only [Tile.Construction.Prefix.ProbeResetLN.spell]; ((
                                                                       repeat (first
                                                                           | (with_reducible exact probe_noat _)
                                                                           | (with_reducible exact noAt_parity _)
                                                                           | (with_reducible exact noAt_nat _)
                                                                           | with_reducible apply noAt_append
                                                                           | (with_reducible apply noAt_ite)
                                                                           | (exact noAt_lit (by decide)))))

theorem seal_port_ok (a : Tile.Construction.Prefix.SealLN.Port) :
    Ok (Tile.Construction.Prefix.SealLN.spell a) := by
  cases a with
  | launch => exact ok_of_noat (probe_noat (.north (.lo false .head 3)))
  | _ => dsimp only [Tile.Construction.Prefix.SealLN.spell,
      Tile.Construction.Prefix.SealLN.oddNamespace,
      Tile.Construction.Prefix.WorkingReset.resetEntry,
          Tile.Construction.Prefix.WorkingReset.returnExit]; ((
                                                                 first
                                                                     | (apply ok_of_stem
                                                                        (try simp only [Bool.false_eq_true, ↓reduceIte, ← String.append_assoc,
                                                                          String.reduceAppend])
                                                                        (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedBaseAtWalk Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace Tile.Construction.Labels.Inventory Tile.Checker.TreeStock Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads in (
                                                                  repeat (first
                                                                      | with_reducible apply StemIn.append
                                                                      | (exact stemIn_of_any (by decide)))))
                                                                        done)
                                                                     | (apply ok_of_noat
                                                                        (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedBaseAtWalk Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace Tile.Construction.Labels.Inventory Tile.Checker.TreeStock Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedFamOddHeads in (
                                                                  repeat (first
                                                                      | (with_reducible exact probe_noat _)
                                                                      | (with_reducible exact noAt_parity _)
                                                                      | (with_reducible exact noAt_nat _)
                                                                      | with_reducible apply noAt_append
                                                                      | (with_reducible apply noAt_ite)
                                                                      | (exact noAt_lit (by decide)))))
                                                                        done)))

theorem side0_noat : NoAt "#side0" := noAt_lit (by decide)

/-- **Core.** The odd Q6SER station labels by the hypothesis `hN`; the PROBE repair only
appends `#side0`. -/
theorem core_ok (hN : ∀ l : Tile.Construction.Prefix.PrefixStructuralReader.Label,
      '@' ∉ (Tile.Construction.Prefix.Spelling.labelSpell l).toList) :
    FaceOk Tile.Construction.FrameZero.Core.coreFamily := by
  intro i e l h
  rcases i with i | i | i | i | i | i
  · change (Tile.Construction.Prefix.OddFamily.stationTile i e).map
      Tile.Construction.Prefix.Spelling.labelSpell = some l at h
    obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ok_of_noat (hN m)
  · obtain ⟨r, hr⟩ := Tile.Construction.Prefix.WorkingReset.recipe.gen_surjective i
    change Tile.Construction.Prefix.WorkingReset.recipe.gen i e = some l at h
    rw [← hr] at h
    exact reset_role_ok r e l h
  · obtain ⟨r, hr⟩ := Tile.Construction.Prefix.Return.recipe.gen_surjective i
    change Tile.Construction.Prefix.Return.recipe.gen i e = some l at h
    rw [← hr] at h
    change (Tile.Construction.Prefix.Return.typedFaces r e).map
        Tile.Construction.Prefix.Return.spell = some l at h
    obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact return_port_ok m
  · obtain ⟨r, hr⟩ := Tile.Construction.Prefix.SealLN.recipe.gen_surjective i
    change Tile.Construction.Prefix.SealLN.recipe.gen i e = some l at h
    rw [← hr] at h
    change (Tile.Construction.Prefix.SealLN.typedFaces r e).map
        Tile.Construction.Prefix.SealLN.spell = some l at h
    obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact seal_port_ok m
  · change Tile.Construction.FrameZero.Probe.repair
      (Tile.Construction.Prefix.ProbeFamily.stringFamily.gen i) e = some l at h
    have hbase : ∀ f m, (Tile.Construction.Prefix.ProbeFamily.stringFamily.gen i) f = some m →
        NoAt m := by
      intro f m hm
      obtain ⟨a, _, rfl⟩ := Option.map_eq_some_iff.mp hm
      exact probe_noat a
    unfold Tile.Construction.FrameZero.Probe.repair at h
    split at h
    · simp only [Tile.Construction.Prefix.InventoryRepair.sideZeroFork] at h
      split_ifs at h
      · obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp h
        exact ok_of_noat (noAt_append (hbase _ m hm) side0_noat)
      · exact ok_of_noat (hbase e l h)
    · exact ok_of_noat (hbase e l h)
  · change (Tile.Construction.Prefix.ProbeResetLN.typedFaces i.val e).map
      Tile.Construction.Prefix.ProbeResetLN.spell = some l at h
    obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ok_of_noat (probe_reset_port_noat m)

/-- **The complete Z10B source base**, generator form. -/
theorem base_ok (hN : ∀ l : Tile.Construction.Prefix.PrefixStructuralReader.Label,
      '@' ∉ (Tile.Construction.Prefix.Spelling.labelSpell l).toList) :
    FaceOk Tile.Construction.FrameZero.Z10BStructural.base :=
  faceOk_union seed_ok (faceOk_union drop_ok (core_ok hN))

/-- **The complete Z10B source base**, stock form: a face label of a source tile that begins
with a head of `H` contains no `@`. -/
theorem base_stock_ok (hN : ∀ l : Tile.Construction.Prefix.PrefixStructuralReader.Label,
      '@' ∉ (Tile.Construction.Prefix.Spelling.labelSpell l).toList) :
    ∀ y ∈ Tile.Construction.FrameZero.Z10BStructural.base.stock, ∀ (d : Direction 3) (ℓ : String),
      y d = some ℓ → HeadIn H ℓ → '@' ∉ ℓ.toList := by
  intro y hy d ℓ hℓ
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp hy
  exact base_ok hN i d ℓ hℓ

end Tile.Construction.Family.OwnedBaseAtWalk



end

-- source: Tile.Construction.Family.OwnedSplit
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedSplit

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamOddHeads

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Spelling

/-- `Hrest` is the grammar list `Tile.Construction.Prefix.NorthStationHeads.HrestL`: the one
comparison of the literal list with its grammar. -/
theorem Hrest_toList : Hrest.map String.toList =
    Tile.Construction.Prefix.NorthStationHeads.HrestL := by
  decide +kernel

/-- The spelling of the reader port `ln o head 0` begins with `ln0H`. -/
theorem ln0_headIn : HeadIn [ln0H] (labelSpell (.north (.ln true .head ⟨0, by decide⟩))) := by
  unfold ln0H
  ((
      (dsimp only [labelSpell, northPortSpell, northBase, stateSpell, paritySpell,
          sourceName]
       simp only [Tile.Construction.Family.OwnedSplit.toString_zero, Tile.Construction.Family.OwnedSplit.toString_one, ↓reduceIte, ← String.append_assoc,
         String.reduceAppend]
       (open Tile Tile.Construction Tile.Construction.Family Tile.Construction.Family.OwnedFamOddHeads Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Spelling in (
           repeat (first
               | (exact headIn_of_any (by decide))
               | apply HeadIn.append))))))

end Tile.Construction.Family.OwnedSplit



end

-- source: Tile.Construction.Orientation.Heads
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.Heads

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Spelling

open Tile.Construction.Orientation.Projection

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Platform.Construction.simulator

theorem base_output (parity : Bool) :
    base parity xp = some (outputLabel parity) := by
  change ((Tile.Construction.Prefix.Decrement.reader parity false) xp).map labelSpell = _
  rw [Tile.Construction.Prefix.Decrement.reader_eq_raw] <;> rfl

end Tile.Construction.Orientation.Heads



end

-- source: Tile.Construction.Family.OwnedFrameZero
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFrameZero

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.ATAM.R5Service (Macro Side)

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.Owned

open Tile.Construction.Family.OwnedFrame

open Tile.Construction.Prefix.State (State)

open Tile.Construction.Prefix.PrefixStructuralReader (Label)

open Tile.Construction.Prefix.Spelling (labelSpell physicalSpell)

open Tile.Construction.Prefix.Station (stationPiece)

open Tile.Construction.Passes.Lift.TypedDriver (typedDriver)

open Tile.Construction.Model.ServiceInstallLayout (opp)

noncomputable section

/-- The fine heads are the grammar heads `Tile.Construction.Prefix.NorthStationHeads.oddHeadsL`: the
one comparison of the literal list with its grammar. -/
theorem oddHeads_toList : oddHeads.map String.toList =
    Tile.Construction.Prefix.NorthStationHeads.oddHeadsL := by
  decide +kernel

/-- **No face of any seam fork carries an odd-Q6SER-headed label** (four frames, two parities,
six faces, decided by the kernel from the generator: the output face is the RACE55
reset-terminal seam label, the others the PROBE terminal fork's labels). -/
theorem seamFork_off_oddL : ∀ (j : Fin 4) (p : Bool) (d : Direction 3),
    ∀ l ∈ (Tile.Construction.FrameZero.ApexSeamRepair.seamFork j p d).toList,
      ¬ Tile.Construction.Prefix.NorthStationHeads.HeadInL
          Tile.Construction.Prefix.NorthStationHeads.oddHeadsL l := by
  decide +kernel

theorem seamFork_off_odd : ∀ (j : Fin 4) (p : Bool) (d : Direction 3),
    ∀ l ∈ (Tile.Construction.FrameZero.ApexSeamRepair.seamFork j p d).toList, ¬ HeadIn oddHeads l :=
  fun j p d l hl h =>
    seamFork_off_oddL j p d l hl (Tile.Construction.Prefix.NorthStationHeads.headInL_of_mem
        oddHeads_toList h)

theorem suffix_length (j : Fin 4) (hj : j ≠ 0) :
    (Tile.Construction.Frames.Frozen.suffix j).toList.length = 3 := by
  fin_cases j
  · exact absurd rfl hj
  all_goals decide

theorem suffix_inj (j j' : Fin 4) (h : Tile.Construction.Frames.Frozen.suffix j =
    Tile.Construction.Frames.Frozen.suffix j') :
    j = j' := by
  fin_cases j <;> fin_cases j' <;> first | rfl | exact absurd h (by decide)

/-- Two nonzero frames with the same framed label are the same frame. -/
theorem frame_eq_of_label {j j' : Fin 4} (hj : j ≠ 0) (hj' : j' ≠ 0) {a b : String}
    (h : Tile.Construction.Frames.Frozen.label j a = Tile.Construction.Frames.Frozen.label j' b) :
        j = j' := by
  apply suffix_inj
  apply String.toList_injective
  have h' := congrArg String.toList h
  simp only [Tile.Construction.Frames.Frozen.label, String.toList_append] at h'
  exact List.append_inj_right' h' (by rw [suffix_length j hj, suffix_length j' hj'])

/-- A nonzero frame suffix contains `@`. -/
theorem at_mem_suffix (j : Fin 4) (hj : j ≠ 0) (a : String) :
    '@' ∈ (Tile.Construction.Frames.Frozen.label j a).toList := by
  simp only [Tile.Construction.Frames.Frozen.label, String.toList_append, List.mem_append]
  right
  fin_cases j
  · exact absurd rfl hj
  all_goals decide

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : Tile.Construction.Model.Witness.R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code hcode)

theorem z10b_stock (j' : Fin 4) (x : PhysicalTile 3 String) :
    x ∈ (Inv.family (.z10b j')).stock ↔ ∃ y ∈ Tile.Construction.FrameZero.Z10BStructural.base.stock,
      Tile.Construction.Frames.Frozen.tile j' y = x := by
  change x ∈ (Tile.Construction.Frames.Frozen.family j'
      Tile.Construction.FrameZero.Z10BStructural.base).stock ↔ _
  rw [Tile.Construction.Frames.Frozen.stock_family, Finset.mem_image]

end

end Tile.Construction.Family.OwnedFrameZero



end

-- source: Tile.Construction.Family.OwnedSpellInjNoAt
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedSpellInjNoAt

open Tile.Construction.Prefix.State

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Spelling

open Tile.Construction.Family.OwnedSpellInjChars

open Tile.Construction.Family.OwnedSpellInjFree

theorem noAt_free {a : List Char} (h : Free a) : NoAt a :=
  fun hm => absurd (h '@' hm) (by decide)

theorem noAt_lit {a : List Char} (h : a.all (fun c => c != '@') = true) : NoAt a :=
  fun hm => absurd (List.all_eq_true.mp h '@' hm) (by decide)

theorem noAt_append {a b : List Char} (ha : NoAt a) (hb : NoAt b) : NoAt (a ++ b) :=
  fun hm => (List.mem_append.mp hm).elim ha hb

theorem noAt_transition (tr : Transition) : NoAt (transitionChars tr) := by
  unfold transitionChars
  ((
      
          repeat (first
            | with_reducible exact noAt_free (free_parity _)
            | with_reducible exact noAt_free (free_bool _)
            | with_reducible exact noAt_free (free_nat _)
            | with_reducible exact noAt_free (free_name _)
            | with_reducible exact noAt_free (free_state _ _)
            | with_reducible exact noAt_free (free_storeEdge _)
            | with_reducible exact noAt_free (free_dir _)
            | with_reducible apply noAt_append
            | exact noAt_lit (by decide))))

theorem noAt_north (g : NorthPort) : NoAt (northPortChars g) := by
  cases g <;> dsimp only [northPortChars, northBaseChars] <;> ((
                                                                  
                                                                      repeat (first
                                                                        | with_reducible exact noAt_transition _
                                                                        | with_reducible exact noAt_free (free_parity _)
                                                                        | with_reducible exact noAt_free (free_bool _)
                                                                        | with_reducible exact noAt_free (free_nat _)
                                                                        | with_reducible exact noAt_free (free_state _ _)
                                                                        | with_reducible exact noAt_free (free_storeEdge _)
                                                                        | with_reducible exact noAt_free (free_dir _)
                                                                        | with_reducible apply noAt_append
                                                                        | exact noAt_lit (by decide))))

theorem noAt_guide (p : Parity) (s : State) (port : GuidePort) :
    NoAt (guidePortChars p s port) := by
  cases port <;> dsimp only [guidePortChars] <;> ((
                                                     
                                                         repeat (first
                                                           | with_reducible exact noAt_free (free_parity _)
                                                           | with_reducible exact noAt_free (free_bool _)
                                                           | with_reducible exact noAt_free (free_nat _)
                                                           | with_reducible exact noAt_free (free_name _)
                                                           | with_reducible exact noAt_free (free_state _ _)
                                                           | with_reducible exact noAt_free (free_storeEdge _)
                                                           | with_reducible exact noAt_free (free_dir _)
                                                           | with_reducible apply noAt_append
                                                           | exact noAt_lit (by decide))))

theorem noAt_resetKey (k : ResetKey) : NoAt (resetKeyChars k) := by
  cases k <;> dsimp only [resetKeyChars] <;> ((
                                                 
                                                     repeat (first
                                                       | with_reducible exact noAt_free (free_parity _)
                                                       | with_reducible exact noAt_free (free_bool _)
                                                       | with_reducible exact noAt_free (free_nat _)
                                                       | with_reducible exact noAt_free (free_name _)
                                                       | with_reducible exact noAt_free (free_state _ _)
                                                       | with_reducible exact noAt_free (free_storeEdge _)
                                                       | with_reducible exact noAt_free (free_dir _)
                                                       | with_reducible apply noAt_append
                                                       | exact noAt_lit (by decide))))

/-- The character form of every station label is free of `@`; recursion on the `downDown`
wrapper. -/
theorem noAt_label : ∀ l : Label, NoAt (labelChars l)
  | .north g => noAt_north g
  | .downDown g =>
      show NoAt (['z', '9', '-', 'd', 'o', 'w', 'n', '[', 'z', '9', '-', 'd', 'o', 'w', 'n', '['] ++ labelChars g ++ [']', ']']) from
        noAt_append (noAt_append (noAt_lit (by decide)) (noAt_label g)) (noAt_lit (by decide))
  | .entryRoute => noAt_lit (by decide)
  | .guide p s port => noAt_guide p s port
  | .resetStart p key =>
      show NoAt (['c', '4', '3', '-', 'r', '1', '-', 'r', 'e', 's', 'e', 't', '-', 's', 't', 'a', 'r', 't', '['] ++ parityChars p ++ [','] ++
        resetKeyChars key ++ [']']) from
        noAt_append (noAt_append (noAt_append (noAt_append (noAt_lit (by decide))
          (noAt_free (free_parity p))) (noAt_lit (by decide))) (noAt_resetKey key))
          (noAt_lit (by decide))
  | .doubleIn p s b => by
      show NoAt (['c', '4', '3', '-', 'r', '1', '-', 'Q', '6', 'S', 'E', 'R', '-', 'd', 'o', 'u', 'b', 'l', 'e', '-', 'i', 'n', '['] ++ parityChars p ++ [','] ++
        nameChars s ++ [','] ++ boolChars b ++ [']'])
      ((
          
              repeat (first
                | with_reducible exact noAt_free (free_parity _)
                | with_reducible exact noAt_free (free_bool _)
                | with_reducible exact noAt_free (free_nat _)
                | with_reducible exact noAt_free (free_name _)
                | with_reducible exact noAt_free (free_state _ _)
                | with_reducible exact noAt_free (free_storeEdge _)
                | with_reducible exact noAt_free (free_dir _)
                | with_reducible apply noAt_append
                | exact noAt_lit (by decide))))
  | .doubleOut p s b => by
      show NoAt (['c', '4', '3', '-', 'r', '1', '-', 'Q', '6', 'S', 'E', 'R', '-', 'd', 'o', 'u', 'b', 'l', 'e', '-', 'o', 'u', 't', '['] ++ parityChars p ++ [','] ++
        nameChars s ++ [','] ++ boolChars b ++ [']'])
      ((
          
              repeat (first
                | with_reducible exact noAt_free (free_parity _)
                | with_reducible exact noAt_free (free_bool _)
                | with_reducible exact noAt_free (free_nat _)
                | with_reducible exact noAt_free (free_name _)
                | with_reducible exact noAt_free (free_state _ _)
                | with_reducible exact noAt_free (free_storeEdge _)
                | with_reducible exact noAt_free (free_dir _)
                | with_reducible apply noAt_append
                | exact noAt_lit (by decide))))
  | .doubleEdge p s b i => by
      show NoAt (['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'Q', '6', 'S', 'E', 'R', ',', 'd', 'o', 'u', 'b', 'l', 'e', '-', 's', 't', 'o', 'r', 'e', ','] ++ parityChars p ++
        [','] ++ nameChars s ++ [','] ++ boolChars b ++ [','] ++
        natChars i.val ++ [']'])
      ((
          
              repeat (first
                | with_reducible exact noAt_free (free_parity _)
                | with_reducible exact noAt_free (free_bool _)
                | with_reducible exact noAt_free (free_nat _)
                | with_reducible exact noAt_free (free_name _)
                | with_reducible exact noAt_free (free_state _ _)
                | with_reducible exact noAt_free (free_storeEdge _)
                | with_reducible exact noAt_free (free_dir _)
                | with_reducible apply noAt_append
                | exact noAt_lit (by decide))))
  | .markIn p s =>
      show NoAt (['c', '4', '3', '-', 'r', '1', '-', 'Q', '6', 'S', 'E', 'A', 'L', '-', 'm', 'a', 'r', 'k', '['] ++ guidePortChars p s GuidePort.entrance ++
        [']']) from
        noAt_append (noAt_append (noAt_lit (by decide)) (noAt_guide p s _))
          (noAt_lit (by decide))
  | .markEdge p s i =>
      show NoAt (['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'Q', '6', 'S', 'E', 'A', 'L', ',', 'm', 'a', 'r', 'k', ','] ++
        guidePortChars p s GuidePort.entrance ++ [','] ++ natChars i ++ [']']) from
        noAt_append (noAt_append (noAt_append (noAt_append (noAt_lit (by decide))
          (noAt_guide p s _)) (noAt_lit (by decide))) (noAt_free (free_nat i)))
          (noAt_lit (by decide))
  | .backwriteIn => noAt_lit (by decide)
  | .backwriteEdge i => by
      show NoAt (['c', '4', '3', '-', 'r', '1', '-', 'e', 'd', 'g', 'e', '[', 'Q', '6', 'S', 'E', 'R', ',', 'b', 'a', 'c', 'k', 'w', 'r', 'i', 't', 'e', ',', 'o', ','] ++ natChars i.val ++ [']'])
      ((
          
              repeat (first
                | with_reducible exact noAt_free (free_parity _)
                | with_reducible exact noAt_free (free_bool _)
                | with_reducible exact noAt_free (free_nat _)
                | with_reducible exact noAt_free (free_name _)
                | with_reducible exact noAt_free (free_state _ _)
                | with_reducible exact noAt_free (free_storeEdge _)
                | with_reducible exact noAt_free (free_dir _)
                | with_reducible apply noAt_append
                | exact noAt_lit (by decide))))
  | .backwriteResume => noAt_lit (by decide)

/-- **No typed Q6SER station label spelling contains the frame delimiter `@`.** -/
theorem labelSpell_no_at (l : Label) : '@' ∉ (labelSpell l).toList := by
  rewrite [labelSpell_eq, String.toList_ofList]
  exact noAt_label l

/-- The named input `Tile.Construction.Family.OwnedFrameZero.OddNoAt`. -/
theorem oddNoAt : Tile.Construction.Family.OwnedFrameZero.OddNoAt := labelSpell_no_at

end Tile.Construction.Family.OwnedSpellInjNoAt



end

-- source: Tile.Construction.Family.OwnedPresent
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedPresent

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (pos xm xp zm)

open Tile.ATAM.R5Service (Macro Side)

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.Owned

open Tile.Construction.Family.OwnedFrame

open Tile.Construction.Family.OwnedFrameZero

open Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamOddHeads (headIn_of_any)

open Tile.Construction.Family.OwnedSplit

open Tile.Construction.Prefix.State (State)

open Tile.Construction.Prefix.PrefixStructuralReader (Label)

open Tile.Construction.Prefix.Spelling (labelSpell physicalSpell)

open Tile.Construction.Prefix.Station (stationPiece)

open Tile.Construction.Passes.Lift.TypedDriver (typedDriver)

open Tile.Construction.Model.ServiceInstallLayout (opp)

/-- A head list each of whose heads extends a head of `H'` has the smaller namespace. -/
theorem headIn_of_cover {H H' : List String}
    (hc : ∀ h ∈ H, (H'.any fun p => p.toList.isPrefixOf h.toList) = true) {ℓ : String}
    (h : HeadIn H ℓ) : HeadIn H' ℓ := by
  obtain ⟨p, hp, hpre⟩ := h
  obtain ⟨q, hq, hqp⟩ := List.any_eq_true.mp (hc p hp)
  exact ⟨q, hq, (List.isPrefixOf_iff_prefix.mp hqp).trans hpre⟩

theorem cover_rest_oddL :
    ∀ c ∈ loH.toList :: ln0H.toList :: Tile.Construction.Prefix.NorthStationHeads.HrestL,
      (Tile.Construction.Prefix.NorthStationHeads.oddHeadsL.any fun q => q.isPrefixOf c) =
          true := by
  decide +kernel

theorem cover_rest_odd :
    ∀ h ∈ loH :: ln0H :: Hrest,
      (oddHeads.any fun p => p.toList.isPrefixOf h.toList) = true := by
  intro h hh
  have hm : (loH :: ln0H :: Hrest).map String.toList =
      loH.toList :: ln0H.toList :: Tile.Construction.Prefix.NorthStationHeads.HrestL := by
    rw [List.map_cons, List.map_cons, Hrest_toList]
  obtain ⟨q, hq, hpre⟩ :=
    List.any_eq_true.mp
        (cover_rest_oddL h.toList (Tile.Construction.Prefix.NorthStationHeads.mem_of_map hm hh))
  rw [← oddHeads_toList] at hq
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
  exact List.any_eq_true.mpr ⟨p, hp, hpre⟩

/-- **`loH`, `ln0H`, `Hrest` refine `oddHeads`.** -/
theorem headIn_odd_of_rest {ℓ : String} (h : HeadIn (loH :: ln0H :: Hrest) ℓ) :
    HeadIn oddHeads ℓ :=
  headIn_of_cover cover_rest_odd h

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : Tile.Construction.Model.Witness.R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code hcode)

end Tile.Construction.Family.OwnedPresent



end

-- source: Tile.Construction.Family.OwnedBaseAt
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedBaseAt

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.ATAM.R5Service (Macro Side)

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.Owned

open Tile.Construction.Family.OwnedFrame

open Tile.Construction.Family.OwnedFrameZero

open Tile.Construction.Family.OwnedSource

open Tile.Construction.Model.ServiceInstallLayout (opp)

noncomputable section

/-- The head list of the walk is `oddHeads`: both have the character lists of the grammar
`Tile.Construction.Prefix.NorthStationHeads.oddHeadsL`. -/
theorem walk_heads : Tile.Construction.Family.OwnedBaseAtWalk.H =
    Tile.Construction.Family.OwnedFrameZero.oddHeads :=
  Tile.Construction.Prefix.NorthStationHeads.eq_of_map_toList
      Tile.Construction.Family.OwnedBaseAtWalk.H_toList
      Tile.Construction.Family.OwnedFrameZero.oddHeads_toList

/-- **`BaseOddNoAt` from `OddNoAt`**, by the structural walk of the source base. -/
theorem baseOddNoAt (hN : Tile.Construction.Family.OwnedFrameZero.OddNoAt) : BaseOddNoAt := by
  intro y hy d ℓ hℓ hh
  rw [← walk_heads] at hh
  exact Tile.Construction.Family.OwnedBaseAtWalk.base_stock_ok hN y hy d ℓ hℓ hh

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : Tile.Construction.Model.Witness.R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code hcode)

end

end Tile.Construction.Family.OwnedBaseAt



end

-- source: Tile.Construction.Family.OwnedSpecial
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedSpecial

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (pos xm xp zm)

open Tile.ATAM.R5Service (Macro Side)

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.Owned

open Tile.Construction.Family.OwnedFrame

open Tile.Construction.Family.OwnedFrameZero

open Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamOddHeads (headIn_of_any)

open Tile.Construction.Family.OwnedSplit

open Tile.Construction.Family.OwnedPresent

open Tile.Construction.Prefix.State (State)

open Tile.Construction.Prefix.Spelling

open Tile.Construction.Model.ServiceInstallLayout (opp)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : Tile.Construction.Model.Witness.R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code hcode)

theorem cons_of_ln0 {ℓ : String} (h : HeadIn [ln0H] ℓ) : HeadIn (ln0H :: Hrest) ℓ :=
  headIn_mono h (fun p hp => by
    rcases List.mem_singleton.mp hp with rfl
    exact List.mem_cons_self)

end Tile.Construction.Family.OwnedSpecial



end

-- source: Tile.Construction.Family.OwnedBaseAtClosed
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedBaseAtClosed

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.Owned

open Tile.Construction.Family.OwnedBaseAt

/-- **The weak base fact holds.** -/
theorem baseOddNoAt_closed : BaseOddNoAt :=
  baseOddNoAt Tile.Construction.Family.OwnedSpellInjNoAt.oddNoAt

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  (D : Tile.Construction.Model.Witness.R5CodeData Tile.Construction.Platform.TileNumbering.platform
      Tile.Construction.Platform.TileNumbering.tileIndex code hcode)

end Tile.Construction.Family.OwnedBaseAtClosed



end

-- source: Tile.Construction.Head.OwnershipOdd
section

set_option autoImplicit false

namespace Tile.Construction.Head.OwnershipOdd

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Spelling

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic Tile.Construction.Orientation.Heads

open Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFrame

open Tile.Construction.Family.OwnedFrameZero

open Tile.Construction.Family.OwnedFamHeads Tile.Construction.Family.OwnedSplit

open Tile.Construction.Family.OwnedPresent

open Tile.Construction.Family.OwnedSpecial

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

theorem head_rest : HeadIn (ln0H :: Hrest) headLabel :=
  cons_of_ln0 ln0_headIn

theorem head_odd : HeadIn oddHeads headLabel :=
  headIn_odd_of_rest (headIn_mono head_rest
    (fun _ hp => List.mem_cons_of_mem _ hp))

theorem head_no_at : '@' ∉ headLabel.toList :=
  Tile.Construction.Family.OwnedSpellInjNoAt.oddNoAt (.north (.ln true .head 0))

theorem output_eq (turn : Fin 4) :
    Tile.Construction.Frames.Frozen.tile turn (base true) (turnJ turn xp) =
      some (Tile.Construction.Frames.Frozen.label turn headLabel) := by
  rw [tile_face, base_output] <;> rfl

/-- The actual Z10B owner, with cross-frame aliases eliminated using the
proved weak no-at-sign theorem on the complete source base. -/
theorem owned_z10b_proof (turn j : Fin 4) :
    FamOwned Tile.Construction.Family.Owned.Sz (Tile.Construction.Frames.Frozen.tile turn)
        (turnJ turn)
      Dom Exempt (.z10b j) := by
  intro u hu e he x hx hxe _hs
  change u = base true at hu
  subst u
  have heq : e = xp := by
    by_contra h
    exact he h
  subst e
  rw [output_eq] at hxe
  have hin : HeadIn oddHeads (Tile.Construction.Frames.Frozen.label turn headLabel) :=
      head_odd.append _
  rcases Tile.Construction.Family.ExemptWorld.mem_installed_family_cases hx with
      ⟨hx', _⟩ | ⟨j', p, _, rfl, _⟩
  · obtain ⟨y, hy, rfl⟩ := (z10b_stock j x).mp hx'
    by_cases hj : j = turn
    · subst j
      exact Finset.mem_image.mpr ⟨y, hy, rfl⟩
    · exfalso
      rw [Tile.Construction.Frames.Frozen.tile_apply] at hxe
      obtain ⟨ly, hly, hlab⟩ := Option.map_eq_some_iff.mp hxe
      by_cases h0 : turn = 0
      · rw [h0, Tile.Construction.Frames.Frozen.label_zero] at hlab
        have hj0 : j ≠ 0 := fun h => hj (h.trans h0.symm)
        exact head_no_at (hlab ▸ at_mem_suffix j hj0 ly)
      · by_cases hj0 : j = 0
        · rw [hj0, Tile.Construction.Frames.Frozen.label_zero] at hlab
          have hiny : HeadIn oddHeads ly := by rw [hlab]; exact hin
          exact Tile.Construction.Family.OwnedBaseAtClosed.baseOddNoAt_closed y hy _ ly hly hiny
            (hlab ▸ at_mem_suffix turn h0 headLabel)
        · exact hj (frame_eq_of_label hj0 h0 hlab)
  · exfalso
    exact seamFork_off_odd j' p _ _
      (by rw [hxe]; exact Option.mem_toList.mpr rfl) hin

end Tile.Construction.Head.OwnershipOdd



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Head in
open Tile.Construction.Head.OwnershipOdd in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Prefix.PrefixStructuralReader in
open Tile.Construction.Prefix.Spelling in
open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic in
open Tile.Construction.Orientation.Heads in
open Tile.Construction.Family.OwnedCore in
open Tile.Construction.Family.OwnedFrame in
open Tile.Construction.Family.OwnedFrameZero in
open Tile.Construction.Family.OwnedFamHeads in
open Tile.Construction.Family.OwnedSplit in
open Tile.Construction.Family.OwnedSpecial in
theorem solution :
    ∀ (turn j : Fin 4),
    FamOwned Tile.Construction.Family.Owned.Sz (Tile.Construction.Frames.Frozen.tile turn)
        (turnJ turn)
      Dom Exempt (.z10b j) :=
  @Tile.Construction.Head.OwnershipOdd.owned_z10b_proof
end
