-- Prove2me | solution 1 for Tile.Construction.Head.ContactEven.F_no_receiver
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-27T21:13:54.989611+00:00
-- url     : https://prove2.me/submissions/e9aca9ae-2df0-4fbb-b12e-dfe8e22451ac

import Definitions.hex_13.hex_7b.Def_Tile_Construction_Passes_Delay_DepositCatalogForeign
import Theorems.hex_32.hex_9c.Thm_Tile_Construction_Head_EvenFExclusion_FTdm_tdm_stem
import Theorems.hex_e3.hex_f4.Thm_Tile_Construction_Head_EvenFExclusion_FTdn_tdn_stem
import Theorems.hex_e2.hex_84.Thm_Tile_Construction_Head_EvenFExclusion_FTrv_trv_stem
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import Mathlib.Data.String.Basic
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
import Init.Data.List.FinRange
import Init.Data.List.OfFn
import Init.Data.List.Perm
import Init.Data.Nat.Basic
import Init.Data.Nat.Bitwise.Basic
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
import Init.Data.ToString.Basic
import Init.Data.Zero
import Init.Omega.Coeffs
import Init.Omega.Constraint
import Init.Omega.IntList
import Init.Omega.LinearCombo
import Init.Prelude
import Init.PropLemmas
import Init.SizeOf
import Init.WF
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.List.Basic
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
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.SProd
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Function.Defs
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Tactic
import Init.Data.BitVec.Basic
import Init.Data.Sum.Basic
import Init.Data.UInt.Basic
import Init.Data.UInt.BasicAux
import Init.GetElem
import Mathlib
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.List.Monad
import Std.Data.String.ToNat
import Init.Control.Id
import Init.Data.Array.Basic
import Init.Data.Bool
import Init.Data.List.BasicAux
import Init.Data.List.Sublist
import Init.Data.Nat.Lemmas
import Init.Util
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Multiset.Filter
import Aesop.Search.Queue
import Aesop.Tree.UnsafeQueue
import Batteries.Data.MLList.Basic
import Init.Data.Array.DecidableEq
import Init.Data.Int.DivMod.Basic
import Init.Data.List.Lemmas
import Init.Data.List.Zip
import Init.Data.String.Lemmas.Splits
import Init.Data.String.Lemmas.StringOrder
import Init.System.IO
import Lean.Elab.DocString.Builtin
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk
import Mathlib.Computability.ContextFreeGrammar
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Option
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bits
import Mathlib.Data.PNat.Xgcd
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Logic.Function.Basic
import Mathlib.Order.Basic
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Defs.Prop
import Mathlib.Order.Hom.Basic
import Mathlib.Order.Lattice
import Mathlib.Order.PropInstances
import Mathlib.Order.RelIso.Basic
import Mathlib.Tactic.NormNum.Result
import Mathlib.Topology.MetricSpace.Antilipschitz
import Std.Http.Protocol.H1
import Std.Http.Test.Helpers
import Batteries.Data.Fin.Lemmas
import Init.Classical
import Init.Control.Basic
import Init.Data.Iterators.Basic
import Init.Data.Iterators.Consumers.Collect
import Init.Data.Iterators.Consumers.Loop
import Init.Data.Iterators.Consumers.Monadic.Collect
import Init.Data.Iterators.Consumers.Monadic.Loop
import Init.Data.Iterators.Lemmas.Consumers.Loop
import Init.Data.List.Sort.Basic
import Init.Data.Nat.Coprime
import Init.Data.Nat.Div.Basic
import Init.Data.Nat.Gcd
import Init.Data.Nat.Internal.Linear
import Init.Data.Nat.Log2
import Init.Data.Ord.String
import Init.Data.Order.Factories
import Init.Data.Order.PackageFactories
import Init.Data.Rat.Basic
import Init.Data.String.Lemmas.Pattern.Basic
import Init.Data.String.Lemmas.Pattern.String.Basic
import Init.Data.Vector.Basic
import Init.Ext
import Init.Tactics
import Init.WFExtrinsicFix
import Lean
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Fin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Int
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Notation.Prod
import Mathlib.Algebra.Order.CauSeq.Basic
import Mathlib.Algebra.Order.CauSeq.Completion
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.Ring.Unbundled.Rat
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
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Init
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.Int.SuccPred
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sort
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Multiset.Pi
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.NNReal.Defs
import Mathlib.Data.Nat.BinaryRec
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.SuccPred
import Mathlib.Data.Option.NAry
import Mathlib.Data.PNat.Notation
import Mathlib.Data.Quot
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Rel
import Mathlib.Data.Set.BooleanAlgebra
import Mathlib.Data.Set.CoeSort
import Mathlib.Data.Set.Operations
import Mathlib.Logic.Basic
import Mathlib.Logic.ExistsUnique
import Mathlib.Logic.Function.Iterate
import Mathlib.Order.BooleanAlgebra.Defs
import Mathlib.Order.BooleanAlgebra.Set
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Order.Bounds.Defs
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.CompleteLattice.Defs
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Defs
import Mathlib.Order.ConditionallyCompletePartialOrder.Defs
import Mathlib.Order.Directed
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Fin.Basic
import Mathlib.Order.GaloisConnection.Basic
import Mathlib.Order.GaloisConnection.Defs
import Mathlib.Order.Lex
import Mathlib.Order.Notation
import Mathlib.Order.OrderDual
import Mathlib.Order.PiLex
import Mathlib.Order.RelClasses
import Mathlib.Order.SetNotation
import Mathlib.Order.SuccPred.Basic
import Mathlib.Order.TypeTags
import Mathlib.Order.WithBot
import Mathlib.Tactic.Abel
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Bornology.Basic
import Mathlib.Topology.Bornology.Constructions
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Defs.Induced
import Mathlib.Topology.EMetricSpace.Defs
import Mathlib.Topology.Instances.Int
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order
import Mathlib.Topology.UniformSpace.Basic
import Mathlib.Topology.UniformSpace.Defs
import Mathlib.Topology.UniformSpace.OfFun
import Init.Coe
import Init.Control.Reader
import Init.Control.StateRef
import Init.Data.BitVec.BasicAux
import Init.Data.Format.Basic
import Init.Data.Format.Instances
import Init.Data.Hashable
import Init.Data.Iterators.Combinators.FilterMap
import Init.Data.Iterators.Combinators.Monadic.FilterMap
import Init.Data.Iterators.PostconditionMonad
import Init.Data.Nat.Power2.Basic
import Init.Data.Option.BasicAux
import Init.Data.Ord.UInt
import Init.Data.ToString.Name
import Init.Dynamic
import Init.Meta.Defs
import Init.System.IOError
import Init.System.ST
import Lean.Elab.Tactic
import Std.Data.DHashMap.Basic
import Std.Data.DHashMap.Internal.Defs
import Std.Data.DHashMap.Raw
import Std.Data.DHashMap.RawDef
import Std.Data.DTreeMap.Basic
import Std.Data.DTreeMap.Internal.Def
import Std.Data.DTreeMap.Internal.Operations
import Std.Data.DTreeMap.Internal.Queries
import Std.Data.HashMap.Basic
import Std.Data.TreeMap.Basic
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.EuclideanDomain.Defs
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.BourbakiWitt
import Mathlib.Order.Disjoint
import Mathlib.Order.Heyting.Basic
import Init.Data.Nat.ToString
import Init.Data.Option.Lemmas
import Lean.Elab.Tactic.Omega
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Tactic.Tauto
import Mathlib.Data.Finset.Fold
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Multiset.Fold
import Mathlib.Logic.Nonempty
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.Nat
import Batteries.Tactic.OpenPrivate

open private IsValidSearchFrom.splitFromSteps_eq_extend_split from Init.Data.String.Lemmas.Pattern.Split.Basic

open private splitFromSteps from Init.Data.String.Lemmas.Pattern.Split.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Labels.StringReplaceCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Labels.StringReplaceCertificate

open String String.Slice String.Slice.Pattern String.Slice.Pattern.Model

theorem slice_concat {s : Slice} (p q r : s.Pos) (hpq : p ≤ q) (hqr : q ≤ r) :
    (s.slice p q hpq).copy ++ (s.slice q r hqr).copy =
      (s.slice p r (Std.le_trans hpq hqr)).copy := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append, Slice.toByteArray_copy_slice]
  exact (ByteArray.extract_eq_extract_append_extract q.offset.byteIdx hpq hqr).symm

theorem split_ne_nil {s : Slice} (p : s.Pos) (steps : List (SearchStep s)) :
    splitFromSteps p steps ≠ [] := by
  induction steps generalizing p with
  | nil => simp [splitFromSteps]
  | cons step steps ih => cases step <;> simp [splitFromSteps, ih]

/-- The rendered split list agrees with the certificate output, with an
initial unchanged interval retained explicitly. -/
theorem intercalate_split {s : Slice} {pattern : String} {p : s.Pos}
    {steps : List (SearchStep s)} (valid : IsValidSearchFrom pattern p steps)
    (replacement : String) (first : s.Pos) (hle : first ≤ p) :
    String.intercalate replacement ((splitFromSteps first steps).map (fun x => x.toSlice.copy)) =
      (s.slice first p hle).copy ++ output replacement steps := by
  induction valid generalizing first with
  | endPos => simp [splitFromSteps, output]
  | @matched steps p q hm hv ih =>
    simp only [splitFromSteps, List.map_cons]
    rw [String.intercalate_cons_of_ne_nil (by simpa using split_ne_nil q steps)]
    rw [ih q (Std.le_refl _)]
    simp [output, chunk, String.append_assoc, Slice.subslice!_eq_subslice hle]
  | @mismatched steps p q hpq hn hv ih =>
    rw [show splitFromSteps first (.rejected p q :: steps) = splitFromSteps first steps from rfl]
    rw [ih first (Std.le_trans hle (Std.le_of_lt hpq))]
    simp only [output, List.map_cons, List.foldr_cons, chunk]
    rw [← Slice.slice_eq_slice! (h := Std.le_of_lt hpq), ← String.append_assoc,
      slice_concat first p q hle (Std.le_of_lt hpq)]

theorem fold_chunks {s : Slice} (replacement acc : String) (steps : List (SearchStep s)) :
    steps.foldl (fun a step => a ++ chunk replacement step) acc = acc ++
        output replacement steps := by
  induction steps generalizing acc with
  | nil => simp [output]
  | cons step steps ih => simp [List.foldl_cons, ih, output, String.append_assoc]

/-- Any valid grouped-interval search certificate computes the actual library
replacement. This uses the searcher's semantic contract, not its implementation. -/
theorem replace_of_certificate (s pattern replacement : String) (hp : pattern ≠ "")
    (steps : List (SearchStep s.toSlice))
    (valid : IsValidSearchFrom pattern s.toSlice.startPos steps) :
    s.replace pattern replacement = output replacement steps := by
  letI := ForwardStringSearcher.lawfulToForwardSearcherModel hp
  letI := ForwardStringSearcher.strictPatternModel hp
  have actual : IsValidSearchFrom pattern s.toSlice.startPos
      (ToForwardSearcher.toSearcher pattern s.toSlice).toList :=
    LawfulToForwardSearcherModel.isValidSearchFrom_toList s.toSlice
  have same : splitFromSteps s.toSlice.startPos
      (ToForwardSearcher.toSearcher pattern s.toSlice).toList =
      splitFromSteps s.toSlice.startPos steps := by
    rw [IsValidSearchFrom.splitFromSteps_eq_extend_split pattern _ _ _ (Std.le_refl _)
        (by intro p h h'; exact False.elim ((Std.not_lt_of_ge h) h')) actual,
      IsValidSearchFrom.splitFromSteps_eq_extend_split pattern _ _ _ (Std.le_refl _)
        (by intro p h h'; exact False.elim ((Std.not_lt_of_ge h) h')) valid]
  have houtput := congrArg
    (fun xs => String.intercalate replacement (xs.map (fun x => x.toSlice.copy))) same
  rw [intercalate_split actual replacement _ (Std.le_refl _),
    intercalate_split valid replacement _ (Std.le_refl _)] at houtput
  simp only [Slice.copy_slice_self, String.empty_append] at houtput
  unfold String.replace String.Slice.replace
  rw [← Std.Iter.foldl_toList]
  change _ = output replacement steps
  trans (ToForwardSearcher.toSearcher pattern s.toSlice).toList.foldl
    (fun a step => a ++ chunk replacement step) ""
  · congr 1
    funext a step
    cases step <;> simp [chunk, String.ToSlice.toSlice]
  · rw [fold_chunks, String.empty_append, houtput]

end Tile.Construction.Labels.StringReplaceCertificate



end

-- source: Tile.Construction.Family.Inventory
section

set_option autoImplicit false

namespace Tile.Construction.Family

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

attribute [instance] Tile.Construction.Family.Family.fintype

namespace Family

variable {Label : Type} [DecidableEq Label]

theorem stock_lift {Label₀ : Type} [DecidableEq Label₀] (ι : Label₀ → Label)
    (F : Family Label₀) : (F.lift ι).stock = F.stock.image (GlueLift.liftTile ι) :=
  stock_map _ F

end Family

attribute [instance] Tile.Construction.Family.Inventory.fintype

end Tile.Construction.Family

namespace Tile.Construction.Family.Inventory

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

variable {Label : Type} [DecidableEq Label]

end Tile.Construction.Family.Inventory



end

-- source: Tile.Construction.Family.Frames
section

set_option autoImplicit false

namespace Tile.Construction.Family

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

namespace FrameAction

variable {Label : Type}

/-- On a frame-0 tile the standard rotation is the side tile: turned by `ρ^k`, every
label tagged `k` (`PassDriverReturnSides.sideTile`). -/
theorem standard_rotateTile_tag0 (Label₀ : Type) (k : Fin 4) (t : PhysicalTile 3 Label₀) :
    (standard Label₀).rotateTile k (GlueLift.liftTile (tag0 Label₀) t) =
      GlueLift.liftTile (fun l => (l, k))
        (Tile.ATAM.rotateTile (Tile.Construction.Native.QT.rhoPow k.val) t) := by
  have h0 : ∀ j : Fin 4, (0 : Fin 4) + j = j := by decide
  funext d
  simp only [rotateTile_apply, standard_rotDir_symm_apply, standard_rotLabel,
    GlueLift.liftTile_apply, Tile.ATAM.rotateTile, Option.map_map]
  congr 1
  funext l
  simp [tagAdd, tag0, h0]

end FrameAction

namespace Family

variable {Label : Type} [DecidableEq Label]

theorem stock_frame (A : FrameAction Label) (k : Fin 4) (F : Family Label) :
    (F.frame A k).stock = F.stock.image (A.rotateTile k) :=
  stock_map _ _

end Family

end Tile.Construction.Family



end

-- source: Tile.Construction.Family.F0TaggedCore
section

set_option autoImplicit false

namespace Tile.Construction.Family.F0TaggedCore

open Tile.Checker.FiniteSingletonTrace

theorem stock_plainTagged_image (F : Family String) :
    (plainTagged F).stock =
      F.stock.image (Tile.ATAM.GlueLift.liftTile (FrameAction.tag0 String)) := by
  exact Tile.Construction.Family.Family.stock_lift (FrameAction.tag0 String) F

theorem mem_plainTagged_iff (F : Family String) (t : PhysicalTile 3 FGlue) :
    t ∈ (plainTagged F).stock ↔
      ∃ s ∈ F.stock,
        Tile.ATAM.GlueLift.liftTile (FrameAction.tag0 String) s = t := by
  rw [stock_plainTagged_image]
  exact Finset.mem_image

end Tile.Construction.Family.F0TaggedCore



end

-- source: Tile.Construction.Prefix.ProbeTailForkReplacementDesign
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.ProbeTailForkReplacementDesign

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

theorem newFork_output (j s : Fin 4) (p : Bool) :
    newFork j s p (outputDir j) = some (seamLabel s p) := by
  unfold newFork
  exact if_pos rfl

theorem newFork_off_output (j s : Fin 4) (p : Bool) (d : Direction 3)
    (h : d ≠ outputDir j) : newFork j s p d = oldFork j p d := by
  simp only [newFork, if_neg h]

end Tile.Construction.Prefix.ProbeTailForkReplacementDesign



end

-- source: Tile.Construction.Family.F0Tdn
section

set_option autoImplicit false

namespace Tile.Construction.Family.F0Tdn

open Tile.ATAM Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Station

open Tile.Construction.Passes.Tdn.GuideFork

open Tile.Construction.Passes.Tdn.Route

/-- Physical deduplication is precisely the union of the four source components. -/
theorem component_stock : componentFamily.stock =
    ((shearedStationFamily.stock ∪ guideFamily.stock) ∪ forkFamily.stock) ∪
      shearedRouteFamily.stock := by
  simp [componentFamily, Tile.Construction.Family.Family.stock_union]

end Tile.Construction.Family.F0Tdn



end

-- source: Tile.Construction.Family.SeedTdn12Runtime
section

set_option autoImplicit false

namespace Tile.Construction.Family.SeedTdn12Runtime

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

/-- Every role of E is supplied by its original TDN constructor. This native
inclusion does not assert that the half-turned role has an installed owner. -/
theorem sourceTile_mem_component (r : SourceRole) :
    sourceTile r ∈ Tile.Construction.Family.F0Tdn.componentFamily.stock := by
  rw [Tile.Construction.Family.F0Tdn.component_stock]
  simp only [Finset.mem_union]
  cases r with
  | station b i =>
    apply Or.inl ∘ Or.inl ∘ Or.inl
    rw [Tile.Construction.Passes.Tdn.Station.shearedStationFamily,
        Tile.Construction.Family.Family.stock_union]
    apply Finset.mem_union_left
    exact Tile.Construction.Family.Family.mem_stock.mpr
        ⟨⟨((11, false), b), ⟨i.val, by simpa only [stationCount] using i.isLt⟩⟩, rfl⟩
  | stationBridge b c i =>
    apply Or.inl ∘ Or.inl ∘ Or.inl
    rw [Tile.Construction.Passes.Tdn.Station.shearedStationFamily,
        Tile.Construction.Family.Family.stock_union]
    apply Finset.mem_union_right
    exact Tile.Construction.Family.Family.mem_stock.mpr ⟨(((11, false), b), c, i), rfl⟩
  | guide i =>
    exact Or.inl (Or.inl (Or.inr (Tile.Construction.Family.Family.mem_stock.mpr
        ⟨((11, false), i), rfl⟩)))
  | fork =>
    exact Or.inl (Or.inr (Tile.Construction.Family.Family.mem_stock.mpr ⟨(11, false), rfl⟩))
  | route r =>
    exact Or.inr (Tile.Construction.Family.Family.mem_stock.mpr ⟨((11, false), r), rfl⟩)

end Tile.Construction.Family.SeedTdn12Runtime



end

-- source: Tile.Construction.Family.F0
section

set_option autoImplicit false

namespace Tile.Construction.Family.F0

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.F0TaggedCore

theorem tagged_stock :
    taggedFamily.stock =
      Tile.Construction.Family.F0Four.family.stock ∪ tdnTagged.stock := by
  simp [taggedFamily, Tile.Construction.Family.Family.stock_union]

/-- The runtime image is the rendered standard frame image of the frame-0 tagging. -/
theorem seedRuntimeImage_eq_frame (j : Fin 4) (t : PhysicalTile 3 String) :
    seedRuntimeImage j t = Tile.ATAM.GlueLift.liftTile render
      ((FrameAction.standard String).rotateTile j
        (Tile.ATAM.GlueLift.liftTile (FrameAction.tag0 String) t)) := by
  rw [FrameAction.standard_rotateTile_tag0]
  funext d
  simp only [seedRuntimeImage, Tile.ATAM.GlueLift.liftTile_apply, Option.map_map]
  rfl

/-- The original source-frame image is retained as a separate API. -/
theorem stock_baseFamily (j : Fin 4) :
    (baseFamily j).stock =
      (taggedFamily.stock.image
          ((FrameAction.standard String).rotateTile j)).image
        (Tile.ATAM.GlueLift.liftTile render) := by
  rw [baseFamily, Tile.Construction.Family.Family.stock_lift,
      Tile.Construction.Family.Family.stock_frame]

/-- Membership in an unextended source frame is exactly its generator image. -/
theorem mem_stock_baseFamily_iff (j : Fin 4) (t : PhysicalTile 3 String) :
    t ∈ (baseFamily j).stock ↔
      ∃ s ∈ taggedFamily.stock,
        Tile.ATAM.GlueLift.liftTile render
          ((FrameAction.standard String).rotateTile j s) = t := by
  rw [stock_baseFamily]
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨u, ⟨s, hs, hsu⟩, hut⟩
    subst u
    exact ⟨s, hs, hut⟩
  · rintro ⟨s, hs, hst⟩
    exact ⟨_, ⟨s, hs, rfl⟩, hst⟩

/-- Every source role's runtime image is a standard frame-`j` generator. -/
theorem seedRuntimeImage_mem_base (j : Fin 4) (r :
    Tile.Construction.Family.SeedTdn12Runtime.SourceRole) :
    seedRuntimeImage j (Tile.Construction.Family.SeedTdn12Runtime.sourceTile r) ∈
        (baseFamily j).stock := by
  rw [mem_stock_baseFamily_iff, seedRuntimeImage_eq_frame]
  refine ⟨_, ?_, rfl⟩
  rw [tagged_stock]
  apply Finset.mem_union_right
  exact (mem_plainTagged_iff _ _).mpr
    ⟨_, Tile.Construction.Family.SeedTdn12Runtime.sourceTile_mem_component r, rfl⟩

/-- Membership: a standard frame generator, or (on odd frames) a source role's standard
image, which is itself a frame generator. -/
theorem mem_stock_family_iff (j : Fin 4) (t : PhysicalTile 3 String) :
    t ∈ (family j).stock ↔
      (∃ s ∈ taggedFamily.stock,
        Tile.ATAM.GlueLift.liftTile render
          ((FrameAction.standard String).rotateTile j s) = t) ∨
      ((j = 1 ∨ j = 3) ∧ ∃ r : Tile.Construction.Family.SeedTdn12Runtime.SourceRole,
        seedRuntimeImage j (Tile.Construction.Family.SeedTdn12Runtime.sourceTile r) = t) := by
  rw [← mem_stock_baseFamily_iff]
  constructor
  · exact Or.inl
  · rintro (h | ⟨-, r, rfl⟩)
    · exact h
    · exact seedRuntimeImage_mem_base j r

end Tile.Construction.Family.F0



end

-- source: Tile.Construction.FrameZero.ApexSeamRepair
section

set_option autoImplicit false

namespace Tile.Construction.FrameZero.ApexSeamRepair

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeTailForkReplacementDesign

theorem seamFork_output (j : Fin 4) (p : Bool) :
    seamFork j p (outputDir j) = some (seamLabel (j + 2) p) :=
  newFork_output j (j + 2) p

theorem seamFork_off_output (j : Fin 4) (p : Bool) (d : Direction 3)
    (h : d ≠ outputDir j) : seamFork j p d = oldFork j p d :=
  newFork_off_output j (j + 2) p d h

end Tile.Construction.FrameZero.ApexSeamRepair



end

-- source: Tile.Construction.Labels.LabelOwnershipR1F
section

set_option autoImplicit false

namespace Tile.Construction.Labels.LabelOwnershipR1F

open Tile.ATAM Tile.Geometry

open Tile.Construction.Family.F0TaggedCore

theorem plain_face {F : Tile.Construction.Family.Family String} (i : F.Index)
    (d : Direction 3) (g : FGlue)
    (h : (Tile.Construction.Family.F0TaggedCore.plainTagged F).gen i d = some g) :
    ∃ s : String, F.gen i d = some s ∧ g = Tile.Construction.Family.FrameAction.tag0 String s := by
  change (F.gen i d).map (Tile.Construction.Family.FrameAction.tag0 String) = some g at h
  cases hs : F.gen i d with
  | none => simp [hs] at h
  | some s =>
    refine ⟨s, rfl, ?_⟩
    simpa [hs] using h.symm

/-- A plain-tagged component face records its original String generator. -/
theorem plain_source_sound (F : Tile.Construction.Family.Family String) :
    (Tile.Construction.Family.F0TaggedCore.plainTagged F).FaceLabelsIn
      (fun d g => ∃ i : F.Index, ∃ s : String,
        F.gen i d = some s ∧ g = Tile.Construction.Family.FrameAction.tag0 String s) := by
  intro i d g h
  exact ⟨i, plain_face i d g h⟩

/-- DELAY retains the source's one nonzero tag in the common frame alphabet. -/
theorem delay_source_sound :
    Tile.Construction.Family.F0DelayTagged.dlyTagged.FaceLabelsIn
      (fun d g => ∃ i : Tile.Construction.Passes.Delay.Inventory.delayFamily.Index,
        ∃ a : Tile.Construction.Passes.Delay.Core.Label,
          Tile.Construction.Passes.Delay.Inventory.delayFamily.gen i d = some a ∧
            g = Tile.Construction.Family.F0DelayTagged.taggedSpell a) := by
  intro i d g h
  change (Tile.Construction.Passes.Delay.Inventory.delayFamily.gen i d).map
    Tile.Construction.Family.F0DelayTagged.taggedSpell = some g at h
  cases ha : Tile.Construction.Passes.Delay.Inventory.delayFamily.gen i d with
  | none => simp [ha] at h
  | some a => exact ⟨i, a, ha, by simpa [ha] using h.symm⟩

/-- Source unions inherit the disjunction of their component grammars. -/
theorem union_source_sound (F G : Tile.Construction.Family.Family FGlue)
    (P Q : Direction 3 → FGlue → Prop)
    (hF : F.FaceLabelsIn P) (hG : G.FaceLabelsIn Q) :
    (F.union G).FaceLabelsIn (fun d g => P d g ∨ Q d g) := by
  intro i d g h
  cases i with
  | inl i => exact Or.inl (hF i d g h)
  | inr i => exact Or.inr (hG i d g h)

/-- The four-component structural source follows its nested union shape. -/
theorem four_source_sound :
    Tile.Construction.Family.F0Four.family.FaceLabelsIn
      (fun d g =>
        (((∃ i : Tile.Construction.Travel.TrvFamily.trvFamily.Index,
            ∃ s : String, Tile.Construction.Travel.TrvFamily.trvFamily.gen i d = some s ∧
              g = Tile.Construction.Family.FrameAction.tag0 String s) ∨
          (∃ i : Tile.Construction.Passes.Delay.Inventory.delayFamily.Index,
            ∃ a : Tile.Construction.Passes.Delay.Core.Label,
              Tile.Construction.Passes.Delay.Inventory.delayFamily.gen i d = some a ∧
                g = Tile.Construction.Family.F0DelayTagged.taggedSpell a)) ∨
          (∃ i : Tile.Construction.Passes.Lift.CopyFamily.lftFamily.Index,
            ∃ s : String, Tile.Construction.Passes.Lift.CopyFamily.lftFamily.gen i d = some s ∧
              g = Tile.Construction.Family.FrameAction.tag0 String s)) ∨
        (∃ i : Tile.Construction.Passes.Tdm.PassFamily.componentFamily.Index,
          ∃ s : String, Tile.Construction.Passes.Tdm.PassFamily.componentFamily.gen i d = some s ∧
            g = Tile.Construction.Family.FrameAction.tag0 String s)) := by
  exact union_source_sound _ _ _ _
    (union_source_sound _ _ _ _
      (union_source_sound _ _ _ _
        (plain_source_sound Tile.Construction.Travel.TrvFamily.trvFamily)
        delay_source_sound)
      (plain_source_sound Tile.Construction.Passes.Lift.CopyFamily.lftFamily))
    (plain_source_sound Tile.Construction.Passes.Tdm.PassFamily.componentFamily)

/-- The five-way source relation covers every tagged F0 generator face. -/
theorem tagged_sound : Tile.Construction.Family.F0.taggedFamily.FaceLabelsIn sourceAllows := by
  exact union_source_sound _ _ _ _ four_source_sound
    (plain_source_sound Tile.Construction.Family.F0Tdn.componentFamily)

/-- Every face of the installed family has a component source generator at
the inverse-rotated direction and the exact rendered output label. -/
theorem base_sound (j : Fin 4) :
    (Tile.Construction.Family.F0.baseFamily j).FaceLabelsIn (baseAllows j) := by
  intro i e l h
  change ((Tile.Construction.Family.F0.taggedFamily.gen i
    (((Tile.Construction.Family.FrameAction.standard String).rotDir j).symm e)).map
      ((Tile.Construction.Family.FrameAction.standard String).rotLabel j)).map render = some l at h
  obtain ⟨g', hg', hr⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨g, hg, hrot⟩ := Option.map_eq_some_iff.mp hg'
  subst g'
  exact ⟨g, tagged_sound i _ g hg, hr⟩

/-- Every installed F-family face retains its exact old-component or odd
runtime source-role owner. -/
theorem installed_sound (j : Fin 4) :
    (Tile.Construction.Labels.Inventory.r5Inventory.family (.f j)).FaceLabelsIn (allows j) := by
  intro i e l h
  have hs : (Tile.Construction.Labels.Inventory.r5Inventory.family (.f j)).gen i ∈
      (Tile.Construction.Family.F0.family j).stock := Tile.Construction.Family.Family.mem_stock.mpr
          ⟨i, rfl⟩
  rcases (Tile.Construction.Family.F0.mem_stock_family_iff j _).mp hs with
    ⟨u, hu, heq⟩ | ⟨hj, r, heq⟩
  · have hb := (Tile.Construction.Family.F0.mem_stock_baseFamily_iff j _).mpr ⟨u, hu, heq⟩
    obtain ⟨b, hb⟩ := Tile.Construction.Family.Family.mem_stock.mp hb
    rw [← hb] at h
    exact Or.inl (base_sound j b e l h)
  · rw [← heq] at h
    exact Or.inr ⟨hj, r, h⟩

end Tile.Construction.Labels.LabelOwnershipR1F



end

-- source: Tile.Construction.Seed.ForeignLabelCensusHard
section

set_option autoImplicit false

namespace Tile.Construction.Seed.RootedNative

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

section Replace

open String String.Slice String.Slice.Pattern String.Slice.Pattern.Model

open Tile.Construction.Labels.StringReplaceCertificate

theorem slice_concat' (s : Slice) (a b c : s.Pos) (hab : a ≤ b) (hbc : b ≤ c) :
    (s.slice a b hab).copy ++ (s.slice b c hbc).copy =
      (s.slice a c (Std.le_trans hab hbc)).copy := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append, Slice.toByteArray_copy_slice]
  exact (ByteArray.extract_eq_extract_append_extract b.offset.byteIdx hab hbc).symm

/-- Along any valid search certificate from `pos`, if no match starts in
`[pos, bound)`, the rendered output begins with the untouched slice
`[pos, bound)`; if moreover a match starts at `bound`, the replacement
follows immediately. -/
theorem output_prefix (pat r : String) (hp : pat ≠ "")
    (s : Slice) (pos bound : s.Pos) (xs : List (SearchStep s))
    (hv : IsValidSearchFrom pat pos xs) (hb : pos ≤ bound)
    (hn : ∀ q, pos ≤ q → q < bound → ¬ MatchesAt pat q) :
    (∃ tail, output r xs = (s.slice pos bound hb).copy ++ tail) ∧
    (MatchesAt pat bound → ∃ tail, output r xs = (s.slice pos bound hb).copy ++ (r ++ tail)) := by
  letI := ForwardStringSearcher.strictPatternModel hp
  induction hv with
  | endPos =>
    have he : bound = s.endPos := Std.le_antisymm (Slice.Pos.le_endPos _) hb
    subst bound
    refine ⟨⟨"", by simp [output]⟩, fun hm => ?_⟩
    obtain ⟨e, he⟩ := hm.exists_isLongestMatchAt
    exact False.elim (Std.not_lt_of_ge e.le_endPos he.lt)
  | @matched xs a b hab hv ih =>
    have he : a = bound := by
      by_contra he
      exact hn a (Std.le_refl _) (by grind) hab.matchesAt
    subst bound
    refine ⟨⟨r ++ output r xs, by simp [output, chunk]⟩,
      fun _ => ⟨output r xs, by simp [output, chunk]⟩⟩
  | @mismatched xs a b hab hnom hv ih =>
    by_cases hbb : b ≤ bound
    · obtain ⟨⟨tail, ht⟩, hm⟩ :=
        ih hbb (fun q hq hqb => hn q (Std.le_trans (Std.le_of_lt hab) hq) hqb)
      have hsplit : (s.slice! a b).copy = (s.slice a b (Std.le_of_lt hab)).copy := by
        rw [← String.Slice.slice_eq_slice! (h := Std.le_of_lt hab)]
      refine ⟨⟨tail, ?_⟩, fun hmb => ?_⟩
      · simp only [output, List.map_cons, List.foldr_cons, chunk] at ht ⊢
        rw [ht, hsplit, ← String.append_assoc, slice_concat']
      · obtain ⟨tail', ht'⟩ := hm hmb
        refine ⟨tail', ?_⟩
        simp only [output, List.map_cons, List.foldr_cons, chunk] at ht' ⊢
        rw [ht', hsplit, ← String.append_assoc, slice_concat']
    · have hlt : bound < b := by grind
      refine ⟨⟨(s.slice bound b (Std.le_of_lt hlt)).copy ++ output r xs, ?_⟩,
        fun hmb => False.elim (hnom bound hb hlt hmb)⟩
      simp only [output, List.map_cons, List.foldr_cons, chunk]
      rw [← String.Slice.slice_eq_slice! (h := Std.le_of_lt hab), ← String.append_assoc,
        slice_concat']

/-- **Stem kept.** If no occurrence of `pat` can start inside `p`, every
replacement of `pat` keeps `p` as a prefix. -/
theorem replace_keep (p tail pat r : String) (hpat : pat ≠ "") (hn : NoStartIn p pat) :
    ∃ tail', (p ++ tail).replace pat r = p ++ tail' := by
  let s := (p ++ tail).toSlice
  have he : s.copy = p ++ tail := String.copy_toSlice
  let bound := Slice.Pos.ofEqAppend he
  have hno : ∀ q : s.Pos, s.startPos ≤ q → q < bound → ¬ MatchesAt pat q := by
    intro q _ hq hm
    have hbo : bound.offset = p.rawEndPos := (Slice.Pos.splits_ofEqAppend he).offset_eq_rawEndPos
    have hqi : q.offset.byteIdx < p.toByteArray.size := by
      have h1 := Slice.Pos.lt_iff.mp hq
      rw [hbo] at h1
      simpa [String.Pos.Raw.lt_iff, String.size_toByteArray] using h1
    obtain ⟨_, hb⟩ := (ForwardStringSearcher.matchesAt_iff_getElem hpat).mp hm
    obtain ⟨k, hk, hqk, hne⟩ := hn _ hqi
    have hz := hb k hk
    have key : s.copy.toByteArray = p.toByteArray ++ tail.toByteArray := by
      rw [he, String.toByteArray_append]
    apply hne
    rw [getElem?_pos p.toByteArray _ hqk, getElem?_pos pat.toByteArray _ hk, hz]
    congr 1
    simp only [key]
    rw [ByteArray.getElem_append_left hqk]
  have hv := (ForwardStringSearcher.lawfulToForwardSearcherModel hpat).isValidSearchFrom_toList s
  obtain ⟨⟨rest, hr⟩, _⟩ := output_prefix pat r hpat s s.startPos bound _ hv
    (Slice.Pos.startPos_le _) hno
  refine ⟨rest, ?_⟩
  rw [replace_of_certificate _ pat r hpat _ hv, hr, Slice.slice_startPos,
    (Slice.Pos.splits_ofEqAppend he).copy_sliceTo_eq]

/-- **Stem hit.** If no occurrence of `pat` can start inside `p` and `pat`
follows `p`, the replacement renders exactly `p ++ r` before an unknown
remainder. -/
theorem replace_hit (p tail pat r : String) (hpat : pat ≠ "") (hn : NoStartIn p pat) :
    ∃ tail', (p ++ (pat ++ tail)).replace pat r = p ++ (r ++ tail') := by
  let s := (p ++ (pat ++ tail)).toSlice
  have he : s.copy = p ++ (pat ++ tail) := String.copy_toSlice
  let bound := Slice.Pos.ofEqAppend he
  have he' : s.copy = (p ++ pat) ++ tail := he.trans (String.append_assoc ..).symm
  let finish := Slice.Pos.ofEqAppend he'
  have hbf : bound ≤ finish := by
    have hbo : bound.offset = p.rawEndPos := (Slice.Pos.splits_ofEqAppend he).offset_eq_rawEndPos
    have hfo : finish.offset = (p ++ pat).rawEndPos :=
        (Slice.Pos.splits_ofEqAppend he').offset_eq_rawEndPos
    rw [Slice.Pos.le_iff, hbo, hfo]
    simp [String.Pos.Raw.le_iff]
  have hm : IsLongestMatchAt pat bound finish := by
    apply (ForwardStringSearcher.isLongestMatchAt_iff_extract hpat).mpr
    have hsplit := Slice.Pos.splits_ofEqAppend he'
    have hsplit0 := Slice.Pos.splits_ofEqAppend he
    have hc : (s.slice bound finish hbf).copy = pat := by
      have hh := slice_concat' s s.startPos bound finish (Slice.Pos.startPos_le _) hbf
      rw [Slice.slice_startPos, Slice.slice_startPos, hsplit.copy_sliceTo_eq,
        hsplit0.copy_sliceTo_eq] at hh
      exact (String.append_right_inj p).mp hh
    simpa only [Slice.toByteArray_copy_slice] using congrArg String.toByteArray hc
  have hno : ∀ q : s.Pos, s.startPos ≤ q → q < bound → ¬ MatchesAt pat q := by
    intro q _ hq hmq
    have hbo : bound.offset = p.rawEndPos := (Slice.Pos.splits_ofEqAppend he).offset_eq_rawEndPos
    have hqi : q.offset.byteIdx < p.toByteArray.size := by
      have h1 := Slice.Pos.lt_iff.mp hq
      rw [hbo] at h1
      simpa [String.Pos.Raw.lt_iff, String.size_toByteArray] using h1
    obtain ⟨_, hb⟩ := (ForwardStringSearcher.matchesAt_iff_getElem hpat).mp hmq
    obtain ⟨k, hk, hqk, hne⟩ := hn _ hqi
    have hz := hb k hk
    have key : s.copy.toByteArray = p.toByteArray ++ (pat ++ tail).toByteArray := by
      rw [he, String.toByteArray_append]
    apply hne
    rw [getElem?_pos p.toByteArray _ hqk, getElem?_pos pat.toByteArray _ hk, hz]
    congr 1
    simp only [key]
    rw [ByteArray.getElem_append_left hqk]
  have hv := (ForwardStringSearcher.lawfulToForwardSearcherModel hpat).isValidSearchFrom_toList s
  obtain ⟨_, hhit⟩ := output_prefix pat r hpat s s.startPos bound _ hv
    (Slice.Pos.startPos_le _) hno
  obtain ⟨rest, hr⟩ := hhit hm.matchesAt
  refine ⟨rest, ?_⟩
  rw [replace_of_certificate _ pat r hpat _ hv, hr, Slice.slice_startPos,
    (Slice.Pos.splits_ofEqAppend he).copy_sliceTo_eq]

end Replace

section Fan

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling

end Fan

section CBP

open Tile.Construction.Family.SelectSpelling

end CBP

set_option linter.unusedSimpArgs false

namespace FLCTrv

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

section TRV

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvRoute

end TRV

section TRVStation

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvControl

open Tile.Construction.Travel.TrvReader Tile.Construction.Travel.TrvStore Tile.Construction.Travel.TrvReturn Tile.Construction.Travel.TrvGuide Tile.Construction.Travel.TrvStation

end TRVStation

section DLY

open Tile.Construction.Passes.Delay.Core

end DLY

end FLCTrv

namespace FLCLft

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling

open Tile.Construction.Passes.Lift.Lft1Reader

open Tile.Construction.Passes.Lift.Lft1Store

open Tile.Construction.Passes.Lift.Lft1Return

open Tile.Construction.Passes.Lift.Lft1Guide

open Tile.Construction.Passes.Lift.Lft1Station

open Tile.Construction.Passes.Lift.Lft1Route

open Tile.Construction.Passes.Lift.Lft1Shear

section Generic

variable {P : String → Prop}

variable (hsh : ∀ g k, P (shearLabel g k))

include hsh

end Generic

end FLCLft

namespace FLCTdm

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdm.Core

namespace TdmHard

end TdmHard

end FLCTdm

namespace FLCTdn

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core

namespace TdnStem

end TdnStem

end FLCTdn

section F

open Tile.Construction.Family.F0TaggedCore

end F

end Tile.Construction.Seed.RootedNative



end

-- source: Tile.Construction.Head.EvenFStem
section

set_option autoImplicit false

namespace Tile.Construction.Head.EvenFExclusion

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- A source spelling projection; the target is not replaced by an unrelated literal. -/
theorem evenHead_literal :
    evenHead = "c43-r1-north[north17[base,ln[e,e:kQ6SER.HEAD,0]]]" := by
  change
    ("c43-r1-north[north17[base," ++
      ("ln[" ++ "e" ++ "," ++ ("e" ++ ":k" ++ "Q6SER.HEAD") ++ "," ++
        "0" ++ "]")) ++ "]]" =
      "c43-r1-north[north17[base,ln[e,e:kQ6SER.HEAD,0]]]"
  rfl

theorem Stem.intro {s : String} (n x y : Nat)
    (hs : (s.toList[n]?).map Char.toNat = some x)
    (hq : (evenHead.toList[n]?).map Char.toNat = some y)
    (hne : x ≠ y) : Stem s := ⟨n, x, y, hs, hq, hne⟩

theorem Stem.lit {s : String} (h : Pre s) : Stem s := h

theorem Stem.pre {s : String} (h : Stem s) : Pre s := h

theorem entry_append (xs ys : List Char) (n x : Nat)
    (h : (xs[n]?).map Char.toNat = some x) :
    ((xs ++ ys)[n]?).map Char.toNat = some x := by
  induction xs generalizing n with
  | nil => simp at h
  | cons c xs ih =>
    cases n with
    | zero => exact h
    | succ n => exact ih n h

/-- A frame suffix, mode suffix, or arbitrary right continuation preserves a witness. -/
theorem Stem.append {s : String} (h : Stem s) (tail : String) : Stem (s ++ tail) := by
  obtain ⟨n, x, y, hs, hq, hne⟩ := h
  refine ⟨n, x, y, ?_, hq, hne⟩
  rw [String.toList_append]
  exact entry_append _ _ n x hs

/-- Separation is independent of both right suffixes. -/
theorem Stem.ne_append {s : String} (h : Stem s) (a b : String) :
    s ++ a ≠ evenHead ++ b := by
  intro he
  obtain ⟨n, x, y, hs, hq, hne⟩ := h
  have hs' := entry_append s.toList a.toList n x hs
  have hq' := entry_append evenHead.toList b.toList n y hq
  rw [← String.toList_append, he, String.toList_append, hq'] at hs'
  exact hne (Option.some.inj hs').symm

/-- The independent output frame is arbitrary, including frame zero. -/
theorem Stem.ne_frozen {s : String} (h : Stem s) (k : Fin 4) :
    s ≠ Tile.Construction.Frames.Frozen.label k evenHead := by
  simpa only [Tile.Construction.Frames.Frozen.label, String.append_empty] using
    h.ne_append "" (Tile.Construction.Frames.Frozen.suffix k)

/-- Rendering the normalized tagged alphabet only appends a suffix. -/
theorem render_stem {g : Tile.Construction.Family.F0TaggedCore.FGlue} (h : Stem g.1) :
    Stem (Tile.Construction.Family.F0TaggedCore.render g) := by
  unfold Tile.Construction.Family.F0TaggedCore.render
  split_ifs
  · exact h
  · exact (h.append _).append _

theorem diffB_witness : ∀ (xs ys : List Char), diffB xs ys = true →
    ∃ n x y : Nat, (xs[n]?).map Char.toNat = some x ∧ (ys[n]?).map Char.toNat = some y ∧ x ≠ y
  | [], _, h => by simp only [diffB, Bool.false_eq_true] at h
  | _ :: _, [], h => by simp only [diffB, Bool.false_eq_true] at h
  | x :: xs, y :: ys, h => by
    simp only [diffB, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
    rcases h with h | h
    · exact ⟨0, x.toNat, y.toNat, rfl, rfl, fun e => h (Char.toNat_inj.mp e)⟩
    · obtain ⟨n, a, b, h1, h2, h3⟩ := diffB_witness xs ys h
      exact ⟨n + 1, a, b, h1, h2, h3⟩

/-- A literal differing from the target spelling at some position is a stem. -/
theorem Stem.of_diffB {s : String}
    (h : diffB s.toList "c43-r1-north[north17[base,ln[e,e:kQ6SER.HEAD,0]]]".toList = true) :
    Stem s := by
  obtain ⟨n, x, y, h1, h2, h3⟩ := diffB_witness _ _ h
  exact ⟨n, x, y, h1, by rw [evenHead_literal]; exact h2, h3⟩

theorem intercalate_head (a : String) (fs : List String) :
    ∃ r, String.intercalate "," (a :: fs) = a ++ r := by
  cases fs with
  | nil => exact ⟨"", by simp⟩
  | cons b t => exact ⟨"," ++ String.intercalate "," (b :: t), by
      rw [String.intercalate_cons_cons, String.append_assoc]⟩

end Tile.Construction.Head.EvenFExclusion



end

-- source: Tile.Construction.Head.EvenFTrvDelay
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace Tile.Construction.Head.EvenFExclusion

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

namespace SourceRoots

/-- The source TRAVEL grammar begins with TRV, for every semantic state. -/
theorem trv_ssn (s : Tile.Construction.Travel.TrvControl.State) :
    ∃ r, Tile.Construction.Travel.TrvControl.sourceStateName s = "TRV" ++ r := by
  unfold Tile.Construction.Travel.TrvControl.sourceStateName
  generalize Tile.Construction.Travel.TrvControl.stateName s = n
  cases n with
  | q c =>
    refine ⟨".q" ++ toString c, ?_⟩
    show "TRV.q" ++ toString c = _
    simp only [← String.append_assoc, String.reduceAppend]
  | header m =>
    cases m
    all_goals first
      | exact ⟨".HD", by
          change "TRV.HD" = "TRV" ++ ".HD"
          simp only [String.reduceAppend]⟩
      | exact ⟨".HT", by
          change "TRV.HT" = "TRV" ++ ".HT"
          simp only [String.reduceAppend]⟩
  | final k =>
    refine ⟨".END." ++ Tile.Construction.Travel.TrvControl.renderFinalKey k, ?_⟩
    show "TRV.END." ++ Tile.Construction.Travel.TrvControl.renderFinalKey k = _
    simp only [← String.append_assoc, String.reduceAppend]

/-- The source DELAY grammar begins with DLY, without a driver-state table check. -/
theorem dly_ssn (s : Tile.Construction.Passes.Delay.Control.DState) :
    ∃ r, Tile.Construction.Passes.Delay.Control.stateName s = "DLY." ++ r := by
  obtain ⟨v, hv⟩ := s
  cases v with
  | idle phase =>
    refine ⟨"I" ++ toString phase.val, ?_⟩
    show "DLY.I" ++ toString phase.val = _
    simp only [← String.append_assoc, String.reduceAppend]
  | output phase first held seen =>
    refine ⟨"O" ++ toString phase.val ++ (if first then "F" else "") ++ "p" ++
      Tile.Construction.Passes.Delay.Control.bitName held ++ "s" ++
          Tile.Construction.Passes.Delay.Control.bitName seen, ?_⟩
    show "DLY.O" ++ toString phase.val ++ (if first then "F" else "") ++ "p" ++
      Tile.Construction.Passes.Delay.Control.bitName held ++ "s" ++
          Tile.Construction.Passes.Delay.Control.bitName seen = _
    simp only [← String.append_assoc, String.reduceAppend]

end SourceRoots

namespace FTrv

section Shared

/-- Every DELAY north17 station port: parity, then the state-name root `DLY.`. -/
theorem dly_north_stem (μ : Tile.Construction.Passes.Delay.Control.Mode)
    (port : Tile.Construction.Passes.Delay.Core.NorthPort) :
    Stem (Tile.Construction.Passes.Delay.NorthSpelling.spell μ port) := by
  cases port with
  | lo p s n | ln p s n | bi p s | cp p s | branch p s b | q p s b | d p s b | sa p s b =>
    obtain ⟨r, hr⟩ := SourceRoots.dly_ssn s
    cases p <;>
      (dsimp only [Tile.Construction.Passes.Delay.NorthSpelling.spell,
          Tile.Construction.Passes.Delay.NorthSpelling.portSpell,
        Tile.Construction.Passes.Delay.NorthSpelling.northBase,
            Tile.Construction.Passes.Delay.Control.sourceStateName,
        Tile.Construction.Passes.Delay.WestSpelling.paritySpell]
       ((
           (simp only [hr, beq_self_eq_true, beq_iff_eq, reduceCtorEq, ↓reduceIte,
               Bool.false_eq_true, ← String.append_assoc, String.reduceAppend]; (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (repeat (first | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))) | apply Stem.append)))))))
  | store tr e | northPath tr e | evenJog tr e | evenDrop tr e | oddRepair tr e
    | returnPath tr e | bridge tr e o =>
    obtain ⟨p, c, rb, wb, nx⟩ := tr
    obtain ⟨r, hr⟩ := SourceRoots.dly_ssn c
    cases p <;>
      (dsimp only [Tile.Construction.Passes.Delay.NorthSpelling.spell,
          Tile.Construction.Passes.Delay.NorthSpelling.portSpell,
        Tile.Construction.Passes.Delay.NorthSpelling.northBase,
            Tile.Construction.Passes.Delay.NorthSpelling.transitionTuple,
        Tile.Construction.Passes.Delay.Control.sourceStateName,
            Tile.Construction.Passes.Delay.WestSpelling.paritySpell]
       ((
           (simp only [hr, beq_self_eq_true, beq_iff_eq, reduceCtorEq, ↓reduceIte,
               Bool.false_eq_true, ← String.append_assoc, String.reduceAppend]; (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (repeat (first | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))) | apply Stem.append)))))))

end Shared

section TRV

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvRoute

/-- Every north17 station port of TRAVEL: parity, then the state-name root `TRV`. -/
theorem trv_northPort_stem (g : NorthPort) : Stem (northPortSpell g) := by
  cases g with
  | lo p s n | ln p s n | bi p s | cp p s | branch p s b | q p s b | d p s b | sa p s b =>
    obtain ⟨r, hr⟩ := SourceRoots.trv_ssn s
    cases p <;>
      (dsimp only [northPortSpell, northBase, Tile.Construction.Travel.TrvSpelling.sourceStateName,
          paritySpell]
       ((
           (simp only [hr, ↓reduceIte, ← String.append_assoc,
               String.reduceAppend]; (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (repeat (first | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))) | apply Stem.append)))))))
  | store tr e | northPath tr e | evenJog tr e | evenDrop tr e | oddRepair tr e
    | returnPath tr e | bridge tr e o =>
    obtain ⟨p, c, rb, wb, nx⟩ := tr
    obtain ⟨r, hr⟩ := SourceRoots.trv_ssn c
    cases p <;>
      (dsimp only [northPortSpell, northBase, transitionTuple,
        Tile.Construction.Travel.TrvSpelling.sourceStateName, paritySpell]
       ((
           (simp only [hr, ↓reduceIte, ← String.append_assoc,
               String.reduceAppend]; (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (repeat (first | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))) | apply Stem.append)))))))

theorem trv_lo_stem (p s) (n : Nat) :
    Stem (Tile.Construction.Travel.TrvSpelling.northPortSpell (.lo p s n)) := trv_northPort_stem _

end TRV

section TRVStation

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvControl

open Tile.Construction.Travel.TrvReader Tile.Construction.Travel.TrvStore Tile.Construction.Travel.TrvReturn Tile.Construction.Travel.TrvGuide Tile.Construction.Travel.TrvStation

end TRVStation

section TRVRoute

open Tile.Construction.Travel.TrvSpelling Tile.Construction.Travel.TrvRoute

end TRVRoute

section DLY

open Tile.Construction.Passes.Delay.Core

/-- Every DELAY label is spelled (after frame tagging) with a separated literal head: north17
station ports and guide ports through the parity to the root `DLY.`, reset starts to the
token initial (`DLY…`, `INVALID…`), west-chain and route ports at the family, the unused
excursion fallback, and the gate base `lo[<parity>,<parity>:kTRV.H`. -/
theorem delay_taggedSpell_stem (a : Tile.Construction.Passes.Delay.Core.Label) :
    Stem (Tile.Construction.Family.F0DelayTagged.taggedSpell a).1 := by
  cases a with
  | north μ port =>
    dsimp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
        Tile.Construction.Passes.Delay.Spelling.spell]
    exact dly_north_stem _ _
  | guide μ p next port =>
    obtain ⟨r, hr⟩ := SourceRoots.dly_ssn next
    cases port <;> cases p <;>
      (dsimp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
          Tile.Construction.Passes.Delay.Spelling.spell,
        Tile.Construction.Passes.Delay.NorthSpelling.guidePortSpell,
            Tile.Construction.Passes.Delay.WestSpelling.paritySpell,
        Tile.Construction.Passes.Delay.StateView.stateName]
       ((
           (simp only [hr, beq_self_eq_true, beq_iff_eq, reduceCtorEq, ↓reduceIte,
               Bool.false_eq_true, ← String.append_assoc, String.reduceAppend]; (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (repeat (first | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))) | apply Stem.append)))))))
  | excursion μ p k port =>
    dsimp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
        Tile.Construction.Passes.Delay.Spelling.spell]
    exact Stem.lit (by ((exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel))))
  | resetStart μ p token =>
    cases p
    · dsimp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
        Tile.Construction.Passes.Delay.Spelling.spell,
        Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell,
            Tile.Construction.Passes.Delay.WestSpelling.paritySpell]
      ((
          ((try simp only [↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
              String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (repeat (first | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))) | apply Stem.append))))))
    · cases token with
      | live key =>
        cases key <;>
          (dsimp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
              Tile.Construction.Passes.Delay.Spelling.spell,
            Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell,
            Tile.Construction.Passes.Delay.WestSpelling.paritySpell,
            Tile.Construction.Passes.Delay.NorthSpelling.resetTokenSpell,
                Tile.Construction.Passes.Delay.WestSpelling.keySpell]
           ((
               ((try simp only [↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
                   String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (repeat (first | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))) | apply Stem.append)))))))
      | dormant state =>
        dsimp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
            Tile.Construction.Passes.Delay.Spelling.spell,
          Tile.Construction.Passes.Delay.NorthSpelling.resetStartSpell,
          Tile.Construction.Passes.Delay.WestSpelling.paritySpell,
          Tile.Construction.Passes.Delay.NorthSpelling.resetTokenSpell]
        split
        · split <;> ((
                        ((try simp only [↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
                            String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (repeat (first | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))) | apply Stem.append))))))
        · ((
              ((try simp only [↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
                  String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (repeat (first | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))) | apply Stem.append))))))
  | west g =>
    obtain ⟨μ, p, k, port⟩ := g
    cases port <;>
      (dsimp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
          Tile.Construction.Passes.Delay.Spelling.spell,
        Tile.Construction.Passes.Delay.WestSpelling.spell,
            Tile.Construction.Passes.Delay.WestSpelling.portSpell]
       ((
           ((try simp only [↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
               String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (repeat (first | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))) | apply Stem.append)))))))
  | route μ p k port =>
    cases port <;>
      (dsimp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
          Tile.Construction.Passes.Delay.Spelling.spell,
        Tile.Construction.Passes.Delay.Spelling.routeSpell,
            Tile.Construction.Passes.Delay.Spelling.routePortSpell]
       ((
           ((try simp only [↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
               String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (repeat (first | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))) | apply Stem.append)))))))
  | gate μ p =>
    cases p <;>
      (dsimp only [Tile.Construction.Family.F0DelayTagged.taggedSpell,
          Tile.Construction.Family.F0DelayTagged.gateBase,
        Tile.Construction.Passes.Delay.WestSpelling.paritySpell]
       ((
           ((try simp only [↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
               String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (repeat (first | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))) | apply Stem.append)))))))

end DLY

/-- **DELAY face labels are stemmed.**  Every face label of the native DELAY
family, spelled through the frame-tagged `taggedSpell`, begins with a
separating literal stem; in fact this holds for every DELAY label
constructor (`delay_taggedSpell_stem`). -/
theorem delay_stem :
    Tile.Construction.Passes.Delay.Inventory.delayFamily.FaceLabelsIn
      (fun _ a => Stem (Tile.Construction.Family.F0DelayTagged.taggedSpell a).1) :=
  fun _ _ a _ => delay_taggedSpell_stem a

end FTrv

end Tile.Construction.Head.EvenFExclusion



end

-- source: Tile.Construction.Head.EvenFLft
section

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace Tile.Construction.Head.EvenFExclusion

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Seed.RootedNative (NoStartIn replace_keep replace_hit)

namespace FLft

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling

open Tile.Construction.Passes.Lift.Lft1Reader

open Tile.Construction.Passes.Lift.Lft1Store

open Tile.Construction.Passes.Lift.Lft1Return

open Tile.Construction.Passes.Lift.Lft1Guide

open Tile.Construction.Passes.Lift.Lft1Station

open Tile.Construction.Passes.Lift.Lft1Route

open Tile.Construction.Passes.Lift.Lft1Shear

theorem ba_left (a b : ByteArray) (i : Nat) (h : i < a.size) : (a ++ b)[i]? = a[i]? := by
  have h' : i < (a ++ b).size := by rw [ByteArray.size_append]; omega
  rw [getElem?_pos (a ++ b) i h', getElem?_pos a i h, ByteArray.getElem_append_left h]

theorem ba_right (a b : ByteArray) (i : Nat) (h : a.size ≤ i) (h2 : i < a.size + b.size) :
    (a ++ b)[i]? = b[i - a.size]? := by
  have h' : i < (a ++ b).size := by rw [ByteArray.size_append]; omega
  have h'' : i - a.size < b.size := by omega
  rw [getElem?_pos (a ++ b) i h', getElem?_pos b (i - a.size) h'',
    ByteArray.getElem_append_right h]

/-- A pattern that can start neither inside `h` nor inside `x` cannot start inside `h ++ x`
(each start position already disagrees inside its own piece). -/
theorem noStartIn_append {h x pat : String} (hh : NoStartIn h pat) (hx : NoStartIn x pat) :
    NoStartIn (h ++ x) pat := by
  intro q hq
  rw [String.toByteArray_append, ByteArray.size_append] at hq
  rw [String.toByteArray_append, ByteArray.size_append]
  by_cases hlt : q < h.toByteArray.size
  · obtain ⟨k, hk, hqk, hne⟩ := hh q hlt
    refine ⟨k, hk, by omega, ?_⟩
    rw [ba_left _ _ _ hqk]
    exact hne
  · obtain ⟨k, hk, hqk, hne⟩ := hx (q - h.toByteArray.size) (by omega)
    refine ⟨k, hk, by omega, ?_⟩
    rw [ba_right _ _ _ (by omega) (by omega)]
    have e : q + k - h.toByteArray.size = q - h.toByteArray.size + k := by omega
    rw [e]
    exact hne

theorem Pre.append {ℓ : String} (h : Pre ℓ) (x : String) : Pre (ℓ ++ x) :=
  ((Stem.lit h).append x).pre

theorem fixed_good_16_long : NoStartIn "c43-r1-edge[tail" "LFT1.END.LFT1D" := by
  ((((try simp only [String.reduceAppend]); decide)))

theorem fixed_good_16_short : NoStartIn "c43-r1-edge[tail" "LFT1D" := by
  ((((try simp only [String.reduceAppend]); decide)))

theorem fixed_good_16 : LftGood "c43-r1-edge[tail" :=
  ⟨by ((exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel))), fixed_good_16_long, fixed_good_16_short⟩

theorem fixed_good_17_long : NoStartIn "c43-r1-reset-tail-fork" "LFT1.END.LFT1D" := by
  ((((try simp only [String.reduceAppend]); decide)))

theorem fixed_good_17_short : NoStartIn "c43-r1-reset-tail-fork" "LFT1D" := by
  ((((try simp only [String.reduceAppend]); decide)))

theorem fixed_good_17 : LftGood "c43-r1-reset-tail-fork" :=
  ⟨by ((exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel))), fixed_good_17_long, fixed_good_17_short⟩

theorem fixed_good_18_long : NoStartIn "c43-r1-reset-lower" "LFT1.END.LFT1D" := by
  ((((try simp only [String.reduceAppend]); decide)))

theorem fixed_good_18_short : NoStartIn "c43-r1-reset-lower" "LFT1D" := by
  ((((try simp only [String.reduceAppend]); decide)))

theorem fixed_good_18 : LftGood "c43-r1-reset-lower" :=
  ⟨by ((exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel))), fixed_good_18_long, fixed_good_18_short⟩

theorem fixed_good_19_long : NoStartIn "c43-r1-edge[lower" "LFT1.END.LFT1D" := by
  ((((try simp only [String.reduceAppend]); decide)))

theorem fixed_good_19_short : NoStartIn "c43-r1-edge[lower" "LFT1D" := by
  ((((try simp only [String.reduceAppend]); decide)))

theorem fixed_good_19 : LftGood "c43-r1-edge[lower" :=
  ⟨by ((exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel))), fixed_good_19_long, fixed_good_19_short⟩

theorem fixed_good_20_long : NoStartIn "c43-r1-reset-west-in" "LFT1.END.LFT1D" := by
  ((((try simp only [String.reduceAppend]); decide)))

theorem fixed_good_20_short : NoStartIn "c43-r1-reset-west-in" "LFT1D" := by
  ((((try simp only [String.reduceAppend]); decide)))

theorem fixed_good_20 : LftGood "c43-r1-reset-west-in" :=
  ⟨by ((exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel))), fixed_good_20_long, fixed_good_20_short⟩

theorem fixed_good_21_long : NoStartIn "c43-r1-edge[west" "LFT1.END.LFT1D" := by
  ((((try simp only [String.reduceAppend]); decide)))

theorem fixed_good_21_short : NoStartIn "c43-r1-edge[west" "LFT1D" := by
  ((((try simp only [String.reduceAppend]); decide)))

theorem fixed_good_21 : LftGood "c43-r1-edge[west" :=
  ⟨by ((exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel))), fixed_good_21_long, fixed_good_21_short⟩

theorem fixed_good_22_long : NoStartIn "c43-r1-reset-arrive" "LFT1.END.LFT1D" := by
  ((((try simp only [String.reduceAppend]); decide)))

theorem fixed_good_22_short : NoStartIn "c43-r1-reset-arrive" "LFT1D" := by
  ((((try simp only [String.reduceAppend]); decide)))

theorem fixed_good_22 : LftGood "c43-r1-reset-arrive" :=
  ⟨by ((exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel))), fixed_good_22_long, fixed_good_22_short⟩

theorem fixed_good_23_long : NoStartIn "c43-r1-reset-upper" "LFT1.END.LFT1D" := by
  ((((try simp only [String.reduceAppend]); decide)))

theorem fixed_good_23_short : NoStartIn "c43-r1-reset-upper" "LFT1D" := by
  ((((try simp only [String.reduceAppend]); decide)))

theorem fixed_good_23 : LftGood "c43-r1-reset-upper" :=
  ⟨by ((exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel))), fixed_good_23_long, fixed_good_23_short⟩

theorem fixed_good_24_long : NoStartIn "c43-r1-edge[head" "LFT1.END.LFT1D" := by
  ((((try simp only [String.reduceAppend]); decide)))

theorem fixed_good_24_short : NoStartIn "c43-r1-edge[head" "LFT1D" := by
  ((((try simp only [String.reduceAppend]); decide)))

theorem fixed_good_24 : LftGood "c43-r1-edge[head" :=
  ⟨by ((exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel))), fixed_good_24_long, fixed_good_24_short⟩

theorem fixed_head_00_long : NoStartIn "c43-r1-north[north17[base,ln[e,e:k"
    "LFT1.END.LFT1D" := by
  ((((try simp only [String.reduceAppend]); decide)))

theorem fixed_head_00_short : NoStartIn "c43-r1-north[north17[base,ln[e,e:k" "LFT1D" := by
  ((((try simp only [String.reduceAppend]); decide)))

theorem fixed_head_00 : LHead "c43-r1-north[north17[base,ln[e,e:k" :=
  ⟨by change Pre "c43-r1-north[north17[base,ln[e,e:kL"; ((exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel))),
    fixed_head_00_long, fixed_head_00_short⟩

theorem fixed_head_02_long : NoStartIn "c43-r1-reset-start[o," "LFT1.END.LFT1D" := by
  ((((try simp only [String.reduceAppend]); decide)))

theorem fixed_head_02_short : NoStartIn "c43-r1-reset-start[o," "LFT1D" := by
  ((((try simp only [String.reduceAppend]); decide)))

theorem fixed_head_02 : LHead "c43-r1-reset-start[o," :=
  ⟨by change Pre "c43-r1-reset-start[o,L"; ((exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel))),
    fixed_head_02_long, fixed_head_02_short⟩

theorem LStem.lit {ℓ : String} (h : LftGood ℓ) : LStem ℓ := Or.inl ⟨ℓ, "", h, by simp⟩

theorem LStem.append {ℓ : String} (h : LStem ℓ) (x : String) : LStem (ℓ ++ x) := by
  rcases h with ⟨p, rest, hp, rfl⟩ | ⟨h, rest, hh, rfl⟩ | ⟨h, rest, hh, rfl⟩
  · exact Or.inl ⟨p, rest ++ x, hp, String.append_assoc ..⟩
  · exact Or.inr (Or.inl ⟨h, rest ++ x, hh, by simp only [String.append_assoc]⟩)
  · exact Or.inr (Or.inr ⟨h, rest ++ x, hh, by simp only [String.append_assoc]⟩)

/-- A head followed by a name that begins with `L` is stemmed. -/
theorem stem_L {h : String} (hp : Pre (h ++ "L")) (x rest : String) :
    Stem (h ++ ("L" ++ x ++ rest)) := by
  have := (Stem.lit hp).append (x ++ rest)
  simpa only [String.append_assoc] using this

theorem LStem.stem {ℓ : String} (h : LStem ℓ) : Stem ℓ := by
  rcases h with ⟨p, rest, hp, rfl⟩ | ⟨h, rest, hh, rfl⟩ | ⟨h, rest, hh, rfl⟩
  · exact (Stem.lit hp.1).append rest
  · have e : ("LFT1.END.LFT1D" : String) = "L" ++ "FT1.END.LFT1D" := by first | (((((try simp only [String.reduceAppend]); decide))); done) | (simp only [String.reduceAppend]; done) | simp
    rw [e]
    exact stem_L hh.1 _ _
  · have e : ("LFT1D" : String) = "L" ++ "FT1D" := by first | (((((try simp only [String.reduceAppend]); decide))); done) | (simp only [String.reduceAppend]; done) | simp
    rw [e]
    exact stem_L hh.1 _ _

/-- The state name after a constructor head: one of the three alternatives of `LStem`. -/
theorem lft_state_lstem (h : String) (hh : LHead h) (s : State) :
    LStem (h ++ Tile.Construction.Passes.Lift.Lft1Control.sourceStateName s) := by
  obtain ⟨hp, h1, h2⟩ := hh
  have good : ∀ x y : String, NoStartIn ("L" ++ x) "LFT1.END.LFT1D" →
      NoStartIn ("L" ++ x) "LFT1D" → LStem (h ++ ("L" ++ x ++ y)) := by
    intro x y hx1 hx2
    refine Or.inl ⟨h ++ ("L" ++ x), y, ⟨?_, noStartIn_append h1 hx1, noStartIn_append h2 hx2⟩,
      by simp only [String.append_assoc]⟩
    rw [← String.append_assoc]
    exact Pre.append hp x
  unfold Tile.Construction.Passes.Lift.Lft1Control.sourceStateName
  generalize Tile.Construction.Passes.Lift.Lft1Control.stateName s = m
  cases m with
  | q c =>
    have e : ("LFT1.q" : String) = "L" ++ "FT1.q" := by
        first | (((((try simp only [String.reduceAppend]); decide))); done) | (simp only [String.reduceAppend]; done) | simp
    dsimp only [Tile.Construction.Passes.Lift.Lft1Control.renderStateName]
    rw [e]
    exact good _ _ (by first | (((((try simp only [String.reduceAppend]); decide))); done) | (simp only [String.reduceAppend]; done) | simp)
        (by first | (((((try simp only [String.reduceAppend]); decide))); done) | (simp only [String.reduceAppend]; done) | simp)
  | header =>
    have e : ("LFT1.H" : String) = "L" ++ "FT1.H" ++ "" := by
        first | (((((try simp only [String.reduceAppend]); decide))); done) | (simp only [String.reduceAppend]; done) | simp
    dsimp only [Tile.Construction.Passes.Lift.Lft1Control.renderStateName]
    rw [e]
    exact good _ _ (by first | (((((try simp only [String.reduceAppend]); decide))); done) | (simp only [String.reduceAppend]; done) | simp)
        (by first | (((((try simp only [String.reduceAppend]); decide))); done) | (simp only [String.reduceAppend]; done) | simp)
  | final key =>
    cases key with
    | D =>
      dsimp only [Tile.Construction.Passes.Lift.Lft1Control.renderStateName,
          Tile.Construction.Passes.Lift.Lft1Control.renderFinalKey]
      exact Or.inr (Or.inl ⟨h, "", ⟨hp, h1, h2⟩, by
        rw [show ("LFT1.END." ++ "LFT1D" : String) = "LFT1.END.LFT1D" ++
            "" by first | (((((try simp only [String.reduceAppend]); decide))); done) | (simp only [String.reduceAppend]; done) | simp]⟩)
    | T =>
      have e : ("LFT1.END." ++ "LFT1T" : String) = "L" ++ "FT1.END.LFT1T" ++ "" := by
          first | (((((try simp only [String.reduceAppend]); decide))); done) | (simp only [String.reduceAppend]; done) | simp
      dsimp only [Tile.Construction.Passes.Lift.Lft1Control.renderStateName,
          Tile.Construction.Passes.Lift.Lft1Control.renderFinalKey]
      rw [e]
      exact good _ _ (by first | (((((try simp only [String.reduceAppend]); decide))); done) | (simp only [String.reduceAppend]; done) | simp)
          (by first | (((((try simp only [String.reduceAppend]); decide))); done) | (simp only [String.reduceAppend]; done) | simp)
    | dormantBad =>
      have e : ("LFT1.END." ++ "dormant-bad" : String) =
          "L" ++ "FT1.END.dormant-bad" ++ "" := by
              first | (((((try simp only [String.reduceAppend]); decide))); done) | (simp only [String.reduceAppend]; done) | simp
      dsimp only [Tile.Construction.Passes.Lift.Lft1Control.renderStateName,
          Tile.Construction.Passes.Lift.Lft1Control.renderFinalKey]
      rw [e]
      exact good _ _ (by first | (((((try simp only [String.reduceAppend]); decide))); done) | (simp only [String.reduceAppend]; done) | simp)
          (by first | (((((try simp only [String.reduceAppend]); decide))); done) | (simp only [String.reduceAppend]; done) | simp)

/-- A constructor head followed by the key `LFT1D`. -/
theorem lft_keyD_lstem (h : String) (hh : LHead h) : LStem (h ++ "LFT1D") :=
  Or.inr (Or.inr ⟨h, "", hh, by simp⟩)

/-- A constructor head followed by the key `LFT1T`. -/
theorem lft_keyT_lstem (h : String) (hh : LHead h) : LStem (h ++ "LFT1T") := by
  obtain ⟨hp, h1, h2⟩ := hh
  have e : ("LFT1T" : String) = "L" ++ "FT1T" := by
      first | (((((try simp only [String.reduceAppend]); decide))); done) | (simp only [String.reduceAppend]; done) | simp
  refine Or.inl ⟨h ++ "LFT1T", "", ⟨?_, noStartIn_append h1
      (by first | (((((try simp only [String.reduceAppend]); decide))); done) | (simp only [String.reduceAppend]; done) | simp),
    noStartIn_append h2 (by
        first | (((((try simp only [String.reduceAppend]); decide))); done) | (simp only [String.reduceAppend]; done) | simp)⟩, by simp⟩
  rw [e, ← String.append_assoc]
  exact Pre.append hp _

/-- Some prefix length of the literal differs from the even head spelling and is rename-stable. -/
theorem LStem.of_check {s : String}
    (h : (List.range (s.toList.length + 1)).any (fun n =>
      diffB (s.toList.take n) "c43-r1-north[north17[base,ln[e,e:kQ6SER.HEAD,0]]]".toList &&
      decide (NoStartIn (String.ofList (s.toList.take n)) "LFT1.END.LFT1D") &&
      decide (NoStartIn (String.ofList (s.toList.take n)) "LFT1D")) = true) : LStem s := by
  obtain ⟨n, -, hn⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hn
  obtain ⟨⟨hd, h1⟩, h2⟩ := hn
  have hp : Pre (String.ofList (s.toList.take n)) :=
    Stem.of_diffB (by rw [String.toList_ofList]; exact hd)
  have e : s = String.ofList (s.toList.take n) ++ String.ofList (s.toList.drop n) :=
    String.toList_injective (by
      rw [String.toList_append, String.toList_ofList, String.toList_ofList, List.take_append_drop])
  rw [e]
  exact (LStem.lit ⟨hp, h1, h2⟩).append _

/-- **Copy spelling keeps the stem.**  The two LFT1 renamings cannot touch a good literal or
a constructor head, they write `LFT.<n>` / `LFT<n>` after a constructor head, and the mode suffix
only appends. -/
theorem copySpell_stem (j : Tile.Construction.Passes.Lift.CopyFamily.Pass)
    (mu : Tile.Construction.Passes.Lift.CopyFamily.Mode)
    {ℓ : String} (h : LStem ℓ) : Stem (Tile.Construction.Passes.Lift.CopyFamily.copySpell j mu
        ℓ) := by
  have hname : ∀ j : Tile.Construction.Passes.Lift.CopyFamily.Pass,
      ∃ r, Tile.Construction.Passes.Lift.CopyFamily.passName j = "L" ++ r ∧
          NoStartIn ("L" ++ r) "LFT1D" := by
    intro j
    refine ⟨"FT." ++ toString (Tile.Construction.Passes.Lift.CopyFamily.passNumber j), ?_, ?_⟩
    · unfold Tile.Construction.Passes.Lift.CopyFamily.passName
      rw [← String.append_assoc, show ("L" ++ "FT." : String) =
          "LFT." by first | (((((try simp only [String.reduceAppend]); decide))); done) | (simp only [String.reduceAppend]; done) | simp]
    · fin_cases j
      · change NoStartIn "LFT.2" "LFT1D"
        ((((try simp only [String.reduceAppend]); decide)))
      · change NoStartIn "LFT.3" "LFT1D"
        ((((try simp only [String.reduceAppend]); decide)))
  have hkey : ∀ j : Tile.Construction.Passes.Lift.CopyFamily.Pass, ∃ r,
      Tile.Construction.Passes.Lift.CopyFamily.passKey j = "L" ++ r := by
    intro j
    refine ⟨"FT" ++ toString (Tile.Construction.Passes.Lift.CopyFamily.passNumber j), ?_⟩
    unfold Tile.Construction.Passes.Lift.CopyFamily.passKey
    rw [← String.append_assoc, show ("L" ++ "FT" : String) =
        "LFT" by first | (((((try simp only [String.reduceAppend]); decide))); done) | (simp only [String.reduceAppend]; done) | simp]
  unfold Tile.Construction.Passes.Lift.CopyFamily.copySpell
      Tile.Construction.Passes.Lift.CopyFamily.modeSpell
      Tile.Construction.Passes.Lift.CopyFamily.copyBaseSpell
  rcases h with ⟨p, rest, ⟨hs, h1, h2⟩, rfl⟩ | ⟨h, rest, ⟨hp, h1, h2⟩, rfl⟩ |
    ⟨h, rest, ⟨hp, h1, h2⟩, rfl⟩
  · obtain ⟨t1, ht1⟩ := replace_keep p rest "LFT1.END.LFT1D"
      (Tile.Construction.Passes.Lift.CopyFamily.passName j)
          (by first | (((((try simp only [String.reduceAppend]); decide))); done) | (simp only [String.reduceAppend]; done) | simp) h1
    obtain ⟨t2, ht2⟩ := replace_keep p t1 "LFT1D" (Tile.Construction.Passes.Lift.CopyFamily.passKey
        j) (by first | (((((try simp only [String.reduceAppend]); decide))); done) | (simp only [String.reduceAppend]; done) | simp) h2
    rw [ht1, ht2]
    exact (((Stem.lit hs).append _).append _).append _
  · obtain ⟨r, hr, hn⟩ := hname j
    obtain ⟨t1, ht1⟩ := replace_hit h rest "LFT1.END.LFT1D"
      (Tile.Construction.Passes.Lift.CopyFamily.passName j)
          (by first | (((((try simp only [String.reduceAppend]); decide))); done) | (simp only [String.reduceAppend]; done) | simp) h1
    rw [ht1, hr, ← @String.append_assoc h ("L" ++ r) t1]
    obtain ⟨t2, ht2⟩ := replace_keep (h ++ ("L" ++ r)) t1 "LFT1D"
      (Tile.Construction.Passes.Lift.CopyFamily.passKey j)
          (by first | (((((try simp only [String.reduceAppend]); decide))); done) | (simp only [String.reduceAppend]; done) | simp)
          (noStartIn_append h2 hn)
    rw [ht2]
    have hst : Stem (h ++ ("L" ++ r)) := by
      rw [← String.append_assoc]
      exact (Stem.lit hp).append r
    exact ((hst.append _).append _).append _
  · have hk : NoStartIn (h ++ "LFT1D") "LFT1.END.LFT1D" :=
      noStartIn_append h1 (by first | (((((try simp only [String.reduceAppend]); decide))); done) | (simp only [String.reduceAppend]; done) | simp)
    obtain ⟨t1, ht1⟩ := replace_keep (h ++ "LFT1D") rest "LFT1.END.LFT1D"
      (Tile.Construction.Passes.Lift.CopyFamily.passName j)
          (by first | (((((try simp only [String.reduceAppend]); decide))); done) | (simp only [String.reduceAppend]; done) | simp) hk
    rw [← String.append_assoc, ht1, @String.append_assoc h "LFT1D" t1]
    obtain ⟨t2, ht2⟩ := replace_hit h t1 "LFT1D" (Tile.Construction.Passes.Lift.CopyFamily.passKey
        j) (by first | (((((try simp only [String.reduceAppend]); decide))); done) | (simp only [String.reduceAppend]; done) | simp) h2
    obtain ⟨r, hr⟩ := hkey j
    rw [ht2, hr]
    have hst : Stem (h ++ ("L" ++ r ++ t2)) := stem_L hp _ _
    exact (hst.append _).append _

theorem northPort_lstem_ln : ∀ p s n, LStem (northPortSpell (.ln p s n)) := by
  intro p s n
  cases p
  · dsimp only [northPortSpell, northBase,
      Tile.Construction.Passes.Lift.Lft1Spelling.sourceStateName, paritySpell]
    have hs : LStem ("c43-r1-north[north17[base,ln[e,e:k" ++
        Tile.Construction.Passes.Lift.Lft1Control.sourceStateName s) :=
      lft_state_lstem "c43-r1-north[north17[base,ln[e,e:k" fixed_head_00 s
    simpa only [← String.append_assoc, String.reduceAppend] using
      ((((hs.append ",").append (toString n.val)).append "]").append "]]")
  · dsimp only [northPortSpell, northBase,
      Tile.Construction.Passes.Lift.Lft1Spelling.sourceStateName, paritySpell]
    ((
        ((try simp only [↓reduceIte, ← String.append_assoc,
            String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                             repeat (first
                                 | (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                             exact Tile.Construction.Head.EvenFExclusion.FLft.LStem.of_check
                                 (by decide +kernel)))
                                 | ((with_reducible_and_instances apply LStem.append); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                                                                 exact Tile.Construction.Head.EvenFExclusion.FLft.LStem.of_check
                                                                                     (by decide +kernel))))
                                 | (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                             ((with_reducible_and_instances
                                 refine Tile.Construction.Head.EvenFExclusion.FLft.lft_state_lstem _ ?_ _); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                                                                                      (first
                                                                                                          | (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                                                                                      first
                                                                                                          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_head_00
                                                                                                          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_head_01
                                                                                                          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_head_02))
                                                                                                          | exact ⟨by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))))), by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (((try simp only [String.reduceAppend]); decide))), by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (((try simp only [String.reduceAppend]); decide)))⟩))))))
                                 | with_reducible_and_instances apply LStem.append))))))

theorem northPort_lstem_lo : ∀ p s n, LStem (northPortSpell (.lo p s n)) := by
  intro p s n
  cases p <;>
    (dsimp only
        [northPortSpell, northBase, Tile.Construction.Passes.Lift.Lft1Spelling.sourceStateName,
        paritySpell]
     ((
         ((try simp only [↓reduceIte, ← String.append_assoc,
             String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                              repeat (first
                                  | (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                              exact Tile.Construction.Head.EvenFExclusion.FLft.LStem.of_check
                                  (by decide +kernel)))
                                  | ((with_reducible_and_instances apply LStem.append); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                                                                  exact Tile.Construction.Head.EvenFExclusion.FLft.LStem.of_check
                                                                                      (by decide +kernel))))
                                  | (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                              ((with_reducible_and_instances
                                  refine Tile.Construction.Head.EvenFExclusion.FLft.lft_state_lstem _ ?_ _); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                                                                                       (first
                                                                                                           | (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                                                                                       first
                                                                                                           | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_head_00
                                                                                                           | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_head_01
                                                                                                           | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_head_02))
                                                                                                           | exact ⟨by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))))), by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (((try simp only [String.reduceAppend]); decide))), by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (((try simp only [String.reduceAppend]); decide)))⟩))))))
                                  | with_reducible_and_instances apply LStem.append)))))))

theorem northPort_lstem_bi : ∀ p s, LStem (northPortSpell (.bi p s)) := by
  intro p s
  cases p <;>
    (dsimp only
        [northPortSpell, northBase, Tile.Construction.Passes.Lift.Lft1Spelling.sourceStateName,
        paritySpell]
     ((
         ((try simp only [↓reduceIte, ← String.append_assoc,
             String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                              repeat (first
                                  | (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                              exact Tile.Construction.Head.EvenFExclusion.FLft.LStem.of_check
                                  (by decide +kernel)))
                                  | ((with_reducible_and_instances apply LStem.append); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                                                                  exact Tile.Construction.Head.EvenFExclusion.FLft.LStem.of_check
                                                                                      (by decide +kernel))))
                                  | (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                              ((with_reducible_and_instances
                                  refine Tile.Construction.Head.EvenFExclusion.FLft.lft_state_lstem _ ?_ _); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                                                                                       (first
                                                                                                           | (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                                                                                       first
                                                                                                           | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_head_00
                                                                                                           | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_head_01
                                                                                                           | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_head_02))
                                                                                                           | exact ⟨by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))))), by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (((try simp only [String.reduceAppend]); decide))), by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (((try simp only [String.reduceAppend]); decide)))⟩))))))
                                  | with_reducible_and_instances apply LStem.append)))))))

theorem northPort_lstem_cp : ∀ p s, LStem (northPortSpell (.cp p s)) := by
  intro p s
  cases p <;>
    (dsimp only
        [northPortSpell, northBase, Tile.Construction.Passes.Lift.Lft1Spelling.sourceStateName,
        paritySpell]
     ((
         ((try simp only [↓reduceIte, ← String.append_assoc,
             String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                              repeat (first
                                  | (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                              exact Tile.Construction.Head.EvenFExclusion.FLft.LStem.of_check
                                  (by decide +kernel)))
                                  | ((with_reducible_and_instances apply LStem.append); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                                                                  exact Tile.Construction.Head.EvenFExclusion.FLft.LStem.of_check
                                                                                      (by decide +kernel))))
                                  | (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                              ((with_reducible_and_instances
                                  refine Tile.Construction.Head.EvenFExclusion.FLft.lft_state_lstem _ ?_ _); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                                                                                       (first
                                                                                                           | (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                                                                                       first
                                                                                                           | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_head_00
                                                                                                           | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_head_01
                                                                                                           | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_head_02))
                                                                                                           | exact ⟨by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))))), by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (((try simp only [String.reduceAppend]); decide))), by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (((try simp only [String.reduceAppend]); decide)))⟩))))))
                                  | with_reducible_and_instances apply LStem.append)))))))

theorem northPort_lstem_branch : ∀ p s b, LStem (northPortSpell (.branch p s b)) := by
  intro p s b
  cases p <;>
    (dsimp only
        [northPortSpell, northBase, Tile.Construction.Passes.Lift.Lft1Spelling.sourceStateName,
        paritySpell]
     ((
         ((try simp only [↓reduceIte, ← String.append_assoc,
             String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                              repeat (first
                                  | (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                              exact Tile.Construction.Head.EvenFExclusion.FLft.LStem.of_check
                                  (by decide +kernel)))
                                  | ((with_reducible_and_instances apply LStem.append); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                                                                  exact Tile.Construction.Head.EvenFExclusion.FLft.LStem.of_check
                                                                                      (by decide +kernel))))
                                  | (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                              ((with_reducible_and_instances
                                  refine Tile.Construction.Head.EvenFExclusion.FLft.lft_state_lstem _ ?_ _); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                                                                                       (first
                                                                                                           | (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                                                                                       first
                                                                                                           | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_head_00
                                                                                                           | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_head_01
                                                                                                           | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_head_02))
                                                                                                           | exact ⟨by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))))), by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (((try simp only [String.reduceAppend]); decide))), by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (((try simp only [String.reduceAppend]); decide)))⟩))))))
                                  | with_reducible_and_instances apply LStem.append)))))))

theorem northPort_lstem_q : ∀ p s b, LStem (northPortSpell (.q p s b)) := by
  intro p s b
  cases p <;>
    (dsimp only
        [northPortSpell, northBase, Tile.Construction.Passes.Lift.Lft1Spelling.sourceStateName,
        paritySpell]
     ((
         ((try simp only [↓reduceIte, ← String.append_assoc,
             String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                              repeat (first
                                  | (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                              exact Tile.Construction.Head.EvenFExclusion.FLft.LStem.of_check
                                  (by decide +kernel)))
                                  | ((with_reducible_and_instances apply LStem.append); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                                                                  exact Tile.Construction.Head.EvenFExclusion.FLft.LStem.of_check
                                                                                      (by decide +kernel))))
                                  | (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                              ((with_reducible_and_instances
                                  refine Tile.Construction.Head.EvenFExclusion.FLft.lft_state_lstem _ ?_ _); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                                                                                       (first
                                                                                                           | (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                                                                                       first
                                                                                                           | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_head_00
                                                                                                           | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_head_01
                                                                                                           | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_head_02))
                                                                                                           | exact ⟨by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))))), by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (((try simp only [String.reduceAppend]); decide))), by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (((try simp only [String.reduceAppend]); decide)))⟩))))))
                                  | with_reducible_and_instances apply LStem.append)))))))

theorem northPort_lstem_d : ∀ p s b, LStem (northPortSpell (.d p s b)) := by
  intro p s b
  cases p <;>
    (dsimp only
        [northPortSpell, northBase, Tile.Construction.Passes.Lift.Lft1Spelling.sourceStateName,
        paritySpell]
     ((
         ((try simp only [↓reduceIte, ← String.append_assoc,
             String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                              repeat (first
                                  | (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                              exact Tile.Construction.Head.EvenFExclusion.FLft.LStem.of_check
                                  (by decide +kernel)))
                                  | ((with_reducible_and_instances apply LStem.append); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                                                                  exact Tile.Construction.Head.EvenFExclusion.FLft.LStem.of_check
                                                                                      (by decide +kernel))))
                                  | (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                              ((with_reducible_and_instances
                                  refine Tile.Construction.Head.EvenFExclusion.FLft.lft_state_lstem _ ?_ _); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                                                                                       (first
                                                                                                           | (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                                                                                       first
                                                                                                           | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_head_00
                                                                                                           | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_head_01
                                                                                                           | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_head_02))
                                                                                                           | exact ⟨by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))))), by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (((try simp only [String.reduceAppend]); decide))), by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (((try simp only [String.reduceAppend]); decide)))⟩))))))
                                  | with_reducible_and_instances apply LStem.append)))))))

theorem northPort_lstem_sa : ∀ p s b, LStem (northPortSpell (.sa p s b)) := by
  intro p s b
  cases p <;>
    (dsimp only
        [northPortSpell, northBase, Tile.Construction.Passes.Lift.Lft1Spelling.sourceStateName,
        paritySpell]
     ((
         ((try simp only [↓reduceIte, ← String.append_assoc,
             String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                              repeat (first
                                  | (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                              exact Tile.Construction.Head.EvenFExclusion.FLft.LStem.of_check
                                  (by decide +kernel)))
                                  | ((with_reducible_and_instances apply LStem.append); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                                                                  exact Tile.Construction.Head.EvenFExclusion.FLft.LStem.of_check
                                                                                      (by decide +kernel))))
                                  | (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                              ((with_reducible_and_instances
                                  refine Tile.Construction.Head.EvenFExclusion.FLft.lft_state_lstem _ ?_ _); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                                                                                       (first
                                                                                                           | (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                                                                                       first
                                                                                                           | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_head_00
                                                                                                           | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_head_01
                                                                                                           | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_head_02))
                                                                                                           | exact ⟨by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))))), by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (((try simp only [String.reduceAppend]); decide))), by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (((try simp only [String.reduceAppend]); decide)))⟩))))))
                                  | with_reducible_and_instances apply LStem.append)))))))

theorem northPort_lstem_store : ∀ tr e, LStem (northPortSpell (.store tr e)) := by
  intro tr e
  obtain ⟨p, c, rb, wb, nx⟩ := tr
  cases p <;>
    (dsimp only [northPortSpell, northBase, transitionTuple,
      Tile.Construction.Passes.Lift.Lft1Spelling.sourceStateName, paritySpell]
     ((
         ((try simp only [↓reduceIte, ← String.append_assoc,
             String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                              repeat (first
                                  | (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                              exact Tile.Construction.Head.EvenFExclusion.FLft.LStem.of_check
                                  (by decide +kernel)))
                                  | ((with_reducible_and_instances apply LStem.append); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                                                                  exact Tile.Construction.Head.EvenFExclusion.FLft.LStem.of_check
                                                                                      (by decide +kernel))))
                                  | (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                              ((with_reducible_and_instances
                                  refine Tile.Construction.Head.EvenFExclusion.FLft.lft_state_lstem _ ?_ _); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                                                                                       (first
                                                                                                           | (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                                                                                       first
                                                                                                           | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_head_00
                                                                                                           | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_head_01
                                                                                                           | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_head_02))
                                                                                                           | exact ⟨by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))))), by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (((try simp only [String.reduceAppend]); decide))), by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (((try simp only [String.reduceAppend]); decide)))⟩))))))
                                  | with_reducible_and_instances apply LStem.append)))))))

theorem northPort_lstem_northPath : ∀ tr e, LStem (northPortSpell (.northPath tr e)) := by
  intro tr e
  obtain ⟨p, c, rb, wb, nx⟩ := tr
  cases p <;>
    (dsimp only [northPortSpell, northBase, transitionTuple,
      Tile.Construction.Passes.Lift.Lft1Spelling.sourceStateName, paritySpell]
     ((
         ((try simp only [↓reduceIte, ← String.append_assoc,
             String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                              repeat (first
                                  | (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                              exact Tile.Construction.Head.EvenFExclusion.FLft.LStem.of_check
                                  (by decide +kernel)))
                                  | ((with_reducible_and_instances apply LStem.append); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                                                                  exact Tile.Construction.Head.EvenFExclusion.FLft.LStem.of_check
                                                                                      (by decide +kernel))))
                                  | (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                              ((with_reducible_and_instances
                                  refine Tile.Construction.Head.EvenFExclusion.FLft.lft_state_lstem _ ?_ _); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                                                                                       (first
                                                                                                           | (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                                                                                       first
                                                                                                           | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_head_00
                                                                                                           | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_head_01
                                                                                                           | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_head_02))
                                                                                                           | exact ⟨by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))))), by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (((try simp only [String.reduceAppend]); decide))), by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (((try simp only [String.reduceAppend]); decide)))⟩))))))
                                  | with_reducible_and_instances apply LStem.append)))))))

theorem northPort_lstem_evenJog : ∀ tr e, LStem (northPortSpell (.evenJog tr e)) := by
  intro tr e
  obtain ⟨p, c, rb, wb, nx⟩ := tr
  cases p <;>
    (dsimp only [northPortSpell, northBase, transitionTuple,
      Tile.Construction.Passes.Lift.Lft1Spelling.sourceStateName, paritySpell]
     ((
         ((try simp only [↓reduceIte, ← String.append_assoc,
             String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                              repeat (first
                                  | (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                              exact Tile.Construction.Head.EvenFExclusion.FLft.LStem.of_check
                                  (by decide +kernel)))
                                  | ((with_reducible_and_instances apply LStem.append); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                                                                  exact Tile.Construction.Head.EvenFExclusion.FLft.LStem.of_check
                                                                                      (by decide +kernel))))
                                  | (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                              ((with_reducible_and_instances
                                  refine Tile.Construction.Head.EvenFExclusion.FLft.lft_state_lstem _ ?_ _); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                                                                                       (first
                                                                                                           | (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                                                                                       first
                                                                                                           | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_head_00
                                                                                                           | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_head_01
                                                                                                           | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_head_02))
                                                                                                           | exact ⟨by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))))), by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (((try simp only [String.reduceAppend]); decide))), by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (((try simp only [String.reduceAppend]); decide)))⟩))))))
                                  | with_reducible_and_instances apply LStem.append)))))))

theorem northPort_lstem_evenDrop : ∀ tr e, LStem (northPortSpell (.evenDrop tr e)) := by
  intro tr e
  obtain ⟨p, c, rb, wb, nx⟩ := tr
  cases p <;>
    (dsimp only [northPortSpell, northBase, transitionTuple,
      Tile.Construction.Passes.Lift.Lft1Spelling.sourceStateName, paritySpell]
     ((
         ((try simp only [↓reduceIte, ← String.append_assoc,
             String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                              repeat (first
                                  | (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                              exact Tile.Construction.Head.EvenFExclusion.FLft.LStem.of_check
                                  (by decide +kernel)))
                                  | ((with_reducible_and_instances apply LStem.append); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                                                                  exact Tile.Construction.Head.EvenFExclusion.FLft.LStem.of_check
                                                                                      (by decide +kernel))))
                                  | (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                              ((with_reducible_and_instances
                                  refine Tile.Construction.Head.EvenFExclusion.FLft.lft_state_lstem _ ?_ _); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                                                                                       (first
                                                                                                           | (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                                                                                       first
                                                                                                           | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_head_00
                                                                                                           | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_head_01
                                                                                                           | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_head_02))
                                                                                                           | exact ⟨by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))))), by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (((try simp only [String.reduceAppend]); decide))), by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (((try simp only [String.reduceAppend]); decide)))⟩))))))
                                  | with_reducible_and_instances apply LStem.append)))))))

theorem northPort_lstem_oddRepair : ∀ tr e, LStem (northPortSpell (.oddRepair tr e)) := by
  intro tr e
  obtain ⟨p, c, rb, wb, nx⟩ := tr
  cases p <;>
    (dsimp only [northPortSpell, northBase, transitionTuple,
      Tile.Construction.Passes.Lift.Lft1Spelling.sourceStateName, paritySpell]
     ((
         ((try simp only [↓reduceIte, ← String.append_assoc,
             String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                              repeat (first
                                  | (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                              exact Tile.Construction.Head.EvenFExclusion.FLft.LStem.of_check
                                  (by decide +kernel)))
                                  | ((with_reducible_and_instances apply LStem.append); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                                                                  exact Tile.Construction.Head.EvenFExclusion.FLft.LStem.of_check
                                                                                      (by decide +kernel))))
                                  | (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                              ((with_reducible_and_instances
                                  refine Tile.Construction.Head.EvenFExclusion.FLft.lft_state_lstem _ ?_ _); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                                                                                       (first
                                                                                                           | (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                                                                                       first
                                                                                                           | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_head_00
                                                                                                           | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_head_01
                                                                                                           | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_head_02))
                                                                                                           | exact ⟨by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))))), by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (((try simp only [String.reduceAppend]); decide))), by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (((try simp only [String.reduceAppend]); decide)))⟩))))))
                                  | with_reducible_and_instances apply LStem.append)))))))

theorem northPort_lstem_returnPath : ∀ tr e, LStem (northPortSpell (.returnPath tr e)) := by
  intro tr e
  obtain ⟨p, c, rb, wb, nx⟩ := tr
  cases p <;>
    (dsimp only [northPortSpell, northBase, transitionTuple,
      Tile.Construction.Passes.Lift.Lft1Spelling.sourceStateName, paritySpell]
     ((
         ((try simp only [↓reduceIte, ← String.append_assoc,
             String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                              repeat (first
                                  | (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                              exact Tile.Construction.Head.EvenFExclusion.FLft.LStem.of_check
                                  (by decide +kernel)))
                                  | ((with_reducible_and_instances apply LStem.append); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                                                                  exact Tile.Construction.Head.EvenFExclusion.FLft.LStem.of_check
                                                                                      (by decide +kernel))))
                                  | (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                              ((with_reducible_and_instances
                                  refine Tile.Construction.Head.EvenFExclusion.FLft.lft_state_lstem _ ?_ _); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                                                                                       (first
                                                                                                           | (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                                                                                       first
                                                                                                           | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_head_00
                                                                                                           | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_head_01
                                                                                                           | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_head_02))
                                                                                                           | exact ⟨by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))))), by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (((try simp only [String.reduceAppend]); decide))), by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (((try simp only [String.reduceAppend]); decide)))⟩))))))
                                  | with_reducible_and_instances apply LStem.append)))))))

theorem northPort_lstem_bridge : ∀ tr e o, LStem (northPortSpell (.bridge tr e o)) := by
  intro tr e o
  obtain ⟨p, c, rb, wb, nx⟩ := tr
  cases p <;>
    (dsimp only [northPortSpell, northBase, transitionTuple,
      Tile.Construction.Passes.Lift.Lft1Spelling.sourceStateName, paritySpell]
     ((
         ((try simp only [↓reduceIte, ← String.append_assoc,
             String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                              repeat (first
                                  | (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                              exact Tile.Construction.Head.EvenFExclusion.FLft.LStem.of_check
                                  (by decide +kernel)))
                                  | ((with_reducible_and_instances apply LStem.append); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                                                                  exact Tile.Construction.Head.EvenFExclusion.FLft.LStem.of_check
                                                                                      (by decide +kernel))))
                                  | (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                              ((with_reducible_and_instances
                                  refine Tile.Construction.Head.EvenFExclusion.FLft.lft_state_lstem _ ?_ _); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                                                                                       (first
                                                                                                           | (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                                                                                       first
                                                                                                           | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_head_00
                                                                                                           | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_head_01
                                                                                                           | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_head_02))
                                                                                                           | exact ⟨by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))))), by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (((try simp only [String.reduceAppend]); decide))), by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (((try simp only [String.reduceAppend]); decide)))⟩))))))
                                  | with_reducible_and_instances apply LStem.append)))))))

/-- Every LIFT_1 north17 station port: parity, then (at either parity) the state name. -/
theorem northPort_lstem (g : NorthPort) : LStem (northPortSpell g) := by
  cases g with
  | ln p s n => exact northPort_lstem_ln p s n
  | lo p s n => exact northPort_lstem_lo p s n
  | bi p s => exact northPort_lstem_bi p s
  | cp p s => exact northPort_lstem_cp p s
  | branch p s b => exact northPort_lstem_branch p s b
  | q p s b => exact northPort_lstem_q p s b
  | d p s b => exact northPort_lstem_d p s b
  | sa p s b => exact northPort_lstem_sa p s b
  | store tr e => exact northPort_lstem_store tr e
  | northPath tr e => exact northPort_lstem_northPath tr e
  | evenJog tr e => exact northPort_lstem_evenJog tr e
  | evenDrop tr e => exact northPort_lstem_evenDrop tr e
  | oddRepair tr e => exact northPort_lstem_oddRepair tr e
  | returnPath tr e => exact northPort_lstem_returnPath tr e
  | bridge tr e o => exact northPort_lstem_bridge tr e o

theorem guidePort_lstem (p : Parity) (q : State) (g : GuidePort) :
    LStem (guidePortSpell p q g) := by
  cases g <;> cases p <;> (dsimp only [guidePortSpell, paritySpell]; ((
                                                                         ((try simp only [↓reduceIte, ← String.append_assoc,
                                                                             String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                                                                              repeat (first
                                                                                                  | (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                                                                              exact Tile.Construction.Head.EvenFExclusion.FLft.LStem.of_check
                                                                                                  (by decide +kernel)))
                                                                                                  | ((with_reducible_and_instances apply LStem.append); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                                                                                                                                  exact Tile.Construction.Head.EvenFExclusion.FLft.LStem.of_check
                                                                                                                                                      (by decide +kernel))))
                                                                                                  | (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                                                                              ((with_reducible_and_instances
                                                                                                  refine Tile.Construction.Head.EvenFExclusion.FLft.lft_state_lstem _ ?_ _); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                                                                                                                                                       (first
                                                                                                                                                                           | (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                                                                                                                                                       first
                                                                                                                                                                           | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_head_00
                                                                                                                                                                           | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_head_01
                                                                                                                                                                           | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_head_02))
                                                                                                                                                                           | exact ⟨by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))))), by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (((try simp only [String.reduceAppend]); decide))), by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (((try simp only [String.reduceAppend]); decide)))⟩))))))
                                                                                                  | with_reducible_and_instances apply LStem.append)))))))

/-- The station reset start: the token is `LFT1D`, `LFT1T`, `dormant-bad` or
`dormant-<state name>`. -/
theorem resetStartSpell_lstem (p : Parity) (q : State) :
    LStem (resetStartSpell p q) := by
  cases p
  · dsimp only [resetStartSpell, paritySpell]
    ((
        ((try simp only [↓reduceIte, ← String.append_assoc,
            String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                             repeat (first
                                 | (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                             exact Tile.Construction.Head.EvenFExclusion.FLft.LStem.of_check
                                 (by decide +kernel)))
                                 | ((with_reducible_and_instances apply LStem.append); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                                                                 exact Tile.Construction.Head.EvenFExclusion.FLft.LStem.of_check
                                                                                     (by decide +kernel))))
                                 | (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                             ((with_reducible_and_instances
                                 refine Tile.Construction.Head.EvenFExclusion.FLft.lft_state_lstem _ ?_ _); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                                                                                      (first
                                                                                                          | (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                                                                                      first
                                                                                                          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_head_00
                                                                                                          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_head_01
                                                                                                          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_head_02))
                                                                                                          | exact ⟨by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))))), by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (((try simp only [String.reduceAppend]); decide))), by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (((try simp only [String.reduceAppend]); decide)))⟩))))))
                                 | with_reducible_and_instances apply LStem.append))))))
  · dsimp only [resetStartSpell, paritySpell]
    simp only [← String.append_assoc, String.reduceAppend]
    apply LStem.append
    dsimp only [resetTokenSpell]
    split
    · apply lft_keyD_lstem
      ((
          (first
              | (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
          first
              | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_head_00
              | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_head_01
              | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_head_02))
              | exact ⟨by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))))), by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (((try simp only [String.reduceAppend]); decide))), by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (((try simp only [String.reduceAppend]); decide)))⟩)))
    · apply lft_keyT_lstem
      ((
          (first
              | (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
          first
              | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_head_00
              | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_head_01
              | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_head_02))
              | exact ⟨by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))))), by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (((try simp only [String.reduceAppend]); decide))), by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (((try simp only [String.reduceAppend]); decide)))⟩)))
    · ((
          ((try simp only [↓reduceIte, ← String.append_assoc,
              String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                               repeat (first
                                   | (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                               exact Tile.Construction.Head.EvenFExclusion.FLft.LStem.of_check
                                   (by decide +kernel)))
                                   | ((with_reducible_and_instances apply LStem.append); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                                                                   exact Tile.Construction.Head.EvenFExclusion.FLft.LStem.of_check
                                                                                       (by decide +kernel))))
                                   | (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                               ((with_reducible_and_instances
                                   refine Tile.Construction.Head.EvenFExclusion.FLft.lft_state_lstem _ ?_ _); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                                                                                        (first
                                                                                                            | (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                                                                                        first
                                                                                                            | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_head_00
                                                                                                            | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_head_01
                                                                                                            | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_head_02))
                                                                                                            | exact ⟨by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))))), by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (((try simp only [String.reduceAppend]); decide))), by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (((try simp only [String.reduceAppend]); decide)))⟩))))))
                                   | with_reducible_and_instances apply LStem.append))))))
    · ((
          ((try simp only [↓reduceIte, ← String.append_assoc,
              String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                               repeat (first
                                   | (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                               exact Tile.Construction.Head.EvenFExclusion.FLft.LStem.of_check
                                   (by decide +kernel)))
                                   | ((with_reducible_and_instances apply LStem.append); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                                                                   exact Tile.Construction.Head.EvenFExclusion.FLft.LStem.of_check
                                                                                       (by decide +kernel))))
                                   | (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                               ((with_reducible_and_instances
                                   refine Tile.Construction.Head.EvenFExclusion.FLft.lft_state_lstem _ ?_ _); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                                                                                        (first
                                                                                                            | (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                                                                                        first
                                                                                                            | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_head_00
                                                                                                            | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_head_01
                                                                                                            | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_head_02))
                                                                                                            | exact ⟨by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))))), by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (((try simp only [String.reduceAppend]); decide))), by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (((try simp only [String.reduceAppend]); decide)))⟩))))))
                                   | with_reducible_and_instances apply LStem.append))))))

theorem resetStart_lstem (p : Parity) (k : RouteKey) : LStem (resetStart p k) := by
  cases p
  · dsimp only [resetStart, paritySpell]
    ((
        ((try simp only [↓reduceIte, ← String.append_assoc,
            String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                             repeat (first
                                 | (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                             exact Tile.Construction.Head.EvenFExclusion.FLft.LStem.of_check
                                 (by decide +kernel)))
                                 | ((with_reducible_and_instances apply LStem.append); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                                                                 exact Tile.Construction.Head.EvenFExclusion.FLft.LStem.of_check
                                                                                     (by decide +kernel))))
                                 | (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                             ((with_reducible_and_instances
                                 refine Tile.Construction.Head.EvenFExclusion.FLft.lft_state_lstem _ ?_ _); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                                                                                      (first
                                                                                                          | (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                                                                                      first
                                                                                                          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_head_00
                                                                                                          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_head_01
                                                                                                          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_head_02))
                                                                                                          | exact ⟨by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))))), by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (((try simp only [String.reduceAppend]); decide))), by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (((try simp only [String.reduceAppend]); decide)))⟩))))))
                                 | with_reducible_and_instances apply LStem.append))))))
  · dsimp only [resetStart, paritySpell]
    simp only [← String.append_assoc, String.reduceAppend]
    apply LStem.append
    cases k
    · apply lft_keyD_lstem
      ((
          (first
              | (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
          first
              | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_head_00
              | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_head_01
              | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_head_02))
              | exact ⟨by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))))), by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (((try simp only [String.reduceAppend]); decide))), by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (((try simp only [String.reduceAppend]); decide)))⟩)))
    · apply lft_keyT_lstem
      ((
          (first
              | (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
          first
              | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_head_00
              | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_head_01
              | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_head_02))
              | exact ⟨by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))))), by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (((try simp only [String.reduceAppend]); decide))), by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (((try simp only [String.reduceAppend]); decide)))⟩)))

/-- A keyed route label is rename-stable as soon as its `c43-r1-<family>` head is. -/
theorem routeLabel_lstem (k : RouteKey) (family : String) (fields : List String)
    (h : LftGood ("c43-r1-" ++ family)) : LStem (routeLabel k family fields) := by
  change LStem ((((("c43-r1-" ++ family) ++ "[" ++
    String.intercalate "," fields) ++ "]") ++ "#") ++ routeKeyName k)
  exact (((((LStem.lit h).append "[").append (String.intercalate "," fields)).append
    "]").append "#").append (routeKeyName k)

/-- A keyed route label of the family `edge`: rename-stable at its first field. -/
theorem routeLabel_lstem1 (k : RouteKey) (family f0 : String) (fields : List String)
    (h : LftGood ("c43-r1-" ++ family ++ "[" ++ f0)) :
    LStem (routeLabel k family (f0 :: fields)) := by
  obtain ⟨r, hr⟩ := intercalate_head f0 fields
  change LStem ((((("c43-r1-" ++ family) ++ "[" ++
    String.intercalate "," (f0 :: fields)) ++ "]") ++ "#") ++ routeKeyName k)
  rw [hr]
  simpa only [String.append_assoc] using
    ((((LStem.lit h).append r).append "]").append "#").append (routeKeyName k)

theorem tailEdge_lstem (p : Parity) (k : RouteKey) (i : Nat) : LStem (tailEdge p k i) := by
  apply routeLabel_lstem1
  ((
      ((try simp only [String.reduceAppend]); first
          | (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
      first
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_00
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_01
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_02
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_03
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_04
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_05
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_06
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_07
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_08
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_09
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_10
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_11
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_12
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_13
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_14
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_15
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_16
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_17
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_18
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_19
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_20
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_21
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_22
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_23
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_24))
          | exact ⟨by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel))), by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (((try simp only [String.reduceAppend]); decide))), by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (((try simp only [String.reduceAppend]); decide)))⟩)))

theorem tailFork_lstem (p : Parity) (k : RouteKey) : LStem (tailFork p k) := by
  apply routeLabel_lstem
  ((
      ((try simp only [String.reduceAppend]); first
          | (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
      first
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_00
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_01
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_02
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_03
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_04
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_05
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_06
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_07
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_08
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_09
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_10
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_11
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_12
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_13
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_14
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_15
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_16
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_17
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_18
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_19
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_20
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_21
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_22
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_23
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_24))
          | exact ⟨by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel))), by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (((try simp only [String.reduceAppend]); decide))), by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (((try simp only [String.reduceAppend]); decide)))⟩)))

theorem lowerStart_lstem (p : Parity) (k : RouteKey) (first : Bool) :
    LStem (lowerStart p k first) := by
  apply routeLabel_lstem
  ((
      ((try simp only [String.reduceAppend]); first
          | (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
      first
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_00
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_01
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_02
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_03
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_04
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_05
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_06
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_07
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_08
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_09
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_10
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_11
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_12
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_13
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_14
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_15
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_16
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_17
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_18
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_19
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_20
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_21
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_22
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_23
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_24))
          | exact ⟨by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel))), by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (((try simp only [String.reduceAppend]); decide))), by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (((try simp only [String.reduceAppend]); decide)))⟩)))

theorem lowerEdge_lstem (p : Parity) (k : RouteKey) (first : Bool) (i : Nat) :
    LStem (lowerEdge p k first i) := by
  apply routeLabel_lstem1
  ((
      ((try simp only [String.reduceAppend]); first
          | (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
      first
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_00
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_01
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_02
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_03
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_04
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_05
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_06
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_07
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_08
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_09
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_10
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_11
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_12
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_13
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_14
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_15
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_16
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_17
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_18
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_19
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_20
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_21
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_22
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_23
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_24))
          | exact ⟨by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel))), by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (((try simp only [String.reduceAppend]); decide))), by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (((try simp only [String.reduceAppend]); decide)))⟩)))

theorem westIn_lstem (p : Parity) (k : RouteKey) : LStem (westIn p k) := by
  apply routeLabel_lstem
  ((
      ((try simp only [String.reduceAppend]); first
          | (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
      first
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_00
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_01
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_02
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_03
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_04
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_05
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_06
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_07
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_08
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_09
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_10
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_11
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_12
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_13
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_14
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_15
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_16
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_17
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_18
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_19
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_20
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_21
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_22
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_23
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_24))
          | exact ⟨by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel))), by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (((try simp only [String.reduceAppend]); decide))), by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (((try simp only [String.reduceAppend]); decide)))⟩)))

theorem westEdge_lstem (p : Parity) (k : RouteKey) (i : Nat) : LStem (westEdge p k i) := by
  apply routeLabel_lstem1
  ((
      ((try simp only [String.reduceAppend]); first
          | (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
      first
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_00
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_01
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_02
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_03
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_04
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_05
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_06
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_07
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_08
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_09
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_10
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_11
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_12
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_13
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_14
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_15
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_16
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_17
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_18
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_19
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_20
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_21
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_22
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_23
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_24))
          | exact ⟨by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel))), by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (((try simp only [String.reduceAppend]); decide))), by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (((try simp only [String.reduceAppend]); decide)))⟩)))

theorem westArrive_lstem (p : Parity) (k : RouteKey) : LStem (westArrive p k) := by
  apply routeLabel_lstem
  ((
      ((try simp only [String.reduceAppend]); first
          | (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
      first
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_00
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_01
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_02
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_03
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_04
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_05
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_06
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_07
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_08
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_09
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_10
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_11
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_12
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_13
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_14
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_15
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_16
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_17
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_18
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_19
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_20
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_21
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_22
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_23
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_24))
          | exact ⟨by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel))), by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (((try simp only [String.reduceAppend]); decide))), by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (((try simp only [String.reduceAppend]); decide)))⟩)))

theorem upperStart_lstem (p : Parity) (k : RouteKey) : LStem (upperStart p k) := by
  apply routeLabel_lstem
  ((
      ((try simp only [String.reduceAppend]); first
          | (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
      first
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_00
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_01
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_02
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_03
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_04
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_05
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_06
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_07
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_08
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_09
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_10
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_11
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_12
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_13
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_14
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_15
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_16
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_17
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_18
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_19
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_20
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_21
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_22
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_23
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_24))
          | exact ⟨by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel))), by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (((try simp only [String.reduceAppend]); decide))), by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (((try simp only [String.reduceAppend]); decide)))⟩)))

theorem headEdge_lstem (p : Parity) (k : RouteKey) (i : Nat) : LStem (headEdge p k i) := by
  apply routeLabel_lstem1
  ((
      ((try simp only [String.reduceAppend]); first
          | (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
      first
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_00
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_01
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_02
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_03
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_04
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_05
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_06
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_07
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_08
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_09
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_10
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_11
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_12
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_13
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_14
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_15
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_16
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_17
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_18
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_19
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_20
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_21
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_22
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_23
          | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_good_24))
          | exact ⟨by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel))), by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (((try simp only [String.reduceAppend]); decide))), by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (((try simp only [String.reduceAppend]); decide)))⟩)))

/-- The LIFT_1 receiver launch `lo[<parity>,<parity>:kLFT.2,3]`. -/
theorem route_nextLaunch_lstem (p : Parity) (k : RouteKey) :
    LStem (Tile.Construction.Passes.Lift.Lft1Route.nextLaunch p k) := by
  dsimp only [Tile.Construction.Passes.Lift.Lft1Route.nextLaunch]
  generalize p.flip = q
  cases q <;> (dsimp only [paritySpell]; ((
                                             ((try simp only [↓reduceIte, ← String.append_assoc,
                                                 String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                                                  repeat (first
                                                                      | (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                                                  exact Tile.Construction.Head.EvenFExclusion.FLft.LStem.of_check
                                                                      (by decide +kernel)))
                                                                      | ((with_reducible_and_instances apply LStem.append); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                                                                                                      exact Tile.Construction.Head.EvenFExclusion.FLft.LStem.of_check
                                                                                                                          (by decide +kernel))))
                                                                      | (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                                                  ((with_reducible_and_instances
                                                                      refine Tile.Construction.Head.EvenFExclusion.FLft.lft_state_lstem _ ?_ _); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                                                                                                                           (first
                                                                                                                                               | (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                                                                                                                           first
                                                                                                                                               | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_head_00
                                                                                                                                               | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_head_01
                                                                                                                                               | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_head_02))
                                                                                                                                               | exact ⟨by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))))), by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (((try simp only [String.reduceAppend]); decide))), by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (((try simp only [String.reduceAppend]); decide)))⟩))))))
                                                                      | with_reducible_and_instances apply LStem.append)))))))

theorem shearLabel_lstem (g : String) (k : Nat) : LStem (shearLabel g k) := by
  dsimp only [shearLabel]
  ((
      ((try simp only [↓reduceIte, ← String.append_assoc,
          String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                           repeat (first
                               | (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                           exact Tile.Construction.Head.EvenFExclusion.FLft.LStem.of_check
                               (by decide +kernel)))
                               | ((with_reducible_and_instances apply LStem.append); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                                                               exact Tile.Construction.Head.EvenFExclusion.FLft.LStem.of_check
                                                                                   (by decide +kernel))))
                               | (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                           ((with_reducible_and_instances
                               refine Tile.Construction.Head.EvenFExclusion.FLft.lft_state_lstem _ ?_ _); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                                                                                    (first
                                                                                                        | (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (
                                                                                                    first
                                                                                                        | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_head_00
                                                                                                        | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_head_01
                                                                                                        | with_reducible exact Tile.Construction.Head.EvenFExclusion.FLft.fixed_head_02))
                                                                                                        | exact ⟨by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (((try simp only [String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))))), by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (((try simp only [String.reduceAppend]); decide))), by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.Construction.Head.EvenFExclusion.FLft Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock Tile.Construction.Seed.RootedNative Tile.Construction.Passes.Lift.Lft1Control Tile.Construction.Passes.Lift.Lft1Spelling Tile.Construction.Passes.Lift.Lft1Reader Tile.Construction.Passes.Lift.Lft1Store Tile.Construction.Passes.Lift.Lft1Return Tile.Construction.Passes.Lift.Lft1Guide Tile.Construction.Passes.Lift.Lft1Station Tile.Construction.Passes.Lift.Lft1Route Tile.Construction.Passes.Lift.Lft1Shear in (((try simp only [String.reduceAppend]); decide)))⟩))))))
                               | with_reducible_and_instances apply LStem.append))))))

section Generic

variable {P : String → Prop}

theorem allIn_nil : AllIn P [] := by simp [AllIn]

theorem allIn_cons {x : Move} {xs : List Move} :
    AllIn P (x :: xs) ↔ TileIn P x.2 ∧ AllIn P xs := by simp [AllIn]

theorem allIn_append {xs ys : List Move} :
    AllIn P (xs ++ ys) ↔ AllIn P xs ∧ AllIn P ys := by
  simp only [AllIn, List.mem_append]
  exact ⟨fun h => ⟨fun x hx => h x (.inl hx), fun x hx => h x (.inr hx)⟩,
    fun h x hx => hx.elim (h.1 x) (h.2 x)⟩

theorem allIn_map {α : Type} (f : α → Move) (xs : List α) :
    AllIn P (xs.map f) ↔ ∀ a ∈ xs, TileIn P (f a).2 := by simp [AllIn]

theorem allIn_flatMap {α : Type} (f : α → List Move) (xs : List α) :
    AllIn P (xs.flatMap f) ↔ ∀ a ∈ xs, AllIn P (f a) := by
  simp only [AllIn, List.mem_flatMap]
  exact ⟨fun h a ha x hx => h x ⟨a, ha, hx⟩, fun h x ⟨a, ha, hx⟩ => h a ha x hx⟩

theorem tileIn_tile2 (d₁ : Direction 3) (g₁ : String) (d₂ : Direction 3) (g₂ : String)
    (h₁ : P g₁) (h₂ : P g₂) : TileIn P (tile2 d₁ g₁ d₂ g₂) := by
  intro e l h
  simp only [tile2] at h
  split_ifs at h <;> cases h <;> assumption

theorem tileIn_setFace (t : PhysicalTile 3 String) (d : Direction 3) (g : Option String)
    (ht : TileIn P t) (hg : ∀ l, g = some l → P l) : TileIn P (setFace t d g) := by
  intro e l h
  simp only [setFace] at h
  split_ifs at h
  · exact hg l h
  · exact ht e l h

variable (hsh : ∀ g k, P (shearLabel g k))

include hsh

theorem tileIn_bridgeTile (g : String) (up : Bool) (k : Fin 7) :
    TileIn P (bridgeTile g up k) := by
  intro e l h
  simp only [bridgeTile] at h
  split_ifs at h <;> cases h <;> exact hsh _ _

theorem allIn_bridgeMoves (a b : Move) (g : String) (up : Bool) :
    AllIn P (bridgeMoves a b g up) := by
  simp only [bridgeMoves, allIn_map]
  intro k _
  exact tileIn_bridgeTile hsh g up k

theorem tileIn_beforeBridge (a : Move) (g : String) (up : Bool) (ha : TileIn P a.2) :
    TileIn P (beforeBridge a g up).2 :=
  tileIn_setFace _ _ _ ha (by rintro l ⟨⟩; exact hsh _ _)

theorem tileIn_afterBridge (b : Move) (g : String) (up : Bool) (hb : TileIn P b.2) :
    TileIn P (afterBridge b g up).2 :=
  tileIn_setFace _ _ _ (tileIn_setFace _ _ _ hb (by rintro l ⟨⟩))
    (by rintro l ⟨⟩; exact hsh _ _)

theorem allIn_shearGo (oldPrev shiftedPrev : Move) (xs : List Move)
    (hprev : TileIn P shiftedPrev.2) (hxs : AllIn P xs) :
    AllIn P (shearGo oldPrev shiftedPrev xs) := by
  induction xs generalizing oldPrev shiftedPrev with
  | nil => simpa [shearGo, AllIn] using hprev
  | cons cur rest ih =>
    rw [allIn_cons] at hxs
    have hnext : TileIn P (shifted cur).2 := hxs.1
    simp only [shearGo]
    split
    · rw [allIn_append, allIn_cons]
      exact ⟨⟨tileIn_beforeBridge hsh _ _ _ hprev, allIn_bridgeMoves hsh _ _ _ _⟩,
        ih _ _ (tileIn_afterBridge hsh _ _ _ hnext) hxs.2⟩
    · split
      · rw [allIn_append, allIn_cons]
        exact ⟨⟨tileIn_beforeBridge hsh _ _ _ hprev, allIn_bridgeMoves hsh _ _ _ _⟩,
          ih _ _ (tileIn_afterBridge hsh _ _ _ hnext) hxs.2⟩
      · rw [allIn_cons]
        exact ⟨hprev, ih _ _ hnext hxs.2⟩

/-- The source shear adds only its private bridge labels. -/
theorem allIn_shearMoves (xs : List Move) (hxs : AllIn P xs) :
    AllIn P (shearMoves xs) := by
  cases xs with
  | nil => exact allIn_nil
  | cons first rest =>
    rw [allIn_cons] at hxs
    exact allIn_shearGo hsh _ _ _ hxs.1 hxs.2

end Generic

theorem tileIn_readerTile (p : Parity) (s : State) (b : Bool) (role : Role) :
    TileIn LStem (readerTile p s b role) := by
  intro e l h
  cases role <;> simp only [readerTile] at h <;> split_ifs at h <;> cases h <;>
    exact northPort_lstem _

theorem allIn_readerPiece (p : Parity) (s : State) (b : Bool) :
    AllIn LStem (readerPiece p s b) := by
  simp only [readerPiece, allIn_map]
  intro role _
  exact tileIn_readerTile p s b role

theorem allIn_rawStorePiece (p : Parity) (s : State) (b : Bool) :
    AllIn LStem (rawStorePiece p s b) := by
  cases p <;>
    simp only [rawStorePiece, oddTerminal, evenTerminal, startTile, startSecondTile,
      bridgeStartTile, northCornerTile, northRunTile, reduceCtorEq, ↓reduceIte,
      allIn_append, allIn_cons, allIn_nil, allIn_map, and_true] <;>
    and_intros <;>
    first
      | ((exact tileIn_tile2 _ _ _ _ (northPort_lstem _) (northPort_lstem _)))
      | (intro i _; ((exact tileIn_tile2 _ _ _ _ (northPort_lstem _) (northPort_lstem _))))

theorem tileIn_changedStoreTile (p : Parity) (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 String) (ht : TileIn LStem t) :
    TileIn LStem (changedStoreTile p s b q t) := by
  intro e l h
  simp only [changedStoreTile] at h
  split_ifs at h
  · cases h; exact northPort_lstem _
  · cases h; exact northPort_lstem _
  · exact ht e l h

theorem allIn_nativeStorePiece (p : Parity) (s : State) (b : Bool) :
    AllIn LStem (nativeStorePiece p s b) := by
  simp only [nativeStorePiece, allIn_flatMap]
  rintro ⟨q, t⟩ hmem
  have ht : TileIn LStem t := allIn_rawStorePiece p s b _ hmem
  have htr := tileIn_changedStoreTile p s b q t ht
  dsimp only
  split
  · exact allIn_cons.mpr ⟨by simp only [storeBridge]; ((exact tileIn_tile2 _ _ _ _ (northPort_lstem _) (northPort_lstem _))),
      allIn_cons.mpr ⟨htr, allIn_nil⟩⟩
  · exact allIn_cons.mpr ⟨htr, allIn_nil⟩

theorem tileIn_returnTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (written s b)).length) :
    TileIn LStem (returnTile p s b i) := by
  intro e l h
  simp only [returnTile] at h
  split_ifs at h <;> cases h <;> exact northPort_lstem _

theorem tileIn_changedReturnTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (written s b)).length) :
    TileIn LStem (changedReturnTile p s b i) := by
  intro e l h
  simp only [changedReturnTile] at h
  split_ifs at h
  · cases h; exact northPort_lstem _
  · cases h; exact northPort_lstem _
  · exact tileIn_returnTile p s b i e l h

theorem tileIn_changedLoTile (p : Parity) (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 String) (ht : TileIn LStem t) :
    TileIn LStem (changedLoTile p s b q t) := by
  intro e l h
  simp only [changedLoTile] at h
  split_ifs at h <;>
    first | (cases h; exact guidePort_lstem _ _ _) | exact ht e l h

theorem allIn_nativeReturnPiece (p : Parity) (s : State) (b : Bool) :
    AllIn LStem (nativeReturnPiece p s b) := by
  simp only [nativeReturnPiece, allIn_append]
  constructor
  · simp only [nativeReturnPath, allIn_flatMap]
    intro i _
    try dsimp only
    split
    · exact allIn_cons.mpr ⟨tileIn_changedReturnTile p s b i,
        allIn_cons.mpr ⟨by simp only [returnBridge]; ((exact tileIn_tile2 _ _ _ _ (northPort_lstem _) (northPort_lstem _))), allIn_nil⟩⟩
    · exact allIn_cons.mpr ⟨tileIn_changedReturnTile p s b i, allIn_nil⟩
  · cases p <;>
      simp only [oddLoTail, evenLoTail, reduceCtorEq, ↓reduceIte, allIn_map,
        List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] <;>
      and_intros <;>
      exact tileIn_changedLoTile _ _ _ _ _ (by ((exact tileIn_tile2 _ _ _ _ (northPort_lstem _) (northPort_lstem _))))

theorem tileIn_guideTile (p : Parity) (q : State) (i : Fin 63) :
    TileIn LStem (guideTile p q i) := by
  intro e l h
  simp only [guideTile] at h
  split_ifs at h <;> cases h <;> exact guidePort_lstem _ _ _

theorem tileIn_forkTile (p : Parity) (s : State) (b : Bool) :
    TileIn LStem (forkTile p s b) := by
  intro e l h
  simp only [forkTile] at h
  split_ifs at h
  · cases h; exact guidePort_lstem _ _ _
  · cases h; exact northPort_lstem _
  · cases h; exact resetStartSpell_lstem _ _

/-- Every face of a LIFT_1 source station carries a rename-stable stem. -/
theorem allIn_stationPiece (p : Parity) (s : State) (b : Bool) :
    AllIn LStem (stationPiece p s b) := by
  simp only [stationPiece, nativeStationPiece, allIn_append, allIn_cons, allIn_nil,
    and_true]
  refine ⟨⟨⟨⟨allIn_readerPiece p s b, allIn_nativeStorePiece p s b⟩,
    allIn_nativeReturnPiece p s b⟩, ?_⟩, tileIn_forkTile p s b⟩
  simp only [guidePiece, allIn_map]
  intro i _
  exact tileIn_guideTile p _ i

/-- A serial route tile carries only its incoming label, an edge label, or
its final port label. -/
theorem tileIn_serialTile {P : String → Prop} (xs :
    List Tile.Construction.Passes.Fan.StructuralGuide.Pt)
    (producer : Tile.Construction.Passes.Fan.StructuralGuide.Pt)
    (incoming : String) (edge : Nat → String) (finalPort : Option (Direction 3 × String))
    (i : Fin xs.length) (hin : P incoming) (hedge : ∀ n, P (edge n))
    (hfinal : ∀ d g, finalPort = some (d, g) → P g) :
    TileIn P (serialTile xs producer incoming edge finalPort i) := by
  intro e l h
  simp only [serialTile] at h
  split at h
  · cases h
    split
    · exact hin
    · exact hedge _
  · split at h
    · rename_i d g hof
      split at h
      · cases h
        split at hof
        · cases hof; exact hedge _
        · exact hfinal _ _ hof
      · cases h
    · cases h

theorem allIn_serialPiece {P : String → Prop} (xs :
    List Tile.Construction.Passes.Fan.StructuralGuide.Pt)
    (producer : Tile.Construction.Passes.Fan.StructuralGuide.Pt)
    (incoming : String) (edge : Nat → String) (finalPort : Option (Direction 3 × String))
    (hin : P incoming) (hedge : ∀ n, P (edge n))
    (hfinal : ∀ d g, finalPort = some (d, g) → P g) :
    AllIn P (serialPiece xs producer incoming edge finalPort) := by
  simp only [serialPiece, allIn_map]
  intro i _
  exact tileIn_serialTile xs producer incoming edge finalPort i hin hedge hfinal

/-- Every face of a LIFT_1 keyed route of any length carries a rename-stable
stem. -/
theorem allIn_routePieceN (p : Parity) (k : RouteKey) (n : Nat) :
    AllIn LStem (routePieceN p k n) := by
  simp only [routePieceN, allIn_append, allIn_cons, allIn_nil, and_true, allIn_flatMap]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · apply allIn_serialPiece
    · exact resetStart_lstem p k
    · exact tailEdge_lstem p k
    · intro d g hdg; cases hdg; exact tailFork_lstem p k
  · intro e l h
    simp only [tailForkTile] at h
    split_ifs at h <;> cases h
    · exact tailFork_lstem p k
    · exact lowerStart_lstem p k true
    · exact upperStart_lstem p k
  · intro i _
    simp only [segmentPiece, allIn_append, allIn_cons, allIn_nil, and_true]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · apply allIn_serialPiece
      · exact lowerStart_lstem p k _
      · exact lowerEdge_lstem p k _
      · intro d g hdg; cases hdg; exact westIn_lstem p k
    · simp only [westPiece, allIn_map]
      intro w _ e l h
      have hin : LStem (if w.val = 0 then westIn p k else westEdge p k (w.val - 1)) := by
        split
        · exact westIn_lstem p k
        · exact westEdge_lstem p k _
      have hout : LStem (if _h : w.val + 1 < 30 then westEdge p k w.val
          else westArrive p k) := by
        split
        · exact westEdge_lstem p k _
        · exact westArrive_lstem p k
      unfold westTile at h
      dsimp only at h
      split at h
      · cases h; exact hin
      · split at h
        · cases h; exact hout
        · cases h
    · intro e l h
      simp only [middleForkTile] at h
      split_ifs at h <;> cases h
      · exact westArrive_lstem p k
      · exact lowerStart_lstem p k false
      · exact upperStart_lstem p k
  · apply allIn_serialPiece
    · exact upperStart_lstem p k
    · exact headEdge_lstem p k
    · intro d g hdg; cases hdg; exact route_nextLaunch_lstem p k

theorem tileIn_copyTile (j : Tile.Construction.Passes.Lift.CopyFamily.Pass)
    (mu : Tile.Construction.Passes.Lift.CopyFamily.Mode)
    (t : PhysicalTile 3 String) (ht : TileIn LStem t) :
    TileIn Stem (Tile.Construction.Passes.Lift.CopyFamily.copyTile j mu t) := by
  intro e l h
  simp only [Tile.Construction.Passes.Lift.CopyFamily.copyTile, Option.map_eq_some_iff] at h
  obtain ⟨a, ha, rfl⟩ := h
  exact copySpell_stem j mu (ht e a ha)

theorem allIn_copyMap (j : Tile.Construction.Passes.Lift.CopyFamily.Pass)
    (mu : Tile.Construction.Passes.Lift.CopyFamily.Mode)
    (xs : List Move) (hxs : AllIn LStem xs) :
    AllIn Stem (xs.map fun (q, t) => (q, Tile.Construction.Passes.Lift.CopyFamily.copyTile j mu
                                        t)) := by
  rw [allIn_map]
  rintro ⟨q, t⟩ hmem
  exact tileIn_copyTile j mu t (hxs _ hmem)

theorem allIn_setLastLaunch {P : String → Prop} (xs : List Move) (launch : String)
    (hxs : AllIn P xs) (hl : P launch) :
    AllIn P (Tile.Construction.Passes.Lift.CopyFamily.setLastLaunch xs launch) := by
  induction xs with
  | nil => exact allIn_nil
  | cons a rest ih =>
    rw [allIn_cons] at hxs
    cases rest with
    | nil =>
      simp only [Tile.Construction.Passes.Lift.CopyFamily.setLastLaunch]
      exact allIn_cons.mpr ⟨tileIn_setFace _ _ _ hxs.1 (by rintro l ⟨⟩; exact hl), allIn_nil⟩
    | cons b tail =>
      simp only [Tile.Construction.Passes.Lift.CopyFamily.setLastLaunch]
      exact allIn_cons.mpr ⟨hxs.1, ih hxs.2⟩

theorem copy_nextLaunch_stem (p : Parity) (j : Tile.Construction.Passes.Lift.CopyFamily.Pass)
    (mu : Tile.Construction.Passes.Lift.CopyFamily.Mode) :
        Stem (Tile.Construction.Passes.Lift.CopyFamily.nextLaunch p j mu) := by
  unfold Tile.Construction.Passes.Lift.CopyFamily.nextLaunch
  split
  · generalize p.flip = q
    cases q <;> (dsimp only [Tile.Construction.Passes.Lift.CopyFamily.modeSpell,
                    paritySpell]; ((
                                      ((try simp only [↓reduceIte, Bool.false_eq_true, ← String.append_assoc,
                                          String.reduceAppend]); (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (repeat (first | exact Stem.lit (by (open Tile Tile.Construction Tile.Construction.Head Tile.Construction.Head.EvenFExclusion Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace in (exact Tile.Construction.Head.EvenFExclusion.Stem.of_diffB (by decide +kernel)))) | apply Stem.append)))))))
  · simp only [Tile.Construction.Travel.TrvRoute.trvLaunch]
    exact FTrv.trv_lo_stem _ _ _

theorem allIn_copyOrderedPass (p : Parity) (j : Tile.Construction.Passes.Lift.CopyFamily.Pass)
    (mu : Tile.Construction.Passes.Lift.CopyFamily.Mode) (bits : List Bool) :
    AllIn Stem (Tile.Construction.Passes.Lift.CopyFamily.orderedPass p j mu bits) := by
  simp only [Tile.Construction.Passes.Lift.CopyFamily.orderedPass, allIn_append, allIn_flatMap]
  refine ⟨?_, ?_⟩
  · rintro ⟨b, i⟩ _
    have hc : AllIn Stem (Tile.Construction.Passes.Lift.CopyFamily.copyStationPiece p j mu b) :=
      allIn_copyMap j mu _ (allIn_stationPiece p _ b)
    rw [allIn_map]
    rintro ⟨q, t⟩ hmem
    exact hc (q, t) hmem
  · exact allIn_setLastLaunch _ _ (allIn_copyMap j mu _ (allIn_routePieceN p .D _))
      (copy_nextLaunch_stem p j mu)

/-- **LFT stems.** Every present face of every generator tile of the R5 LFT
String family — the sheared LIFT_1 stations and keyed routes, and the
sheared LFT.2/3 copy passes — carries a label that begins with a separating
literal stem.  LIFT_1 labels have rename-stable literal heads
(`c43-r1-north[`, `c43-r1-guide…`, `c43-r1-edge[`, `c43-r1-reset-…`,
`c43-r1-shear[`); the copy renaming keeps those heads (`replace_keep`), the
mode suffix only appends, the receiver launch is a north17 port, and the
shear adds only `c43-r1-shear[` bridge labels. -/
theorem lft_stem :
    Tile.Construction.Passes.Lift.CopyFamily.lftFamily.FaceLabelsIn (fun _ ℓ => Stem ℓ) := by
  rintro ((⟨⟨p, s, b⟩, i⟩ | ⟨⟨p, k, n0⟩, i⟩) | ⟨⟨p, j, mu, n0, u, v⟩, i⟩) e l h
  · simp only [Tile.Construction.Passes.Lift.CopyFamily.lftFamily, lift1Family,
      Tile.Construction.Family.Family.union, Sum.elim_inl,
      shearedStationFamily] at h
    exact (allIn_shearMoves shearLabel_lstem _ (allIn_stationPiece p s b) _
      (List.getElem_mem i.isLt) e l h).stem
  · simp only [Tile.Construction.Passes.Lift.CopyFamily.lftFamily, lift1Family,
      Tile.Construction.Family.Family.union, Sum.elim_inl,
      Sum.elim_inr, shearedRouteFamily] at h
    exact (allIn_shearMoves shearLabel_lstem _ (allIn_routePieceN p k _) _
      (List.getElem_mem i.isLt) e l h).stem
  · simp only [Tile.Construction.Passes.Lift.CopyFamily.lftFamily,
      Tile.Construction.Family.Family.union, Sum.elim_inr,
      Tile.Construction.Passes.Lift.CopyFamily.copyFamily] at h
    rw [List.getD_eq_getElem _ _ i.isLt] at h
    exact allIn_shearMoves (fun g k => (shearLabel_lstem g k).stem) _
      (allIn_copyOrderedPass p j mu _) _ (List.getElem_mem i.isLt) e l h

end FLft

end Tile.Construction.Head.EvenFExclusion



end

-- source: Tile.Construction.Head.EvenFExclusion
section

set_option autoImplicit false

namespace Tile.Construction.Head.EvenFExclusion

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Family.F0TaggedCore

set_option backward.isDefEq.respectTransparency false in
/-- Every present label in the actual installed `.f j` grammar has a fixed
character distinguishing it from the even ordinary HEAD output. -/
theorem f_label_stem (j : Fin 4) (i : (r5Inventory.family (.f j)).Index)
    (e : Direction 3) (l : String)
    (hl : (r5Inventory.family (.f j)).gen i e = some l) : Stem l := by
  rcases Tile.Construction.Labels.LabelOwnershipR1F.installed_sound j i e l hl with
    ⟨g, hsrc, rfl⟩ | ⟨_, r, hr⟩
  · apply render_stem
    change Stem g.1
    rcases hsrc with ((((⟨a, s, hs, rfl⟩ | ⟨a, s, hs, rfl⟩) |
        ⟨a, s, hs, rfl⟩) | ⟨a, s, hs, rfl⟩) | ⟨a, s, hs, rfl⟩)
    · exact FTrv.trv_stem a _ s hs
    · exact FTrv.delay_stem a _ s hs
    · exact FLft.lft_stem a _ s hs
    · exact FTdm.tdm_stem a _ s hs
    · exact FTdn.tdn_stem a _ s hs
  · simp only [Tile.Construction.Family.F0.seedRuntimeImage, GlueLift.liftTile_apply,
      Tile.ATAM.rotateTile] at hr
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hr
    obtain ⟨i', hi'⟩ := Tile.Construction.Family.Family.mem_stock.mp
      (Tile.Construction.Family.SeedTdn12Runtime.sourceTile_mem_component r)
    exact render_stem (g := (a, j))
      (FTdn.tdn_stem i' _ a (by rw [hi']; exact ha))

/-- Family frame `j`, queried label frame `k`, and face `e` are independent. -/
theorem f_face_ne_evenHead (j k : Fin 4)
    (i : (r5Inventory.family (.f j)).Index) (e : Direction 3) :
    (r5Inventory.family (.f j)).gen i e ≠
      some (Tile.Construction.Frames.Frozen.label k evenHead) := by
  intro h
  exact (f_label_stem j i e _ h).ne_frozen k rfl

/-- All faces of every actual family tile exclude the framed even HEAD output. -/
theorem f_stock_face_ne_evenHead (j k : Fin 4) (t : PhysicalTile 3 String)
    (ht : t ∈ (r5Inventory.family (.f j)).stock) (e : Direction 3) :
    t e ≠ some (Tile.Construction.Frames.Frozen.label k
      (Tile.Construction.Prefix.Spelling.labelSpell (.north (.ln false .head 0)))) := by
  obtain ⟨i, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  exact f_face_ne_evenHead j k i e

end Tile.Construction.Head.EvenFExclusion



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

-- source: Tile.Construction.Family.OwnedTdnCore
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedTdnCore

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Native.RotatedRef

open Tile.Construction.Family.ExemptWorld (OwnedX)

open Tile.Construction.Passes.Tdn.StructJ (GLab spellG stockG globSys t0Tile)

open Tile.Construction.Passes.Tdn.RouteJ (GR stockR routeSys)

open Tile.Construction.Passes.Lift.Lift1J (relabel)

/-- A property of labels on every face of an installed family tile, from the same property on
the v7g family and on the output labels of the seam keys replacing its old forks. -/
theorem installed_faces_of_old (k : Inv.Fam) (P : String → Prop)
    (hold : ∀ x ∈ (Inv.family k).stock, ∀ d ℓ, x d = some ℓ → P ℓ)
    (hseam : ∀ j p, j ≠ 2 → P (Tile.Construction.Prefix.ProbeTailForkReplacementDesign.seamLabel
        (j + 2) p)) :
    ∀ x ∈ (InstInv.family k).stock, ∀ d ℓ, x d = some ℓ → P ℓ := by
  intro x hx d ℓ hxd
  rcases Tile.Construction.Family.ExemptWorld.mem_installed_family_cases hx with
    ⟨hx', -⟩ | ⟨j, p, hj, rfl, hold'⟩
  · exact hold x hx' d ℓ hxd
  · by_cases hd : d = Tile.Construction.Prefix.ProbeTailForkReplacementDesign.outputDir j
    · subst hd
      rw [Tile.Construction.FrameZero.ApexSeamRepair.seamFork_output] at hxd
      cases hxd
      exact hseam j p hj
    · rw [Tile.Construction.FrameZero.ApexSeamRepair.seamFork_off_output j p d hd] at hxd
      exact hold _ hold' d ℓ hxd

end Tile.Construction.Family.OwnedTdnCore



end

-- source: Tile.Construction.Family.OwnedCore
section

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedCore

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.ExemptWorld (OwnedX)

variable {La : Type} [DecidableEq La]

/-- Freeness of the installed family from freeness of the v7g family and of the seam output
labels of the P5 fork replacement
(`Tile.Construction.Family.OwnedTdnCore.installed_faces_of_old`). -/
theorem free_installed_of_old (Ns : String → Prop) (k : Inv.Fam)
    (hold : Free Ns (Inv.family k))
    (hseam : ∀ j p, j ≠ 2 → ¬ Ns (Tile.Construction.Prefix.ProbeTailForkReplacementDesign.seamLabel
        (j + 2) p)) :
    Free Ns (InstInv.family k) :=
  Tile.Construction.Family.OwnedTdnCore.installed_faces_of_old k (fun ℓ => ¬ Ns ℓ) hold hseam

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

theorem StemIn.mono {P P' : List String} {ℓ : String} (h : StemIn P ℓ) (hs : ∀ p ∈ P, p ∈ P') :
    StemIn P' ℓ := by
  obtain ⟨p, hp, rest, rfl⟩ := h
  exact ⟨p, hs p hp, rest, rfl⟩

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

/-- A label spelled `p ++ rest` has the first stem of `p :: P`. -/
theorem stemIn_head {p : String} {P : List String} {ℓ : String} (rest : String)
    (h : ℓ = p ++ rest) : StemIn (p :: P) ℓ :=
  ⟨p, List.Mem.head _, rest, h⟩

/-- Weakening by one more stem in front. -/
theorem stemIn_tail {q : String} {P : List String} {ℓ : String} (h : StemIn P ℓ) :
    StemIn (q :: P) ℓ :=
  h.mono (fun _ hp => List.Mem.tail _ hp)

theorem resetTerminal_spell (p : Bool) :
    Tile.Construction.Race.Race55Source.baseSpell (.resetTerminal p) =
      if p then "c43-r1-reset-start[o,terminal]" else "c43-r1-reset-start[e,terminal]" := by
  cases p <;> rfl

/-- **The seam label begins with `c43-r1-reset-start[<parity>,terminal]`.** -/
theorem seam_grammar (s : Fin 4) (p : Bool) :
    StemIn seamStems (Tile.Construction.Prefix.ProbeTailForkReplacementDesign.seamLabel s p) := by
  have h : Tile.Construction.Prefix.ProbeTailForkReplacementDesign.seamLabel s p =
      Tile.Construction.Race.Race55Source.baseSpell (.resetTerminal p) ++
        ("#side" ++ toString s.val ++ Tile.Construction.Frames.Frozen.suffix 2) := by
    unfold Tile.Construction.Prefix.ProbeTailForkReplacementDesign.seamLabel
        Tile.Construction.Frames.Frozen.label Tile.Construction.Race.Race55Source.spell
      Tile.Construction.Labels.SourceSpell.side Tile.Construction.Labels.SourceSpell.suffix
    exact String.append_assoc ..
  rw [resetTerminal_spell] at h
  cases p
  · exact stemIn_tail (stemIn_head _ h)
  · exact stemIn_head _ h

variable {La : Type} [DecidableEq La]

end Tile.Construction.Family.OwnedFamHeads



end

-- source: Tile.Construction.Head.EvenForeign
section

set_option autoImplicit false

namespace Tile.Construction.Head.EvenForeign

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic Tile.Construction.Orientation.Heads

open Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFrame

open Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamGroupA Tile.Construction.Family.OwnedFamGroupB

open Tile.Construction.Family.OwnedFamRet Tile.Construction.Family.OwnedFamCbp

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

/-- A fixed character witness separates two finite namespace prefixes.
The arbitrary appended tails never enter the comparison. -/
theorem mismatch_separates {p : String} {n : Nat} {c d : Char}
    (hp : p.toList[n]? = some c) (hh : headLabel.toList[n]? = some d)
    (hne : c ≠ d) : Sep p [headLabel] := by
  intro h hm
  have heq : h = headLabel := List.mem_singleton.mp hm
  subst h
  constructor
  · rintro ⟨tail, ht⟩
    have hc := Tile.Construction.Passes.Delay.DepositCatalogForeign.entry_append p.toList tail n c
        hp
    have hc' : headLabel.toList[n]? = some c := by simpa only [ht] using hc
    exact hne (Option.some.inj (hc'.symm.trans hh))
  · rintro ⟨tail, ht⟩
    have hd := Tile.Construction.Passes.Delay.DepositCatalogForeign.entry_append headLabel.toList
        tail n d hh
    have hd' : p.toList[n]? = some d := by simpa only [ht] using hd
    exact hne (Option.some.inj (hp.symm.trans hd'))

/-- Normalize the target once, before inspecting any source literal. -/
theorem headLabel_literal :
    headLabel = "c43-r1-north[north17[base,ln[e,e:kQ6SER.HEAD,0]]]" := rfl

theorem head_char7 : headLabel.toList[7]? = some 'n' := by
  rw [headLabel_literal] <;> rfl

/-- Keep the target character explicit. Source-character inequality, rather
than a metavariable character produced by `rfl`, drives literal separation. -/
theorem literal_mismatch {p : String} (n : Nat) (d : Char)
    (hh : headLabel.toList[n]? = some d)
    (hp : p.toList[n]? ≠ none) (hne : p.toList[n]? ≠ some d) :
    Sep p [headLabel] := by
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp hp
  apply mismatch_separates hc hh
  intro he
  exact hne (hc.trans (congrArg some he))

theorem seam_sep : ∀ p ∈ seamStems, Sep p [headLabel] := by
  intro p hp
  simp only [seamStems, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> ((
                                   first
                                       | (apply literal_mismatch 0 'c' head_char0 <;>
                                           (simp [Tile.Construction.Family.ProbeTailOwnForeign.loQ6]; done))
                                       | (apply literal_mismatch 4 'r' head_char4 <;>
                                           (simp [Tile.Construction.Family.ProbeTailOwnForeign.loQ6]; done))
                                       | (apply literal_mismatch 7 'n' head_char7 <;>
                                           (simp [Tile.Construction.Family.ProbeTailOwnForeign.loQ6]; done))
                                       | (apply literal_mismatch 27 'n' head_char27 <;>
                                           (simp [Tile.Construction.Family.ProbeTailOwnForeign.loQ6]; done))))

theorem head_in (turn : Fin 4) :
    HeadIn [headLabel] (Tile.Construction.Frames.Frozen.label turn headLabel) := by
  have h : HeadIn [headLabel] headLabel :=
    ⟨headLabel, List.mem_singleton_self _, ⟨[], List.append_nil _⟩⟩
  exact h.append _

/-- The existing seam repair adds only its reset-start namespace. This
helper transports a closed actual old-family exclusion without evaluating
its stock or assuming the repair is pointwise the identity. -/
theorem installed_no_receiver (f : Tile.Construction.Labels.Inventory.Fam) (turn : Fin 4)
    (hold : ∀ (tile : PhysicalTile 3 String),
      tile ∈ (Tile.Construction.Labels.Inventory.r5Inventory.family f).stock → ∀ e,
        tile e ≠ some (Tile.Construction.Frames.Frozen.label turn headLabel))
    (tile : PhysicalTile 3 String)
    (ht : tile ∈ (Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.family f).stock)
        (e : Direction 3) :
    tile e ≠ some (Tile.Construction.Frames.Frozen.label turn headLabel) := by
  have hfree : Free (fun l => l = Tile.Construction.Frames.Frozen.label turn headLabel)
      (Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.family f) := by
    apply free_installed_of_old
    · intro old hstock face label hface heq
      subst label
      exact hold old hstock face hface
    · intro frame parity _ heq
      have hn := not_headIn_of_stemIn seam_sep (seam_grammar (frame + 2) parity)
      rw [heq] at hn
      exact hn (head_in turn)
  intro hface
  exact hfree tile ht e _ hface rfl

end Tile.Construction.Head.EvenForeign



end

-- source: Tile.Construction.Head.ContactEven
section

set_option autoImplicit false

namespace Tile.Construction.Head.ContactEven

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic Tile.Construction.Orientation.Heads

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Passes.Delay.DepositRepairStock.N

/-- Complete installed F exclusion, including the actual runtime image and
any P5-replaced face. Source and query frames are independent. -/
theorem F_no_receiver_proof (frame turn : Fin 4) (tile : PhysicalTile 3 String)
    (ht : tile ∈ (Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.family
        (.f frame)).stock)
    (e : Direction 3) :
    tile e ≠ some (Tile.Construction.Frames.Frozen.label turn (outputLabel false)) :=
  Tile.Construction.Head.EvenForeign.installed_no_receiver (.f frame) turn
    (fun old hold face => Tile.Construction.Head.EvenFExclusion.f_stock_face_ne_evenHead
      frame turn old hold face) tile ht e

end Tile.Construction.Head.ContactEven



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Head in
open Tile.Construction.Head.ContactEven in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Simulation in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic in
open Tile.Construction.Orientation.Heads in
theorem solution :
    ∀ (frame turn : Fin 4) (tile : PhysicalTile 3 String)
    (ht : tile ∈ (Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.family
        (.f frame)).stock)
    (e : Direction 3),
    tile e ≠ some (Tile.Construction.Frames.Frozen.label turn (outputLabel false)) :=
  @Tile.Construction.Head.ContactEven.F_no_receiver_proof
end
