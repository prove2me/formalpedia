-- Prove2me | solution 1 for Tile.Construction.Passes.Fan.HeadRegistration.raw_fan_head_admitted
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T22:03:24.757678+00:00
-- url     : https://prove2.me/submissions/0b6ec389-330e-4f7b-8889-fa7e515df19d

import Definitions.hex_ea.hex_4c.Def_Tile_Construction_Tower_PredCell
import Definitions.hex_c1.hex_f8.Def_Tile_Construction_Tower_BlockedOccupied
import Definitions.hex_84.hex_fe.Def_Tile_Construction_Passes_Fup_Contact
import Definitions.hex_aa.hex_d1.Def_Tile_Construction_Passes_Fan_SpellInj
import Definitions.hex_49.hex_c6.Def_Tile_Construction_Orientation_Fan
import Definitions.hex_15.hex_6b.Def_Tile_Construction_Select_SeamLifts
import Definitions.hex_91.hex_1e.Def_Tile_Construction_Passes_Cbp_MaterialStep_grp
import Definitions.hex_27.hex_c4.Def_Tile_Construction_Passes_Tdn_RouteRegistration_grp
import Theorems.hex_13.hex_21.Thm_Tile_Construction_Passes_Fan_SpellInj_spell_injective
import Theorems.hex_39.hex_e2.Thm_Tile_Construction_Family_FNs_fanNs_owner
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import Mathlib.Data.String.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.PNat.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.List.Basic
import Mathlib.Tactic
import Mathlib.Tactic.DeriveFintype
import Std.Data.String.ToNat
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
import Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk
import Mathlib.Computability.ContextFreeGrammar
import Std.Http.Protocol.H1
import Std.Http.Test.Helpers
import Mathlib.Computability.Primrec.List
import Init.Data.Nat.Lemmas
import Init.Data.List.Lemmas
import Aesop.Search.Queue
import Init.Data.Array.Basic
import Init.Data.Array.DecidableEq
import Init.Data.Bool
import Init.Data.Cast
import Init.Data.Fin.Basic
import Init.Data.Fin.Fold
import Init.Data.Int.Basic
import Init.Data.List.Basic
import Init.Data.List.FinRange
import Init.Data.List.OfFn
import Init.Data.Zero
import Init.GetElem
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Data.PNat.Xgcd
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Topology.MetricSpace.Antilipschitz
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.List.Infix
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Init.Classical
import Init.Control.Id
import Init.Data.ByteArray.Basic
import Init.Data.ByteArray.Bootstrap
import Init.Data.Fin.Lemmas
import Init.Data.Function
import Init.Data.Int.DivMod.Basic
import Init.Data.List.Attach
import Init.Data.List.Perm
import Init.Data.List.Zip
import Init.Data.Nat.Basic
import Init.Data.Nat.Bitwise.Basic
import Init.Data.Option.Basic
import Init.Data.Ord.Basic
import Init.Ext
import Init.Omega.Coeffs
import Init.Omega.Constraint
import Init.Omega.IntList
import Init.Omega.LinearCombo
import Init.PropLemmas
import Init.SizeOf
import Init.WF
import Mathlib
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Notation.Prod
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Defs
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Dedup
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Multiset.FinsetOps
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Multiset.Sum
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.SuccPred
import Mathlib.Data.SProd
import Mathlib.Data.Set.CoeSort
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Function.Defs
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
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum.Result
import Mathlib.Tactic.IntervalCases
import Init.Data.BitVec.Basic
import Init.Data.List.BasicAux
import Init.Data.List.Sublist
import Init.Data.String.Lemmas.StringOrder
import Init.Data.Sum.Basic
import Init.Data.UInt.Basic
import Init.Data.UInt.BasicAux
import Init.Util
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.List.Monad
import Mathlib.Data.List.Nodup
import Mathlib.Data.Multiset.Range
import Mathlib.Order.PiLex
import Mathlib.Order.WithBot
import Batteries.Data.Fin.Lemmas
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
import Init.Tactics
import Init.WFExtrinsicFix
import Lean
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Fin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Int
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Algebra.EuclideanDomain.Defs
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Hom.Defs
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
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Int.Init
import Mathlib.Data.Int.SuccPred
import Mathlib.Data.List.Sort
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Multiset.Pi
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.NNReal.Defs
import Mathlib.Data.Nat.BinaryRec
import Mathlib.Data.Option.NAry
import Mathlib.Data.PNat.Notation
import Mathlib.Data.Quot
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Rel
import Mathlib.Data.Set.BooleanAlgebra
import Mathlib.Data.Set.Operations
import Mathlib.Logic.Basic
import Mathlib.Logic.ExistsUnique
import Mathlib.Logic.Function.Iterate
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.BooleanAlgebra.Defs
import Mathlib.Order.BooleanAlgebra.Set
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Order.BourbakiWitt
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.CompleteLattice.Defs
import Mathlib.Order.Disjoint
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Fin.Basic
import Mathlib.Order.GaloisConnection.Basic
import Mathlib.Order.GaloisConnection.Defs
import Mathlib.Order.Heyting.Basic
import Mathlib.Order.Lex
import Mathlib.Order.Notation
import Mathlib.Order.OrderDual
import Mathlib.Order.RelClasses
import Mathlib.Order.SetNotation
import Mathlib.Order.TypeTags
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
import Init.Data.Nat.ToString
import Init.Data.Option.Lemmas
import Lean.Elab.Tactic.Omega
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Tactic.Tauto
import Lean.Elab.Tactic
import Mathlib.Data.Finset.Fold
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Multiset.Fold
import Mathlib.Logic.Nonempty
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.Nat
import Mathlib.Data.Nat.Nth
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

/-- The bounded substring check excludes every valid UTF-8 match position. -/
theorem noMatchRange_sound (s pattern : String) (hp : pattern ≠ "") (lo hi : Nat)
    (check : NoMatchRange s pattern lo hi) (p : s.toSlice.Pos)
    (hlo : lo ≤ p.offset.byteIdx) (hhi : p.offset.byteIdx < hi) :
    ¬ MatchesAt pattern p := by
  intro hm
  obtain ⟨q, hq⟩ := matchesAt_iff_exists_isLongestMatchAt.mp hm
  have hoff := ForwardStringSearcher.offset_of_isLongestMatchAt hp hq
  have heq := (ForwardStringSearcher.isLongestMatchAt_iff_extract hp).mp hq
  have hbound : p.offset.byteIdx < s.utf8ByteSize + 1 := by
    have h := p.le_endPos
    simp only [Slice.Pos.le_iff, Pos.Raw.le_iff, Slice.offset_endPos,
      Slice.byteIdx_rawEndPos, String.utf8ByteSize_toSlice] at h
    omega
  apply check ⟨p.offset.byteIdx, hbound⟩ hlo hhi
  simpa [hoff] using heq

/-- Replacing an absent nonempty pattern leaves a nonempty literal unchanged. -/
theorem replace_of_noMatch (s pattern replacement : String) (hp : pattern ≠ "")
    (hs : 0 < s.utf8ByteSize) (check : NoMatchRange s pattern 0 s.utf8ByteSize) :
    s.replace pattern replacement = s := by
  have hlt : s.toSlice.startPos < s.toSlice.endPos := by
    simpa [Slice.Pos.lt_iff, Pos.Raw.lt_iff] using hs
  have valid : IsValidSearchFrom pattern s.toSlice.startPos
      [.rejected s.toSlice.startPos s.toSlice.endPos] := by
    apply IsValidSearchFrom.mismatched hlt
    · intro p _ hhi
      apply noMatchRange_sound s pattern hp 0 s.utf8ByteSize check p (Nat.zero_le _)
      simpa [Slice.Pos.lt_iff, Pos.Raw.lt_iff] using hhi
    · exact .endPos
  rw [replace_of_certificate s pattern replacement hp _ valid]
  simp only [output, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
    chunk, String.append_empty]
  rw [← Slice.slice_eq_slice! (h := Std.le_of_lt hlt)]
  simp

end Tile.Construction.Labels.StringReplaceCertificate



end

-- source: Tile.ATAM.Advance
section

namespace Tile

namespace ATAM

variable {d : ℕ} {PortState : Type*}

/-- Stepping back along the opposite direction returns to where you were. -/
@[simp]
theorem nbr_nbr_opposite (q : Geometry.Position d) (e : Geometry.Direction d) :
    nbr (nbr q e) e.opposite = q := by
  simp only [nbr, Geometry.Position.translate, Geometry.Direction.step_opposite]
  ext i
  simp

variable {Label : Type*} [DecidableEq Label]

end ATAM

end Tile



end

-- source: Tile.Checker.FiniteSingletonTraceCertificate
section

set_option autoImplicit false

namespace Tile.Checker.FiniteSingletonTrace

open Tile.ATAM

open Tile.Checker.FiniteSeed

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

namespace PortIndex

variable (index : PortIndex d Label)

end PortIndex

namespace ExactSupport

variable {S : System d Label} {st : S.State}

variable {occupied : Finset (Geometry.Position d)}

end ExactSupport

namespace KernelSnapshot

@[simp] theorem replay_nil (snapshot : KernelSnapshot d Label) :
    replay snapshot [] = snapshot := rfl

@[simp] theorem replay_cons (snapshot : KernelSnapshot d Label)
    (row : SingletonRow d Label) (rest : List (SingletonRow d Label)) :
    replay snapshot (row :: rest) = replay (advance snapshot row) rest := rfl

end KernelSnapshot

@[simp]
theorem mem_directions (direction : Geometry.Direction d) :
    direction ∈ directions d := by
  rcases direction with ⟨axis, sign⟩
  cases sign <;> simp [directions]

namespace Move

end Move

namespace CertifiedTrace

variable {S : System d Label} {start : S.State}

variable {snapshot : KernelSnapshot d Label}

variable {rows : List (SingletonRow d Label)}

end CertifiedTrace

end Tile.Checker.FiniteSingletonTrace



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

theorem stock_lift {Label₀ : Type} [DecidableEq Label₀] (ι : Label₀ → Label)
    (F : Family Label₀) : (F.lift ι).stock = F.stock.image (GlueLift.liftTile ι) :=
  stock_map _ F

theorem fibre_union (F G : Family Label) (e : Direction 3) (p : GluePort Label) :
    (F.union G).fibre e p = F.fibre e p ∪ G.fibre e p := by
  simp only [fibre, stock_union, Finset.filter_union]

end Family

attribute [instance] Tile.Construction.Family.Inventory.fintype

end Tile.Construction.Family

namespace Tile.Construction.Family.Inventory

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Simulation

variable {Label : Type} [DecidableEq Label]

end Tile.Construction.Family.Inventory



end

-- source: Tile.Construction.Passes.Fan.Station
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralReader

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

end Tile.Construction.Passes.Fan.StructuralReader

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

end Tile.Construction.Passes.Fan.StructuralGuide

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralExcursion

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.StructuralMachine

end Tile.Construction.Passes.Fan.StructuralExcursion

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralStore

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

end Tile.Construction.Passes.Fan.StructuralStore

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralReturn

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralGuide

end Tile.Construction.Passes.Fan.StructuralReturn

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.Station

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.StructuralExcursion

open Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralReturn

open Tile.Construction.Passes.Fan.StructuralReader

/-- A station stock tile is exactly the image of one source path role. This
keeps deliberate duplicate types as one physical stock member. -/
theorem mem_stationFamily_stock_iff (t : PhysicalTile 3 Label) :
    t ∈ stationFamily.stock ↔
      ∃ (p : Parity) (s : State) (b : Bool) (q : Position 3),
        (q, t) ∈ stationPiece p s b := by
  constructor
  · intro ht
    obtain ⟨⟨⟨p, s, b⟩, i⟩, hi⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    change ((stationPiece p s b)[i.val]'i.isLt).2 = t at hi
    refine ⟨p, s, b, ((stationPiece p s b)[i.val]'i.isLt).1, ?_⟩
    have hmem : (stationPiece p s b)[i.val]'i.isLt ∈ stationPiece p s b :=
      List.getElem_mem i.isLt
    have hpair : (stationPiece p s b)[i.val]'i.isLt =
        (((stationPiece p s b)[i.val]'i.isLt).1, t) := Prod.ext rfl hi
    rw [← hpair]
    exact hmem
  · rintro ⟨p, s, b, q, hmem⟩
    obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hmem
    apply Tile.Construction.Family.Family.mem_stock.mpr
    refine ⟨⟨(p, s, b), ⟨j, hj⟩⟩, ?_⟩
    change ((stationPiece p s b)[j]'hj).2 = t
    exact congrArg Prod.snd hget

end Tile.Construction.Passes.Fan.Station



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

-- source: Tile.Construction.Passes.Fan.Route
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.Route

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.StructuralStore

end Tile.Construction.Passes.Fan.Route

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralInventory

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.Route

end Tile.Construction.Passes.Fan.StructuralInventory

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralLaunchFibre

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.Route

end Tile.Construction.Passes.Fan.StructuralLaunchFibre

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralLaunchPrimitive

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralReader

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.StructuralExcursion

open Tile.Construction.Passes.Fan.StructuralLaunchFibre

end Tile.Construction.Passes.Fan.StructuralLaunchPrimitive

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralLaunchRoute

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralLaunchFibre

theorem noLaunch_twoport (din : Direction 3) (gin : Label)
    (outPort : Option (Direction 3 × Label))
    (hin : ∀ q, gin ≠ .bfLaunch q)
    (hout : ∀ d g, outPort = some (d, g) → ∀ q, g ≠ .bfLaunch q) :
    NoLaunch (fun e => if e = din then some gin else selectedPort outPort e) := by
  intro e q h
  by_cases he : e = din
  · simp only [he, ↓reduceIte] at h
    exact hin q (Option.some.inj h)
  · simp only [he, ↓reduceIte] at h
    cases outPort with
    | none => simp [selectedPort] at h
    | some dg =>
      obtain ⟨d, g⟩ := dg
      simp only [selectedPort] at h
      by_cases hed : e = d
      · simp only [hed, ↓reduceIte] at h
        exact hout d g rfl q (Option.some.inj h)
      · simp [hed] at h

theorem noLaunch_serialTile (xs : List Pt) (producer : Pt)
    (incoming : Label) (edge : Nat → Label)
    (finalPort : Option (Direction 3 × Label)) (i : Fin xs.length)
    (hin : ∀ q, incoming ≠ .bfLaunch q)
    (hedge : ∀ k q, edge k ≠ .bfLaunch q)
    (hfinal : ∀ d g, finalPort = some (d, g) → ∀ q, g ≠ .bfLaunch q) :
    NoLaunch (serialTile xs producer incoming edge finalPort i) := by
  have hIn : ∀ q,
      (if i.val = 0 then incoming else edge (i.val - 1)) ≠ .bfLaunch q := by
    intro q
    split_ifs
    · exact hin q
    · exact hedge _ q
  have hOut : ∀ d g,
      (if h : i.val + 1 < xs.length then
        some (toward (point xs i) (point xs ⟨i.val + 1, h⟩), edge i.val)
       else finalPort) = some (d, g) →
      ∀ q, g ≠ .bfLaunch q := by
    intro d g h q
    split_ifs at h with hnext
    · cases h
      exact hedge _ q
    · exact hfinal d g h q
  exact
    (noLaunch_twoport
      (toward (point xs i) (prior xs producer i))
      (if i.val = 0 then incoming else edge (i.val - 1))
      (if h : i.val + 1 < xs.length then
        some (toward (point xs i) (point xs ⟨i.val + 1, h⟩), edge i.val)
       else finalPort) hIn hOut)

theorem noLaunch_headTile (p : Parity) (x : Int)
    (i : Fin (headPoints x).length) : NoLaunch (headTile p x i) := by
  have hbase : NoLaunch (serialTile (headPoints x) (x, 8, 5)
      (.route p .upperStart) (fun k => .route p (.headEdge k)) none i) :=
    noLaunch_serialTile _ _ _ _ none i
      (by intro q; cases q <;> simp)
      (by intro k q; cases q <;> simp)
      (by intro d g h q; simp at h)
  intro e q h
  by_cases he : e = zp
  · cases hbay : forkBay x (point (headPoints x) i) with
    | none =>
      simp [headTile, he, hbay] at h
      exact hbase zp q h
    | some k => simp [headTile, he, hbay] at h
  · simp [headTile, he] at h
    exact hbase e q h

end Tile.Construction.Passes.Fan.StructuralLaunchRoute

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralLaunchRoutePieces

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralLaunchFibre

open Tile.Construction.Passes.Fan.StructuralLaunchRoute

end Tile.Construction.Passes.Fan.StructuralLaunchRoutePieces

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralLaunchFibre

open Tile.Construction.Passes.Fan.StructuralLaunchRoute

end Tile.Construction.Passes.Fan.StructuralRouteRoles

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralTranslate

open Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Route

end Tile.Construction.Passes.Fan.StructuralTranslate

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralRouteCoverage

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.StructuralTranslate

theorem role_mem (p : Parity) (r : Role) :
    roleTile p r ∈ routeRoleFamily.stock :=
  Tile.Construction.Family.Family.gen_mem_stock routeRoleFamily (p,r)

end Tile.Construction.Passes.Fan.StructuralRouteCoverage

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralSerialReceivers

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Route

/-- Face selection cannot introduce a label absent from the source ports. -/
theorem serialTile_ne_face (xs : List Pt) (producer : Pt)
    (incoming : Label) (edge : Nat → Label)
    (finalPort : Option (Direction 3 × Label)) (i : Fin xs.length)
    (g : Label) (e : Direction 3) (hin : incoming ≠ g) (hedge : ∀ k, edge k ≠ g)
    (hfinal : ∀ d l, finalPort = some (d,l) → e = d → l ≠ g) :
    serialTile xs producer incoming edge finalPort i e ≠ some g := by
  intro hface
  by_cases he : e = toward (point xs i) (prior xs producer i)
  · simp only [serialTile, he, ↓reduceIte] at hface
    by_cases hz : i.val = 0
    · simp only [hz, ↓reduceIte] at hface
      exact hin (Option.some.inj hface)
    · simp only [hz, ↓reduceIte] at hface
      exact hedge _ (Option.some.inj hface)
  · simp only [serialTile, he, ↓reduceIte] at hface
    by_cases hn : i.val + 1 < xs.length
    · simp only [hn, dite_true] at hface
      by_cases hd : e = toward (point xs i) (point xs ⟨i.val + 1,hn⟩)
      · simp only [hd, ↓reduceIte] at hface
        exact hedge _ (Option.some.inj hface)
      · simp only [hd, ↓reduceIte] at hface
        contradiction
    · simp only [hn, dite_false] at hface
      cases hf : finalPort with
      | none => simp only [hf] at hface; contradiction
      | some dl =>
        obtain ⟨d,l⟩ := dl
        simp only [hf] at hface
        by_cases hd : e = d
        · simp only [hd, ↓reduceIte] at hface
          exact hfinal d l hf hd (Option.some.inj hface)
        · simp only [hd, ↓reduceIte] at hface
          contradiction

theorem serialTile_ne_label (xs : List Pt) (producer : Pt)
    (incoming : Label) (edge : Nat → Label)
    (finalPort : Option (Direction 3 × Label)) (i : Fin xs.length)
    (g : Label) (hin : incoming ≠ g) (hedge : ∀ k, edge k ≠ g)
    (hfinal : ∀ d l, finalPort = some (d,l) → l ≠ g) :
    ∀ e, serialTile xs producer incoming edge finalPort i e ≠ some g := by
  intro e
  exact serialTile_ne_face xs producer incoming edge finalPort i g e hin hedge
    (fun d l hf _ => hfinal d l hf)

theorem serialTile_edge_index (xs : List Pt) (producer : Pt)
    (incoming : Label) (edge : Nat → Label)
    (finalPort : Option (Direction 3 × Label)) (i : Fin xs.length)
    (k : Nat) (e : Direction 3)
    (hin : incoming ≠ edge k) (hedge : Function.Injective edge)
    (hfinal : ∀ d g, finalPort = some (d,g) → g ≠ edge k)
    (hface : serialTile xs producer incoming edge finalPort i e = some (edge k)) :
    i.val = k + 1 ∨ i.val = k := by
  by_cases he : e = toward (point xs i) (prior xs producer i)
  · simp only [↓reduceIte, dite_false, dite_true, serialTile, he] at hface
    by_cases hz : i.val = 0
    · simp only [↓reduceIte, dite_false, dite_true, hz] at hface
      exact False.elim (hin (Option.some.inj hface))
    · simp only [↓reduceIte, dite_false, dite_true, hz] at hface
      have hk := hedge (Option.some.inj hface)
      left
      omega
  · simp only [↓reduceIte, dite_false, dite_true, serialTile, he] at hface
    by_cases hn : i.val + 1 < xs.length
    · simp only [↓reduceIte, dite_false, dite_true, hn] at hface
      by_cases hd : e = toward (point xs i) (point xs ⟨i.val + 1,hn⟩)
      · simp only [↓reduceIte, dite_false, dite_true, hd] at hface
        exact Or.inr (hedge (Option.some.inj hface))
      · simp only [↓reduceIte, dite_false, dite_true, hd] at hface
        contradiction
    · simp only [↓reduceIte, dite_false, dite_true, hn] at hface
      cases hf : finalPort with
      | none => simp only [↓reduceIte, dite_false, dite_true, hf] at hface; contradiction
      | some dg =>
        obtain ⟨d,g⟩ := dg
        simp only [↓reduceIte, dite_false, dite_true, hf] at hface
        by_cases hd : e = d
        · simp only [↓reduceIte, dite_false, dite_true, hd] at hface
          exact False.elim (hfinal d g hf (Option.some.inj hface))
        · simp only [↓reduceIte, dite_false, dite_true, hd] at hface
          contradiction

/-- A serial row cannot receive its own outgoing edge from the opposite
direction. This uses the edge grammar and direction involution only. -/
theorem serialTile_no_own_edge (xs : List Pt) (producer : Pt)
    (incoming : Label) (edge : Nat → Label)
    (finalPort : Option (Direction 3 × Label)) (i : Fin xs.length)
    (hn : i.val + 1 < xs.length) (hin : incoming ≠ edge i.val)
    (hedge : Function.Injective edge) :
    serialTile xs producer incoming edge finalPort i
      (toward (point xs i) (point xs ⟨i.val + 1,hn⟩)).opposite ≠
      some (edge i.val) := by
  intro hface
  let d := toward (point xs i) (point xs ⟨i.val + 1,hn⟩)
  by_cases he : d.opposite = toward (point xs i) (prior xs producer i)
  · change serialTile xs producer incoming edge finalPort i d.opposite = _ at hface
    simp only [serialTile, he, ↓reduceIte] at hface
    by_cases hz : i.val = 0
    · simp only [hz, ↓reduceIte] at hface
      apply hin
      simpa only [hz] using Option.some.inj hface
    · simp only [hz, ↓reduceIte] at hface
      have h := hedge (Option.some.inj hface)
      omega
  · change serialTile xs producer incoming edge finalPort i d.opposite = _ at hface
    simp only [serialTile, he, hn, ↓reduceIte] at hface
    have hd : d.opposite ≠ d := Direction.opposite_ne_self d
    change (if d.opposite = d then some (edge i.val) else none) = _ at hface
    simp only [hd, ↓reduceIte] at hface
    contradiction

theorem serial_next_receiver (xs : List Pt) (producer : Pt)
    (incoming : Label) (edge : Nat → Label)
    (finalPort : Option (Direction 3 × Label)) (i : Fin xs.length)
    (hn : i.val + 1 < xs.length)
    (hreverse : toward (point xs ⟨i.val + 1,hn⟩) (point xs i) =
      (toward (point xs i) (point xs ⟨i.val + 1,hn⟩)).opposite) :
    serialTile xs producer incoming edge finalPort ⟨i.val + 1,hn⟩
      (toward (point xs i) (point xs ⟨i.val + 1,hn⟩)).opposite =
        some (edge i.val) := by
  have hz : i.val + 1 ≠ 0 := by omega
  simp only [serialTile, prior, hz, ↓reduceIte, Nat.add_sub_cancel]
  rw [hreverse]
  simp

end Tile.Construction.Passes.Fan.StructuralSerialReceivers



end

-- source: Tile.Construction.Select.StoreSpelling
section

set_option autoImplicit false

namespace Tile.Construction.Select.StoreSpelling

open String String.Slice String.Slice.Pattern String.Slice.Pattern.Model

open Tile.Construction.Labels.StringReplaceCertificate

section Replace

theorem NoByte.append {b : UInt8} {x y : String} (hx : NoByte b x) (hy : NoByte b y) :
    NoByte b (x ++ y) := by
  intro i hi
  simp only [String.toByteArray_append] at hi ⊢
  by_cases h : i < x.toByteArray.size
  · rw [ByteArray.getElem_append_left h]
    exact hx i h
  · rw [ByteArray.getElem_append_right (by omega)]
    exact hy _ (by rw [ByteArray.size_append] at hi; omega)

/-- A string avoiding the first byte of `pat` admits no start of `pat`. -/
theorem noStartIn_of_noByte {p pat : String} (h0 : 0 < pat.toByteArray.size)
    (hp : NoByte (pat.toByteArray[0]'h0) p) : NoStartIn p pat := by
  intro q hq
  refine ⟨0, h0, by omega, ?_⟩
  rw [getElem?_pos p.toByteArray _ (by omega), getElem?_pos pat.toByteArray _ h0]
  intro he
  exact hp q hq (Option.some.inj he)

end Replace

end Tile.Construction.Select.StoreSpelling



end

-- source: Tile.Construction.Labels.ReplaceChunks
section

set_option autoImplicit false

namespace Tile.Construction.Labels.ReplaceChunks

open String String.Slice String.Slice.Pattern String.Slice.Pattern.Model

open Tile.Construction.Labels.StringReplaceCertificate

open Tile.Construction.Select.StoreSpelling (NoStartIn)

theorem concat_cons (c : String) (cs : List String) : concat (c :: cs) = c ++ concat cs := rfl

theorem concat_nil : concat [] = "" := rfl

theorem slice_concat (s : Slice) (a b c : s.Pos) (hab : a ≤ b) (hbc : b ≤ c) :
    (s.slice a b hab).copy ++ (s.slice b c hbc).copy =
      (s.slice a c (Std.le_trans hab hbc)).copy := by
  apply String.toByteArray_inj.mp
  simp only [String.toByteArray_append, Slice.toByteArray_copy_slice]
  exact (ByteArray.extract_eq_extract_append_extract b.offset.byteIdx hab hbc).symm

/-- No match of `pat` starts in `[lo, lo + |p|)` of `s` when those bytes are `p`. -/
theorem noMatch_of_noStartIn (pat : String) (hpat : pat ≠ "") (s : Slice)
    (p : String) (lo : Nat) (hn : NoStartIn p pat)
    (hbytes : ∀ i, i < p.toByteArray.size → s.copy.toByteArray[lo + i]? = p.toByteArray[i]?)
    (q : s.Pos) (hlo : lo ≤ q.offset.byteIdx) (hhi : q.offset.byteIdx < lo + p.toByteArray.size) :
    ¬ MatchesAt pat q := by
  intro hm
  obtain ⟨hlen, hb⟩ := (ForwardStringSearcher.matchesAt_iff_getElem hpat).mp hm
  obtain ⟨k, hk, hqk, hne⟩ := hn (q.offset.byteIdx - lo) (by omega)
  have hz := hb k hk
  apply hne
  have h1 := hbytes (q.offset.byteIdx - lo + k) hqk
  have he : lo + (q.offset.byteIdx - lo + k) = q.offset.byteIdx + k := by omega
  rw [he] at h1
  rw [← h1, getElem?_pos pat.toByteArray _ hk, hz]
  exact getElem?_pos s.copy.toByteArray _ (by omega)

/-- The bytes between two adjacent split points are the middle chunk. -/
theorem middle_copy (s : Slice) {A c T : String} (h : s.copy = A ++ (c ++ T))
    (h' : s.copy = (A ++ c) ++ T) (hle : Slice.Pos.ofEqAppend h ≤ Slice.Pos.ofEqAppend h') :
    (s.slice (Slice.Pos.ofEqAppend h) (Slice.Pos.ofEqAppend h') hle).copy = c := by
  have hh := slice_concat s s.startPos (Slice.Pos.ofEqAppend h) (Slice.Pos.ofEqAppend h')
    (Slice.Pos.startPos_le _) hle
  rw [Slice.slice_startPos, Slice.slice_startPos,
    (Slice.Pos.splits_ofEqAppend h').copy_sliceTo_eq,
    (Slice.Pos.splits_ofEqAppend h).copy_sliceTo_eq] at hh
  exact (String.append_right_inj A).mp hh

/-- The search certificate from the split point after `A`. -/
theorem steps_exist (pat r : String) (hpat : pat ≠ "") (s : Slice) :
    ∀ (cs : List String) (A : String) (h : s.copy = A ++ concat cs), (∀ c ∈ cs, Chunk pat c) →
      ∃ steps, IsValidSearchFrom pat (Slice.Pos.ofEqAppend h) steps ∧
        output r steps = render pat r cs
  | [], A, h, _ => by
      have he : Slice.Pos.ofEqAppend h = s.endPos :=
        (Slice.Pos.splits_ofEqAppend h).eq_endPos_iff.mpr rfl
      refine ⟨[], ?_, rfl⟩
      rw [he]
      exact .endPos
  | c :: cs, A, h, hc => by
      have h' : s.copy = (A ++ c) ++ concat cs := by
        rw [h, concat_cons, String.append_assoc]
      obtain ⟨steps, hv, ho⟩ := steps_exist pat r hpat s cs (A ++ c) h'
        (fun x hx => hc x (List.mem_cons_of_mem _ hx))
      have hle : Slice.Pos.ofEqAppend h ≤ Slice.Pos.ofEqAppend h' := by
        change A.utf8ByteSize ≤ (A ++ c).utf8ByteSize
        simp
      have hmid := middle_copy s h h' hle
      by_cases hcp : c = pat
      · refine ⟨.matched (Slice.Pos.ofEqAppend h) (Slice.Pos.ofEqAppend h') :: steps,
          .matched ?_ hv, ?_⟩
        · apply ForwardStringSearcher.isLongestMatchAt_iff_splits.mpr
          refine ⟨A, concat cs, ?_, ?_⟩
          · rw [← hcp]; exact Slice.Pos.splits_ofEqAppend h
          · rw [← hcp]; exact Slice.Pos.splits_ofEqAppend h'
        · simp only [output, List.map_cons, List.foldr_cons, chunk] at ho ⊢
          rw [ho]
          simp only [render, List.map_cons, concat_cons, if_pos hcp]
      · have hc' : 0 < c.utf8ByteSize ∧ NoStartIn c pat :=
          (hc c (List.mem_cons_self ..)).resolve_left hcp
        have hlt : Slice.Pos.ofEqAppend h < Slice.Pos.ofEqAppend h' := by
          change A.utf8ByteSize < (A ++ c).utf8ByteSize
          simp only [String.utf8ByteSize_append]
          omega
        have key : s.copy.toByteArray = A.toByteArray ++ (c.toByteArray ++
            (concat cs).toByteArray) := by
          rw [h, concat_cons, String.toByteArray_append, String.toByteArray_append]
        refine ⟨.rejected (Slice.Pos.ofEqAppend h) (Slice.Pos.ofEqAppend h') :: steps,
          .mismatched hlt ?_ hv, ?_⟩
        · intro q hq hq'
          have hq1 : A.toByteArray.size ≤ q.offset.byteIdx := hq
          have hq2 : q.offset.byteIdx < A.toByteArray.size + c.toByteArray.size := by
            have : q.offset.byteIdx < (A ++ c).utf8ByteSize := hq'
            simp only [String.utf8ByteSize_append, String.size_toByteArray] at this ⊢
            omega
          apply noMatch_of_noStartIn pat hpat s c _ hc'.2 _ q hq1 hq2
          intro i hi
          rw [key, getElem?_pos (A.toByteArray ++ (c.toByteArray ++ (concat cs).toByteArray)) _
              (by simp only [ByteArray.size_append]; omega),
            getElem?_pos c.toByteArray i hi,
            ByteArray.getElem_append_right (by omega),
            ByteArray.getElem_append_left (by omega)]
          congr 2
          omega
        · have hs : (s.slice! (Slice.Pos.ofEqAppend h) (Slice.Pos.ofEqAppend h')).copy = c := by
            rw [← Slice.slice_eq_slice! (h := hle)]
            exact hmid
          simp only [output, List.map_cons, List.foldr_cons, chunk] at ho ⊢
          rw [ho, hs]
          simp only [render, List.map_cons, concat_cons, if_neg hcp]

/-- **Chunkwise replacement.** -/
theorem replace_chunks (pat r : String) (hpat : pat ≠ "") (cs : List String)
    (hcs : ∀ c ∈ cs, Chunk pat c) :
    (concat cs).replace pat r = render pat r cs := by
  let s := (concat cs).toSlice
  have h0 : s.copy = "" ++ concat cs := by
    rw [String.empty_append]
    exact String.copy_toSlice
  obtain ⟨steps, hv, ho⟩ := steps_exist pat r hpat s cs "" h0 hcs
  have hst : Slice.Pos.ofEqAppend h0 = s.startPos :=
    (Slice.Pos.splits_ofEqAppend h0).eq_startPos_iff.mpr rfl
  rw [hst] at hv
  rw [replace_of_certificate (concat cs) pat r hpat steps hv, ho]

end Tile.Construction.Labels.ReplaceChunks



end

-- source: Tile.Construction.Passes.Fan.String
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.String

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.Spelling

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

theorem own_stock_union_launchers :
    canonicalFanFamily.stock = ownFamily.stock ∪ bfLauncherFamily.stock := by
  simp only [canonicalFanFamily, ownFamily, Tile.Construction.Family.Family.stock_union]

theorem stock_sourceFamily (side : Fin 4) :
    (sourceFamily side).stock =
      ownFamily.stock.image (Tile.ATAM.GlueLift.liftTile (labelName side)) :=
  Tile.Construction.Family.Family.stock_lift _ _

theorem mem_sourceFamily_iff (side : Fin 4) (t : PhysicalTile 3 String) :
    t ∈ (sourceFamily side).stock ↔
      ∃ s ∈ ownFamily.stock,
        Tile.ATAM.GlueLift.liftTile (labelName side) s = t := by
  rw [stock_sourceFamily]
  exact Finset.mem_image

theorem stock_family (side : Fin 4) :
    (family side).stock =
      (sourceFamily side).stock.image (Tile.Construction.Frames.Frozen.tile (outerFrame side)) :=
  Tile.Construction.Frames.Frozen.stock_family _ _

theorem mem_family_iff (side : Fin 4) (t : PhysicalTile 3 String) :
    t ∈ (family side).stock ↔
      ∃ s ∈ (sourceFamily side).stock,
        Tile.Construction.Frames.Frozen.tile (outerFrame side) s = t := by
  rw [stock_family]
  exact Finset.mem_image

end Tile.Construction.Passes.Fan.String



end

-- source: Tile.Construction.Select.Transfer
section

set_option autoImplicit false

namespace Tile.Construction.Select.TraceTable

open Tile.Construction.Select.Select

end Tile.Construction.Select.TraceTable

namespace Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

namespace Data

section WithTable

variable (D : Data) (kt : List ℕ) (ot : List (List (Bool × ℕ)))

theorem withTable_slots : (D.withTable kt ot).slots = D.slots := rfl

end WithTable

namespace TablesAgree

variable {R : List ℕ} {D E : Data}

section Scan

variable {σ : Type} [DecidableEq σ]

end Scan

end TablesAgree

end Data

end Tile.Construction.Select.Select



end

-- source: Tile.Construction.Passes.Fan.Orientation
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.Orientation

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralGuide (Pt toward guidePoints sourcePoint)

open Tile.Construction.Passes.Fan.StructuralStore (tile2)

theorem opp_ne (d : Direction 3) : d.opposite ≠ d := by
  revert d; decide

/-- The receiving face of an oriented tile is unique. -/
theorem oriented_unique {t : PhysicalTile 3 Label} {d0 d : Direction 3} (h : Oriented t d0)
    {g : Label} (hd : t d = some g) (hr : recv g = d) : d = d0 := by
  by_contra hne
  have := h.2 d g hne hd
  rw [hr] at this
  exact opp_ne d this.symm

theorem tile2_oriented (d₁ : Direction 3) (g₁ : Label) (d₂ : Direction 3) (g₂ : Label)
    (h₁ : recv g₁ = d₁) (h₂ : d₂ = (recv g₂).opposite) : Oriented (tile2 d₁ g₁ d₂ g₂) d₁ := by
  refine ⟨⟨g₁, by simp [tile2], h₁⟩, ?_⟩
  intro d g hd h
  unfold tile2 at h
  rw [if_neg hd] at h
  split_ifs at h with h2
  · cases h; exact h2.trans h₂

theorem tile3_oriented (d₁ : Direction 3) (g₁ : Label) (d₂ : Direction 3) (g₂ : Label)
    (d₃ : Direction 3) (g₃ : Label) (h₁ : recv g₁ = d₁) (h₂ : d₂ = (recv g₂).opposite)
    (h₃ : d₃ = (recv g₃).opposite) : Oriented (tile3 d₁ g₁ d₂ g₂ d₃ g₃) d₁ := by
  refine ⟨⟨g₁, by simp [tile3], h₁⟩, ?_⟩
  intro d g hd h
  unfold tile3 at h
  rw [if_neg hd] at h
  split_ifs at h with h2 h3
  · cases h; exact h2.trans h₂
  · cases h; exact h3.trans h₃

/-- A patch that keeps the receiving face receiving and only adds sending faces. -/
theorem patch_oriented {t t' : PhysicalTile 3 Label} {d0 : Direction 3} (ht : Oriented t d0)
    (h0 : ∃ g, t' d0 = some g ∧ recv g = d0)
    (h : ∀ d g, d ≠ d0 → t' d = some g → t' d = t d ∨ d = (recv g).opposite) :
    Oriented t' d0 := by
  refine ⟨h0, fun d g hd hg => ?_⟩
  rcases h d g hd hg with he | he
  · exact ht.2 d g hd (he ▸ hg)
  · exact he

theorem anti_of {xs : List Pt} (h : antiB xs = true) (i : Nat) (hi : i + 1 < xs.length) :
    toward (ptD xs i) (ptD xs (i + 1)) = (edgeRecv xs i).opposite := by
  unfold antiB at h
  have := List.all_eq_true.mp h i (List.mem_range.mpr (by omega))
  exact of_decide_eq_true this

theorem ptD_eq (xs : List Pt) (i : Nat) (hi : i < xs.length) : ptD xs i = xs[i] := by
  unfold ptD
  rw [List.getD_eq_getElem]

open Tile.Construction.Passes.Fan.Route (serialTile point prior tailPoints lowerPoints headPoints headTile forkBay tailForkTile middleForkTile)

theorem point_eq (xs : List Pt) (i : Fin xs.length) : point xs i = ptD xs i.val :=
  (ptD_eq xs i.val i.isLt).symm

/-- **Every serial row is oriented at the face toward its predecessor.** -/
theorem serial_oriented (xs : List Pt) (producer : Pt) (incoming : Label)
    (edge : Nat → Label) (finalPort : Option (Direction 3 × Label)) (i : Fin xs.length)
    (hanti : antiB xs = true)
    (hin0 : recv incoming = toward (ptD xs 0) producer)
    (hedge : ∀ k, recv (edge k) = edgeRecv xs k)
    (hfin : ∀ d g, finalPort = some (d, g) → d = (recv g).opposite) :
    Oriented (serialTile xs producer incoming edge finalPort i)
      (toward (point xs i) (prior xs producer i)) := by
  constructor
  · refine ⟨if i.val = 0 then incoming else edge (i.val - 1), by simp [serialTile], ?_⟩
    by_cases h0 : i.val = 0
    · rw [if_pos h0, hin0, point_eq, h0]
      simp [prior, h0]
    · rw [if_neg h0, hedge, point_eq]
      have hp : prior xs producer i = ptD xs (i.val - 1) := by
        simp only [prior, if_neg h0]
        exact point_eq xs _
      rw [hp, edgeRecv, Nat.sub_add_cancel (by omega)]
  · intro d g hd h
    simp only [serialTile] at h
    rw [if_neg hd] at h
    split at h
    · rename_i hout
      split at hout
      · rename_i hlt
        cases hout
        split_ifs at h with hd2
        cases h
        rw [hd2, hedge, point_eq, point_eq]
        exact anti_of hanti i.val hlt
      · split_ifs at h with hd2
        cases h
        exact hd2.trans (hfin _ _ hout)
    · simp at h

theorem antiB_tail : antiB (tailPoints 31) = true := by decide +kernel

theorem antiB_lower (first : Bool) : antiB (lowerPoints first 31) = true := by
  cases first <;> decide +kernel

theorem antiB_head : antiB (headPoints (-1)) = true := by decide +kernel

theorem tail_in0 : toward (ptD (tailPoints 31) 0) (31, 1, 0) = ym := by decide +kernel

theorem lower_in0 (first : Bool) : toward (ptD (lowerPoints first 31) 0) (31, 8, 5) = zp := by
  cases first <;> decide +kernel

theorem head_in0 : toward (ptD (headPoints (-1)) 0) (-1, 8, 5) = zm := by decide +kernel

theorem headBayB_true : headBayB = true := by decide +kernel

open Tile.Construction.Passes.Fan.StructuralRouteRoles (Role roleTile)

theorem head_oriented (p : Parity) (i : Fin (headPoints (-1)).length) :
    Oriented (headTile p (-1) i)
      (toward (point (headPoints (-1)) i) (prior (headPoints (-1)) (-1, 8, 5) i)) := by
  have hb := serial_oriented (headPoints (-1)) (-1, 8, 5) (.route p .upperStart)
    (fun k => .route p (.headEdge k)) none i antiB_head (by rw [head_in0]; rfl)
    (fun _ => rfl) (by intro d g h; cases h)
  have hbay : ∀ k, forkBay (-1) (point (headPoints (-1)) i) = some k →
      toward (point (headPoints (-1)) i) (prior (headPoints (-1)) (-1, 8, 5) i) ≠ zp := by
    intro k hk
    have h := List.all_eq_true.mp headBayB_true i.val (List.mem_range.mpr i.isLt)
    rw [point_eq] at hk ⊢
    rw [hk] at h
    have hp : prior (headPoints (-1)) (-1, 8, 5) i =
        (if i.val = 0 then (-1, 8, 5) else ptD (headPoints (-1)) (i.val - 1)) := by
      unfold prior
      split_ifs
      · rfl
      · exact point_eq _ _
    rw [hp]
    exact of_decide_eq_true h
  apply patch_oriented hb
  · obtain ⟨g, hg, hr⟩ := hb.1
    refine ⟨g, ?_, hr⟩
    simp only [headTile]
    split_ifs with hz
    · split
      · rename_i k hk
        exact absurd hz (hbay k hk)
      · exact hg
    · exact hg
  · intro d g _ h
    simp only [headTile] at h ⊢
    split_ifs at h ⊢ with hz
    · split at h
      · cases h; right; rw [hz]; rfl
      · left; rfl
    · left; rfl

/-- **Every release-route role is oriented.** -/
theorem role_oriented (p : Parity) (r : Role) : ∃ d0, Oriented (roleTile p r) d0 := by
  cases r with
  | tail i =>
      exact ⟨_, serial_oriented (tailPoints 31) (31, 1, 0) (.resetStart p .live)
        (fun k => .route p (.tailEdge k)) (some (xm, .route p .tailFork)) i antiB_tail
        (by rw [tail_in0]; rfl) (fun _ => rfl)
        (by intro d g h; cases h; rfl)⟩
  | tailFork =>
      refine ⟨xp, ?_⟩
      have : roleTile p .tailFork = tile3 xp (.route p .tailFork) zm (.route p (.lowerStart true))
          zp (.route p .upperStart) := rfl
      rw [this]
      exact tile3_oriented _ _ _ _ _ _ rfl rfl rfl
  | lowerFirst i =>
      exact ⟨_, serial_oriented (lowerPoints true 31) (31, 8, 5) (.route p (.lowerStart true))
        (fun k => .route p (.lowerEdge true k)) (some (xm, .west p .entrance)) i (antiB_lower true)
        (by rw [lower_in0]; rfl) (fun _ => rfl)
        (by intro d g h; cases h; rfl)⟩
  | lowerMiddle i =>
      exact ⟨_, serial_oriented (lowerPoints false 31) (31, 8, 5) (.route p (.lowerStart false))
        (fun k => .route p (.lowerEdge false k)) (some (xm, .west p .entrance)) i
        (antiB_lower false) (by rw [lower_in0]; rfl) (fun _ => rfl)
        (by intro d g h; cases h; rfl)⟩
  | west i =>
      refine ⟨xp, ?_⟩
      have : roleTile p (.west i) = tile2 xp (.west p (westIncoming i)) xm
          (.west p (westOutgoing i)) := rfl
      rw [this]
      exact tile2_oriented _ _ _ _ rfl rfl
  | middleFork =>
      refine ⟨xp, ?_⟩
      have : roleTile p .middleFork = tile3 xp (.west p .arrive) zm (.route p (.lowerStart false))
          zp (.route p .upperStart) := rfl
      rw [this]
      exact tile3_oriented _ _ _ _ _ _ rfl rfl rfl
  | head i => exact ⟨_, head_oriented p i⟩
  | gate bay =>
      refine ⟨zm, ?_⟩
      have : roleTile p (.gate bay) = tile2 zm (.gateWire p bay) zp (.bfLaunch (!p)) := rfl
      rw [this]
      exact tile2_oriented _ _ _ _ rfl rfl

section Station

open Tile.Construction.Passes.Fan.StructuralReader (readerTile readerPiece)

open Tile.Construction.Passes.Fan.StructuralGuide (guideTile guidePiece thisPoint prevPoint nextPoint)

open Tile.Construction.Passes.Fan.Station

theorem reader_oriented (p : Parity) (s : State) (b : Bool)
    (r : Tile.Construction.Passes.Fan.StructuralReader.Role) : ∃ d0,
        Oriented (readerTile p s b r) d0 := by
  cases r with
  | lu => exact ⟨zm, tile2_oriented zm (.north (.lo p s 3)) xp (.north (.ln p s 0)) rfl rfl⟩
  | ln => exact ⟨xm, tile2_oriented xm (.north (.ln p s 0)) xp (.north (.ln p s 1)) rfl rfl⟩
  | pb => exact ⟨xm, tile2_oriented xm (.north (.ln p s 1)) zm (.north (.bi p s)) rfl rfl⟩
  | bl => exact ⟨zp, tile2_oriented zp (.north (.bi p s)) xp (.north (.cp p s)) rfl rfl⟩
  | en => exact ⟨xm, tile3_oriented xm (.north (.cp p s)) ym (.north (.branch p s false))
      yp (.north (.branch p s true)) rfl rfl rfl⟩
  | branch =>
      cases b
      · exact ⟨yp, tile2_oriented yp (.north (.branch p s false)) xm (.north (.q p s false))
          rfl rfl⟩
      · exact ⟨ym, tile2_oriented ym (.north (.branch p s true)) xm (.north (.q p s true))
          rfl rfl⟩
  | branchBack =>
      cases b
      · exact ⟨xp, tile2_oriented xp (.north (.q p s false)) ym (.north (.d p s false)) rfl rfl⟩
      · exact ⟨xp, tile2_oriented xp (.north (.q p s true)) yp (.north (.d p s true)) rfl rfl⟩
  | branchLow =>
      cases b
      · exact ⟨yp, tile2_oriented yp (.north (.d p s false)) xm (.north (.sa p s false)) rfl rfl⟩
      · exact ⟨ym, tile2_oriented ym (.north (.d p s true)) xm (.north (.sa p s true)) rfl rfl⟩

theorem readerPiece_oriented (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ readerPiece p s b, ∃ d0, Oriented x.2 d0 := by
  intro x hx
  obtain ⟨r, -, rfl⟩ := List.mem_map.mp hx
  exact reader_oriented p s b r

theorem guideB_true : guideB = true := by decide +kernel

theorem recv_guide (p : Parity) (q : State) (g : GuidePort) :
    recv (.guide p q g) = recv (.guide false .dead g) := by
  cases g <;> rfl

theorem guide_oriented (p : Parity) (q : State) (i : Fin 63) :
    Oriented (guideTile p q i) (toward (thisPoint i) (prevPoint i)) := by
  have h := List.all_eq_true.mp guideB_true i (List.mem_finRange i)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have ht : guideTile p q i = tile2 (toward (thisPoint i) (prevPoint i))
      (.guide p q (Tile.Construction.Passes.Fan.StructuralGuide.incoming i))
          (toward (thisPoint i) (nextPoint i))
      (.guide p q (Tile.Construction.Passes.Fan.StructuralGuide.outgoing i)) := rfl
  rw [ht]
  exact tile2_oriented _ _ _ _ (by rw [recv_guide]; exact h.1.symm) (by rw [recv_guide]; exact h.2)

theorem guidePiece_oriented (p : Parity) (q : State) :
    ∀ x ∈ guidePiece p q, ∃ d0, Oriented x.2 d0 := by
  intro x hx
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
  exact ⟨_, guide_oriented p q i⟩

theorem recv_exc (p : Parity) (s : State) (b : Bool) (g : ExcursionPort) :
    recv (.excursion p s b g) = recvExc (output s b) g := by
  cases g <;> rfl

theorem excB_true : ∀ w, excB w = true := by decide +kernel

theorem exc_oriented (p : Parity) (s : State) (b : Bool)
    (i : Fin (Tile.Construction.Passes.Fan.StructuralExcursion.excursionPoints
        (output s b)).length) :
    ∃ d0, Oriented (Tile.Construction.Passes.Fan.StructuralExcursion.excursionTile p s b i) d0 := by
  have h := List.all_eq_true.mp (excB_true (output s b)) i (List.mem_finRange i)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨toward (Tile.Construction.Passes.Fan.StructuralExcursion.excursionPoint (output s b) i)
    (Tile.Construction.Passes.Fan.StructuralExcursion.predecessor (output s b) i), ?_⟩
  have ht : Tile.Construction.Passes.Fan.StructuralExcursion.excursionTile p s b i =
      tile2 (toward (Tile.Construction.Passes.Fan.StructuralExcursion.excursionPoint (output s b) i)
          (Tile.Construction.Passes.Fan.StructuralExcursion.predecessor (output s b) i))
        (.excursion p s b (Tile.Construction.Passes.Fan.StructuralExcursion.incoming i))
        (toward (Tile.Construction.Passes.Fan.StructuralExcursion.excursionPoint (output s b) i)
          (Tile.Construction.Passes.Fan.StructuralExcursion.successor (output s b) i))
        (.excursion p s b (Tile.Construction.Passes.Fan.StructuralExcursion.outgoing (output s b)
            i)) := rfl
  rw [ht]
  exact tile2_oriented _ _ _ _ (by rw [recv_exc]; exact h.1.symm) (by rw [recv_exc]; exact h.2)

theorem excPiece_oriented (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ Tile.Construction.Passes.Fan.StructuralExcursion.excursionPiece p s b, ∃ d0,
        Oriented x.2 d0 := by
  intro x hx
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
  exact exc_oriented p s b i

theorem pos_inj {a b c a' b' c' : ℤ} (h : pos a b c = pos a' b' c') :
    a = a' ∧ b = b' ∧ c = c' := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [pos] using congrFun h 0
  · simpa [pos] using congrFun h 1
  · simpa [pos] using congrFun h 2

open Tile.Construction.Passes.Fan.StructuralStore (storeX sourceStoreY sourceStartY northRunCount rawStorePiece startTile startSecondTile bridgeStartTile northCornerTile northRunTile evenTerminal oddTerminal transitionOf)

/-- The four patches of a changed store cell. -/
theorem changedStore_cases (p : Parity) (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (e : Direction 3) :
    (¬ (q = pos (storeX p) (sourceStoreY (output s b).1 - 1) 2 ∧ e = yp) ∧
      ¬ (q = pos (storeX p) (sourceStoreY (output s b).1) 2 ∧ e = ym) ∧
      ¬ (q = pos 2 (sourceStoreY (output s b).1) 0 ∧ e = xp) ∧
      ¬ (q = pos 2 (sourceStoreY (output s b).1) 0 ∧ e = zm) ∧
      changedStoreTile p s b q t e = t e) ∨
    (q = pos (storeX p) (sourceStoreY (output s b).1 - 1) 2 ∧ e = yp ∧
      changedStoreTile p s b q t e = some (.north (.bridge (transition p s b) 0 false))) ∨
    (q = pos (storeX p) (sourceStoreY (output s b).1) 2 ∧ e = ym ∧
      changedStoreTile p s b q t e = some (.north (.bridge (transition p s b) 0 true))) ∨
    (q = pos 2 (sourceStoreY (output s b).1) 0 ∧ changedStoreTile p s b q t e = none) ∨
    (q = pos 2 (sourceStoreY (output s b).1) 0 ∧ e = zm ∧
      changedStoreTile p s b q t e = some (.excursion p s b .entrance)) := by
  unfold changedStoreTile
  split_ifs with c1 c2 c3 c4
  · exact Or.inr (Or.inl ⟨c1.1, c1.2, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨c2.1, c2.2, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨c3.1, rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨c4.1, c4.2, rfl⟩)))
  · exact Or.inl ⟨c1, c2, c3, c4, rfl⟩

/-- The changed store tile at a raw store cell other than the excursion cell. -/
theorem changed_store_oriented (p : Parity) (s : State) (b : Bool) (q : Position 3)
    (t : PhysicalTile 3 Label) (d0 : Direction 3) (ht : Oriented t d0)
    (h1 : q = pos (storeX p) (sourceStoreY (output s b).1 - 1) 2 → d0 ≠ yp)
    (h2 : q = pos (storeX p) (sourceStoreY (output s b).1) 2 → d0 = ym)
    (h3 : q ≠ pos 2 (sourceStoreY (output s b).1) 0) :
    Oriented (changedStoreTile p s b q t) d0 := by
  apply patch_oriented ht
  · rcases changedStore_cases p s b q t d0 with ⟨-, -, -, -, h⟩ | ⟨hq, he, -⟩ | ⟨-, he, h⟩ |
      ⟨hq, -⟩ | ⟨hq, -, -⟩
    · rw [h]; exact ht.1
    · exact absurd he (h1 hq)
    · exact ⟨_, h, by rw [he]; rfl⟩
    · exact absurd hq h3
    · exact absurd hq h3
  · intro d g hd hg
    rcases changedStore_cases p s b q t d with ⟨-, -, -, -, h⟩ | ⟨-, he, h⟩ | ⟨hq, he, -⟩ |
      ⟨hq, -⟩ | ⟨hq, -, -⟩
    · exact Or.inl h
    · rw [h] at hg; cases hg; right; rw [he]; rfl
    · exact absurd (he.trans (h2 hq).symm) hd
    · exact absurd hq h3
    · exact absurd hq h3

/-- The changed excursion-entry cell of the store. -/
theorem store_last_oriented (p : Parity) (s : State) (b : Bool) (g₁ gx : Label)
    (hg₁ : recv g₁ = zp) :
    Oriented (changedStoreTile p s b (pos 2 (sourceStoreY (output s b).1) 0)
      (tile2 zp g₁ xp gx)) zp := by
  have hz1 : ¬ pos 2 (sourceStoreY (output s b).1) 0 =
      pos (storeX p) (sourceStoreY (output s b).1 - 1) 2 := fun h => by
    have := (pos_inj h).2.2; omega
  have hz2 : ¬ pos 2 (sourceStoreY (output s b).1) 0 =
      pos (storeX p) (sourceStoreY (output s b).1) 2 := fun h => by
    have := (pos_inj h).2.2; omega
  have hzx : (zp : Direction 3) ≠ xp := by decide
  have hzz : (zp : Direction 3) ≠ zm := by decide
  refine ⟨⟨g₁, ?_, hg₁⟩, ?_⟩
  · simp [changedStoreTile, hz1, hz2, hzx, hzz, tile2]
  · intro d g hd hg
    rcases changedStore_cases p s b (pos 2 (sourceStoreY (output s b).1) 0) (tile2 zp g₁ xp gx) d
      with ⟨-, -, c3, -, h⟩ | ⟨hq, -, -⟩ | ⟨hq, -, -⟩ | ⟨-, h⟩ | ⟨-, he, h⟩
    · rw [h] at hg
      have hx : d ≠ xp := fun hx => c3 ⟨rfl, hx⟩
      simp only [tile2, if_neg hd, if_neg hx] at hg
      cases hg
    · exact absurd hq hz1
    · exact absurd hq hz2
    · rw [h] at hg; cases hg
    · rw [h] at hg; cases hg; rw [he]; rfl

theorem storeY_cases (w : Bool) : sourceStoreY w = 16 ∨ sourceStoreY w = 18 := by
  cases w <;> simp [sourceStoreY]

theorem startY_cases (b : Bool) : sourceStartY b = 3 ∨ sourceStartY b = -1 := by
  cases b <;> simp [sourceStartY]

theorem runCount_eq (b w : Bool) :
    (northRunCount b w : ℤ) = sourceStoreY w - sourceStartY b - 1 := by
  cases b <;> cases w <;> rfl

/-- **Every changed raw store cell is oriented** (except the excursion cell, separately). -/
theorem rawStore_oriented (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ rawStorePiece p s b, ∃ d0, Oriented (changedStoreTile p s b x.1 x.2) d0 := by
  have hy := storeY_cases (output s b).1
  have hys := startY_cases b
  have hc := runCount_eq b (output s b).1
  intro x hx
  cases p
  · simp only [rawStorePiece, Bool.false_eq_true, ↓reduceIte, List.append_nil, evenTerminal,
      List.mem_append,
      List.mem_cons, List.mem_map, List.mem_finRange, true_and, List.not_mem_nil, or_false,
      or_assoc] at hx
    rcases hx with rfl | rfl | rfl | ⟨i, rfl⟩ | rfl | rfl | rfl | rfl | rfl
    · refine ⟨xp, changed_store_oriented _ _ _ _ _ _ (tile2_oriented xp _ zp _ rfl rfl) ?_ ?_ ?_⟩
      · intro h; have := (pos_inj h).2.2; omega
      · intro h; have := (pos_inj h).2.2; omega
      · intro h; have := (pos_inj h).1; omega
    · refine ⟨zm, changed_store_oriented _ _ _ _ _ _ (tile2_oriented zm _ zp _ rfl rfl) ?_ ?_ ?_⟩
      · intro h; have := (pos_inj h).2.2; omega
      · intro h; have := (pos_inj h).2.2; omega
      · intro h; have := (pos_inj h).2.2; omega
    · refine ⟨zm, changed_store_oriented _ _ _ _ _ _ (tile2_oriented zm _ yp _ rfl rfl) ?_ ?_ ?_⟩
      · intro h; have := (pos_inj h).2.1; (try simp only [storeX] at this); omega
      · intro h; have := (pos_inj h).2.1; omega
      · intro h; have := (pos_inj h).2.2; omega
    · refine ⟨ym, changed_store_oriented _ _ _ _ _ _ (tile2_oriented ym _ yp _ rfl rfl) ?_ ?_ ?_⟩
      · intro _; decide
      · intro h; have := (pos_inj h).2.1; have := i.isLt; omega
      · intro h; have := (pos_inj h).2.2; omega
    · refine ⟨ym, changed_store_oriented _ _ _ _ _ _ (tile2_oriented ym _ xp _ rfl rfl) ?_ ?_ ?_⟩
      · intro h; have := (pos_inj h).2.1; omega
      · intro _; rfl
      · intro h; have := (pos_inj h).2.2; omega
    · refine ⟨xm, changed_store_oriented _ _ _ _ _ _ (tile2_oriented xm _ xp _ rfl rfl) ?_ ?_ ?_⟩
      · intro h; have := (pos_inj h).1; (try simp only [storeX] at this); omega
      · intro h; have := (pos_inj h).1; (try simp only [storeX] at this); omega
      · intro h; have := (pos_inj h).2.2; omega
    · refine ⟨xm, changed_store_oriented _ _ _ _ _ _ (tile2_oriented xm _ zm _ rfl rfl) ?_ ?_ ?_⟩
      · intro h; have := (pos_inj h).1; (try simp only [storeX] at this); omega
      · intro h; have := (pos_inj h).1; (try simp only [storeX] at this); omega
      · intro h; have := (pos_inj h).2.2; omega
    · refine ⟨zp, changed_store_oriented _ _ _ _ _ _ (tile2_oriented zp _ zm _ rfl rfl) ?_ ?_ ?_⟩
      · intro h; have := (pos_inj h).2.2; omega
      · intro h; have := (pos_inj h).2.2; omega
      · intro h; have := (pos_inj h).2.2; omega
    · exact ⟨zp, store_last_oriented _ _ _ _ _ rfl⟩
  · simp only [rawStorePiece, if_true, oddTerminal, List.mem_append,
      List.mem_cons, List.mem_map, List.mem_finRange, true_and, List.not_mem_nil, or_false,
      or_assoc] at hx
    rcases hx with rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨xp, changed_store_oriented _ _ _ _ _ _ (tile2_oriented xp _ xm _ rfl rfl) ?_ ?_ ?_⟩
      · intro h; have := (pos_inj h).2.2; omega
      · intro h; have := (pos_inj h).2.2; omega
      · intro h; have := (pos_inj h).1; omega
    · refine ⟨xp, changed_store_oriented _ _ _ _ _ _ (tile2_oriented xp _ zp _ rfl rfl) ?_ ?_ ?_⟩
      · intro h; have := (pos_inj h).2.2; omega
      · intro h; have := (pos_inj h).2.2; omega
      · intro h; have := (pos_inj h).1; omega
    · refine ⟨zm, changed_store_oriented _ _ _ _ _ _ (tile2_oriented zm _ zp _ rfl rfl) ?_ ?_ ?_⟩
      · intro h; have := (pos_inj h).2.2; omega
      · intro h; have := (pos_inj h).2.2; omega
      · intro h; have := (pos_inj h).2.2; omega
    · refine ⟨zm, changed_store_oriented _ _ _ _ _ _ (tile2_oriented zm _ yp _ rfl rfl) ?_ ?_ ?_⟩
      · intro h; have := (pos_inj h).2.1; omega
      · intro h; have := (pos_inj h).2.1; omega
      · intro h; have := (pos_inj h).2.2; omega
    · refine ⟨ym, changed_store_oriented _ _ _ _ _ _ (tile2_oriented ym _ yp _ rfl rfl) ?_ ?_ ?_⟩
      · intro _; decide
      · intro h; have := (pos_inj h).2.1; have := i.isLt; omega
      · intro h; have := (pos_inj h).2.2; omega
    · refine ⟨ym, changed_store_oriented _ _ _ _ _ _ (tile2_oriented ym _ zm _ rfl rfl) ?_ ?_ ?_⟩
      · intro h; have := (pos_inj h).2.1; omega
      · intro _; rfl
      · intro h; have := (pos_inj h).2.2; omega
    · refine ⟨zp, changed_store_oriented _ _ _ _ _ _ (tile2_oriented zp _ xp _ rfl rfl) ?_ ?_ ?_⟩
      · intro h; have := (pos_inj h).2.2; omega
      · intro h; have := (pos_inj h).2.2; omega
      · intro h; have := (pos_inj h).2.2; omega
    · refine ⟨xm, changed_store_oriented _ _ _ _ _ _ (tile2_oriented xm _ xp _ rfl rfl) ?_ ?_ ?_⟩
      · intro h; have := (pos_inj h).2.2; omega
      · intro h; have := (pos_inj h).2.2; omega
      · intro h; have := (pos_inj h).2.2; omega
    · refine ⟨xm, changed_store_oriented _ _ _ _ _ _ (tile2_oriented xm _ xp _ rfl rfl) ?_ ?_ ?_⟩
      · intro h; have := (pos_inj h).2.2; omega
      · intro h; have := (pos_inj h).2.2; omega
      · intro h; have := (pos_inj h).2.2; omega
    · refine ⟨xm, changed_store_oriented _ _ _ _ _ _ (tile2_oriented xm _ zm _ rfl rfl) ?_ ?_ ?_⟩
      · intro h; have := (pos_inj h).2.2; omega
      · intro h; have := (pos_inj h).2.2; omega
      · intro h; have := (pos_inj h).2.2; omega
    · exact ⟨zp, store_last_oriented _ _ _ _ _ rfl⟩

theorem nativeStore_oriented (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeStorePiece p s b, ∃ d0, Oriented x.2 d0 := by
  intro x hx
  simp only [nativeStorePiece, List.mem_flatMap] at hx
  obtain ⟨y, hy, hx⟩ := hx
  have hc := rawStore_oriented p s b y hy
  split_ifs at hx
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨ym, tile2_oriented ym _ yp _ rfl rfl⟩
    · exact hc
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact hc

open Tile.Construction.Passes.Fan.StructuralReturn (returnPoints returnPoint returnTile)

theorem retB_true : ∀ p w, retB p w = true := by decide +kernel

/-- The four patches of a changed return cell. -/
theorem changedReturn_cases (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (output s b).1).length) (e : Direction 3) :
    (¬ (i.val = 0 ∧ e = xm) ∧ ¬ (i.val = 0 ∧ e = zm) ∧
      ¬ (crossesDown p (output s b).1 i = true ∧ e = ym) ∧
      ¬ (crossesIn p (output s b).1 i = true ∧ e = yp) ∧
      changedReturnTile p s b i e = returnTile p s b i e) ∨
    (i.val = 0 ∧ e = xm ∧ changedReturnTile p s b i e = none) ∨
    (i.val = 0 ∧ e = zm ∧ changedReturnTile p s b i e = some (.excursion p s b .exit)) ∨
    (crossesDown p (output s b).1 i = true ∧ e = ym ∧
      changedReturnTile p s b i e = some (.north (.bridge (transition p s b) 1 false))) ∨
    (crossesIn p (output s b).1 i = true ∧ e = yp ∧
      changedReturnTile p s b i e = some (.north (.bridge (transition p s b) 1 true))) := by
  unfold changedReturnTile
  split_ifs with c1 c2 c3 c4
  · exact Or.inr (Or.inl ⟨c1.1, c1.2, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨c2.1, c2.2, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨c3.1, c3.2, rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨c4.1, c4.2, rfl⟩)))
  · exact Or.inl ⟨c1, c2, c3, c4, rfl⟩

theorem return_oriented (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (output s b).1).length) :
    ∃ d0, Oriented (changedReturnTile p s b i) d0 := by
  have h := List.all_eq_true.mp (retB_true p (output s b).1) i (List.mem_finRange i)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hA, hA0⟩, hB⟩, hD⟩, hI⟩ := h
  have hout : ∀ d g, d ≠ toward (returnPoint p (output s b).1 i)
      (Tile.Construction.Passes.Fan.StructuralReturn.predecessor p (output s b).1 i) →
          returnTile p s b i d = some g →
      d = (recv g).opposite := by
    intro d g hd hg
    simp only [returnTile, if_neg hd] at hg
    split_ifs at hg with hd2
    all_goals first
      | (cases hg; done)
      | (cases hg; rw [hd2, hB]; congr 1; split_ifs <;> first | rfl | (exfalso; simp_all))
  by_cases h0 : i.val = 0
  · refine ⟨zm, ⟨.excursion p s b .exit, ?_, rfl⟩, ?_⟩
    · rcases changedReturn_cases p s b i zm with ⟨-, c2, -, -, -⟩ | ⟨-, he, -⟩ | ⟨-, -, h⟩ |
        ⟨-, he, -⟩ | ⟨-, he, -⟩
      · exact absurd ⟨h0, rfl⟩ c2
      · exact absurd he (by decide)
      · exact h
      · exact absurd he (by decide)
      · exact absurd he (by decide)
    · intro d g hd hg
      rcases changedReturn_cases p s b i d with ⟨c1, -, -, -, h⟩ | ⟨-, -, h⟩ | ⟨-, he, -⟩ |
        ⟨-, he, h⟩ | ⟨hc, -, -⟩
      · rw [h] at hg
        exact hout d g (by rw [hA0 h0]; exact fun hx => c1 ⟨h0, hx⟩) hg
      · rw [h] at hg; cases hg
      · exact absurd he hd
      · rw [h] at hg; cases hg; rw [he]; rfl
      · exact absurd h0 (hI hc).1
  · refine ⟨toward (returnPoint p (output s b).1 i)
      (Tile.Construction.Passes.Fan.StructuralReturn.predecessor p (output s b).1 i), ?_⟩
    have hbase : Oriented (returnTile p s b i) (toward (returnPoint p (output s b).1 i)
        (Tile.Construction.Passes.Fan.StructuralReturn.predecessor p (output s b).1 i)) :=
      ⟨⟨.north (.returnPath (transition p s b) i.val), by simp [returnTile], by
        exact (hA h0).symm⟩, hout⟩
    apply patch_oriented hbase
    · rcases changedReturn_cases p s b i (toward (returnPoint p (output s b).1 i)
          (Tile.Construction.Passes.Fan.StructuralReturn.predecessor p (output s b).1 i)) with
        ⟨-, -, -, -, h⟩ | ⟨hz, -, -⟩ | ⟨hz, -, -⟩ | ⟨hc, he, -⟩ | ⟨-, he, h⟩
      · rw [h]; exact hbase.1
      · exact absurd hz h0
      · exact absurd hz h0
      · exact absurd he (hD hc)
      · exact ⟨_, h, by rw [he]; rfl⟩
    · intro d g hd hg
      rcases changedReturn_cases p s b i d with ⟨-, -, -, -, h⟩ | ⟨hz, -, -⟩ | ⟨hz, -, -⟩ |
        ⟨-, he, h⟩ | ⟨hc, he, -⟩
      · exact Or.inl h
      · exact absurd hz h0
      · exact absurd hz h0
      · rw [h] at hg; cases hg; right; rw [he]; rfl
      · exact absurd (he.trans (hI hc).2.symm) hd

theorem nativeReturnPath_oriented (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeReturnPath p s b, ∃ d0, Oriented x.2 d0 := by
  intro x hx
  simp only [nativeReturnPath, List.mem_flatMap] at hx
  obtain ⟨i, -, hx⟩ := hx
  split_ifs at hx
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact return_oriented p s b i
    · exact ⟨yp, tile2_oriented yp _ ym _ rfl rfl⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact return_oriented p s b i

theorem lo_changed_oriented (p : Parity) (s : State) (b : Bool) (g : Label) (hg : recv g = xm)
    (gz : Label) :
    Oriented (changedLoTile p s b (pos 7 1 0) (tile2 xm g zp gz)) xm := by
  have hc : changedLoTile p s b (pos 7 1 0) (tile2 xm g zp gz) =
      tile2 xm g xp (.guide p (nextState s b) .entrance) := by
    funext e
    unfold changedLoTile tile2
    have d1 : (zp : Direction 3) ≠ xm := by decide
    have d2 : (zp : Direction 3) ≠ xp := by decide
    have d3 : (xp : Direction 3) ≠ xm := by decide
    have d4 : (xp : Direction 3) ≠ zp := by decide
    by_cases h1 : e = zp
    · subst h1; simp [d1, d2]
    · by_cases h2 : e = xp
      · subst h2; simp [d3, d4]
      · simp [h1, h2]
  rw [hc]
  exact tile2_oriented _ _ _ _ hg rfl

theorem nativeReturnPiece_oriented (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeReturnPiece p s b, ∃ d0, Oriented x.2 d0 := by
  intro x hx
  simp only [nativeReturnPiece, List.mem_append] at hx
  rcases hx with hx | hx
  · exact nativeReturnPath_oriented p s b x hx
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    cases p
    · simp only
        [Bool.false_eq_true, ↓reduceIte, Tile.Construction.Passes.Fan.StructuralReturn.evenLoTail,
        List.mem_cons, List.not_mem_nil,
        or_false] at hy
      rcases hy with rfl | rfl | rfl
      · have he : changedLoTile false s b (pos 5 1 0)
            (tile2 xm (.north (.lo false (nextState s b) 0)) xp
              (.north (.lo false (nextState s b) 1))) =
            tile2 xm (.north (.lo false (nextState s b) 0)) xp
              (.north (.lo false (nextState s b) 1)) := by
          funext e
          simp [changedLoTile, show pos 5 1 0 ≠ pos 7 1 0 by decide]
        exact ⟨xm, by rw [he]; exact tile2_oriented _ _ _ _ rfl rfl⟩
      · have he : changedLoTile false s b (pos 6 1 0)
            (tile2 xm (.north (.lo false (nextState s b) 1)) xp
              (.north (.lo false (nextState s b) 2))) =
            tile2 xm (.north (.lo false (nextState s b) 1)) xp
              (.north (.lo false (nextState s b) 2)) := by
          funext e
          simp [changedLoTile, show pos 6 1 0 ≠ pos 7 1 0 by decide]
        exact ⟨xm, by rw [he]; exact tile2_oriented _ _ _ _ rfl rfl⟩
      · exact ⟨xm, lo_changed_oriented _ _ _ _ rfl _⟩
    · simp only [↓reduceIte, Tile.Construction.Passes.Fan.StructuralReturn.oddLoTail, List.mem_cons,
        List.not_mem_nil,
        or_false] at hy
      subst hy
      exact ⟨xm, lo_changed_oriented _ _ _ _ rfl _⟩

theorem fork_oriented (p : Parity) (s : State) (b : Bool) :
    Oriented (forkTile p s b) xm := by
  have : forkTile p s b = tile3 xm (.guide p (nextState s b) .fork) zp
      (.north (.lo p (nextState s b) 3)) yp (.resetStart p (resetKey (nextState s b))) := rfl
  rw [this]
  exact tile3_oriented _ _ _ _ _ _ rfl rfl rfl

/-- **Every station row is oriented.** -/
theorem stationPiece_oriented (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ stationPiece p s b, ∃ d0, Oriented x.2 d0 := by
  intro x hx
  simp only [stationPiece, nativeStationPiece, List.mem_append, List.mem_singleton,
    or_assoc] at hx
  rcases hx with h | h | h | h | h | rfl
  · exact readerPiece_oriented p s b x h
  · exact nativeStore_oriented p s b x h
  · exact excPiece_oriented p s b x h
  · exact nativeReturnPiece_oriented p s b x h
  · exact guidePiece_oriented p _ x h
  · exact ⟨xm, fork_oriented p s b⟩

end Station

/-- **Every tile of the FAN-owned source family is oriented.** -/
theorem own_oriented (t : PhysicalTile 3 Label) (ht : t ∈
    Tile.Construction.Passes.Fan.String.ownFamily.stock) :
    ∃ d0, Oriented t d0 := by
  rw [Tile.Construction.Passes.Fan.String.ownFamily, Tile.Construction.Family.Family.stock_union,
      Finset.mem_union] at ht
  rcases ht with ht | ht
  · obtain ⟨p, s, b, q, hq⟩ := (Tile.Construction.Passes.Fan.Station.mem_stationFamily_stock_iff
      t).mp ht
    exact stationPiece_oriented p s b _ hq
  · obtain ⟨⟨p, r⟩, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    exact role_oriented p r

theorem input_spec (t : PhysicalTile 3 Label) (ht : t ∈
    Tile.Construction.Passes.Fan.String.ownFamily.stock) :
    Oriented t (input t) := by
  classical
  have h := own_oriented t ht
  unfold input
  rw [dif_pos h]
  exact Classical.choose_spec h

/-- A face carrying a label received there is the input. -/
theorem input_of_recv {t : PhysicalTile 3 Label} (ht : t ∈
    Tile.Construction.Passes.Fan.String.ownFamily.stock)
    {d : Direction 3} {g : Label} (hd : t d = some g) (hr : recv g = d) : d = input t :=
  oriented_unique (input_spec t ht) hd hr

/-- **Typed contact closure inside the FAN-owned family.** A non-input face of `x` carrying `g`
faces, in every own tile `y` carrying `g` on the opposite face, the input of `y`. -/
theorem own_closure {x y : PhysicalTile 3 Label} (hx : x ∈
    Tile.Construction.Passes.Fan.String.ownFamily.stock)
    (hy : y ∈ Tile.Construction.Passes.Fan.String.ownFamily.stock) (d : Direction 3) (g : Label)
    (hxd : x d = some g) (hyd : y d.opposite = some g) (hne : d ≠ input x) :
    d.opposite = input y := by
  have h1 := (input_spec x hx).2 d g hne hxd
  have hr : recv g = d.opposite := by rw [h1, Direction.opposite_opposite]
  exact input_of_recv hy hyd hr

end Tile.Construction.Passes.Fan.Orientation



end

-- source: Tile.Construction.Select.StoreSpellingClass
section

set_option autoImplicit false

namespace Tile.Construction.Select.StoreSpelling

open Tile.Construction.Family.SelectSpelling Tile.Construction.Prefix.Q6ECodebook

open Tile.Construction.Native.CommonSelectSourceDecoder (StateName)

open Tile.Construction.Select.Select (Label)

theorem NoByteBA.append {b : UInt8} {A B : ByteArray} (hA : NoByteBA b A) (hB : NoByteBA b B) :
    NoByteBA b (A ++ B) := by
  intro i hi
  by_cases h : i < A.size
  · rw [ByteArray.getElem_append_left h]
    exact hA i h
  · rw [ByteArray.getElem_append_right (by omega)]
    exact hB _ (by rw [ByteArray.size_append] at hi; omega)

/-- A byte absent from the ten decimal digits is absent from every decimal numeral
(`Tile.Construction.Select.SkipRows.noByte_toString`). -/
theorem noByte_toString (b : UInt8)
    (hb : ∀ k < 10, NoByteBA b [Nat.digitChar k].utf8Encode) (n : ℕ) :
    NoByte b (toString n) := by
  change NoByteBA b (toString n).toByteArray
  rw [Nat.toString_eq_ofList_toDigits, String.toByteArray_ofList]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [Nat.toDigits_eq_if (by omega)]
    split
    · exact hb n ‹_›
    · rw [List.utf8Encode_append]
      exact NoByteBA.append (ih _ (by omega)) (hb _ (Nat.mod_lt _ (by omega)))

end Tile.Construction.Select.StoreSpelling



end

-- source: Tile.Construction.Prefix.PolylineAdjacency
section

set_option autoImplicit false

namespace Tile.Construction.Prefix.PolylineAdjacency

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Construction.Prefix.NativeReturn (Pt toward)

open Tile.Construction.Prefix.Guide (axisSegment)

/-- A unit grid step reverses its `toward` face at the receiver. -/
theorem toward_reverse_of_nbr (a b : Pt) (e : Direction 3)
    (h : nbr (ptPos a) e = ptPos b) : toward b a = e.opposite := by
  have hx := congrFun h 0
  have hy := congrFun h 1
  have hz := congrFun h 2
  rcases e with ⟨axis,sign⟩
  fin_cases axis <;> cases sign <;>
    simp [nbr,ptPos,pos,toward,Direction.opposite,Direction.step,
      Position.translate,AxisSign.coefficient,xp,xm,yp,ym,zp,zm] at hx hy hz ⊢ <;>
    split_ifs <;> simp_all [Direction.opposite,AxisSign.opposite] <;> omega

theorem toward_of_nbr (a b : Pt) (e : Direction 3)
    (h : nbr (ptPos a) e = ptPos b) : toward a b = e := by
  have hrev : nbr (ptPos b) e.opposite = ptPos a := by
    rw [← h]
    exact nbr_nbr_opposite _ _
  have hr := toward_reverse_of_nbr b a e.opposite hrev
  simpa only [Direction.opposite_opposite] using hr

/-- Consecutive interpolated cells in an x-directed source segment form one
grid edge, independent of its length. -/
theorem axisSegment_x_step (a b : Pt) (hx : b.1 ≠ a.1)
    (j : Nat) (hj : j + 1 < (axisSegment a b).length) :
    nbr (ptPos ((axisSegment a b)[j]'(by omega)))
      (if 0 < b.1 - a.1 then xp else xm) =
      ptPos ((axisSegment a b)[j+1]'hj) := by
  have hdx : b.1 - a.1 ≠ 0 := sub_ne_zero.mpr hx
  have hplus : Matrix.vecHead (Pi.single (0 : Fin 3) (1 : Int)) =
      (1 : Int) := by decide
  have hminus : Matrix.vecHead (Pi.single (0 : Fin 3) (-1 : Int)) =
      (-1 : Int) := by decide
  have hplusY : Matrix.vecHead (Matrix.vecTail
      (Pi.single (0 : Fin 3) (1 : Int))) = (0 : Int) := by decide
  have hminusY : Matrix.vecHead (Matrix.vecTail
      (Pi.single (0 : Fin 3) (-1 : Int))) = (0 : Int) := by decide
  have hplusZ : Matrix.vecHead (Matrix.vecTail (Matrix.vecTail
      (Pi.single (0 : Fin 3) (1 : Int)))) = (0 : Int) := by decide
  have hminusZ : Matrix.vecHead (Matrix.vecTail (Matrix.vecTail
      (Pi.single (0 : Fin 3) (-1 : Int)))) = (0 : Int) := by decide
  simp [axisSegment,hdx,List.getElem_map,List.getElem_range,ptPos,pos,nbr,
    Position.translate,Direction.step,AxisSign.coefficient,xp,xm] at hj ⊢
  split_ifs <;> simp_all [hplus,hminus,hplusY,hminusY,hplusZ,hminusZ] <;> omega

/-- The analogous uniform step for a y-directed source segment. -/
theorem axisSegment_y_step (a b : Pt) (hx : b.1 = a.1)
    (hy : b.2.1 ≠ a.2.1) (j : Nat)
    (hj : j + 1 < (axisSegment a b).length) :
    nbr (ptPos ((axisSegment a b)[j]'(by omega)))
      (if 0 < b.2.1 - a.2.1 then yp else ym) =
      ptPos ((axisSegment a b)[j+1]'hj) := by
  have hdy : b.2.1 - a.2.1 ≠ 0 := sub_ne_zero.mpr hy
  have hplusX : Matrix.vecHead (Pi.single (1 : Fin 3) (1 : Int)) =
      (0 : Int) := by decide
  have hminusX : Matrix.vecHead (Pi.single (1 : Fin 3) (-1 : Int)) =
      (0 : Int) := by decide
  have hplusY : Matrix.vecHead (Matrix.vecTail
      (Pi.single (1 : Fin 3) (1 : Int))) = (1 : Int) := by decide
  have hminusY : Matrix.vecHead (Matrix.vecTail
      (Pi.single (1 : Fin 3) (-1 : Int))) = (-1 : Int) := by decide
  have hplusZ : Matrix.vecHead (Matrix.vecTail (Matrix.vecTail
      (Pi.single (1 : Fin 3) (1 : Int)))) = (0 : Int) := by decide
  have hminusZ : Matrix.vecHead (Matrix.vecTail (Matrix.vecTail
      (Pi.single (1 : Fin 3) (-1 : Int)))) = (0 : Int) := by decide
  simp [axisSegment,hx,hdy,List.getElem_map,List.getElem_range,ptPos,pos,nbr,
    Position.translate,Direction.step,AxisSign.coefficient,yp,ym] at hj ⊢
  split_ifs <;>
    simp_all [hplusX,hminusX,hplusY,hminusY,hplusZ,hminusZ] <;> omega

/-- The final interpolation branch moves along z, including a zero-length
segment where the successor bound makes this statement vacuous. -/
theorem axisSegment_z_step (a b : Pt) (hx : b.1 = a.1)
    (hy : b.2.1 = a.2.1) (j : Nat)
    (hj : j + 1 < (axisSegment a b).length) :
    nbr (ptPos ((axisSegment a b)[j]'(by omega)))
      (if 0 < b.2.2 - a.2.2 then zp else zm) =
      ptPos ((axisSegment a b)[j+1]'hj) := by
  have hplusX : Matrix.vecHead (Pi.single (2 : Fin 3) (1 : Int)) =
      (0 : Int) := by decide
  have hminusX : Matrix.vecHead (Pi.single (2 : Fin 3) (-1 : Int)) =
      (0 : Int) := by decide
  have hplusY : Matrix.vecHead (Matrix.vecTail
      (Pi.single (2 : Fin 3) (1 : Int))) = (0 : Int) := by decide
  have hminusY : Matrix.vecHead (Matrix.vecTail
      (Pi.single (2 : Fin 3) (-1 : Int))) = (0 : Int) := by decide
  have hplusZ : Matrix.vecHead (Matrix.vecTail (Matrix.vecTail
      (Pi.single (2 : Fin 3) (1 : Int)))) = (1 : Int) := by decide
  have hminusZ : Matrix.vecHead (Matrix.vecTail (Matrix.vecTail
      (Pi.single (2 : Fin 3) (-1 : Int)))) = (-1 : Int) := by decide
  simp [axisSegment,hx,hy,List.getElem_map,List.getElem_range,ptPos,pos,nbr,
    Position.translate,Direction.step,AxisSign.coefficient,zp,zm] at hj ⊢
  split_ifs <;>
    simp_all [hplusX,hminusX,hplusY,hminusY,hplusZ,hminusZ] <;> omega

/-- Every consecutive pair inside a source interpolated segment is a lattice
edge, and the receiving `toward` face is its reverse. -/
theorem axisSegment_indexed_step (a b : Pt) (j : Nat)
    (hj : j + 1 < (axisSegment a b).length) :
    let q := (axisSegment a b)[j]'(by omega)
    let r := (axisSegment a b)[j+1]'hj
    nbr (ptPos q) (toward q r) = ptPos r ∧
      toward r q = (toward q r).opposite := by
  dsimp
  have hstep : ∃ e : Direction 3,
      nbr (ptPos ((axisSegment a b)[j]'(by omega))) e =
        ptPos ((axisSegment a b)[j+1]'hj) := by
    by_cases hx : b.1 = a.1
    · by_cases hy : b.2.1 = a.2.1
      · exact ⟨if 0 < b.2.2 - a.2.2 then zp else zm,
          axisSegment_z_step a b hx hy j hj⟩
      · exact ⟨if 0 < b.2.1 - a.2.1 then yp else ym,
          axisSegment_y_step a b hx hy j hj⟩
    · exact ⟨if 0 < b.1 - a.1 then xp else xm,
        axisSegment_x_step a b hx j hj⟩
  obtain ⟨e,he⟩ := hstep
  rw [toward_of_nbr _ _ e he]
  exact ⟨he,toward_reverse_of_nbr _ _ e he⟩

theorem Link.geometry {q r : Pt} (h : Link q r) :
    nbr (ptPos q) (toward q r) = ptPos r := by
  funext k
  fin_cases k
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1

/-- An indexed edge equation gives the source list's recursive chain proof. -/
theorem chain_of_indexed (xs : List Pt)
    (h : ∀ j (hj : j + 1 < xs.length),
      Link (xs[j]'(by omega)) (xs[j+1]'hj)) : Chain xs := by
  induction xs with
  | nil => trivial
  | cons a xs ih =>
    cases xs with
    | nil => trivial
    | cons b rest =>
      constructor
      · simpa [Link] using h 0 (by simp)
      · apply ih
        intro j hj
        have hh := h (j+1) (by simp at hj ⊢; omega)
        simpa using hh

theorem chain_indexed (xs : List Pt) (h : Chain xs)
    (j : Nat) (hj : j + 1 < xs.length) :
    Link (xs[j]'(by omega)) (xs[j+1]'hj) := by
  induction xs generalizing j with
  | nil => simp at hj
  | cons a xs ih =>
    cases xs with
    | nil => simp at hj
    | cons b rest =>
      cases j with
      | zero => simpa using h.1
      | succ k =>
        have hk : k + 1 < (b :: rest).length := by
          simp only [List.length_cons] at hj ⊢
          omega
        simpa using ih h.2 k hk

theorem axisSegment_chain (a b : Pt) : Chain (axisSegment a b) := by
  apply chain_of_indexed
  intro j hj
  obtain ⟨hg,hf⟩ := axisSegment_indexed_step a b j hj
  exact ⟨congrFun hg 0,congrFun hg 1,congrFun hg 2,hf⟩

/-- Concatenating adjacent source chains preserves every internal edge. -/
theorem chain_append (xs ys : List Pt) (hx : Chain xs) (hy : Chain ys)
    (hb : ∀ q r, xs.getLast? = some q → ys.head? = some r → Link q r) :
    Chain (xs ++ ys) := by
  induction xs with
  | nil => simpa using hy
  | cons a xs ih =>
    cases xs with
    | nil =>
      cases ys with
      | nil => trivial
      | cons b rest =>
        exact ⟨hb a b rfl rfl,hy⟩
    | cons b rest =>
      have hab : Link a b := hx.1
      have htail : Chain (b :: rest) := hx.2
      have hb' : ∀ q r, (b :: rest).getLast? = some q →
          ys.head? = some r → Link q r := by
        intro q r hq hr
        exact hb q r hq hr
      exact ⟨hab, ih htail hb'⟩

open Tile.Construction.Prefix.PathGeometry (firstStep)

theorem goodSegments_head {ab : Pt × Pt} {tail : List (Pt × Pt)}
    (h : GoodSegments (ab :: tail)) : GoodSegment ab := by
  cases tail with
  | nil => exact h
  | cons _ _ => exact h.1

/-- A waypoint list whose consecutive source segments meet at their corners
expands to a chain. This theorem is independent of the concrete Q6 paths. -/
theorem flatMap_axisSegment_chain (segs : List (Pt × Pt))
    (h : GoodSegments segs) :
    Chain (segs.flatMap (fun ab => axisSegment ab.1 ab.2)) := by
  induction segs with
  | nil => trivial
  | cons ab tail ih =>
    cases tail with
    | nil => simpa using axisSegment_chain ab.1 ab.2
    | cons cd rest =>
      have hab : GoodSegment ab := h.1
      have hjoin : ab.2 = cd.1 := h.2.1
      have htail : GoodSegments (cd :: rest) := h.2.2
      have hcd : GoodSegment cd := goodSegments_head htail
      change Chain (axisSegment ab.1 ab.2 ++
        (cd :: rest).flatMap (fun x => axisSegment x.1 x.2))
      apply chain_append _ _ (axisSegment_chain _ _) (ih htail)
      intro q r hq hr
      have hq' : q = ab.2 := by
        rw [hab.2.2] at hq
        cases hq
        rfl
      have hr' : r = firstStep cd.1 cd.2 := by
        simp only [List.flatMap_cons] at hr
        simp [hcd.1] at hr
        cases hr
        rfl
      subst q
      subst r
      rw [hjoin]
      exact hcd.2.1

end Tile.Construction.Prefix.PolylineAdjacency



end

-- source: Tile.Construction.Passes.Fan.SpellWord
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.SpellWord

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling

open Tile.Construction.Select.StoreSpelling (NoStartIn NoByte NoByte.append noStartIn_of_noByte noByte_toString)

open Tile.Construction.Labels.ReplaceChunks (concat render Chunk replace_chunks concat_cons concat_nil)

theorem ne_of_noStartIn {s pat : String} (hp : 0 < pat.toByteArray.size)
    (h : NoStartIn s pat) : s ≠ pat := by
  rintro rfl
  obtain ⟨k, hk, -, hne⟩ := h 0 hp
  exact hne (by simp)

/-- **Replacing the `FAN` token.** -/
theorem replace_fan (F B F' : String) (w : List Piece) (hw : GoodW w)
    (hF0 : 0 < F.toByteArray.size) (hFb : F.toByteArray[0]'hF0 = 70)
    (hB : 0 < B.utf8ByteSize ∧ NoStartIn B F) :
    (renderW F B w).replace F F' = renderW F' B w := by
  have hFne : F ≠ "" := by
    rintro rfl; simp at hF0
  have hlit : ∀ s, NoByte 70 s → NoStartIn s F := fun s hs =>
    noStartIn_of_noByte hF0 (hFb ▸ hs)
  rw [renderW, replace_chunks F F' hFne]
  · unfold render renderW
    congr 1
    rw [List.map_map]
    apply List.map_congr_left
    intro x hx
    cases x with
    | fan => simp [pieceStr]
    | bf => simp [pieceStr, ne_of_noStartIn hF0 hB.2]
    | lit s =>
        have := (hw _ hx)
        simp only [GoodP] at this
        simp [pieceStr, ne_of_noStartIn hF0 (hlit s this.2.1)]
  · intro c hc
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
    cases x with
    | fan => exact Or.inl rfl
    | bf => exact Or.inr hB
    | lit s =>
        have := (hw _ hx)
        simp only [GoodP] at this
        exact Or.inr ⟨this.1, hlit s this.2.1⟩

/-- **Replacing the `BF` token.** -/
theorem replace_bf (F B B' : String) (w : List Piece) (hw : GoodW w)
    (hB0 : 0 < B.toByteArray.size) (hBb : B.toByteArray[0]'hB0 = 66)
    (hF : 0 < F.utf8ByteSize ∧ NoStartIn F B) :
    (renderW F B w).replace B B' = renderW F B' w := by
  have hBne : B ≠ "" := by
    rintro rfl; simp at hB0
  have hlit : ∀ s, NoByte 66 s → NoStartIn s B := fun s hs =>
    noStartIn_of_noByte hB0 (hBb ▸ hs)
  rw [renderW, replace_chunks B B' hBne]
  · unfold render renderW
    congr 1
    rw [List.map_map]
    apply List.map_congr_left
    intro x hx
    cases x with
    | fan => simp [pieceStr, ne_of_noStartIn hB0 hF.2]
    | bf => simp [pieceStr]
    | lit s =>
        have := (hw _ hx)
        simp only [GoodP] at this
        simp [pieceStr, ne_of_noStartIn hB0 (hlit s this.2.2)]
  · intro c hc
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
    cases x with
    | fan => exact Or.inr hF
    | bf => exact Or.inl rfl
    | lit s =>
        have := (hw _ hx)
        simp only [GoodP] at this
        exact Or.inr ⟨this.1, hlit s this.2.2⟩

theorem fanTok_facts : ∀ side : Fin 4, ∃ h : 0 < (fanTok side).toByteArray.size,
    (fanTok side).toByteArray[0]'h = 70 := by decide

theorem bfTok_facts : ∀ side : Fin 4, ∃ h : 0 < (bfTok side).toByteArray.size,
    (bfTok side).toByteArray[0]'h = 66 := by decide

theorem fanTok_chunk : ∀ side : Fin 4, 0 < (fanTok side).utf8ByteSize ∧
    NoStartIn (fanTok side) "BF0" ∧ NoStartIn (fanTok side) (bfTok side) := by decide

theorem bfTok_chunk : ∀ side : Fin 4, 0 < (bfTok side).utf8ByteSize ∧
    NoStartIn (bfTok side) (fanTok side) ∧ NoStartIn "BF0" (fanTok side) := by decide

theorem fan0_chunk : 0 < "FAN0".utf8ByteSize ∧ ∀ side : Fin 4, NoStartIn "FAN0" (bfTok side) := by
  decide

theorem bf0_chunk : 0 < "BF0".utf8ByteSize ∧ NoStartIn "BF0" "FAN0" := by decide

/-- **The side spelling of a word replaces exactly its tokens.** -/
theorem sideSpell_word (side : Fin 4) (w : List Piece) (hw : GoodW w) :
    Tile.Construction.Passes.Fan.String.sideSpell side (renderW "FAN0" "BF0" w) =
        renderW (fanTok side) (bfTok side) w := by
  unfold Tile.Construction.Passes.Fan.String.sideSpell
  rw [replace_fan "FAN0" "BF0" ("FAN" ++ toString side.val) w hw (by decide) (by decide)
      bf0_chunk]
  exact replace_bf _ "BF0" ("BF" ++ toString side.val) w hw (by decide) (by decide)
    ⟨(fanTok_chunk side).1, (fanTok_chunk side).2.1⟩

/-- **The reverse replacement recovers the source rendering.** -/
theorem unSide_word (side : Fin 4) (w : List Piece) (hw : GoodW w) :
    unSide side (renderW (fanTok side) (bfTok side) w) = renderW "FAN0" "BF0" w := by
  obtain ⟨hF0, hFb⟩ := fanTok_facts side
  obtain ⟨hB0, hBb⟩ := bfTok_facts side
  unfold unSide
  rw [replace_fan (fanTok side) (bfTok side) "FAN0" w hw hF0 hFb
      ⟨(bfTok_chunk side).1, (bfTok_chunk side).2.1⟩]
  exact replace_bf "FAN0" (bfTok side) "BF0" w hw hB0 hBb ⟨fan0_chunk.1, fan0_chunk.2 side⟩

theorem ssn (p : Parity) (s : State) :
    stateSourceName p s = paritySpell p ++ (":k" ++ stateName s) := by
  rw [stateSourceName, String.append_assoc]; rfl

/-- **Every FAN spelling is the rendering of its word.** -/
theorem spell_eq_word (g : Label) : spell g = renderW "FAN0" "BF0" (word g) := by
  rcases g with ⟨g⟩ | ⟨p, s, g⟩ | ⟨p, s, b, g⟩ | ⟨p, k⟩ | ⟨p, g⟩ | ⟨p, g⟩ | ⟨p, k⟩ | p | p <;>
  (try cases g) <;> (try cases k) <;>
  (dsimp only [spell, northPortSpell, northBase, sourceTuple, guidePortSpell,
    excursionPortSpell, resetKeySpell, westPortSpell, routePortSpell, gateWireSpell, word,
    northWord, baseW, tupW, oneW, routeW, renderW, pieceStr, List.map]) <;>
  apply String.toList_injective <;>
  simp only [ssn, stateName, SR, concat_cons, concat_nil, String.toList_append,
    String.reduceToList, List.cons_append, List.nil_append, List.append_assoc,
    List.append_nil]

theorem NB.app {a b : String} (ha : NB a) (hb : NB b) : NB (a ++ b) :=
  ⟨NoByte.append ha.1 hb.1, NoByte.append ha.2 hb.2⟩

theorem NB_par (p : Parity) : NB (paritySpell p) := by
  cases p <;> exact ⟨by decide, by decide⟩

theorem NB_bit (b : Bool) : NB (bitSpell b) := by
  cases b <;> exact ⟨by decide, by decide⟩

theorem NB_nat (n : Nat) : NB (toString n) :=
  ⟨noByte_toString 70 (by decide) n, noByte_toString 66 (by decide) n⟩

theorem NB_ite (c : Prop) [Decidable c] {a b : String} (ha : NB a) (hb : NB b) :
    NB (if c then a else b) := by
  split <;> assumption

theorem NB_SR (s : State) : NB (SR s) := NB_nat _

theorem NB_edge (e : StoreEdge) : NB (storeEdgeSpell e) := by
  cases e <;> exact ⟨by decide, by decide⟩

theorem pos_left {a b : String} (h : 0 < a.utf8ByteSize) : 0 < (a ++ b).utf8ByteSize := by
  simp only [String.utf8ByteSize_append]; omega

theorem good_lit {s : String} (h0 : 0 < s.utf8ByteSize) (h : NB s) : GoodP (.lit s) :=
  ⟨h0, h.1, h.2⟩

theorem good_cons_lit {s : String} {w : List Piece} (h0 : 0 < s.utf8ByteSize) (h : NB s)
    (hw : GoodW w) : GoodW (.lit s :: w) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact good_lit h0 h
  · exact hw x hx

theorem good_cons_fan {w : List Piece} (hw : GoodW w) : GoodW (.fan :: w) := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl | hy
  · trivial
  · exact hw y hy

theorem good_cons_bf {w : List Piece} (hw : GoodW w) : GoodW (.bf :: w) := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl | hy
  · trivial
  · exact hw y hy

theorem good_nil : GoodW [] := fun _ h => absurd h List.not_mem_nil

/-- **No literal piece of a FAN word has an `F` or a `B` byte.** -/
theorem word_good (g : Label) : GoodW (word g) := by
  rcases g with ⟨g⟩ | ⟨p, s, g⟩ | ⟨p, s, b, g⟩ | ⟨p, k⟩ | ⟨p, g⟩ | ⟨p, g⟩ | ⟨p, k⟩ | p | p <;>
  (try cases g) <;> (try cases k) <;>
  simp only [word, northWord, baseW, tupW, oneW, routeW] <;> ((
                                                                 repeat (first
                                                                     | exact good_nil
                                                                     | refine good_cons_fan ?_
                                                                     | refine good_cons_bf ?_
                                                                     | (refine good_cons_lit ?_ ?_ ?_ <;> [(open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellWord Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling Tile.Construction.Select.StoreSpelling Tile.Construction.Labels.ReplaceChunks in (repeat (first | decide +kernel | apply pos_left))); (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellWord Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling Tile.Construction.Select.StoreSpelling Tile.Construction.Labels.ReplaceChunks in (
                                                                               repeat (open Tile Tile.Construction Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.SpellWord Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling Tile.Construction.Select.StoreSpelling Tile.Construction.Labels.ReplaceChunks in (
                                                                                   first
                                                                                       | with_reducible apply Tile.Construction.Passes.Fan.SpellWord.NB.app
                                                                                       | with_reducible exact Tile.Construction.Passes.Fan.SpellWord.NB_par _
                                                                                       | with_reducible exact Tile.Construction.Passes.Fan.SpellWord.NB_bit _
                                                                                       | with_reducible exact Tile.Construction.Passes.Fan.SpellWord.NB_nat _
                                                                                       | with_reducible exact Tile.Construction.Passes.Fan.SpellWord.NB_SR _
                                                                                       | with_reducible exact Tile.Construction.Passes.Fan.SpellWord.NB_edge _
                                                                                       | with_reducible apply @Tile.Construction.Passes.Fan.SpellWord.NB_ite
                                                                                       | decide +kernel)))); skip]))))

/-- **The side spelling of a FAN label is the side rendering of its word.** -/
theorem labelName_eq_word (side : Fin 4) (g : Label) :
    Tile.Construction.Passes.Fan.String.labelName side g =
        renderW (fanTok side) (bfTok side) (word g) := by
  unfold Tile.Construction.Passes.Fan.String.labelName
  rw [spell_eq_word]
  exact sideSpell_word side _ (word_good g)

/-- **The reverse replacement recovers the source spelling.** -/
theorem unSide_labelName (side : Fin 4) (g : Label) :
    unSide side (Tile.Construction.Passes.Fan.String.labelName side g) = spell g := by
  rw [labelName_eq_word, unSide_word side _ (word_good g), spell_eq_word]

/-- **Equal side spellings have equal source spellings.** -/
theorem labelName_eq_spell (side : Fin 4) {g g' : Label}
    (h : Tile.Construction.Passes.Fan.String.labelName side g =
        Tile.Construction.Passes.Fan.String.labelName side g') : spell g = spell g' := by
  rw [← unSide_labelName side g, ← unSide_labelName side g', h]

end Tile.Construction.Passes.Fan.SpellWord



end

-- source: Tile.Construction.Passes.Fan.SpellInj
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.SpellInj

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling

open Tile.Construction.Labels.ReplaceChunks (concat_cons concat_nil)

open Tile.Construction.Passes.Fan.SpellWord (ssn)

theorem apartL_ne {p q : List Char} (h : apartL p q = true) (a b : List Char) :
    p ++ a ≠ q ++ b := by
  induction p generalizing q with
  | nil => cases q <;> simp [apartL] at h
  | cons c cs ih =>
    cases q with
    | nil => simp [apartL] at h
    | cons d ds =>
      simp only [apartL, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
      intro he
      simp only [List.cons_append, List.cons.injEq] at he
      rcases h with h | h
      · exact h he.1
      · exact ih h he.2

theorem apart_ne {P Q : String} (h : Apart P Q) (a b : String) (he : P ++ a = Q ++ b) : False := by
  have ht := congrArg String.toList he
  simp only [String.toList_append] at ht
  exact apartL_ne h _ _ ht

section Peel

end Peel

/-- **The FAN side spelling is injective.** -/
theorem labelName_injective (side : Fin 4) : Function.Injective
    (Tile.Construction.Passes.Fan.String.labelName side) :=
  fun _ _ h => spell_injective (Tile.Construction.Passes.Fan.SpellWord.labelName_eq_spell side h)

end Tile.Construction.Passes.Fan.SpellInj



end

-- source: Tile.Construction.Select.Certificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

theorem data_last : ∀ b bp : Bool,
    ((data.slots b bp).getLast?).map Prod.fst = some (pos 31 1 0) := by decide +kernel

end Tile.Construction.Select.Select.BF



end

-- source: Tile.Construction.Select.BF1eCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF1e

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF1e data is the `BF` stock with the BF1e machine tables.** -/
theorem data_eq : data = BF.data.withTable BF1e.keyTable BF1e.optTable := id rfl

theorem data_last : ∀ b bp : Bool,
    ((data.slots b bp).getLast?).map Prod.fst = some (pos 31 1 0) := by
  rw [data_eq, Data.withTable_slots]
  exact BF.data_last

end Tile.Construction.Select.Select.BF1e



end

-- source: Tile.Construction.Select.BF0oCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF0o

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

theorem data_last : ∀ b bp : Bool,
    ((data.slots b bp).getLast?).map Prod.fst = some (pos 31 1 0) := by decide +kernel

end Tile.Construction.Select.Select.BF0o



end

-- source: Tile.Construction.Select.BF2eCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF2e

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF2e data is the `BF` stock with the BF2e machine tables.** -/
theorem data_eq : data = BF.data.withTable BF2e.keyTable BF2e.optTable := id rfl

theorem data_last : ∀ b bp : Bool,
    ((data.slots b bp).getLast?).map Prod.fst = some (pos 31 1 0) := by
  rw [data_eq, Data.withTable_slots]
  exact BF.data_last

end Tile.Construction.Select.Select.BF2e



end

-- source: Tile.Construction.Select.BF3eCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF3e

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF3e data is the `BF` stock with the BF3e machine tables.** -/
theorem data_eq : data = BF.data.withTable BF3e.keyTable BF3e.optTable := id rfl

theorem data_last : ∀ b bp : Bool,
    ((data.slots b bp).getLast?).map Prod.fst = some (pos 31 1 0) := by
  rw [data_eq, Data.withTable_slots]
  exact BF.data_last

end Tile.Construction.Select.Select.BF3e



end

-- source: Tile.Construction.Select.BF1oCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF1o

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF1o data is the `BF0o` stock with the BF1o machine tables.** -/
theorem data_eq : data = BF0o.data.withTable BF1o.keyTable BF1o.optTable := id rfl

theorem data_last : ∀ b bp : Bool,
    ((data.slots b bp).getLast?).map Prod.fst = some (pos 31 1 0) := by
  rw [data_eq, Data.withTable_slots]
  exact BF0o.data_last

end Tile.Construction.Select.Select.BF1o



end

-- source: Tile.Construction.Select.BF2oCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF2o

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF2o data is the `BF0o` stock with the BF2o machine tables.** -/
theorem data_eq : data = BF0o.data.withTable BF2o.keyTable BF2o.optTable := id rfl

theorem data_last : ∀ b bp : Bool,
    ((data.slots b bp).getLast?).map Prod.fst = some (pos 31 1 0) := by
  rw [data_eq, Data.withTable_slots]
  exact BF0o.data_last

end Tile.Construction.Select.Select.BF2o



end

-- source: Tile.Construction.Select.BF3oCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF3o

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- **The BF3o data is the `BF0o` stock with the BF3o machine tables.** -/
theorem data_eq : data = BF0o.data.withTable BF3o.keyTable BF3o.optTable := id rfl

theorem data_last : ∀ b bp : Bool,
    ((data.slots b bp).getLast?).map Prod.fst = some (pos 31 1 0) := by
  rw [data_eq, Data.withTable_slots]
  exact BF0o.data_last

end Tile.Construction.Select.Select.BF3o



end

-- source: Tile.Construction.Passes.Out.BtermLiftJCell
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.BtermLiftJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.SelectKeyedRoute (xp xm yp ym zp zm)

theorem mem_dirs (d : Direction 3) : d ∈ dirs := by
  obtain ⟨a, s⟩ := d
  fin_cases a <;> cases s <;> simp [dirs, xp, xm, yp, ym, zp, zm]

end Tile.Construction.Passes.Out.BtermLiftJ



end

-- source: Tile.Construction.Passes.Fup.Restrict
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.Restrict

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Fup.PieceGenerated (tileRows tileSet stockCount TileRow)

theorem fupFamily_eq : fupFamily = Tile.Construction.Family.Family.ofFinset fupRestricted := by
  unfold fupFamily
  rfl

end Tile.Construction.Passes.Fup.Restrict



end

-- source: Tile.Construction.Passes.Fan.OpenFaces
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.OpenFaces

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralReader

open Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.StructuralExcursion

open Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralReturn

open Tile.Construction.Passes.Fan.Driver

/-- The first LU tile can expose a shared source label only on its occupied
back face, and then only in the header state. -/
theorem first_lu_shared_only_back
    (p : Parity) (s : State) (b : Bool)
    (e : Direction 3) (g : Label)
    (hface : ((fanDriver p).first s b).2 e = some g)
    (hshared : SharedStationLabel g) :
    s = .header ∧ e = zm := by
  by_cases he : e = zm
  · subst e
    simp [fanDriver, readerTile, zm, xp] at hface
    subst g
    cases s <;> simp [SharedStationLabel] at hshared ⊢
  · by_cases hx : e = xp
    · subst e
      simp [fanDriver, readerTile, zm, xp] at hface
      subst g
      simp [SharedStationLabel] at hshared
    · simp [fanDriver, readerTile, he, hx] at hface

/-- Across all eight reader roles, the only shared-label occurrence is the
header LU's back face. -/
theorem reader_shared_only_header_lu
    (p : Parity) (s : State) (b : Bool)
    (r : Role) (e : Direction 3) (g : Label)
    (hface : readerTile p s b r e = some g)
    (hshared : SharedStationLabel g) :
    r = .lu ∧ s = .header ∧ e = zm := by
  cases r with
  | lu =>
      have hfirst : ((fanDriver p).first s b).2 e = some g := by
        cases b <;> simpa [fanDriver, readerTile] using hface
      have h := first_lu_shared_only_back p s b e g hfirst hshared
      exact ⟨rfl,h.1,h.2⟩
  | ln =>
      simp [readerTile] at hface; split_ifs
          at hface <;> simp at hface <;> try subst g <;> simp_all [SharedStationLabel]
  | pb =>
      simp [readerTile] at hface; split_ifs
          at hface <;> simp at hface <;> try subst g <;> simp_all [SharedStationLabel]
  | bl =>
      simp [readerTile] at hface; split_ifs
          at hface <;> simp at hface <;> try subst g <;> simp_all [SharedStationLabel]
  | en =>
      simp [readerTile] at hface; split_ifs
          at hface <;> simp at hface <;> try subst g <;> simp_all [SharedStationLabel]
  | branch =>
      simp [readerTile] at hface; split_ifs
          at hface <;> simp at hface <;> try subst g <;> simp_all [SharedStationLabel]
  | branchBack => simp [readerTile] at hface; split_ifs
                      at hface <;> simp at hface <;> try subst g <;> simp_all [SharedStationLabel]
  | branchLow => simp [readerTile] at hface; split_ifs
                  at hface <;> simp at hface <;> try subst g <;> simp_all [SharedStationLabel]

/-- The reader prefix has a unique shared-label occurrence: its first LU
move in the header state, queried from the back. -/
theorem readerPiece_shared_only_first
    (p : Parity) (s : State) (b : Bool)
    (m : PhysicalMove 3 Label) (hm : m ∈ readerPiece p s b)
    (e : Direction 3) (g : Label)
    (hface : m.2 e = some g)
    (hshared : SharedStationLabel g) :
    s = .header ∧ m = (fanDriver p).first s b ∧ e = zm := by
  obtain ⟨r, _, hr⟩ := List.mem_map.mp hm
  have ht : readerTile p s b r e = some g := by
    rw [← congrArg Prod.snd hr] at hface
    exact hface
  obtain ⟨hrlu, hs, he⟩ := reader_shared_only_header_lu p s b r e g ht hshared
  subst r
  refine ⟨hs, ?_, he⟩
  rw [← hr]
  cases b <;> rfl

/-- The source FAN transition never returns to the header control state. -/
theorem nextState_ne_header (s : State) (b : Bool) :
    nextState s b ≠ .header := by
  cases s <;> cases b <;>
    simp [nextState, step] <;>
    split_ifs <;> simp_all

theorem guideTile_private
    (p : Parity) (s : State) (i : Fin 63)
    (e : Direction 3) (g : Label)
    (hface : guideTile p s i e = some g) : FanStationPrivate g := by
  intro hs
  simp [guideTile] at hface
  split_ifs at hface <;> try simp at hface <;> try subst g <;>
    simp_all [SharedStationLabel]

theorem excursionTile_private
    (p : Parity) (s : State) (b : Bool)
    (i : Fin (excursionPoints (output s b)).length)
    (e : Direction 3) (g : Label)
    (hface : excursionTile p s b i e = some g) : FanStationPrivate g := by
  intro hs
  simp [excursionTile] at hface
  split_ifs at hface <;> simp at hface <;> try subst g <;>
    simp_all [SharedStationLabel]

theorem forkTile_private
    (p : Parity) (s : State) (b : Bool)
    (e : Direction 3) (g : Label)
    (hface : forkTile p s b e = some g) : FanStationPrivate g := by
  intro hs
  simp [forkTile] at hface
  split_ifs at hface <;> simp at hface <;> try subst g <;>
    simp_all [SharedStationLabel, nextState_ne_header]

theorem guidePiece_private
    (p : Parity) (s : State) (m : PhysicalMove 3 Label)
    (hm : m ∈ guidePiece p s)
    (e : Direction 3) (g : Label)
    (hface : m.2 e = some g) : FanStationPrivate g := by
  obtain ⟨i, _, hi⟩ := List.mem_map.mp hm
  have ht : guideTile p s i e = some g := by
    rw [← congrArg Prod.snd hi] at hface
    exact hface
  exact guideTile_private p s i e g ht

theorem excursionPiece_private
    (p : Parity) (s : State) (b : Bool) (m : PhysicalMove 3 Label)
    (hm : m ∈ excursionPiece p s b)
    (e : Direction 3) (g : Label)
    (hface : m.2 e = some g) : FanStationPrivate g := by
  obtain ⟨i, _, hi⟩ := List.mem_map.mp hm
  have ht : excursionTile p s b i e = some g := by
    rw [← congrArg Prod.snd hi] at hface
    exact hface
  exact excursionTile_private p s b i e g ht

theorem tile2_private (d₁ d₂ : Direction 3) (g₁ g₂ : Label)
    (h₁ : FanStationPrivate g₁) (h₂ : FanStationPrivate g₂) :
    PrivateTile (tile2 d₁ g₁ d₂ g₂) := by
  intro e g hface
  simp [tile2] at hface
  split_ifs at hface <;> simp at hface <;> try subst g <;>
    assumption

theorem startTile_private (p : Parity) (s : State) (b : Bool) :
    PrivateTile (startTile p s b) := by
  cases p <;> exact tile2_private _ _ _ _ (by simp [FanStationPrivate, SharedStationLabel])
    (by simp [FanStationPrivate, SharedStationLabel])

theorem startSecondTile_private (p : Parity) (s : State) (b : Bool) :
    PrivateTile (startSecondTile p s b) := by
  exact tile2_private _ _ _ _ (by simp [FanStationPrivate, SharedStationLabel])
    (by simp [FanStationPrivate, SharedStationLabel])

theorem bridgeStartTile_private (p : Parity) (s : State) (b : Bool) :
    PrivateTile (bridgeStartTile p s b) := by
  exact tile2_private _ _ _ _ (by simp [FanStationPrivate, SharedStationLabel])
    (by simp [FanStationPrivate, SharedStationLabel])

theorem northCornerTile_private (p : Parity) (s : State) (b : Bool) :
    PrivateTile (northCornerTile p s b) := by
  exact tile2_private _ _ _ _ (by simp [FanStationPrivate, SharedStationLabel])
    (by simp [FanStationPrivate, SharedStationLabel])

theorem northRunTile_private (p : Parity) (s : State) (b : Bool)
    (i : Fin (northRunCount b (output s b).1)) :
    PrivateTile (northRunTile p s b i) := by
  exact tile2_private _ _ _ _ (by simp [FanStationPrivate, SharedStationLabel])
    (by simp [FanStationPrivate, SharedStationLabel])

theorem evenTerminal_private (p : Parity) (s : State) (b : Bool) :
    ∀ m ∈ evenTerminal p s b, PrivateTile m.2 := by
  intro m hm
  simp only [evenTerminal, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  all_goals apply tile2_private <;> simp [FanStationPrivate, SharedStationLabel]

theorem oddTerminal_private (p : Parity) (s : State) (b : Bool) :
    ∀ m ∈ oddTerminal p s b, PrivateTile m.2 := by
  intro m hm
  simp only [oddTerminal, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals apply tile2_private <;> simp [FanStationPrivate, SharedStationLabel]

theorem rawStorePiece_private (p : Parity) (s : State) (b : Bool) :
    ∀ m ∈ rawStorePiece p s b, PrivateTile m.2 := by
  cases p
  · simp [rawStorePiece, startTile_private, bridgeStartTile_private,
      northCornerTile_private]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact northRunTile_private false s b i
    · exact evenTerminal_private false s b (a, t) h
  · simp [rawStorePiece, startTile_private, startSecondTile_private,
      bridgeStartTile_private, northCornerTile_private]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact northRunTile_private true s b i
    · exact oddTerminal_private true s b (a, t) h

theorem storeBridge_private (p : Parity) (s : State) (b : Bool) :
    PrivateTile (storeBridge p s b).2 := by
  exact tile2_private _ _ _ _
    (by simp [FanStationPrivate, SharedStationLabel])
    (by simp [FanStationPrivate, SharedStationLabel])

theorem changedStoreTile_private (p : Parity) (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (ht : PrivateTile t) : PrivateTile (changedStoreTile p s b q t) := by
  intro e g hface
  simp only [changedStoreTile] at hface
  split_ifs at hface <;> try simp at hface <;> try subst g <;>
    try simp [FanStationPrivate, SharedStationLabel]
  exact ht e g hface

theorem nativeStorePiece_private (p : Parity) (s : State) (b : Bool)
    (m : PhysicalMove 3 Label) (hm : m ∈ nativeStorePiece p s b)
    (e : Direction 3) (g : Label) (hface : m.2 e = some g) :
    FanStationPrivate g := by
  simp only [nativeStorePiece] at hm
  obtain ⟨⟨q, t⟩, hraw, hpart⟩ := List.mem_flatMap.mp hm
  have ht : PrivateTile t := rawStorePiece_private p s b (q, t) hraw
  by_cases hbridge : q = pos (storeX p) (sourceStoreY (output s b).1) 2
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · exact storeBridge_private p s b e g hface
    · have hf : changedStoreTile p s b q t e = some g := by
        simpa only [hbridge] using hface
      exact changedStoreTile_private p s b q t ht e g hf
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl
    exact changedStoreTile_private p s b q t ht e g hface

theorem returnTile_private (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (output s b).1).length) :
    PrivateTile (returnTile p s b i) := by
  intro e g hface
  simp [returnTile] at hface
  split_ifs at hface <;> try simp at hface <;> try subst g <;>
    simp_all [FanStationPrivate, SharedStationLabel]

theorem changedReturnTile_private (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (output s b).1).length) :
    PrivateTile (changedReturnTile p s b i) := by
  intro e g hface
  simp only [changedReturnTile] at hface
  split_ifs at hface <;> try simp at hface <;> try subst g <;>
    try simp [FanStationPrivate, SharedStationLabel]
  exact returnTile_private p s b i e g hface

theorem returnBridge_private (p : Parity) (s : State) (b : Bool) :
    PrivateTile (returnBridge p s b).2 := by
  exact tile2_private _ _ _ _
    (by simp [FanStationPrivate, SharedStationLabel])
    (by simp [FanStationPrivate, SharedStationLabel])

theorem nativeReturnPath_private (p : Parity) (s : State) (b : Bool) :
    ∀ m ∈ nativeReturnPath p s b, PrivateTile m.2 := by
  intro m hm
  simp only [nativeReturnPath] at hm
  obtain ⟨i, _, hpart⟩ := List.mem_flatMap.mp hm
  by_cases hcross : crossesDown p (output s b).1 i = true
  · simp only [hcross, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · exact changedReturnTile_private p s b i
    · exact returnBridge_private p s b
  · simp [hcross] at hpart
    rcases hpart with rfl
    exact changedReturnTile_private p s b i

theorem next_lo_private (p : Parity) (s : State) (b : Bool)
    (level : Nat) :
    FanStationPrivate (.north (.lo p (nextState s b) level)) := by
  intro hs
  have hn := nextState_ne_header s b
  cases hq : nextState s b <;>
    simp [SharedStationLabel, hq] at hs <;>
    exact hn hq

theorem evenLoTail_private (p : Parity) (s : State) (b : Bool) :
    ∀ m ∈ evenLoTail p s b, PrivateTile m.2 := by
  intro m hm
  simp only [evenLoTail, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  all_goals exact tile2_private _ _ _ _ (next_lo_private p s b _) (next_lo_private p s b _)

theorem oddLoTail_private (p : Parity) (s : State) (b : Bool) :
    ∀ m ∈ oddLoTail p s b, PrivateTile m.2 := by
  intro m hm
  simp only [oddLoTail, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl
  exact tile2_private _ _ _ _
    (next_lo_private p s b _) (next_lo_private p s b _)

theorem changedLoTile_private (p : Parity) (s : State) (b : Bool)
    (q : Position 3) (t : PhysicalTile 3 Label)
    (ht : PrivateTile t) : PrivateTile (changedLoTile p s b q t) := by
  intro e g hface
  simp only [changedLoTile] at hface
  split_ifs at hface <;> try simp at hface <;> try subst g <;>
    try simp [FanStationPrivate, SharedStationLabel]
  exact ht e g hface

theorem nativeReturnPiece_private (p : Parity) (s : State) (b : Bool)
    (m : PhysicalMove 3 Label) (hm : m ∈ nativeReturnPiece p s b)
    (e : Direction 3) (g : Label) (hface : m.2 e = some g) :
    FanStationPrivate g := by
  simp only [nativeReturnPiece, List.mem_append] at hm
  rcases hm with hpath | htail
  · exact nativeReturnPath_private p s b m hpath e g hface
  · obtain ⟨⟨q, t⟩, hraw, rfl⟩ := List.mem_map.mp htail
    have ht : PrivateTile t := by
      cases p
      · exact evenLoTail_private false s b (q, t) (by simpa using hraw)
      · exact oddLoTail_private true s b (q, t) (by simpa using hraw)
    exact changedLoTile_private p s b q t ht e g hface

/-- Every nonblank source station face is FAN-private, except the header LU
back face carrying the shared FUP entry label. -/
theorem station_face_private_or_entry
    (p : Parity) (s : State) (b : Bool)
    (m : PhysicalMove 3 Label) (hm : m ∈ stationPiece p s b)
    (e : Direction 3) (g : Label) (hface : m.2 e = some g) :
    FanStationPrivate g ∨
      (s = .header ∧ m = (fanDriver p).first s b ∧ e = zm ∧
        g = .north (.lo p .header 3)) := by
  unfold stationPiece at hm
  rcases List.mem_append.mp hm with hfront | hfork
  · rcases List.mem_append.mp hfront with hnative | hguide
    · unfold nativeStationPiece at hnative
      rcases List.mem_append.mp hnative with hfront | hreturn
      · rcases List.mem_append.mp hfront with hfront | hexcursion
        · rcases List.mem_append.mp hfront with hreader | hstore
          · by_cases hp : FanStationPrivate g
            · exact Or.inl hp
            · have hs : SharedStationLabel g := not_not.mp hp
              obtain ⟨hstate, hfirst, hback⟩ :=
                readerPiece_shared_only_first p s b m hreader e g hface hs
              right
              refine ⟨hstate, hfirst, hback, ?_⟩
              rw [hfirst, hstate, hback] at hface
              simpa [fanDriver, readerTile, zm, xp] using hface.symm
          · exact Or.inl (nativeStorePiece_private p s b m hstore e g hface)
        · exact Or.inl (excursionPiece_private p s b m hexcursion e g hface)
      · exact Or.inl (nativeReturnPiece_private p s b m hreturn e g hface)
    · exact Or.inl (guidePiece_private p (nextState s b) m hguide e g hface)
  · have hm' : m = (pos 31 1 0, forkTile p s b) :=
      List.mem_singleton.mp hfork
    subst m
    exact Or.inl (forkTile_private p s b e g hface)

end Tile.Construction.Passes.Fan.OpenFaces



end

-- source: Tile.Construction.Passes.Fan.ReleaseExclusion
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.ReleaseExclusion

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralReader

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.StructuralExcursion

open Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralReturn

open Tile.Construction.Passes.Fan.Station

theorem noRoute_tile2 (d₁ d₂ : Direction 3) (g₁ g₂ : Label)
    (h₁ : ∀ q w, g₁ ≠ .route q w) (h₂ : ∀ q w, g₂ ≠ .route q w) :
    NoRoute (tile2 d₁ g₁ d₂ g₂) := by
  intro e q w
  simp only [tile2]
  split_ifs <;> cases q <;> simp_all

theorem noRoute_readerTile (p : Parity) (s : State) (b : Bool)
    (r : Role) : NoRoute (readerTile p s b r) := by
  intro e q w
  cases r <;> simp [readerTile] <;> split_ifs <;> simp_all

theorem noRoute_guideTile (p : Parity) (s : State) (i : Fin 63) :
    NoRoute (guideTile p s i) := by
  intro e q w
  simp only [guideTile]
  split_ifs <;> simp_all

theorem noRoute_excursionTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (excursionPoints (output s b)).length) :
    NoRoute (excursionTile p s b i) := by
  intro e q w
  simp only [excursionTile]
  split_ifs <;> simp_all

theorem noRoute_readerPiece (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ readerPiece p s b) : NoRoute x.2 := by
  obtain ⟨r, _, hr⟩ := List.mem_map.mp hx
  rw [← hr]
  exact noRoute_readerTile p s b r

theorem noRoute_guidePiece (p : Parity) (s : State)
    (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ guidePiece p s) : NoRoute x.2 := by
  obtain ⟨i, _, hi⟩ := List.mem_map.mp hx
  rw [← hi]
  exact noRoute_guideTile p s i

theorem noRoute_excursionPiece (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ excursionPiece p s b) : NoRoute x.2 := by
  obtain ⟨i, _, hi⟩ := List.mem_map.mp hx
  rw [← hi]
  exact noRoute_excursionTile p s b i

theorem noRoute_north_tile2 (d₁ d₂ : Direction 3)
    (g₁ g₂ : NorthPort) :
    NoRoute (tile2 d₁ (.north g₁) d₂ (.north g₂)) := by
  apply noRoute_tile2
  · intro q w; simp
  · intro q w; simp

theorem noRoute_startTile (p : Parity) (s : State) (b : Bool) :
    NoRoute (startTile p s b) := by
  cases p <;> exact noRoute_north_tile2 _ _ _ _

theorem noRoute_startSecondTile (p : Parity) (s : State) (b : Bool) :
    NoRoute (startSecondTile p s b) := by
  exact noRoute_north_tile2 _ _ _ _

theorem noRoute_bridgeStartTile (p : Parity) (s : State) (b : Bool) :
    NoRoute (bridgeStartTile p s b) := by
  exact noRoute_north_tile2 _ _ _ _

theorem noRoute_northCornerTile (p : Parity) (s : State) (b : Bool) :
    NoRoute (northCornerTile p s b) := by
  exact noRoute_north_tile2 _ _ _ _

theorem noRoute_northRunTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (northRunCount b (output s b).1)) :
    NoRoute (northRunTile p s b i) := by
  exact noRoute_north_tile2 _ _ _ _

theorem noRoute_evenTerminal (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ evenTerminal p s b, NoRoute x.2 := by
  intro x hx
  simp only [evenTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  all_goals exact noRoute_north_tile2 _ _ _ _

theorem noRoute_oddTerminal (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ oddTerminal p s b, NoRoute x.2 := by
  intro x hx
  simp only [oddTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact noRoute_north_tile2 _ _ _ _

theorem noRoute_rawStorePiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ rawStorePiece p s b, NoRoute x.2 := by
  cases p
  · simp [rawStorePiece, noRoute_startTile, noRoute_bridgeStartTile,
      noRoute_northCornerTile]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact noRoute_northRunTile false s b i
    · exact noRoute_evenTerminal false s b (a, t) h
  · simp [rawStorePiece, noRoute_startTile, noRoute_startSecondTile,
      noRoute_bridgeStartTile, noRoute_northCornerTile]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact noRoute_northRunTile true s b i
    · exact noRoute_oddTerminal true s b (a, t) h

theorem noRoute_returnTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (output s b).1).length) :
    NoRoute (returnTile p s b i) := by
  intro e q w
  simp only [returnTile]
  split_ifs <;> simp

theorem noRoute_changedStoreTile (p : Parity) (s : State)
    (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (ht : NoRoute t) :
    NoRoute (changedStoreTile p s b q t) := by
  intro e r w
  simp only [changedStoreTile]
  split_ifs <;> try simp
  exact ht e r w

/-- Every actual native store-path tile, including its inserted north17 bridge
and FAN excursion patch, excludes the west-corridor label on every face. This
feeds the station part of the global launch receiver classification. -/
theorem noRoute_nativeStorePiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeStorePiece p s b, NoRoute x.2 := by
  intro x hx
  simp only [nativeStorePiece] at hx
  obtain ⟨⟨q, t⟩, hraw, hpart⟩ := List.mem_flatMap.mp hx
  have ht : NoRoute t := noRoute_rawStorePiece p s b (q, t) hraw
  by_cases hbridge : q = pos (storeX p) (sourceStoreY (output s b).1) 2
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · exact noRoute_north_tile2 _ _ _ _
    · simpa only [hbridge] using noRoute_changedStoreTile p s b q t ht
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl
    exact noRoute_changedStoreTile p s b q t ht

theorem noRoute_changedReturnTile (p : Parity) (s : State)
    (b : Bool) (i : Fin (returnPoints p (output s b).1).length) :
    NoRoute (changedReturnTile p s b i) := by
  intro e q w
  simp only [changedReturnTile]
  split_ifs <;> try simp
  exact noRoute_returnTile p s b i e q w

theorem noRoute_changedLoTile (p : Parity) (s : State)
    (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (ht : NoRoute t) :
    NoRoute (changedLoTile p s b q t) := by
  intro e r w
  simp only [changedLoTile]
  split_ifs <;> try simp
  exact ht e r w

theorem noRoute_evenLoTail (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ evenLoTail p s b, NoRoute x.2 := by
  intro x hx
  simp only [evenLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  all_goals exact noRoute_north_tile2 _ _ _ _

theorem noRoute_oddLoTail (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ oddLoTail p s b, NoRoute x.2 := by
  intro x hx
  simp only [oddLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact noRoute_north_tile2 _ _ _ _

/-- Every actual native return-path tile, including its second north17 bridge
and patched RA face, excludes the west-corridor label on every face. -/
theorem noRoute_nativeReturnPath (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeReturnPath p s b, NoRoute x.2 := by
  intro x hx
  simp only [nativeReturnPath] at hx
  obtain ⟨i, _, hpart⟩ := List.mem_flatMap.mp hx
  by_cases hcross : crossesDown p (output s b).1 i = true
  · simp only [hcross, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · exact noRoute_changedReturnTile p s b i
    · exact noRoute_north_tile2 _ _ _ _
  · simp [hcross] at hpart
    rcases hpart with rfl
    exact noRoute_changedReturnTile p s b i

/-- The complete native return piece adds the successor LO tail and guide
handoff; all its actual tiles exclude west-corridor on every face. -/
theorem noRoute_nativeReturnPiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeReturnPiece p s b, NoRoute x.2 := by
  intro x hx
  simp only [nativeReturnPiece, List.mem_append] at hx
  rcases hx with hpath | htail
  · exact noRoute_nativeReturnPath p s b x hpath
  · obtain ⟨⟨q, t⟩, hraw, rfl⟩ := List.mem_map.mp htail
    have ht : NoRoute t := by
      cases p
      · exact noRoute_evenLoTail false s b (q, t) (by simpa using hraw)
      · exact noRoute_oddLoTail true s b (q, t) (by simpa using hraw)
    exact noRoute_changedLoTile p s b q t ht

theorem noRoute_forkTile (p : Parity) (s : State) (b : Bool) :
    NoRoute (forkTile p s b) := by
  intro e q w
  simp only [forkTile]
  split_ifs <;> cases q <;> simp_all

theorem noRoute_nativeStationPiece (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ nativeStationPiece p s b) : NoRoute x.2 := by
  unfold nativeStationPiece at hx
  rcases List.mem_append.mp hx with hfront | hreturn
  rcases List.mem_append.mp hfront with hpair | hexcursion
  rcases List.mem_append.mp hpair with hreader | hstore
  · exact noRoute_readerPiece p s b x hreader
  · exact noRoute_nativeStorePiece p s b x hstore
  · exact noRoute_excursionPiece p s b x hexcursion
  · exact noRoute_nativeReturnPiece p s b x hreturn

theorem noRoute_stationPiece (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ stationPiece p s b) : NoRoute x.2 := by
  unfold stationPiece at hx
  rcases List.mem_append.mp hx with hfront | hfork
  rcases List.mem_append.mp hfront with hnative | hguide
  · exact noRoute_nativeStationPiece p s b x hnative
  · exact noRoute_guidePiece p (nextState s b) x hguide
  · simp only [List.mem_singleton] at hfork
    subst x
    exact noRoute_forkTile p s b

theorem stationFamily_noRoute (e : Direction 3) (q : Parity) (w : RoutePort)
    (t : PhysicalTile 3 Label) (ht : t ∈ stationFamily.stock) :
    t e ≠ some (.route q w) := by
  obtain ⟨i, hi⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  change stationTile i = t at hi
  have hmem :
      (stationPiece i.1.1 i.1.2.1 i.1.2.2)[i.2.val]'i.2.isLt ∈
        stationPiece i.1.1 i.1.2.1 i.1.2.2 :=
    List.getElem_mem i.2.isLt
  have hno := noRoute_stationPiece i.1.1 i.1.2.1 i.1.2.2
    ((stationPiece i.1.1 i.1.2.1 i.1.2.2)[i.2.val]'i.2.isLt) hmem
  rw [← hi]
  exact hno e q w

end Tile.Construction.Passes.Fan.ReleaseExclusion



end

-- source: Tile.Construction.Passes.Fan.NoGateWire
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.NoGateWire

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralReader

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.StructuralExcursion

open Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralReturn

open Tile.Construction.Passes.Fan.Station

theorem noGateWire_tile2 (d₁ d₂ : Direction 3) (g₁ g₂ : Label)
    (h₁ : ∀ q w, g₁ ≠ .gateWire q w) (h₂ : ∀ q w, g₂ ≠ .gateWire q w) :
    NoGateWire (tile2 d₁ g₁ d₂ g₂) := by
  intro e q w
  simp only [tile2]
  split_ifs <;> cases q <;> simp_all

theorem noGateWire_readerTile (p : Parity) (s : State) (b : Bool)
    (r : Role) : NoGateWire (readerTile p s b r) := by
  intro e q w
  cases r <;> simp [readerTile] <;> split_ifs <;> simp_all

theorem noGateWire_guideTile (p : Parity) (s : State) (i : Fin 63) :
    NoGateWire (guideTile p s i) := by
  intro e q w
  simp only [guideTile]
  split_ifs <;> simp_all

theorem noGateWire_excursionTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (excursionPoints (output s b)).length) :
    NoGateWire (excursionTile p s b i) := by
  intro e q w
  simp only [excursionTile]
  split_ifs <;> simp_all

theorem noGateWire_readerPiece (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ readerPiece p s b) : NoGateWire x.2 := by
  obtain ⟨r, _, hr⟩ := List.mem_map.mp hx
  rw [← hr]
  exact noGateWire_readerTile p s b r

theorem noGateWire_guidePiece (p : Parity) (s : State)
    (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ guidePiece p s) : NoGateWire x.2 := by
  obtain ⟨i, _, hi⟩ := List.mem_map.mp hx
  rw [← hi]
  exact noGateWire_guideTile p s i

theorem noGateWire_excursionPiece (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ excursionPiece p s b) : NoGateWire x.2 := by
  obtain ⟨i, _, hi⟩ := List.mem_map.mp hx
  rw [← hi]
  exact noGateWire_excursionTile p s b i

theorem noGateWire_north_tile2 (d₁ d₂ : Direction 3)
    (g₁ g₂ : NorthPort) :
    NoGateWire (tile2 d₁ (.north g₁) d₂ (.north g₂)) := by
  apply noGateWire_tile2
  · intro q w; simp
  · intro q w; simp

theorem noGateWire_startTile (p : Parity) (s : State) (b : Bool) :
    NoGateWire (startTile p s b) := by
  cases p <;> exact noGateWire_north_tile2 _ _ _ _

theorem noGateWire_startSecondTile (p : Parity) (s : State) (b : Bool) :
    NoGateWire (startSecondTile p s b) := by
  exact noGateWire_north_tile2 _ _ _ _

theorem noGateWire_bridgeStartTile (p : Parity) (s : State) (b : Bool) :
    NoGateWire (bridgeStartTile p s b) := by
  exact noGateWire_north_tile2 _ _ _ _

theorem noGateWire_northCornerTile (p : Parity) (s : State) (b : Bool) :
    NoGateWire (northCornerTile p s b) := by
  exact noGateWire_north_tile2 _ _ _ _

theorem noGateWire_northRunTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (northRunCount b (output s b).1)) :
    NoGateWire (northRunTile p s b i) := by
  exact noGateWire_north_tile2 _ _ _ _

theorem noGateWire_evenTerminal (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ evenTerminal p s b, NoGateWire x.2 := by
  intro x hx
  simp only [evenTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  all_goals exact noGateWire_north_tile2 _ _ _ _

theorem noGateWire_oddTerminal (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ oddTerminal p s b, NoGateWire x.2 := by
  intro x hx
  simp only [oddTerminal, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact noGateWire_north_tile2 _ _ _ _

theorem noGateWire_rawStorePiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ rawStorePiece p s b, NoGateWire x.2 := by
  cases p
  · simp [rawStorePiece, noGateWire_startTile, noGateWire_bridgeStartTile,
      noGateWire_northCornerTile]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact noGateWire_northRunTile false s b i
    · exact noGateWire_evenTerminal false s b (a, t) h
  · simp [rawStorePiece, noGateWire_startTile, noGateWire_startSecondTile,
      noGateWire_bridgeStartTile, noGateWire_northCornerTile]
    intro a t h
    rcases h with ⟨i, _, rfl⟩ | h
    · exact noGateWire_northRunTile true s b i
    · exact noGateWire_oddTerminal true s b (a, t) h

theorem noGateWire_returnTile (p : Parity) (s : State) (b : Bool)
    (i : Fin (returnPoints p (output s b).1).length) :
    NoGateWire (returnTile p s b i) := by
  intro e q w
  simp only [returnTile]
  split_ifs <;> simp

theorem noGateWire_changedStoreTile (p : Parity) (s : State)
    (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (ht : NoGateWire t) :
    NoGateWire (changedStoreTile p s b q t) := by
  intro e r w
  simp only [changedStoreTile]
  split_ifs <;> try simp
  exact ht e r w

/-- Every actual native store-path tile, including its inserted north17 bridge
and FAN excursion patch, excludes the west-corridor label on every face. This
feeds the station part of the global launch receiver classification. -/
theorem noGateWire_nativeStorePiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeStorePiece p s b, NoGateWire x.2 := by
  intro x hx
  simp only [nativeStorePiece] at hx
  obtain ⟨⟨q, t⟩, hraw, hpart⟩ := List.mem_flatMap.mp hx
  have ht : NoGateWire t := noGateWire_rawStorePiece p s b (q, t) hraw
  by_cases hbridge : q = pos (storeX p) (sourceStoreY (output s b).1) 2
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · exact noGateWire_north_tile2 _ _ _ _
    · simpa only [hbridge] using noGateWire_changedStoreTile p s b q t ht
  · simp only [hbridge, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl
    exact noGateWire_changedStoreTile p s b q t ht

theorem noGateWire_changedReturnTile (p : Parity) (s : State)
    (b : Bool) (i : Fin (returnPoints p (output s b).1).length) :
    NoGateWire (changedReturnTile p s b i) := by
  intro e q w
  simp only [changedReturnTile]
  split_ifs <;> try simp
  exact noGateWire_returnTile p s b i e q w

theorem noGateWire_changedLoTile (p : Parity) (s : State)
    (b : Bool) (q : Position 3) (t : PhysicalTile 3 Label)
    (ht : NoGateWire t) :
    NoGateWire (changedLoTile p s b q t) := by
  intro e r w
  simp only [changedLoTile]
  split_ifs <;> try simp
  exact ht e r w

theorem noGateWire_evenLoTail (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ evenLoTail p s b, NoGateWire x.2 := by
  intro x hx
  simp only [evenLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  all_goals exact noGateWire_north_tile2 _ _ _ _

theorem noGateWire_oddLoTail (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ oddLoTail p s b, NoGateWire x.2 := by
  intro x hx
  simp only [oddLoTail, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl
  exact noGateWire_north_tile2 _ _ _ _

/-- Every actual native return-path tile, including its second north17 bridge
and patched RA face, excludes the west-corridor label on every face. -/
theorem noGateWire_nativeReturnPath (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeReturnPath p s b, NoGateWire x.2 := by
  intro x hx
  simp only [nativeReturnPath] at hx
  obtain ⟨i, _, hpart⟩ := List.mem_flatMap.mp hx
  by_cases hcross : crossesDown p (output s b).1 i = true
  · simp only [hcross, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hpart
    rcases hpart with rfl | rfl
    · exact noGateWire_changedReturnTile p s b i
    · exact noGateWire_north_tile2 _ _ _ _
  · simp [hcross] at hpart
    rcases hpart with rfl
    exact noGateWire_changedReturnTile p s b i

/-- The complete native return piece adds the successor LO tail and guide
handoff; all its actual tiles exclude west-corridor on every face. -/
theorem noGateWire_nativeReturnPiece (p : Parity) (s : State) (b : Bool) :
    ∀ x ∈ nativeReturnPiece p s b, NoGateWire x.2 := by
  intro x hx
  simp only [nativeReturnPiece, List.mem_append] at hx
  rcases hx with hpath | htail
  · exact noGateWire_nativeReturnPath p s b x hpath
  · obtain ⟨⟨q, t⟩, hraw, rfl⟩ := List.mem_map.mp htail
    have ht : NoGateWire t := by
      cases p
      · exact noGateWire_evenLoTail false s b (q, t) (by simpa using hraw)
      · exact noGateWire_oddLoTail true s b (q, t) (by simpa using hraw)
    exact noGateWire_changedLoTile p s b q t ht

theorem noGateWire_forkTile (p : Parity) (s : State) (b : Bool) :
    NoGateWire (forkTile p s b) := by
  intro e q w
  simp only [forkTile]
  split_ifs <;> cases q <;> simp_all

theorem noGateWire_nativeStationPiece (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ nativeStationPiece p s b) : NoGateWire x.2 := by
  unfold nativeStationPiece at hx
  rcases List.mem_append.mp hx with hfront | hreturn
  rcases List.mem_append.mp hfront with hpair | hexcursion
  rcases List.mem_append.mp hpair with hreader | hstore
  · exact noGateWire_readerPiece p s b x hreader
  · exact noGateWire_nativeStorePiece p s b x hstore
  · exact noGateWire_excursionPiece p s b x hexcursion
  · exact noGateWire_nativeReturnPiece p s b x hreturn

theorem noGateWire_stationPiece (p : Parity) (s : State) (b : Bool)
    (x : Position 3 × PhysicalTile 3 Label)
    (hx : x ∈ stationPiece p s b) : NoGateWire x.2 := by
  unfold stationPiece at hx
  rcases List.mem_append.mp hx with hfront | hfork
  rcases List.mem_append.mp hfront with hnative | hguide
  · exact noGateWire_nativeStationPiece p s b x hnative
  · exact noGateWire_guidePiece p (nextState s b) x hguide
  · simp only [List.mem_singleton] at hfork
    subst x
    exact noGateWire_forkTile p s b

theorem stationFamily_noGateWire (e : Direction 3) (q : Parity) (w : Bay)
    (t : PhysicalTile 3 Label) (ht : t ∈ stationFamily.stock) :
    t e ≠ some (.gateWire q w) := by
  obtain ⟨i, hi⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
  change stationTile i = t at hi
  have hmem :
      (stationPiece i.1.1 i.1.2.1 i.1.2.2)[i.2.val]'i.2.isLt ∈
        stationPiece i.1.1 i.1.2.1 i.1.2.2 :=
    List.getElem_mem i.2.isLt
  have hno := noGateWire_stationPiece i.1.1 i.1.2.1 i.1.2.2
    ((stationPiece i.1.1 i.1.2.1 i.1.2.2)[i.2.val]'i.2.isLt) hmem
  rw [← hi]
  exact hno e q w

end Tile.Construction.Passes.Fan.NoGateWire



end

-- source: Tile.Construction.Intake.DeliveryLinkTypes
section

set_option autoImplicit false

namespace Tile.Construction.Intake.DeliveryLinks

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame)

theorem place_step (f : NativeFrame) (p : Position 3) (e : Direction 3) :
    f.place (Position.translate e.step p) =
      Position.translate (Tile.Construction.Family.OwnedFrame.turnJ f.turn e).step (f.place p) := by
  unfold NativeFrame.place
  rw [QuarterTurn.rotate_step]
  show f.origin + ((QuarterTurn.rotateDirection _ e).step + _) =
    (QuarterTurn.rotateDirection _ e).step + (f.origin + _)
  exact add_left_comm _ _ _

end Tile.Construction.Intake.DeliveryLinks



end

-- source: Tile.Construction.Passes.Fup.Links
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.Links

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Intake.DeliveryLinks (Move SLink Serial)

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame StringMove stationOrigin columnOrigin)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root SourcePiece fupTile fupMoves)

open Tile.Construction.Passes.Fup.PieceGenerated (Entry Cell cellPos decodeEntry inventoryTileAt rawRouteCheck)

theorem cbpFrameIndex_eq_outerFrame (side : Fin 4) :
    Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side =
        Tile.Construction.Passes.Fup.String.outerFrame side := by
  fin_cases side <;> rfl

section Root

variable (root : Root)

end Root

end Tile.Construction.Passes.Fup.Links



end

-- source: Tile.Construction.Passes.Fan.HeadBays
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.HeadBays

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

theorem bay_source_point (k : Bay) :
    point (headPoints (-1)) (bayForkIndex k) =
      (-1, 18, -(1 + 21 * (k.val : Int))) ∧
    forkBay (-1) (point (headPoints (-1)) (bayForkIndex k)) = some k := by
  fin_cases k <;> decide +kernel

end Tile.Construction.Passes.Fan.HeadBays



end

-- source: Tile.Construction.Passes.Fan.HeadPolyline
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.HeadPolyline

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

open Tile.Construction.Prefix.PolylineAdjacency

theorem axisSegment_eq (a b : Pt) :
    axisSegment a b = Tile.Construction.Prefix.Guide.axisSegment a b := rfl

theorem toward_eq (a b : Pt) :
    toward a b = Tile.Construction.Prefix.NativeReturn.toward a b := rfl

theorem polyline_eq (xs : List Pt) :
    polyline xs = Tile.Construction.Prefix.Guide.polyline xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b rest =>
      simp only [polyline, Tile.Construction.Prefix.Guide.polyline,
        axisSegment_eq, ih]

theorem q6_polyline_flatMap (xs : List Pt) :
    Tile.Construction.Prefix.Guide.polyline xs =
      match xs with
      | [] => []
      | a :: _ => a :: (xs.zip xs.tail).flatMap
          (fun ab => Tile.Construction.Prefix.Guide.axisSegment ab.1 ab.2) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b rest =>
      simp only [Tile.Construction.Prefix.Guide.polyline, ih]
      simp

/-- Adjoining waypoint pairs meet and each source axis segment has a first
step. This finite check ranges over the twenty source corner pairs. -/
theorem head_goodSegments : GoodSegments headSegments := by decide

theorem head_flatMap_head :
    (headSegments.flatMap (fun ab =>
      Tile.Construction.Prefix.Guide.axisSegment ab.1 ab.2)).head? =
      some ((-2,8,6) : Pt) := by decide

theorem head_first_link :
    Link ((-1,8,6) : Pt) ((-2,8,6) : Pt) := by decide

/-- The source waypoint expansion, with each segment excluding its starting
corner and including its endpoint. -/
theorem headPoints_eq_segments :
    headPoints (-1) = [((-1,8,6) : Pt)] ++
      headSegments.flatMap (fun ab =>
        Tile.Construction.Prefix.Guide.axisSegment ab.1 ab.2) := by
  rw [headPoints]
  change polyline headCorners = _
  rw [polyline_eq, q6_polyline_flatMap]
  rfl

/-- Every consecutive pair of the complete head polyline is adjacent, via
source waypoint composition rather than a full-index cell calculation. -/
theorem head_chain : Chain (headPoints (-1)) := by
  let ys := headSegments.flatMap (fun ab =>
    Tile.Construction.Prefix.Guide.axisSegment ab.1 ab.2)
  have hys : Chain ys := flatMap_axisSegment_chain _ head_goodSegments
  have hjoin : ∀ q r, ([((-1,8,6) : Pt)] : List Pt).getLast? = some q →
      ys.head? = some r → Link q r := by
    intro q r hq hr
    have hq' : q = ((-1,8,6) : Pt) := by simpa using hq.symm
    have hr' : r = ((-2,8,6) : Pt) := by
      rw [show ys.head? = some ((-2,8,6) : Pt) from head_flatMap_head] at hr
      exact Option.some.inj hr.symm
    subst q
    subst r
    exact head_first_link
  have hc := chain_append [((-1,8,6) : Pt)] ys (by trivial) hys hjoin
  simpa only [headPoints_eq_segments] using hc

/-- Every waypoint segment is monotone in one coordinate, so it does not
repeat one of its own source cells. -/
theorem head_segment_nodup :
    ∀ ab ∈ headSegments,
      (Tile.Construction.Prefix.Guide.axisSegment ab.1 ab.2).Nodup := by
  decide

/-- Distinct source waypoint segments have disjoint half-open cell ranges.
This is a check of the thirty source waypoint pairs, not the full head list. -/
theorem head_segment_pairwise :
    headSegments.Pairwise (fun ab cd => List.Disjoint
      (Tile.Construction.Prefix.Guide.axisSegment ab.1 ab.2)
      (Tile.Construction.Prefix.Guide.axisSegment cd.1 cd.2)) := by
  have h : headSegments.Pairwise (fun ab cd =>
      ∀ q ∈ Tile.Construction.Prefix.Guide.axisSegment ab.1 ab.2,
        q ∉ Tile.Construction.Prefix.Guide.axisSegment cd.1 cd.2) := by
    decide
  exact h.imp (by
    intro a b hdis
    exact List.disjoint_left.mpr (fun q hqa hqb => (hdis q hqa) hqb))

theorem head_first_fresh :
    ∀ ab ∈ headSegments,
      ((-1,8,6) : Pt) ∉
        Tile.Construction.Prefix.Guide.axisSegment ab.1 ab.2 := by
  decide

/-- The source head never revisits a lattice cell. This composes the
half-open waypoint segment disjointness with the first corner. -/
theorem headPoints_nodup : (headPoints (-1)).Nodup := by
  rw [headPoints_eq_segments]
  simpa only [List.singleton_append,List.nodup_cons] using
    (show ((-1,8,6) : Pt) ∉ headSegments.flatMap
        (fun ab => Tile.Construction.Prefix.Guide.axisSegment ab.1 ab.2) ∧
      (headSegments.flatMap
        (fun ab => Tile.Construction.Prefix.Guide.axisSegment ab.1 ab.2)).Nodup from
      ⟨by
        intro hmem
        obtain ⟨ab,hab,hseg⟩ := List.mem_flatMap.mp hmem
        exact (head_first_fresh ab hab) hseg,
       List.nodup_flatMap.mpr ⟨head_segment_nodup, head_segment_pairwise⟩⟩)

end Tile.Construction.Passes.Fan.HeadPolyline



end

-- source: Tile.Construction.Passes.Fan.HeadSegments
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.HeadSegments

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

open Tile.Construction.Passes.Fan.HeadPolyline

open Tile.Construction.Prefix.PolylineAdjacency

theorem ptPos_injective :
    Function.Injective (fun q : Pt => pos q.1 q.2.1 q.2.2) := by
  intro a b h
  apply Prod.ext
  · have hx := congrFun h 0
    simpa [pos] using hx
  · apply Prod.ext
    · have hy := congrFun h 1
      simpa [pos] using hy
    · have hz := congrFun h 2
      simpa [pos] using hz

theorem headPosition_injective
    (i j : Fin (headPoints (-1)).length)
    (h : headPosition i = headPosition j) : i = j := by
  have hp : point (headPoints (-1)) i = point (headPoints (-1)) j :=
    ptPos_injective h
  exact Fin.ext ((List.Nodup.getElem_inj_iff headPoints_nodup
    (i := i.val) (hi := i.isLt) (j := j.val) (hj := j.isLt)).1
      (by simpa only [point] using hp))

theorem head_reverse (i : Fin (headPoints (-1)).length)
    (hi : i.val + 1 < (headPoints (-1)).length) :
    toward (point (headPoints (-1)) (headNext i hi))
      (point (headPoints (-1)) i) = (headDirection i hi).opposite := by
  have hlink := chain_indexed (headPoints (-1)) head_chain i.val hi
  have hrev := hlink.2.2.2
  change Tile.Construction.Prefix.NativeReturn.toward
      (point (headPoints (-1)) (headNext i hi))
      (point (headPoints (-1)) i) =
    (Tile.Construction.Prefix.NativeReturn.toward
      (point (headPoints (-1)) i)
      (point (headPoints (-1)) (headNext i hi))).opposite at hrev
  simpa only [headDirection, toward_eq] using hrev

theorem head_neighbor (i : Fin (headPoints (-1)).length)
    (hi : i.val + 1 < (headPoints (-1)).length) :
    nbr (headPosition i) (headDirection i hi) =
      headPosition (headNext i hi) := by
  have hlink := chain_indexed (headPoints (-1)) head_chain i.val hi
  have hg := Link.geometry hlink
  change nbr (headPosition i)
    (Tile.Construction.Prefix.NativeReturn.toward
      (point (headPoints (-1)) i) (point (headPoints (-1)) (headNext i hi))) =
    headPosition (headNext i hi) at hg
  simpa only [headDirection, toward_eq] using hg

end Tile.Construction.Passes.Fan.HeadSegments



end

-- source: Tile.Construction.Passes.Fan.HeadFibre
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.HeadFibre

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.StructuralSerialReceivers

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

open Tile.Construction.Passes.Fan.ReleaseExclusion

open Tile.Construction.Passes.Fan.HeadSegments

theorem headEdge_injective (p : Parity) :
    Function.Injective (fun k : Nat => Label.route p (.headEdge k)) := by
  intro a b h
  exact RoutePort.headEdge.inj ((Label.route.inj h).2)

/-- A head private edge can never arise from a gate override; on any face
carrying it the head role equals its underlying serial source tile. -/
theorem head_edge_from_serial (q p : Parity)
    (j : Fin (headPoints (-1)).length) (k : Nat) (e : Direction 3)
    (hface : roleTile q (.head j) e = some (.route p (.headEdge k))) :
    serialTile (headPoints (-1)) (-1,8,5) (.route q .upperStart)
      (fun n => .route q (.headEdge n)) none j e =
      some (.route p (.headEdge k)) := by
  change headTile q (-1) j e = _ at hface
  simp only [headTile] at hface
  by_cases he : e = zp
  · simp only [he, ↓reduceIte] at hface
    cases hb : forkBay (-1) (point (headPoints (-1)) j) with
    | none => simpa only [he, hb] using hface
    | some bay =>
      simp only [hb] at hface
      have hbad := Option.some.inj hface
      cases hbad
  · simpa only [he, ↓reduceIte] using hface

/-- A head cell carries a gate exactly at the three fork points. -/
theorem forkBay_point_of_some (q : Pt) (k : Bay)
    (h : forkBay (-1) q = some k) :
    q = (-1,18,-1) ∨ q = (-1,18,-22) ∨ q = (-1,18,-43) := by
  unfold forkBay at h
  split_ifs at h with h0 h1 h2
  · exact Or.inl h0
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr h2)

/-- The head edge entering a fork cell (source indices 49, 92, 135) does not run along `z`:
three closed one-cell facts, checked by the kernel. -/
theorem fork_entry_ne_zp (n : Nat) (hn : n = 48 ∨ n = 91 ∨ n = 134)
    (h1 : n < (headPoints (-1)).length) (h2 : n + 1 < (headPoints (-1)).length) :
    (headDirection ⟨n, h1⟩ h2).opposite ≠ zp := by
  rcases hn with rfl | rfl | rfl <;> decide +kernel +revert

/-- The serial head source reverses every next-row edge: the serial receiver lemma, and the
gate override of `headTile` (on `+z` at the three forks) never meets an incoming head edge. -/
theorem head_receiver (p : Parity)
    (i : Fin (headPoints (-1)).length)
    (hi : i.val + 1 < (headPoints (-1)).length) :
    roleTile p (.head (headNext i hi)) (headDirection i hi).opposite =
      some (.route p (.headEdge i.val)) := by
  have hbase : serialTile (headPoints (-1)) (-1,8,5) (.route p .upperStart)
      (fun n => .route p (.headEdge n)) none (headNext i hi) (headDirection i hi).opposite =
      some (.route p (.headEdge i.val)) :=
    serial_next_receiver (headPoints (-1)) (-1,8,5) (.route p .upperStart)
      (fun n => .route p (.headEdge n)) none i hi (head_reverse i hi)
  simp only [roleTile, headTile]
  by_cases hz : (headDirection i hi).opposite = zp
  · rw [if_pos hz]
    cases hb : forkBay (-1) (point (headPoints (-1)) (headNext i hi)) with
    | none => exact hbase
    | some k =>
      exfalso
      have hidx : i.val + 1 = 49 ∨ i.val + 1 = 92 ∨ i.val + 1 = 135 := by
        rcases forkBay_point_of_some _ k hb with hpoint | hpoint | hpoint
        · have heq : headNext i hi = Tile.Construction.Passes.Fan.HeadBays.bayForkIndex 0 := by
            apply headPosition_injective
            simp [headPosition, hpoint, (Tile.Construction.Passes.Fan.HeadBays.bay_source_point
                0).1]
          have hv := congrArg Fin.val heq
          simp [headNext, Tile.Construction.Passes.Fan.HeadBays.bayForkIndex,
            Tile.Construction.Passes.Fan.HeadBays.bayForkNat] at hv
          omega
        · have heq : headNext i hi = Tile.Construction.Passes.Fan.HeadBays.bayForkIndex 1 := by
            apply headPosition_injective
            simp [headPosition, hpoint, (Tile.Construction.Passes.Fan.HeadBays.bay_source_point
                1).1]
          have hv := congrArg Fin.val heq
          simp [headNext, Tile.Construction.Passes.Fan.HeadBays.bayForkIndex,
            Tile.Construction.Passes.Fan.HeadBays.bayForkNat] at hv
          omega
        · have heq : headNext i hi = Tile.Construction.Passes.Fan.HeadBays.bayForkIndex 2 := by
            apply headPosition_injective
            simp [headPosition, hpoint, (Tile.Construction.Passes.Fan.HeadBays.bay_source_point
                2).1]
          have hv := congrArg Fin.val heq
          simp [headNext, Tile.Construction.Passes.Fan.HeadBays.bayForkIndex,
            Tile.Construction.Passes.Fan.HeadBays.bayForkNat] at hv
          omega
      exact fork_entry_ne_zp i.val (by omega) i.isLt hi hz
  · rw [if_neg hz]
    exact hbase

/-- The head route role is the only role type that can expose the private
head edge on a receiver face. Its source index is the successor index. -/
theorem routeRole_headEdge_receiver (q p : Parity) (r : Role)
    (i : Fin (headPoints (-1)).length)
    (hi : i.val + 1 < (headPoints (-1)).length)
    (hface : roleTile q r (headDirection i hi).opposite =
      some (.route p (.headEdge i.val))) :
    q = p ∧ r = .head (headNext i hi) := by
  cases r with
  | head j =>
    have hs := head_edge_from_serial q p j i.val (headDirection i hi).opposite hface
    by_cases hqp : q = p
    · subst q
      have hj := serialTile_edge_index (headPoints (-1)) (-1,8,5)
        (.route p .upperStart) (fun n => .route p (.headEdge n)) none
        j i.val (headDirection i hi).opposite
        (by simp) (headEdge_injective p)
        (by intro d g hf; cases hf) hs
      rcases hj with hnext | hself
      · exact ⟨rfl, congrArg Role.head (Fin.ext hnext)⟩
      · have hj0 : j = i := Fin.ext hself
        subst j
        exact False.elim (serialTile_no_own_edge (headPoints (-1)) (-1,8,5)
          (.route p .upperStart) (fun n => .route p (.headEdge n)) none
          i hi (by simp) (headEdge_injective p) hs)
    · have h := serialTile_ne_label (headPoints (-1)) (-1,8,5)
        (.route q .upperStart) (fun n => .route q (.headEdge n)) none
        j (.route p (.headEdge i.val)) (by simp)
        (by intro n; simp [hqp]) (by intro d g hf; cases hf)
        (headDirection i hi).opposite
      exact False.elim (h hs)
  | tail j =>
    have h := serialTile_ne_label (tailPoints 31) (31,1,0)
      (.resetStart q .live) (fun n => .route q (.tailEdge n))
      (some (xm,.route q .tailFork)) j (.route p (.headEdge i.val))
      (by simp) (by intro n; simp) (by intro d g hf; cases hf; simp)
      (headDirection i hi).opposite
    exact False.elim (h hface)
  | lowerFirst j =>
    have h := serialTile_ne_label (lowerPoints true 31) (31,8,5)
      (.route q (.lowerStart true)) (fun n => .route q (.lowerEdge true n))
      (some (xm,.west q .entrance)) j (.route p (.headEdge i.val))
      (by simp) (by intro n; simp) (by intro d g hf; cases hf; simp)
      (headDirection i hi).opposite
    exact False.elim (h hface)
  | lowerMiddle j =>
    have h := serialTile_ne_label (lowerPoints false 31) (31,8,5)
      (.route q (.lowerStart false)) (fun n => .route q (.lowerEdge false n))
      (some (xm,.west q .entrance)) j (.route p (.headEdge i.val))
      (by simp) (by intro n; simp) (by intro d g hf; cases hf; simp)
      (headDirection i hi).opposite
    exact False.elim (h hface)
  | tailFork => simp [roleTile,tailForkTile] at hface; split_ifs at hface <;> simp_all
  | middleFork => simp [roleTile,middleForkTile] at hface; split_ifs at hface <;> simp_all
  | west j => simp [roleTile,westTile] at hface; split_ifs at hface <;> simp_all
  | gate bay => simp [roleTile,gateTile] at hface; split_ifs at hface <;> simp_all

/-- Every private head edge has exactly the next source head tile as receiver
in the full canonical FAN stock. The station and BF launcher families carry
no route-edge labels. -/
theorem canonical_headEdge_fibre (p : Parity)
    (i : Fin (headPoints (-1)).length)
    (hi : i.val + 1 < (headPoints (-1)).length) :
    canonicalFanFamily.fibre (headDirection i hi).opposite
      (some (.route p (.headEdge i.val))) =
      {roleTile p (.head (headNext i hi))} := by
  have hr : routeRoleFamily.fibre (headDirection i hi).opposite
      (some (.route p (.headEdge i.val))) =
      {roleTile p (.head (headNext i hi))} := by
    ext t
    rw [Tile.Construction.Family.Family.mem_fibre]
    constructor
    · rintro ⟨ht,hface⟩
      obtain ⟨⟨q,r⟩,hrole⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
      change roleTile q r = t at hrole
      rw [← hrole] at hface ⊢
      obtain ⟨rfl,rfl⟩ := routeRole_headEdge_receiver q p r i hi hface
      simp
    · intro ht
      simp only [Finset.mem_singleton] at ht
      subst t
      exact ⟨Tile.Construction.Family.Family.gen_mem_stock routeRoleFamily
          (p,.head (headNext i hi)),
        head_receiver p i hi⟩
  simp only [canonicalFanFamily, Tile.Construction.Family.Family.fibre_union]
  have hs : stationFamily.fibre (headDirection i hi).opposite
      (some (.route p (.headEdge i.val))) = ∅ := by
    ext t
    simp only [Finset.notMem_empty, iff_false]
    intro ht
    exact stationFamily_noRoute _ p (.headEdge i.val) t
      (Tile.Construction.Family.Family.mem_fibre.mp ht).1
          (Tile.Construction.Family.Family.mem_fibre.mp ht).2
  have hb : bfLauncherFamily.fibre (headDirection i hi).opposite
      (some (.route p (.headEdge i.val))) = ∅ := by
    ext t
    simp only [Finset.notMem_empty, iff_false]
    intro ht
    obtain ⟨q,rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp
        (Tile.Construction.Family.Family.mem_fibre.mp ht).1
    have hface := (Tile.Construction.Family.Family.mem_fibre.mp ht).2
    change bfLauncherTile q (headDirection i hi).opposite = _ at hface
    simp only [bfLauncherTile] at hface
    split_ifs at hface <;> simp_all
  rw [hs,hb,hr]
  simp

end Tile.Construction.Passes.Fan.HeadFibre



end

-- source: Tile.Construction.Platform.Platform
section

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Platform.Platform

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.DepositRepairStock

attribute [local irreducible] Tile.Construction.Family.Inventory.stock starInventory E N

attribute [local irreducible] Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

theorem platform_glue : platform.glue = Tile.Construction.Platform.TileNumbering.glue := rfl

end Tile.Construction.Platform.Platform



end

end

-- source: Tile.Construction.Passes.Fan.HeadLocal
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.HeadLocal

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

open Tile.Construction.Passes.Fan.HeadBays

open Tile.Construction.Passes.Fan.HeadSegments

open Tile.Construction.Passes.Fan.HeadFibre

/-- The incoming source face points to the entry parent at index zero and
to the preceding head cell thereafter. -/
theorem head_prior_neighbor (i : Fin (headPoints (-1)).length) :
    nbr (headPosition i)
      (toward (point (headPoints (-1)) i)
        (prior (headPoints (-1)) (-1,8,5) i)) = headPriorPosition i := by
  by_cases hz : i.val = 0
  · have hi0 : i = ⟨0, by rw [headPoints_length]; decide +kernel⟩ := Fin.ext hz
    subst i
    decide +kernel
  · let j : Fin (headPoints (-1)).length := ⟨i.val - 1, by omega⟩
    have hj : j.val + 1 < (headPoints (-1)).length := by
      dsimp [j]
      omega
    have hnext : headNext j hj = i := Fin.ext (by dsimp [headNext,j]; omega)
    have hprior : prior (headPoints (-1)) (-1,8,5) i =
        point (headPoints (-1)) j := by
      simp [prior,hz,j]
    have hrev := head_reverse j hj
    rw [hnext] at hrev
    have hstep := head_neighbor j hj
    rw [hnext] at hstep
    have hback := nbr_nbr_opposite (headPosition j) (headDirection j hj)
    rw [hstep] at hback
    rw [← hrev, ← hprior] at hback
    simpa [headPriorPosition,hz,j] using hback

end Tile.Construction.Passes.Fan.HeadLocal



end

-- source: Tile.Construction.Passes.Fan.HeadGateFibre
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.HeadGateFibre

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.StructuralSerialReceivers

open Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

open Tile.Construction.Passes.Fan.NoGateWire

open Tile.Construction.Passes.Fan.HeadBays

open Tile.Construction.Passes.Fan.HeadSegments

open Tile.Construction.Passes.Fan.HeadFibre

theorem role_gateWire_zm (q p : Parity) (r : Role) (k : Bay)
    (h : roleTile q r zm = some (.gateWire p k)) :
    q = p ∧ r = .gate k := by
  cases r with
  | tail i =>
    have hn := serialTile_ne_label (tailPoints 31) (31,1,0)
      (.resetStart q .live) (fun n => .route q (.tailEdge n))
      (some (xm,.route q .tailFork)) i (.gateWire p k)
      (by simp) (by intro n; simp) (by intro d g hf; cases hf; simp) zm
    exact False.elim (hn h)
  | lowerFirst i =>
    have hn := serialTile_ne_label (lowerPoints true 31) (31,8,5)
      (.route q (.lowerStart true)) (fun n => .route q (.lowerEdge true n))
      (some (xm,.west q .entrance)) i (.gateWire p k)
      (by simp) (by intro n; simp) (by intro d g hf; cases hf; simp) zm
    exact False.elim (hn h)
  | lowerMiddle i =>
    have hn := serialTile_ne_label (lowerPoints false 31) (31,8,5)
      (.route q (.lowerStart false)) (fun n => .route q (.lowerEdge false n))
      (some (xm,.west q .entrance)) i (.gateWire p k)
      (by simp) (by intro n; simp) (by intro d g hf; cases hf; simp) zm
    exact False.elim (hn h)
  | head i =>
    have hs : serialTile (headPoints (-1)) (-1,8,5)
      (.route q .upperStart) (fun n => .route q (.headEdge n)) none i zm =
      some (.gateWire p k) := by
      simpa [roleTile,headTile,zm,zp] using h
    have hn := serialTile_ne_label (headPoints (-1)) (-1,8,5)
      (.route q .upperStart) (fun n => .route q (.headEdge n)) none i
      (.gateWire p k) (by simp) (by intro n; simp)
      (by intro d g hf; cases hf) zm
    exact False.elim (hn hs)
  | tailFork => simp [roleTile,tailForkTile] at h; split_ifs at h <;> simp_all
  | middleFork => simp [roleTile,middleForkTile] at h; split_ifs at h <;> simp_all
  | west i => simp [roleTile,westTile] at h; split_ifs at h <;> simp_all
  | gate bay =>
    have hb : some (Label.gateWire q bay) = some (Label.gateWire p k) := by
      simpa [roleTile,gateTile,zm,zp] using h
    obtain ⟨rfl,rfl⟩ := Label.gateWire.inj (Option.some.inj hb)
    exact ⟨rfl,rfl⟩

theorem canonical_gateWire_fibre (p : Parity) (k : Bay) :
    canonicalFanFamily.fibre zm (some (.gateWire p k)) = {gateTile p k} := by
  have hr : routeRoleFamily.fibre zm (some (.gateWire p k)) = {gateTile p k} := by
    ext t
    rw [Tile.Construction.Family.Family.mem_fibre]
    constructor
    · rintro ⟨ht,hface⟩
      obtain ⟨⟨q,r⟩,hrole⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
      change roleTile q r = t at hrole
      rw [← hrole] at hface ⊢
      obtain ⟨rfl,rfl⟩ := role_gateWire_zm q p r k hface
      simp [roleTile]
    · intro ht
      simp only [Finset.mem_singleton] at ht
      subst t
      exact ⟨by simpa [routeRoleFamily,roleTile] using Tile.Construction.Family.Family.gen_mem_stock
                  routeRoleFamily (p,.gate k),
        by simp [roleTile,gateTile,zm,zp]⟩
  have hs : stationFamily.fibre zm (some (.gateWire p k)) = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    exact stationFamily_noGateWire zm p k t
      (Tile.Construction.Family.Family.mem_fibre.mp ht).1
          (Tile.Construction.Family.Family.mem_fibre.mp ht).2
  have hb : bfLauncherFamily.fibre zm (some (.gateWire p k)) = ∅ := by
    ext t
    simp only [Finset.notMem_empty,iff_false]
    intro ht
    obtain ⟨q,rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp
        (Tile.Construction.Family.Family.mem_fibre.mp ht).1
    have hface := (Tile.Construction.Family.Family.mem_fibre.mp ht).2
    change bfLauncherTile q zm = _ at hface
    simp [bfLauncherTile,zm] at hface
  simp only [canonicalFanFamily,Tile.Construction.Family.Family.fibre_union]
  rw [hs,hb,hr]
  simp

end Tile.Construction.Passes.Fan.HeadGateFibre



end

-- source: Tile.Construction.Passes.Fan.HeadForkSteps
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.HeadForkSteps

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.HeadBays

open Tile.Construction.Passes.Fan.HeadSegments

open Tile.Construction.Passes.Fan.HeadPolyline

open Tile.Construction.Passes.Fan.HeadLocal

open Tile.Construction.Passes.Fan.HeadGateFibre

open Tile.Construction.Passes.Fan.StructuralCanonicalInventory

theorem gatePosition_eq (k : Bay) :
    gatePosition k = pos (-1) 18 (-(21 * (k.val : Int))) := by
  fin_cases k <;> decide +kernel

end Tile.Construction.Passes.Fan.HeadForkSteps



end

-- source: Tile.Construction.Passes.Tdn.RouteJ
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdn.RouteJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Construction.Passes.Lift.Lift1J (Pt relabel relabelMove)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR serialTileR serialPieceR tailPieceR tailForkTileR lowerPieceR westTileR westPieceR middleForkTileR headPieceR MoveR setFaceR)

section Shear

end Shear

section LocalCheck

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv dv P)

open Tile.Construction.Passes.Lift.Lift1J (P3 dirTo)

end LocalCheck

section RouteRef

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs)

open Tile.Construction.Passes.Lift.Lift1J (tileEqB)

end RouteRef

section BlockGood

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv P blk GoodRoute GoodStep)

variable {L' : Type} [DecidableEq L']

end BlockGood

section Assemble

attribute [local irreducible] eT eLo eW eH luE TR LoR WR HR

open Tile.Construction.Passes.Out.BtermLiftJ (P blk GoodRoute)

variable {L' : Type} [DecidableEq L']

theorem sh32_zero : sh32 0 = 0 := by simp [sh32]

section Generic

variable (S : System 3 L') (M : PhysicalTile 3 LR → PhysicalTile 3 L')
  (lo : Bool → List EntR) (w h : List EntR) (lu : EntR) (n : ℕ)
  (hLo : ∀ f s, GoodRoute S (BR n) (P ((31, 8, 5) + s))
    ((lo f).map (mvS M s) ++ [mvS M s (headE w)]))
  (hWc : ∀ m : ℕ, 1 ≤ m → m < n → GoodRoute S (BR n) (P ((30, 8, 5) + sh32 (m : ℤ)))
    (w.map (mvS M (sh32 (m : ℤ))) ++ [mvS M (sh32 ((m : ℤ) - 1)) (headE (lo false))]))
  (hWl : GoodRoute S (BR n) (P ((30, 8, 5) + sh32 0))
      (w.map (mvS M (sh32 0)) ++ [mvS M (sh32 0) (headE h)]))
  (hH : GoodRoute S (BR n) (P ((-1, 8, 5) + sh32 0))
      (h.map (mvS M (sh32 0)) ++ [mvS M (sh32 0) lu]))
  (eLo : ∀ f, (lo f).getLast?.map EntR.c = some (30, 8, 5))
  (eWl : w.getLast?.map EntR.c = some (-1, 8, 5))
  (nW : w ≠ []) (nH : h ≠ []) (nLo : ∀ f, lo f ≠ [])

include hLo hWc hWl hH eLo eWl nW nH nLo

end Generic

end Assemble

section Geometry

open Tile.Construction.Passes.Out.BtermLiftJ (P)

attribute [local irreducible] cT cS cH

end Geometry

section RouteJ

open Tile.Construction.Passes.Out.BtermLiftJ (P)

variable {L' : Type} [DecidableEq L']

end RouteJ

section Roles

open Tile.Construction.Passes.Delay.StructuralRouteGeometry (tailPoints lowerPoints headPoints)

open Tile.Construction.Passes.Tdm.RouteOrder (tailRoles lowerFirstRoles lowerMiddleRoles westRoles headRoles firstBlock middleBlock routeRoleOrder expandRole shearedRoleOrder)

open Tile.Construction.Passes.Tdm.RouteFamily (Role)

open Tile.Construction.Passes.Tdm.RouteShear (ShearedRole Crossing)

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs)

theorem tileEqR_sound {t t' : PhysicalTile 3 LR} (h : tileEqR t t' = true) : t = t' := by
  funext e
  have := (List.all_eq_true.mp h) e (mem_dirs e)
  simpa using this

end Roles

section HeadCells

open Tile.Construction.Native.KeyParams (markerIdx)

open Tile.Construction.Native.KeyData (gateIdx)

theorem gateB_true : gateB = true := by decide +kernel

/-- **The gate (the last head role) is the last entry of the head block**, at
the local cell `(-1, 18, -7)`. -/
theorem gate_ent : ∃ en, eH.getLast? = some en ∧ en.c = (-1, 18, -7) ∧
    en.t = roleTileL (.base (.head gateIdx)) := by
  have h := gateB_true
  unfold gateB at h
  cases hl : eH.getLast? with
  | none => rw [hl] at h; exact absurd h (by simp)
  | some en =>
    rw [hl] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨en, rfl, h.1, tileEqR_sound h.2⟩

end HeadCells

section RouteRoles

open Tile.Construction.Passes.Tdm.RouteOrder (shearedRoleOrder)

variable {L' : Type} [DecidableEq L']

end RouteRoles

section Frame

open Tile.Construction.Family.FamNativeIntake (AffineFrame)

open Tile.Construction.Passes.Tdn.StructJ (GLab tag entsN tdnDriverS globSys t0Tile exitTile)

open Tile.Construction.Passes.Out.BtermLiftJ (P)

open Tile.Construction.Passes.Driver (Driver)

open Tile.Construction.Passes.Choice (mapMoveR)

variable {L' : Type} [DecidableEq L'] {U : System 3 L'}

end Frame

end Tile.Construction.Passes.Tdn.RouteJ



end

-- source: Tile.Construction.Orientation.SelectInput
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.SelectInput

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Select.Select Tile.Construction.Native.SelectClassifier

open Tile.Construction.Labels.SelExhaustion

open Tile.Construction.Select.BondGraph

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Data.stock Data.rows

/-- A generic list search finds its unique satisfying member. No concrete
list or decision table is evaluated. -/
theorem find_unique {α : Type*} (p : α → Bool) (e : α) :
    ∀ l : List α, e ∈ l → p e = true →
      (∀ a, p a = true → a = e) → l.find? p = some e := by
  intro l
  induction l with
  | nil => intro hm _ _; cases hm
  | cons a l ih =>
      intro hm hp hu
      cases hpa : p a with
      | false =>
          have hm' : e ∈ l := by
            rcases List.mem_cons.mp hm with he | he
            · subst a
              rw [hpa] at hp
              cases hp
            · exact he
          simpa [List.find?_cons, hpa] using ih hm' hp hu
      | true =>
          have he : a = e := hu a hpa
          subst a
          simp only [List.find?_cons, hp]

/-- The existing routeDirection search returns the actual unit direction.
Injectivity is a coordinate argument, not a finite shape computation. -/
theorem routeDirection_nbr (p : Position 3) (e : Direction 3) :
    routeDirection p (nbr p e) = e := by
  have hu : ∀ d : Direction 3, decide (nbr p d = nbr p e) = true → d = e := by
    intro d hd
    have heq : nbr p d = nbr p e := of_decide_eq_true hd
    apply Direction.step_injective
    funext axis
    have h := congrFun heq axis
    simp only [nbr, Position.translate_apply] at h
    omega
  have hf := find_unique (fun d : Direction 3 => decide (nbr p d = nbr p e)) e
    (directions 3) (mem_directions e) (by simp) hu
  unfold routeDirection
  rw [hf] <;> rfl

/-- The source route direction is characterized by any proved unit step. -/
theorem routeDirection_eq_of_nbr (p q : Position 3) (e : Direction 3)
    (h : nbr p e = q) : routeDirection p q = e := by
  rw [← h]
  exact routeDirection_nbr p e

end Tile.Construction.Orientation.SelectInput



end

-- source: Tile.Construction.Platform.Construction
section

set_option autoImplicit false

namespace Tile.Construction.Platform.Construction

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace (PhysicalTile)

open Tile.Construction.Model.Witness

open Tile.Construction.Native.CommitDecoder

open Tile.Construction.Seed.MacroSeedValid

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

variable (code : CanonicalTargetCode 2) (hcode : code.Valid)
  (hseed : code.seed.length = 1) (scalePred : Nat) (decoder : List (Option Nat))

theorem simulator_glue : (simulator code hcode hseed scalePred decoder).glue =
    Tile.Construction.Platform.TileNumbering.glue := by
  change Tile.Construction.Platform.Platform.platform.glue =
      Tile.Construction.Platform.TileNumbering.glue
  exact Tile.Construction.Platform.Platform.platform_glue

end Tile.Construction.Platform.Construction



end

-- source: Tile.Construction.Passes.Out.OutgoingSource
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

/-- Choice and deterministic sources use the same suffix-indexed pitch.
Only the origin recursion and the literal source shifts are unfolded. -/
theorem cbp_driver_origin_eq (side : Fin 4) (odd : Bool) (n : Nat) :
    (cbpData side odd).driver.origin n =
      (Tile.Construction.Passes.Delay.Driver.driver .D .even).origin n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change Position.translate (pos (-32) 0 0) ((cbpData side odd).driver.origin n) =
        Position.translate (pos (-32) 0 0)
            ((Tile.Construction.Passes.Delay.Driver.driver .D .even).origin n)
      exact congrArg (Position.translate (pos (-32) 0 0)) ih

theorem cbpStationOrigin_eq (side : Fin 4) (odd : Bool) (length column : Nat) :
    cbpStationOrigin side odd length column = columnOrigin length column := by
  simp only [cbpStationOrigin,columnOrigin,stationOrigin,cbp_driver_origin_eq]

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.Dispatch

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource.Dispatch

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.StaticF

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Passes.Delay.DepositRepairStock.N
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

end Tile.Construction.Passes.Out.OutgoingSource.StaticF

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.StaticReturn

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

end Tile.Construction.Passes.Out.OutgoingSource.StaticReturn

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.StaticOrigin

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

end Tile.Construction.Passes.Out.OutgoingSource.StaticOrigin

namespace Tile.Construction.Passes.Out.OutgoingSource

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

end Tile.Construction.Passes.Out.OutgoingSource

namespace Tile.Construction.Passes.Out.OutgoingSource.PaperStatic

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

open Tile.Simulation

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

end Tile.Construction.Passes.Out.OutgoingSource.PaperStatic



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

-- source: Tile.Construction.Passes.Fan.Links
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.Links

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos xm xp ym yp zm zp)

open Tile.Checker.FiniteSingletonTrace (PhysicalTile PhysicalMove RouteOK LocalStepOK SingletonRow translateMove indexedIncoming)

open Tile.Construction.Passes.Fan.Core (Label Parity Bay State)

open Tile.Construction.Intake.DeliveryLinks (Move SLink Serial)

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame StringMove stationOrigin)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root SourcePiece fanTile fupTile)

open Tile.Construction.Passes.Fup.Links (Ch PathTo Seam placed phi rawAt RLink)

attribute [local irreducible] Tile.Construction.Passes.Fan.J.refFanS
    Tile.Construction.Passes.Fan.Route.headPoints
  Tile.Construction.Passes.Fan.StructuralCanonicalInventory.canonicalFanFamily
  Tile.Checker.FiniteSingletonTrace.canonicalIndex
  Tile.Construction.Passes.Fan.Route.segmentPiece
      Tile.Construction.Passes.Fan.LowerWestRoute.lowerWestRoute

end Tile.Construction.Passes.Fan.Links

namespace Tile.Construction.Passes.Fan.Links.HeaderLabel

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos xm xp ym yp zm zp)

open Tile.Checker.FiniteSingletonTrace (PhysicalTile PhysicalMove RouteOK LocalStepOK SingletonRow translateMove indexedIncoming)

open Tile.Construction.Passes.Fan.Core (Label Parity Bay State)

open Tile.Construction.Intake.DeliveryLinks (Move SLink Serial)

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame StringMove stationOrigin)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root SourcePiece fanTile fupTile)

open Tile.Construction.Passes.Fup.Links (Ch PathTo Seam placed phi rawAt RLink)

attribute [local irreducible] Tile.Construction.Passes.Fan.J.refFanS
    Tile.Construction.Passes.Fan.Route.headPoints
  Tile.Construction.Passes.Fan.StructuralCanonicalInventory.canonicalFanFamily
  Tile.Checker.FiniteSingletonTrace.canonicalIndex
  Tile.Construction.Passes.Fan.Route.segmentPiece
      Tile.Construction.Passes.Fan.LowerWestRoute.lowerWestRoute

open Tile.Construction.Passes.Fan.Spelling

open Tile.Construction.Labels.StringReplaceCertificate

open _root_.String String.Slice String.Slice.Pattern String.Slice.Pattern.Model

theorem spell_header (q : Bool) :
    spell (.north (.lo q .header 3)) = headerText q := by
  cases q <;> decide +kernel

/-- `FAN0` occurs twice (outer namespace and `kFAN0.14`); a replacement certificate records
both occurrences and the three rejected intervals. -/
theorem fan0_replace (q : Bool) (side : Fin 4) :
    (headerText q).replace "FAN0" ("FAN" ++ toString side.val) = sideHeader side q := by
  let s := headerText q
  let a : s.toSlice.Pos := s.toSlice.pos ⟨7⟩ (by cases q <;> decide)
  let b : s.toSlice.Pos := s.toSlice.pos ⟨11⟩ (by cases q <;> decide)
  let c : s.toSlice.Pos := s.toSlice.pos ⟨39⟩ (by cases q <;> decide)
  let d : s.toSlice.Pos := s.toSlice.pos ⟨43⟩ (by cases q <;> decide)
  have hpre : NoMatchRange s "FAN0" 0 a.offset.byteIdx := by
    cases q <;> decide +kernel
  have hmid : NoMatchRange s "FAN0" b.offset.byteIdx c.offset.byteIdx := by
    cases q <;> decide +kernel
  have hsuf : NoMatchRange s "FAN0" d.offset.byteIdx s.utf8ByteSize := by
    cases q <;> decide +kernel
  have hm1 : s.toByteArray.extract a.offset.byteIdx b.offset.byteIdx = "FAN0".toByteArray := by
    cases q <;> decide +kernel
  have hm2 : s.toByteArray.extract c.offset.byteIdx d.offset.byteIdx = "FAN0".toByteArray := by
    cases q <;> decide +kernel
  have valid : IsValidSearchFrom "FAN0" s.toSlice.startPos
      [.rejected s.toSlice.startPos a, .matched a b,
       .rejected b c, .matched c d,
       .rejected d s.toSlice.endPos] := by
    apply IsValidSearchFrom.mismatched (by cases q <;> decide)
    · intro x _ hx
      exact noMatchRange_sound s "FAN0" (by decide)
        0 a.offset.byteIdx hpre x (Nat.zero_le _)
        (by simpa [Slice.Pos.lt_iff, Pos.Raw.lt_iff] using hx)
    · apply IsValidSearchFrom.matched
      · exact (ForwardStringSearcher.isLongestMatchAt_iff_extract
          (by decide)).mpr (by simpa using hm1)
      · apply IsValidSearchFrom.mismatched (by cases q <;> decide)
        · intro x hx hy
          exact noMatchRange_sound s "FAN0" (by decide)
            b.offset.byteIdx c.offset.byteIdx hmid x
            (by simpa [Slice.Pos.le_iff, Pos.Raw.le_iff] using hx)
            (by simpa [Slice.Pos.lt_iff, Pos.Raw.lt_iff] using hy)
        · apply IsValidSearchFrom.matched
          · exact (ForwardStringSearcher.isLongestMatchAt_iff_extract
              (by decide)).mpr (by simpa using hm2)
          · apply IsValidSearchFrom.mismatched (by cases q <;> decide)
            · intro x hx hy
              exact noMatchRange_sound s "FAN0" (by decide)
                d.offset.byteIdx s.utf8ByteSize hsuf x
                (by simpa [Slice.Pos.le_iff, Pos.Raw.le_iff] using hx)
                (by simpa [Slice.Pos.lt_iff, Pos.Raw.lt_iff] using hy)
            · exact .endPos
  change s.replace "FAN0" ("FAN" ++ toString side.val) = _
  rw [replace_of_certificate s "FAN0" ("FAN" ++ toString side.val) (by decide) _ valid]
  fin_cases side <;> cases q <;> decide +kernel

theorem no_bf0 (side : Fin 4) (q : Bool) (r : String) :
    (sideHeader side q).replace "BF0" r = sideHeader side q := by
  apply replace_of_noMatch _ _ _ (by decide)
  · fin_cases side <;> cases q <;> decide
  · fin_cases side <;> cases q <;> decide +kernel

/-- **The FAN header port of every side is the FUP handoff label.** -/
theorem fan_header_label (side : Fin 4) (q : Bool) :
    Tile.Construction.Passes.Fan.String.labelName side (.north (.lo q .header 3)) =
      if q then Tile.Construction.Passes.Fup.String.fanOdd side else
                  Tile.Construction.Passes.Fup.String.fanEven side := by
  simp only [Tile.Construction.Passes.Fan.String.labelName,
      Tile.Construction.Passes.Fan.String.sideSpell, spell_header, fan0_replace, no_bf0]
  fin_cases side <;> cases q <;> decide +kernel

end Tile.Construction.Passes.Fan.Links.HeaderLabel

namespace Tile.Construction.Passes.Fan.Links

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos xm xp ym yp zm zp)

open Tile.Checker.FiniteSingletonTrace (PhysicalTile PhysicalMove RouteOK LocalStepOK SingletonRow translateMove indexedIncoming)

open Tile.Construction.Passes.Fan.Core (Label Parity Bay State)

open Tile.Construction.Intake.DeliveryLinks (Move SLink Serial)

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame StringMove stationOrigin)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root SourcePiece fanTile fupTile)

open Tile.Construction.Passes.Fup.Links (Ch PathTo Seam placed phi rawAt RLink)

attribute [local irreducible] Tile.Construction.Passes.Fan.J.refFanS
    Tile.Construction.Passes.Fan.Route.headPoints
  Tile.Construction.Passes.Fan.StructuralCanonicalInventory.canonicalFanFamily
  Tile.Checker.FiniteSingletonTrace.canonicalIndex
  Tile.Construction.Passes.Fan.Route.segmentPiece
      Tile.Construction.Passes.Fan.LowerWestRoute.lowerWestRoute

section Root

variable (root : Root)

theorem fanFrame_turn : root.fanFrame.turn = Tile.Construction.Passes.Fan.String.outerFrame
    root.side := by
  rw [show root.fanFrame.turn = root.frame.turn from rfl, root.frame_eq,
    Tile.Construction.Passes.Fup.Links.cbpFrameIndex_eq_outerFrame]
  rfl

attribute [local irreducible] FCh

end Root

end Tile.Construction.Passes.Fan.Links

open Tile.Construction.Passes.Fan.Links in
#print axioms HeaderLabel.fan_header_label



end

-- source: Tile.Construction.Invariant.ParentPresent
section

set_option autoImplicit false

namespace Tile.Construction.Invariant.ParentPresent

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

variable (htemp : code.temperature = 1)

include htemp

omit htemp in
/-- A raw parent which is a birth is that very occurrence. -/
theorem parentOf_node (raw : RawSkeleton history) {parent child : history.NonseedOccurrence}
    (h : ParentOf raw parent child) :
    (raw.parent child).atom.position = (history.placement parent).position ∧
      (raw.parent child).atom.tile = (history.placement parent).tile := by
  have hb := (raw.parent child).atom.bound
  unfold ParentOf at h
  rw [h] at hb
  change history.lookup (history.rank parent) = _ at hb
  rw [history.lookup_rank parent] at hb
  simp only [Option.some.injEq, Prod.mk.injEq] at hb
  exact ⟨hb.1.symm, hb.2.symm⟩

end

end Tile.Construction.Invariant.ParentPresent



end

-- source: Tile.Construction.Tower.PredCell
section

set_option autoImplicit false

namespace Tile.Construction.Tower.PredCell

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem lastCell_of_last {fallback : Position 3}
    {l : List Tile.Construction.Passes.Out.OutgoingSource.StringMove}
    (i : Fin l.length) (h : i.val + 1 = l.length) : lastCell fallback l = (l.get i).1 := by
  unfold lastCell
  rw [List.getLast?_eq_getElem?]
  have hi : l.length - 1 = i.val := by omega
  rw [hi, List.getElem?_eq_getElem i.isLt]
  rfl

theorem get_val_congr {α : Type} {l : List α} {i j : Fin l.length} (h : i.val = j.val) :
    l.get i = l.get j :=
  congrArg l.get (Fin.ext h)

theorem predCell_mem_Blk (s : AuthSource code hcode hseed) : s.predCell ∈ s.Blk :=
  List.mem_cons_self

theorem q6_lastCell (context : ReceiverContext code) (c c' : Fin context.original.bits.length)
    (h : c'.val = c.val) (i : Fin (context.q6Moves c).length)
    (hi : i.val + 1 = (context.q6Moves c).length) (fallback : Position 3) :
    lastCell fallback (context.q6Moves c') = ((context.q6Moves c).get i).1 := by
  obtain rfl : c' = c := Fin.ext h
  exact lastCell_of_last i hi

theorem probe_lastCell (context : ReceiverContext code) (r r' : Fin (context.height + 1))
    (h : r'.val = r.val) (i : Fin (context.probeMoves hcode hseed r).length)
    (hi : i.val + 1 = (context.probeMoves hcode hseed r).length) (fallback : Position 3) :
    lastCell fallback (context.probeMoves hcode hseed r') =
      ((context.probeMoves hcode hseed r).get i).1 := by
  obtain rfl : r' = r := Fin.ext h
  exact lastCell_of_last i hi

theorem reset_lastCell (context : ReceiverContext code) (r r' : Fin context.height)
    (h : r'.val = r.val) (i : Fin (context.resetMoves hcode hseed r).length)
    (hi : i.val + 1 = (context.resetMoves hcode hseed r).length) (fallback : Position 3) :
    lastCell fallback (context.resetMoves hcode hseed r') =
      ((context.resetMoves hcode hseed r).get i).1 := by
  obtain rfl : r' = r := Fin.ext h
  exact lastCell_of_last i hi

/-- **PC along a receiver edge.** -/
theorem receiver_edge_predCell {context : ReceiverContext code}
    {before after : ReceiverRole hcode hseed context} (h : ReceiverEdge before after) :
    before.move.1 = receiverPred context after := by
  cases h with
  | q6 c i j next =>
    rw [receiverPred, dif_pos (by omega)]
    exact congrArg Prod.fst (get_val_congr (by simp only; omega))
  | q6Column c d i j column last first =>
    rw [receiverPred, dif_neg (by omega), dif_pos (by omega)]
    exact (q6_lastCell context c _ (by simp only; omega) i last _).symm
  | q6Chain c i j column last first =>
    rw [receiverPred, dif_neg (by omega), dif_pos (by omega)]
    exact (q6_lastCell context c _ (by simp only; omega) i last _).symm
  | chain i j next =>
    rw [receiverPred, dif_pos (by omega)]
    exact congrArg Prod.fst (get_val_congr (by simp only; omega))
  | chainProbe i row j last zero first =>
    rw [receiverPred, dif_neg (by omega), dif_neg (by omega)]
    exact (lastCell_of_last i last).symm
  | probe row i j next =>
    rw [receiverPred, dif_pos (by omega)]
    exact congrArg Prod.fst (get_val_congr (by simp only; omega))
  | probeReset row reset i j same last first =>
    rw [receiverPred, dif_neg (by omega)]
    exact (probe_lastCell context row _ (by simp only; omega) i last _).symm
  | reset row i j next =>
    rw [receiverPred, dif_pos (by omega)]
    exact congrArg Prod.fst (get_val_congr (by simp only; omega))
  | resetProbe reset row i j next last first =>
    rw [receiverPred, dif_neg (by omega), dif_pos (by omega)]
    exact (reset_lastCell context reset _ (by simp only; omega) i last _).symm
  | probeApex row i apex terminal last first =>
    rw [receiverPred, dif_neg (by omega)]
    exact (probe_lastCell context row _ (by simp only; omega) i last _).symm
  | apex i j next =>
    rw [receiverPred, dif_pos (by omega)]
    have hij : (⟨j.val - 1, by have := j.isLt; omega⟩ : Fin 55) = i := Fin.ext (by simp only; omega)
    rw [hij]
    rfl
  | claim i tip =>
    rw [receiverPred]
    have hi : i = (⟨54, by omega⟩ : Fin 55) := Fin.ext tip
    rw [hi]
    rfl
  | claimRet i first =>
    rw [receiverPred, dif_neg (by omega)]
    rfl
  | ret i j next =>
    rw [receiverPred, dif_pos (by omega)]
    exact congrArg Prod.fst (get_val_congr (by simp only; omega))
  | retCd i j last first =>
    rw [receiverPred, dif_neg (by omega)]
    exact (lastCell_of_last i last).symm
  | cd i j next =>
    rw [receiverPred, dif_pos (by omega)]
    exact congrArg Prod.fst (get_val_congr (by simp only; omega))

/-- A list equality transports `get` at equal indices. -/
theorem get_congr_list {α : Type} {l l' : List α} (h : l = l') (i : Fin l.length)
    (j : Fin l'.length) (hij : i.val = j.val) : l.get i = l'.get j := by
  subst h
  exact congrArg _ (Fin.ext hij)

theorem getLast?_cons_ne {α : Type} (a : α) {l : List α} (hl : l ≠ []) :
    (a :: l).getLast? = l.getLast? := by
  cases l with
  | nil => exact absurd rfl hl
  | cons b l => rw [List.getLast?_cons_cons]

theorem elbow_ne_nil (b : Tile.Construction.Select.Select.Slot)
    (l : List Tile.Construction.Select.Select.Slot) :
    Tile.Construction.Passes.Cbp.Elbow.elbowSlots (b :: l) ≠ [] := by
  match l with
  | [] => simp [Tile.Construction.Passes.Cbp.Elbow.elbowSlots]
  | [c] => simp [Tile.Construction.Passes.Cbp.Elbow.elbowSlots]
  | c :: d :: rest =>
    rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots]
    split <;> simp

theorem cell_cons_last (rest : List Tile.Construction.Select.Select.Slot)
    (z z' : Tile.Construction.Select.Select.Slot)
    (h : z.1 = z'.1) :
    ((z :: rest).getLast?).map Prod.fst = ((z' :: rest).getLast?).map Prod.fst := by
  cases rest with
  | nil => simp [h]
  | cons r rs => rw [List.getLast?_cons_cons, List.getLast?_cons_cons]

/-- The elbow rewrite keeps the cell of the last slot. -/
theorem elbow_last_cell : ∀ xs : List Tile.Construction.Select.Select.Slot,
    ((Tile.Construction.Passes.Cbp.Elbow.elbowSlots xs).getLast?).map Prod.fst =
        (xs.getLast?).map Prod.fst
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | a :: b :: c :: rest => by
    by_cases hit : Tile.Construction.Passes.Cbp.Elbow.storeMatch a b c = true
    · rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, if_pos hit, List.getLast?_cons_cons,
        List.getLast?_cons_cons,
        List.getLast?_cons_cons, List.getLast?_cons_cons]
      exact cell_cons_last rest _ _ rfl
    · rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, if_neg hit,
        getLast?_cons_ne a (elbow_ne_nil b (c :: rest)),
        List.getLast?_cons_cons]
      exact elbow_last_cell (b :: c :: rest)

/-- **Every installed CBP shape ends at the fork `(31,1,0)`**: the eight checked
`Data.WF.last` certificates, through the elbow rewrite for odd parity. -/
theorem cbp_last_slot (side : Fin 4) (odd b bp : Bool) :
    (((Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).slots b bp).getLast?).map
        Prod.fst =
      some (Tile.Checker.TreeStock.pos 31 1 0) := by
  unfold Tile.Construction.Passes.Out.OutgoingSource.cbpData
  cases odd with
  | false =>
    simp only [Bool.false_eq_true, if_false]
    fin_cases side
    · exact Tile.Construction.Select.Select.BF.data_last b bp
    · exact Tile.Construction.Select.Select.BF1e.data_last b bp
    · exact Tile.Construction.Select.Select.BF2e.data_last b bp
    · exact Tile.Construction.Select.Select.BF3e.data_last b bp
  | true =>
    simp only [if_true]
    change ((Tile.Construction.Passes.Cbp.Elbow.elbowSlots _).getLast?).map Prod.fst = _
    rw [elbow_last_cell]
    fin_cases side
    · exact Tile.Construction.Select.Select.BF0o.data_last b bp
    · exact Tile.Construction.Select.Select.BF1o.data_last b bp
    · exact Tile.Construction.Select.Select.BF2o.data_last b bp
    · exact Tile.Construction.Select.Select.BF3o.data_last b bp

theorem cell_of_last {α : Type} {l : List (Position 3 × α)} {p : Position 3}
    (hl : (l.getLast?).map Prod.fst = some p) (k : Nat) (hk : k + 1 = l.length) :
    (l[k]'(Nat.lt_of_lt_of_eq (Nat.lt_succ_self k) hk)).1 = p := by
  rw [List.getLast?_eq_getElem?] at hl
  have hk' : l.length - 1 = k := by omega
  rw [hk', List.getElem?_eq_getElem (by omega)] at hl
  simpa using hl

theorem cbp_driver_origin (side : Fin 4) (odd : Bool) (n : Nat) :
    (Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).driver.origin n =
      Tile.Checker.TreeStock.pos (-32 * (n : Int)) 0 0 := by
  induction n with
  | zero =>
    change (0 : Position 3) = Tile.Checker.TreeStock.pos (-32 * (0 : Int)) 0 0
    funext axis
    fin_cases axis <;> simp [Tile.Checker.TreeStock.pos]
  | succ n ih =>
    change Position.translate (Tile.Construction.Select.Select.pos (-32) 0 0)
      ((Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).driver.origin n) = _
    rw [ih]
    funext axis
    fin_cases axis <;>
      simp [Position.translate, Tile.Checker.TreeStock.pos,
          Tile.Construction.Select.Select.pos] <;> omega

/-- The CBP station origin of column `c < len` is `(32c,0,0)`. -/
theorem cbpStationOrigin_val (side : Fin 4) (odd : Bool) (len c : Nat) (hc : c < len) :
    Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin side odd len c =
      Tile.Checker.TreeStock.pos (32 * (c : Int)) 0 0 := by
  simp only [Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin, cbp_driver_origin]
  funext axis
  fin_cases axis <;> simp [Position.translate, Tile.Checker.TreeStock.pos] <;> omega

/-- The fork of column `c` is the predecessor of the next column's LU. -/
theorem cbp_next_column_cell (side : Fin 4) (odd : Bool) (len c : Nat) (hc : c + 1 < len) :
    Position.translate (Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin side odd len c)
        (Tile.Checker.TreeStock.pos 31 1 0) =
      Position.translate (Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin side odd len
          (c + 1))
        (Tile.Checker.TreeStock.pos (-1) 1 0) := by
  rw [cbpStationOrigin_val side odd len c (by omega),
    cbpStationOrigin_val side odd len (c + 1) hc]
  funext axis
  fin_cases axis <;> simp [Position.translate, Tile.Checker.TreeStock.pos] <;> omega

theorem cbpStationOrigin_zero (side : Fin 4) (odd : Bool) (len : Nat) :
    Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin side odd len 0 = 0 := by
  simp only [Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin, Nat.sub_zero]
  funext axis
  simp [Position.translate]

theorem shift_place (f : Tile.Construction.Passes.Out.OutgoingSource.NativeFrame)
    (v u : Position 3) :
    (f.shift v).place u = f.place (v + u) := by
  unfold Tile.Construction.Passes.Out.OutgoingSource.NativeFrame.shift
      Tile.Construction.Passes.Out.OutgoingSource.NativeFrame.place
  rw [QuarterTurn.rotatePosition_add]
  simp only [Position.translate]
  abel

theorem station_position (r : SelectStationRole) :
    r.position = r.frame.place (Position.translate
      (Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin r.side r.odd r.word.bits.length
          r.column.val)
      ((slotsOf r)[r.slot.val]'r.slot.isLt).1) := by
  dsimp only [SelectStationRole.position, SelectStationRole.localPosition,
    SelectStationRole.station,
        Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.localPosition,
    Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.sourceSlot, slotsOf]

theorem cbp_pred_succ (r : Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole)
    (h : 0 < r.slot.val) :
    r.predecessorPosition =
      (((Tile.Construction.Passes.Out.OutgoingSource.cbpData r.side r.odd).slots r.row.b
          r.row.bp)[r.slot.val - 1]'
        (Nat.lt_of_le_of_lt (Nat.sub_le _ _) r.slot.isLt)).1 := by
  unfold Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.predecessorPosition
  rw [dif_neg (by omega)]

theorem cbp_pred_zero (r : Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole)
    (h : r.slot.val = 0) :
    r.predecessorPosition = Tile.Checker.TreeStock.pos (-1) 1 0 := by
  unfold Tile.Construction.Passes.Out.OutgoingSource.CbpStationRole.predecessorPosition
  rw [dif_pos h]

theorem station_pred_succ (r : SelectStationRole) (h : 0 < r.slot.val) :
    r.predecessorPosition = r.frame.place (Position.translate
      (Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin r.side r.odd r.word.bits.length
          r.column.val)
      ((slotsOf r)[r.slot.val - 1]'(Nat.lt_of_le_of_lt (Nat.sub_le _ _) r.slot.isLt)).1) := by
  show r.frame.place (Position.translate _ r.station.predecessorPosition) = _
  rw [cbp_pred_succ r.station h]
  rfl

theorem station_pred_zero (r : SelectStationRole) (h : r.slot.val = 0) :
    r.predecessorPosition = r.frame.place (Position.translate
      (Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin r.side r.odd r.word.bits.length
          r.column.val)
      (Tile.Checker.TreeStock.pos (-1) 1 0)) := by
  show r.frame.place (Position.translate _ r.station.predecessorPosition) = _
  rw [cbp_pred_zero r.station h]

theorem sourcePrefix_cell (r : SelectStationRole) (k : Nat) (hk : k ≤ r.slot.val) :
    (r.sourcePrefix[k]?).map Prod.fst = some (r.frame.place (Position.translate
      (Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin r.side r.odd r.word.bits.length
          r.column.val)
      ((slotsOf r)[k]'(Nat.lt_of_le_of_lt hk r.slot.isLt)).1)) := by
  have hlt : k < (slotsOf r).length := Nat.lt_of_le_of_lt hk r.slot.isLt
  unfold SelectStationRole.sourcePrefix
  simp only
  rw [List.getElem?_map, List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem hlt]
  rfl

/-- PC along a serial SELECT station edge. -/
theorem select_serial_predCell (before after : SelectStationRole)
    (word : before.word = after.word) (side : before.side = after.side)
    (odd : before.odd = after.odd) (frame : before.frame = after.frame)
    (column : before.column.val = after.column.val) (row : before.trace.row = after.trace.row)
    (next : after.slot.val = before.slot.val + 1) :
    before.position = after.predecessorPosition := by
  rw [station_position, station_pred_succ after (by omega), column, frame]
  have hl : slotsOf before = slotsOf after := by
    simp only [slotsOf]; rw [row, side, odd]
  have hget := get_congr_list hl before.slot
    ⟨after.slot.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) after.slot.isLt⟩ (by simp only; omega)
  have hw : before.word.bits.length = after.word.bits.length := by rw [word]
  have e1 : Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin before.side before.odd
      before.word.bits.length =
      Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin after.side after.odd
          after.word.bits.length := by
    rw [side, odd, hw]
  have e2 := congrArg Prod.fst hget
  simp only [List.get_eq_getElem] at e2
  exact congrArg₂ (fun o x => after.frame.place (Position.translate (o after.column.val) x)) e1 e2

/-- PC along a pending SELECT refinement. -/
theorem select_pending_predCell (before after : SelectStationRole)
    (refinement : before.PendingRefinement after)
    (next : after.slot.val = before.slot.val + 1) :
    before.position = after.predecessorPosition := by
  obtain ⟨word, side, odd, frame, column, -, -, -, hprefix⟩ := refinement
  have h1 := sourcePrefix_cell before before.slot.val le_rfl
  have h2 := sourcePrefix_cell after before.slot.val (by omega)
  rw [hprefix, List.getElem?_take_of_lt (by omega), h2] at h1
  rw [station_position, station_pred_succ after (by omega)]
  have hidx : after.slot.val - 1 = before.slot.val := by omega
  simp only [hidx]
  exact (Option.some.inj h1).symm

/-- PC along a SELECT next-column edge. -/
theorem select_nextColumn_predCell (before after : SelectStationRole)
    (word : before.word = after.word) (side : before.side = after.side)
    (odd : before.odd = after.odd) (frame : before.frame = after.frame)
    (last : before.slot.val + 1 = (slotsOf before).length)
    (first : after.slot.val = 0) (column : after.column.val = before.column.val + 1) :
    before.position = after.predecessorPosition := by
  rw [station_position, station_pred_zero after first,
    cell_of_last (cbp_last_slot before.side before.odd _ _) before.slot.val last, frame]
  have hw : before.word.bits.length = after.word.bits.length := by rw [word]
  have hlen : before.column.val + 1 < before.word.bits.length := by
    have := after.column.isLt
    omega
  have e1 : Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin before.side before.odd
      before.word.bits.length =
      Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin after.side after.odd
          after.word.bits.length := by
    rw [side, odd, hw]
  rw [cbp_next_column_cell before.side before.odd _ _ hlen, e1, column]

/-- PC along the SELECT station → extra fork. -/
theorem select_reset_predCell (before : SelectStationRole) (after : SelectReturnRole)
    (edge : SelectStationToReturn before after) :
    before.position = after.predecessorPosition := by
  obtain ⟨word, side, odd, frame, column, -, -, -, last, extra, index⟩ := edge
  rw [station_position, cell_of_last (cbp_last_slot before.side before.odd _ _) before.slot.val
      last]
  have hp : after.predecessorPosition = after.frame.place (Position.translate
      (Tile.Construction.Passes.Out.OutgoingSource.columnOrigin after.word.bits.length
          (after.word.bits.length - 1))
      (Tile.Checker.TreeStock.pos 31 1 0)) := by
    unfold SelectReturnRole.predecessorPosition SelectReturnRole.predecessorLocal
    rw [dif_pos index, if_pos extra]
  rw [hp, frame, Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin_eq]
  have hw : before.word.bits.length = after.word.bits.length := by rw [word]
  have hc : before.column.val = after.word.bits.length - 1 := by
    rw [column]; have := after.exit.final; omega
  rw [hc, hw]

/-- The moves of a SELECT return role depend only on its exit row, column, key and extra flag. -/
theorem return_moves_eq (a b : SelectReturnRole) (word : a.word = b.word)
    (side : a.side = b.side) (odd : a.odd = b.odd)
    (column : a.exit.column.val = b.exit.column.val) (row : a.exit.trace.row = b.exit.trace.row)
    (key : a.exit.key = b.exit.key) (extra : a.extra = b.extra) : a.moves = b.moves := by
  unfold SelectReturnRole.moves
      Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit.extraMoves
    Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit.returnMoves
  rw [extra, column, row, key]
  have hw : a.word.bits.length = b.word.bits.length := by rw [word]
  rw [hw, side, odd]

/-- The return head piece ends at `(0,18,0)`. -/
theorem headPiece_last :
    (Tile.Construction.Passes.Out.BtermLiftJ.headPiece.getLast?).map Prod.fst =
        some ((0, 18, 0) : Tile.Construction.Passes.Out.BtermLiftJ.Pt) := by
  rfl

theorem bodyM_last (m : Nat) :
    ((Tile.Construction.Passes.Out.BtermLiftJ.bodyM m).getLast?).map Prod.fst =
      some (Tile.Checker.TreeStock.pos (-1) 18 0) := by
  have hne : Tile.Construction.Passes.Out.BtermLiftJ.headPiece ≠ [] := by
    intro h
    have := headPiece_last
    rw [h] at this
    cases this
  unfold Tile.Construction.Passes.Out.BtermLiftJ.bodyM
  rw [List.getLast?_append_of_ne_nil _ (by simp [hne]),
    List.getLast?_append_of_ne_nil _ (by simp [hne]),
    List.getLast?_append_of_ne_nil _ (by simp [hne]), List.getLast?_map]
  revert hne
  generalize hp : Tile.Construction.Passes.Out.BtermLiftJ.headPiece.getLast? = o
  intro _
  have := headPiece_last
  rw [hp] at this
  cases o with
  | none => cases this
  | some x =>
    simp only [Option.map_some, Option.some.injEq] at this ⊢
    simp only [Tile.Construction.Passes.Out.BtermLiftJ.toMove,
        Tile.Construction.Passes.Out.BtermLiftJ.P, Tile.Construction.Passes.Out.BtermLiftJ.sh, this]
    funext axis
    fin_cases axis <;> simp [Tile.Checker.TreeStock.pos]

theorem return_position (r : SelectReturnRole) :
    r.position = r.frame.place ((r.moves[r.index.val]'r.index.isLt).1) := rfl

theorem getElem_congr_list {α : Type} {l l' : List α} (h : l = l') {i j : Nat} (hij : i = j)
    (hi : i < l.length) (hj : j < l'.length) : l[i] = l'[j] := by
  subst h
  subst hij
  rfl

/-- PC along a SELECT return edge. -/
theorem select_return_predCell (before after : SelectReturnRole)
    (edge : SelectReturnEdge before after) :
    before.position = after.predecessorPosition := by
  obtain ⟨word, side, odd, frame, column, row, key, -, -, step⟩ := edge
  simp only [SelectReturnRole.predecessorPosition, SelectReturnRole.predecessorLocal]
  rcases step with ⟨extra, next⟩ | ⟨bextra, aextra, blast, first⟩
  · rw [dif_neg (by omega), return_position, frame, List.get_eq_getElem]
    have hm := return_moves_eq before after word side odd column row key extra
    exact congrArg (fun x => after.frame.place x.1)
      (getElem_congr_list hm (i := before.index.val) (j := after.index.val - 1) (by omega) _ _)
  · rw [dif_pos first, if_neg (by simp [aextra]), return_position, frame]
    have hm : before.moves = before.exit.extraMoves := by
      unfold SelectReturnRole.moves; exact if_pos bextra
    have hl : before.exit.extraMoves.length = 1 := by
      simp [Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit.extraMoves]
    have hi : before.index.val = 0 := by
      have := blast.trans (congrArg List.length hm)
      omega
    refine (congrArg (fun x => after.frame.place x.1)
      (getElem_congr_list hm hi before.index.isLt (by omega))).trans ?_
    simp only [Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit.extraMoves,
        List.getElem_cons_zero,
      Tile.Construction.Passes.Out.OutgoingSource.cbpStationOrigin_eq]
    have hw : before.word.bits.length = after.word.bits.length := by rw [word]
    have hc : before.exit.column.val = after.word.bits.length - 1 := by
      rw [column]; have := after.exit.final; omega
    rw [hc, hw]

/-- PC along the SELECT return → dispatch seam. -/
theorem select_dispatch_predCell (before : SelectReturnRole)
    (after : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence)
    (root : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root)
        (phase : Fin (root.content.n + 1))
    (column : Fin (root.phaseWord phase.val).bits.length)
    (trace : Tile.Construction.Passes.Out.OutgoingSource.CbpColumn root.side
        (root.phaseParity phase.val)
      (root.phaseStart phase.val) (root.phaseWord phase.val).bits column)
    (piece : after.source = .cbpStation root phase column trace) (body : before.extra = false)
    (last : before.index.val + 1 = before.moves.length) (frame : root.frame = before.frame)
    (phaseZero : phase.val = 0) (columnZero : column.val = 0) (first : after.index.val = 0) :
    before.position = after.predecessorPosition := by
  have hm : before.moves = before.exit.returnMoves := by
    unfold SelectReturnRole.moves; exact if_neg (by simp [body])
  have hlast : (before.exit.returnMoves.getLast?).map Prod.fst =
      some (Tile.Checker.TreeStock.pos (-1) 18 0) := by
    unfold Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit.returnMoves
    rw [List.getLast?_map, ← bodyM_last (before.word.bits.length - 1)]
    cases (Tile.Construction.Passes.Out.BtermLiftJ.bodyM
        (before.word.bits.length - 1)).getLast? <;> rfl
  have last' := last.trans (congrArg List.length hm)
  rw [return_position]
  have e := getElem_congr_list hm (i := before.index.val) (j := before.index.val) rfl
    before.index.isLt (by omega)
  refine (congrArg (fun x => before.frame.place x.1) e).trans ?_
  refine (congrArg before.frame.place (cell_of_last hlast before.index.val last')).trans ?_
  simp only [Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence.predecessorPosition,
    Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence.predecessorLocal,
    Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence.frame]
  rw [dif_pos first, piece]
  simp only [Tile.Construction.Passes.Out.OutgoingSource.Dispatch.SourcePiece.producer,
    Tile.Construction.Passes.Out.OutgoingSource.Dispatch.SourcePiece.frame,
        Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root.phaseFrame]
  rw [columnZero, cbpStationOrigin_zero, phaseZero, shift_place, frame]
  congr 1
  funext axis
  fin_cases axis <;> simp [Position.translate, Tile.Checker.TreeStock.pos]

/-- **Lemma PC** (paper §1.2): along every native source edge, the parent's source cell is
the child's predecessor cell.  Only the two cross-family seams are hypotheses. -/
theorem edge_predCell (hcd : CdSelectSeam code hcode hseed) (htdn : TdnGateSeam code)
    {ref : Tile.Construction.Passes.Out.OutgoingSource.EntryRef}
        {s₀ s : AuthSource code hcode hseed}
    (h : AuthSourceEdge ref s₀ s) : s₀.move.1 = s.predCell := by
  cases h with
  | receiver context before after edge => exact receiver_edge_predCell edge
  | receiverSelect context index after last word side parity frame column first =>
    show ((context.cdMoves hcode hseed).get index).1 = after.predecessorPosition
    rw [hcd context index last, station_pred_zero after first, frame, column,
      cbpStationOrigin_zero]
    congr 1
    funext axis
    simp [Position.translate]
  | selectStation before after oldChoice newChoice edge choice =>
    show before.position = after.predecessorPosition
    cases edge with
    | serial word side odd frame column row control written next =>
      exact select_serial_predCell before after word side odd frame column row next
    | pending refinement next => exact select_pending_predCell before after refinement next
    | nextColumn word side odd frame last first column control written =>
      exact select_nextColumn_predCell before after word side odd frame last first column
  | selectReset before after choice edge => exact select_reset_predCell before after edge
  | selectReturn before after choice edge => exact select_return_predCell before after edge
  | selectDispatch before choice after root phase column trace piece body last word sender job
      version anchor side parity frame phaseZero columnZero first pending =>
    exact select_dispatch_predCell before after root phase column trace piece body last frame
      phaseZero columnZero first
  | dispatch before after edge => exact edge.position
  | dispatchOutgoing before after edge => exact edge.position
  | outgoing before after edge => exact edge.position
  | outgoingReceiver before context column index target last gate firstColumn first =>
    show before.position = receiverPred (hcode := hcode) (hseed := hseed) context (.q6 column index)
    rw [receiverPred, dif_neg (by omega), dif_neg (by omega)]
    exact htdn before context target last

/-- **PC at the seed entry**: an `Initial` source is a receiver source whose predecessor
cell is its context's gate cell. -/
theorem initial_predCell {par self : Tile.Construction.Passes.Out.OutgoingSource.EntryRef}
    {s : AuthSource code hcode hseed} (h : s.Initial par self) :
    ∃ (context : ReceiverContext code) (role : ReceiverRole hcode hseed context),
      s = .receiver context role ∧ s.predCell = context.gatePosition := by
  cases s with
  | receiver context role =>
    cases role with
    | q6 c i =>
      obtain ⟨_, _, _, _, _, _, _, _, hc, hi⟩ := h
      refine ⟨context, .q6 c i, rfl, ?_⟩
      show receiverPred (hcode := hcode) (hseed := hseed) context (.q6 c i) = _
      rw [receiverPred, dif_neg (by omega), dif_neg (by omega)]
    | _ => exact False.elim h
  | _ => exact False.elim h

end

end Tile.Construction.Tower.PredCell



end

-- source: Tile.Construction.Tower.BirthChain
section

set_option autoImplicit false

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
  Tile.Construction.Platform.Construction.codeData

namespace Tile.Construction.Tower.BirthChain

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.DecoderWitness

open Tile.Construction.Prefix.Source Tile.Construction.Passes.Cbp.Adm0

open Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- A prior binding at `p` moves to a later occurrence `c` whose prior family extends `p`'s. -/
theorem selectedRootBindingPrior_mono {p c : history.NonseedOccurrence}
    {prev' : Prior history p} {prev : Prior history c}
    (hp : history.rank p < history.rank c)
    (hagree : ∀ c' (h : history.rank c' < history.rank p), prev' c' h = prev c' (lt_trans h hp))
    {root : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root}
    (h : SelectedRootBindingPrior prev' root) : SelectedRootBindingPrior prev root := by
  obtain ⟨selected, terminal, role, final, lastChoice, hs, ht, hsel, hrs, hrt, rest⟩ := h
  refine ⟨selected, terminal, role, final, lastChoice, lt_trans hs hp, lt_trans ht hp, hsel,
    ?_, ?_, rest⟩
  · rw [← hagree selected hs]; exact hrs
  · rw [← hagree terminal ht]; exact hrt

end Tile.Construction.Tower.BirthChain



end

-- source: Tile.Construction.Tower.PredSeams
section

set_option autoImplicit false

namespace Tile.Construction.Tower.PredSeams

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Checker.TreeStock (pos)

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem getElem_of_getLast? {α : Type} (l : List α) (i : Nat) (hi : i < l.length)
    (hlast : i + 1 = l.length) {m : α} (h : l.getLast? = some m) : l[i] = m := by
  rw [List.getLast?_eq_getElem?] at h
  have e : l.length - 1 = i := by omega
  rw [e, List.getElem?_eq_getElem hi] at h
  exact Option.some.inj h

theorem getLast?_append_of {α : Type} (l l' : List α) {m : α} (h : l'.getLast? = some m) :
    (l ++ l').getLast? = some m := by
  rw [List.getLast?_append, h]
  rfl

/-- **LanePlace.** The context's first frame places every point at its lane cell. -/
theorem firstFrame_place (c : ReceiverContext code) (v : Position 3) :
    c.firstFrame.place v = c.place v := by
  have h := Tile.Construction.Family.FamNativeIntake.laneCell_translate code.tiles.length
    (Tile.Construction.Model.ServiceInstallLayout.incoming c.receiver c.side) v 0
  have hv : Position.translate v (0 : Position 3) = v := by
    simp [Position.translate]
  rw [hv] at h
  show Position.translate (c.place 0) (QuarterTurn.rotatePosition
      (Tile.Construction.Native.QT.rhoPow c.turn.val) v) =
    Tile.Construction.Intake.Lane.laneCell code.tiles.length
        (Tile.Construction.Model.ServiceInstallLayout.incoming c.receiver c.side) v
  rw [h]
  unfold Tile.Construction.Family.FamNativeIntake.laneRot
  simp only [Position.translate]
  exact add_comm _ _

theorem frame_shift_place (f : NativeFrame) (a b : Position 3) :
    (f.shift a).place b = f.place (a + b) := by
  simp only [NativeFrame.shift, NativeFrame.place, Position.translate,
    QuarterTurn.rotatePosition_add]
  abel

/-- The last move of a TDN route is its gate at local `(-1,18,-7)`. -/
theorem tdnRoute_last (w : WordVersion) (pass : Fin 12) (p : Bool) (j : Fin 4) :
    ∃ t, ((SourcePiece.tdnRoute w pass p).moves j).getLast? = some (pos (-1) 18 (-7), t) := by
  obtain ⟨en, hen, hc, -⟩ := Tile.Construction.Passes.Tdn.RouteJ.gate_ent
  refine ⟨plainTile j ((GlueLift.liftTile (Tile.Construction.Passes.Tdn.RouteJ.spellT pass p))
      en.t), ?_⟩
  simp only [SourcePiece.moves, Tile.Construction.Passes.Tdn.RouteJ.routeBody, List.getLast?_map]
  rw [getLast?_append_of _ _ (getLast?_append_of _ _ (by rw [List.getLast?_map, hen]; rfl))]
  simp only [Option.map_some, Tile.Construction.Passes.Tdn.RouteJ.mvS, hc,
      Tile.Construction.Passes.Tdn.RouteJ.sh32_zero, add_zero]
  rfl

/-- **TdnGateSeam** (static, proved). -/
theorem tdnGateSeam : Tile.Construction.Tower.PredCell.TdnGateSeam code := by
  intro before context htarget hlast
  obtain ⟨w, pass, p, hpiece, hframe⟩ := handoff_q6_frame htarget
  have hloc : before.localMove.1 = pos (-1) 18 (-7) := by
    obtain ⟨t, ht⟩ : ∃ t, (before.source.moves before.frame.turn).getLast? =
        some (pos (-1) 18 (-7), t) := by
      rw [hpiece]; exact tdnRoute_last w pass p before.frame.turn
    unfold Occurrence.localMove
    rw [getElem_of_getLast? _ _ before.index.isLt hlast ht]
  show before.frame.place before.localMove.1 = context.place (pos (-1) 1 0)
  rw [hloc, ← firstFrame_place, hframe, frame_shift_place]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- The C′/D′ frame is affine with linear part the SELECT frame's quarter turn. -/
theorem cdPlace_eq_select (context : ReceiverContext code) (v : Position 3) :
    context.cdPlace hcode hseed v = (context.selectFrame hcode hseed).place v := by
  have hlin := (context.retFrame hcode hseed).lin v (Tile.Construction.Return.CdNativeJ.cdOff
      context.cdWidth)
  have h0 : context.cdPlace hcode hseed 0 =
      (context.retFrame hcode hseed).ρ (Tile.Construction.Return.CdNativeJ.cdOff
          context.cdWidth) := by
    unfold ReceiverContext.cdPlace
    congr 1
    simp [Position.translate]
  have hcomm : Position.translate (Tile.Construction.Return.CdNativeJ.cdOff context.cdWidth) v =
      Position.translate v (Tile.Construction.Return.CdNativeJ.cdOff context.cdWidth) := by
    simp only [Position.translate]; exact add_comm _ _
  show (context.retFrame hcode hseed).ρ
      (Position.translate (Tile.Construction.Return.CdNativeJ.cdOff context.cdWidth) v) =
    Position.translate (context.cdPlace hcode hseed 0)
      (QuarterTurn.rotatePosition (Tile.Construction.Native.QT.rhoPow (2 + context.side).val) v)
  rw [hcomm, hlin, h0, Position.translate, Position.translate]
  rw [add_comm]
  congr 1
  show Tile.Construction.Return.RetNativeJ.rotP 2 context.side v = _
  unfold Tile.Construction.Return.RetNativeJ.rotP
  generalize context.side = s
  fin_cases s <;> funext i <;> fin_cases i <;>
    simp [Tile.Construction.Native.QT.rhoPow, Tile.Construction.Native.QT.rho,
        Tile.Construction.Native.QT.comp, QuarterTurn.rotatePosition] <;> ring

/-- The last CD move is the B_GATE at `cdPlace (-1,1,0)`. -/
theorem cdMoves_last (context : ReceiverContext code) :
    ∃ t, (context.cdMoves hcode hseed).getLast? =
      some (context.cdPlace hcode hseed (pos (-1) 1 0), t) := by
  unfold ReceiverContext.cdMoves
  simp only [Tile.Construction.Return.CdNativeJ.cdFullJ, List.map_append, List.map_cons,
      List.map_nil]
  refine ⟨_, getLast?_append_of _ _ rfl⟩

/-- **CdSelectSeam** (static, proved). -/
theorem cdSelectSeam : Tile.Construction.Tower.PredCell.CdSelectSeam code hcode hseed := by
  intro context index hlast
  obtain ⟨t, ht⟩ := cdMoves_last (hcode := hcode) (hseed := hseed) context
  have h := getElem_of_getLast? _ _ index.isLt hlast ht
  rw [List.get_eq_getElem, h, ← cdPlace_eq_select]

/-- **Lemma PC with no premise.** -/
theorem edge_predCell' {ref : Tile.Construction.Passes.Out.OutgoingSource.EntryRef}
    {s₀ s : AuthSource code hcode hseed}
    (h : AuthSourceEdge ref s₀ s) : s₀.move.1 = s.predCell :=
  Tile.Construction.Tower.PredCell.edge_predCell cdSelectSeam tdnGateSeam h

end

end Tile.Construction.Tower.PredSeams



end

-- source: Tile.Construction.Passes.Fup.Contact
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.Contact

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Passes.Fup.Check

open Tile.Construction.Family.FNs (HU HA)

open Tile.Construction.Passes.Fup.PieceGenerated (TileRow tileRows tileSet)

open Tile.Construction.Passes.Delay.DepositRepairStock

attribute [local irreducible] Tile.Construction.Passes.Fup.PieceGenerated.tileRows

theorem fupTile_apply (s : Fin 4) (k : Nat) (e : Direction 3) :
    fupTile s k e = ((rowTile k ((R s).symm e)).map (Tile.Construction.Passes.Fup.String.labelName
        s)).map
      (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Fup.String.outerFrame
          s)) := by
  simp only [fupTile, R, Tile.Construction.Frames.Frozen.tile_apply, GlueLift.liftTile_apply]

theorem nth_eq {α : Type} : ∀ (l : List α) (k : Nat) (a : α) (h : k < l.length),
    nth l k a = l[k]
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _, _ => rfl
  | _ :: xs, k + 1, a, h => nth_eq xs k a (by simpa using h)

/-- **Every tile of the installed FUP family of side `s` is `fupTile s k` for a row `k < 7884`.** -/
theorem mem_fup_stock (s : Fin 4) (u : PhysicalTile 3 String)
    (hu : u ∈ (r5Inventory.family (Fam.fup s)).stock) : ∃ k, k < 7884 ∧ u = fupTile s k := by
  change u ∈ (Tile.Construction.Passes.Fup.String.family s).stock at hu
  rw [Tile.Construction.Passes.Fup.String.family, Tile.Construction.Frames.Frozen.stock_family,
      Tile.Construction.Passes.Fup.String.sourceFamily, Tile.Construction.Family.Family.stock_map,
    Tile.Construction.Passes.Fup.Restrict.fupFamily_eq,
        Tile.Construction.Family.Family.stock_ofFinset] at hu
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨t0, ht0, rfl⟩ := Finset.mem_image.mp hw
  obtain ⟨hset, hex⟩ := Finset.mem_sdiff.mp ht0
  have hset' : t0 ∈ (tileRows.map TileRow.toPhysical).toFinset := hset
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hset')
  obtain ⟨k, hk, hkr⟩ := List.mem_iff_getElem.mp hr
  have hlen : tileRows.length = 7886 := Tile.Construction.Passes.Fup.PieceGenerated.tileRows_length
  have hk7 : k < 7884 := by
    by_contra hge
    apply hex
    change r.toPhysical ∈ ((tileRows.drop 7884).map TileRow.toPhysical).toFinset
    refine List.mem_toFinset.mpr (List.mem_map.mpr ⟨r, ?_, rfl⟩)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 7884 ≤ k)
    refine List.mem_iff_getElem.mpr ⟨m, by rw [List.length_drop, hlen]; omega, ?_⟩
    rw [List.getElem_drop]
    exact hkr
  refine ⟨k, hk7, ?_⟩
  unfold fupTile rowTile
  rw [nth_eq tileRows k blank hk, hkr]

theorem labelName_fan (s : Fin 4) (c : Fin 7888) (hc : c.val = 7884 ∨ c.val = 7885) :
    Tile.Construction.Passes.Fup.String.labelName s c =
        Tile.Construction.Passes.Fup.String.fanEven s ∨
        Tile.Construction.Passes.Fup.String.labelName s c =
        Tile.Construction.Passes.Fup.String.fanOdd s := by
  unfold Tile.Construction.Passes.Fup.String.labelName
  rcases hc with h | h
  · exact Or.inl (by rw [if_pos h])
  · exact Or.inr (by rw [if_neg (by omega), if_pos h])

attribute [local irreducible] E N starInventory

end Tile.Construction.Passes.Fup.Contact



end

-- source: Tile.Construction.Tower.BlockedOccupied
section

set_option autoImplicit false

namespace Tile.Construction.Tower.BlockedOccupied

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.PredCell

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem mem_take_map {α β : Type} {l : List α} {g : α → β} {i : Nat} {q : β}
    (h : q ∈ (l.take i).map g) : ∃ (k : Nat) (hk : k < l.length), k < i ∧ g l[k] = q := by
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
  obtain ⟨k, hk, rfl⟩ := List.mem_take_iff_getElem.mp ha
  exact ⟨k, by omega, by omega, rfl⟩

theorem take_map_mem {α β : Type} {l : List α} {g : α → β} {i k : Nat} (hk : k < l.length)
    (hki : k < i) : g l[k] ∈ (l.take i).map g :=
  List.mem_map.mpr ⟨l[k], List.mem_take_iff_getElem.mpr ⟨k, by omega, rfl⟩, rfl⟩

/-- One step of a prefix: a cell of the first `i+1` entries is among the first `i` or is
entry `i`. -/
theorem prefix_step {α β : Type} {l : List α} {g : α → β} {i : Nat} (hi : i < l.length) {q : β}
    (h : q ∈ (l.take (i+1)).map g) : q ∈ (l.take i).map g ∨ q = g l[i] := by
  obtain ⟨k, hk, hki, rfl⟩ := mem_take_map h
  rcases Nat.lt_or_ge k i with hlt | hge
  · exact Or.inl (take_map_mem hk hlt)
  · have : k = i := by omega
    subst this
    exact Or.inr rfl

theorem take_zero_map {α β : Type} {l : List α} {g : α → β} {q : β}
    (h : q ∈ (l.take 0).map g) : False := by
  simp at h

theorem cellsBefore_step {l : List StringMove} {i j : Nat} (hi : i < l.length) (hj : j = i + 1)
    {q : Position 3} (h : q ∈ cellsBefore l j) : q ∈ cellsBefore l i ∨ q = l[i].1 := by
  subst hj
  exact prefix_step hi h

theorem cellsBefore_zero {l : List StringMove} {j : Nat} (hj : j = 0) {q : Position 3}
    (h : q ∈ cellsBefore l j) : False := by
  subst hj
  exact take_zero_map h

theorem mem_q6_earlier (context : ReceiverContext code) (c : Fin context.original.bits.length)
    {q : Position 3}
    (h : q ∈ ((List.finRange context.original.bits.length).filter
      (fun d => decide (d.val < c.val))).flatMap (fun d => (context.q6Moves d).map Prod.fst)) :
    ∃ d : Fin context.original.bits.length, d.val < c.val ∧ q ∈
        (context.q6Moves d).map Prod.fst := by
  obtain ⟨d, hd, hq⟩ := List.mem_flatMap.mp h
  refine ⟨d, ?_, hq⟩
  have := (List.mem_filter.mp hd).2
  simpa using this

theorem q6_earlier_mem (context : ReceiverContext code) (c d : Fin context.original.bits.length)
    (hd : d.val < c.val) {q : Position 3} (hq : q ∈ (context.q6Moves d).map Prod.fst) :
    q ∈ ((List.finRange context.original.bits.length).filter
      (fun d => decide (d.val < c.val))).flatMap (fun d => (context.q6Moves d).map Prod.fst) :=
  List.mem_flatMap.mpr ⟨d, List.mem_filter.mpr ⟨List.mem_finRange d, by simpa using hd⟩, hq⟩

theorem mem_apex_earlier (context : ReceiverContext code) (j : Nat) {q : Position 3}
    (h : q ∈ ((List.finRange 55).filter (fun k => decide (k.val < j))).map
      (fun k => (context.apexMove hcode hseed k).1)) :
    ∃ k : Fin 55, k.val < j ∧ (context.apexMove hcode hseed k).1 = q := by
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h
  exact ⟨k, by simpa using (List.mem_filter.mp hk).2, rfl⟩

theorem apex_earlier_mem (context : ReceiverContext code) (j : Nat) (k : Fin 55) (hk : k.val < j) :
    (context.apexMove hcode hseed k).1 ∈ ((List.finRange 55).filter
        (fun k => decide (k.val < j))).map
      (fun k => (context.apexMove hcode hseed k).1) :=
  List.mem_map.mpr ⟨k, List.mem_filter.mpr ⟨List.mem_finRange k, by simpa using hk⟩, rfl⟩

/-- **Prior step along a receiver edge.** -/
theorem receiver_prior_step {context : ReceiverContext code}
    {before after : ReceiverRole hcode hseed context} (h : ReceiverEdge before after)
    {q : Position 3} (hq : q ∈ receiverPrior context after) :
    q ∈ receiverPrior context before ∨ q = before.move.1 := by
  cases h with
  | q6 c i j next =>
    simp only [receiverPrior] at hq ⊢
    rcases List.mem_append.mp hq with hq | hq
    · exact Or.inl (List.mem_append_left _ hq)
    · rcases cellsBefore_step i.isLt next hq with hq | hq
      · exact Or.inl (List.mem_append_right _ hq)
      · exact Or.inr hq
  | q6Column c d i j column last first =>
    simp only [receiverPrior] at hq ⊢
    rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨e, he, hqe⟩ := mem_q6_earlier context d hq
      rcases Nat.lt_or_ge e.val c.val with hlt | hge
      · exact Or.inl (List.mem_append_left _ (q6_earlier_mem context c e hlt hqe))
      · obtain rfl : e = c := Fin.ext (by omega)
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hqe
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ha
        rcases Nat.lt_or_ge k i.val with hki | hki
        · exact Or.inl (List.mem_append_right _ (take_map_mem hk hki))
        · have : k = i.val := by omega
          subst this
          exact Or.inr rfl
    · exact (cellsBefore_zero first hq).elim
  | q6Chain c i j column last first => exact (cellsBefore_zero first hq).elim
  | chain i j next => exact cellsBefore_step i.isLt next hq
  | chainProbe i row j last zero first => exact (cellsBefore_zero first hq).elim
  | probe row i j next => exact cellsBefore_step i.isLt next hq
  | probeReset row reset i j same last first => exact (cellsBefore_zero first hq).elim
  | reset row i j next => exact cellsBefore_step i.isLt next hq
  | resetProbe reset row i j next last first => exact (cellsBefore_zero first hq).elim
  | probeApex row i apex terminal last first =>
    simp only [receiverPrior] at hq
    obtain ⟨k, hk, -⟩ := mem_apex_earlier context apex.val hq
    omega
  | apex i j next =>
    simp only [receiverPrior] at hq ⊢
    obtain ⟨k, hk, rfl⟩ := mem_apex_earlier context j.val hq
    rcases Nat.lt_or_ge k.val i.val with hki | hki
    · exact Or.inl (apex_earlier_mem context i.val k hki)
    · obtain rfl : k = i := Fin.ext (by omega)
      exact Or.inr rfl
  | claim i tip =>
    simp only [receiverPrior] at hq ⊢
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp hq
    rcases Nat.lt_or_ge k.val i.val with hki | hki
    · exact Or.inl (apex_earlier_mem context i.val k hki)
    · obtain rfl : k = i := Fin.ext (by have := k.isLt; omega)
      exact Or.inr rfl
  | claimRet i first => exact (cellsBefore_zero first hq).elim
  | ret i j next => exact cellsBefore_step i.isLt next hq
  | retCd i j last first => exact (cellsBefore_zero first hq).elim
  | cd i j next => exact cellsBefore_step i.isLt next hq

theorem station_prior (r : SelectStationRole) :
    (r.sourcePrefix.take r.slot.val).map Prod.fst =
      selPre r.side r.odd r.frame r.word.bits.length r.column.val r.trace.row r.slot.val := by
  unfold SelectStationRole.sourcePrefix selPre
  rw [← List.map_take, List.take_take, Nat.min_eq_left (Nat.le_succ _), List.map_map]
  rfl

theorem station_full (r : SelectStationRole) :
    r.sourcePrefix.map Prod.fst =
      selPre r.side r.odd r.frame r.word.bits.length r.column.val r.trace.row (r.slot.val+1) := by
  unfold SelectStationRole.sourcePrefix selPre
  rw [List.map_map]
  rfl

theorem station_position (r : SelectStationRole) :
    r.position = r.frame.place (Position.translate
      (cbpStationOrigin r.side r.odd r.word.bits.length r.column.val)
      (((cbpData r.side r.odd).slots r.trace.row.b r.trace.row.bp)[r.slot.val]'r.slot.isLt).1) := by
  simp only [SelectStationRole.position, SelectStationRole.localPosition, SelectStationRole.station,
    CbpStationRole.localPosition, CbpStationRole.sourceSlot]

/-- The SELECT prior step at `slot+1` of the same parameters. -/
theorem selPre_step (r : SelectStationRole) {q : Position 3}
    (h : q ∈ selPre r.side r.odd r.frame r.word.bits.length r.column.val r.trace.row
      (r.slot.val+1)) :
    q ∈ (r.sourcePrefix.take r.slot.val).map Prod.fst ∨ q = r.position := by
  rw [station_prior]
  unfold selPre at h ⊢
  rcases prefix_step r.slot.isLt h with h | h
  · exact Or.inl h
  · exact Or.inr (h.trans (station_position r).symm)

/-- `selPre_step` with the parameters given by equalities (no dependent rewriting). -/
theorem selPre_step' (r : SelectStationRole) {side : Fin 4} {odd : Bool} {frame : NativeFrame}
    {len col : Nat} {row : Tile.Construction.Select.Select.Row}
    (hs : r.side = side) (ho : r.odd = odd) (hf : r.frame = frame)
    (hl : r.word.bits.length = len) (hc : r.column.val = col) (hr : r.trace.row = row)
    {q : Position 3} (h : q ∈ selPre side odd frame len col row (r.slot.val+1)) :
    q ∈ (r.sourcePrefix.take r.slot.val).map Prod.fst ∨ q = r.position := by
  subst hs ho hf hl hc hr
  exact selPre_step r h

theorem moves_cells (r : SelectReturnRole) :
    r.moves.map Prod.fst = retCells r.side r.odd r.word.bits.length r.exit.column.val r.extra := by
  unfold SelectReturnRole.moves retCells
  split_ifs
  · simp [Dispatch.CbpExit.extraMoves]
  · simp [Dispatch.CbpExit.returnMoves, List.map_map, Function.comp_def]

theorem extra_place (r : SelectReturnRole) :
    (r.exit.extraMoves.map fun m => r.frame.place m.1) =
      [r.frame.place (Position.translate
        (cbpStationOrigin r.side r.odd r.word.bits.length r.exit.column.val)
        (Tile.Checker.TreeStock.pos 31 2 0))] := by
  simp only [Dispatch.CbpExit.extraMoves, List.map_cons, List.map_nil]

theorem moves_place (r : SelectReturnRole) (k : Nat) :
    ((r.moves.take k).map fun m => r.frame.place m.1) =
      ((retCells r.side r.odd r.word.bits.length r.exit.column.val r.extra).take k).map
        r.frame.place := by
  rw [← moves_cells, ← List.map_take, List.map_map]
  rfl

/-- The prior cells of a return role in parameter form. -/
theorem return_prior (r : SelectReturnRole) (choice : EntryRef) :
    (AuthSource.selectReturn (code := code) (hcode := hcode) (hseed := hseed) r choice).prior =
      retPrior r.side r.odd r.frame r.word.bits.length r.exit.column.val r.extra r.index.val := by
  show (if r.extra then [] else r.exit.extraMoves.map fun m => r.frame.place m.1) ++
      ((r.moves.take r.index.val).map fun m => r.frame.place m.1) = _
  rw [extra_place, moves_place]
  rfl

theorem getElem_of_map_eq {α β : Type} {l : List (α × β)} {c : List α} (e : l.map Prod.fst = c)
    (i : Nat) (hi : i < c.length) (hl : i < l.length) :
    c.get ⟨i, hi⟩ = (l.get ⟨i, hl⟩).1 := by
  subst e
  simp

theorem retCells_length (r : SelectReturnRole) :
    r.index.val < (retCells r.side r.odd r.word.bits.length r.exit.column.val r.extra).length := by
  rw [← moves_cells, List.length_map]
  exact r.index.isLt

theorem return_position' (r : SelectReturnRole) :
    r.position = r.frame.place
      ((retCells r.side r.odd r.word.bits.length r.exit.column.val r.extra)[r.index.val]'
        (retCells_length r)) := by
  have h := getElem_of_map_eq (moves_cells r) r.index.val (retCells_length r) r.index.isLt
  rw [List.get_eq_getElem] at h
  rw [h]
  rfl

theorem getElem_singleton_of {α : Type} {l : List α} {x : α} (hl : l = [x]) (i : Nat)
    (hi : i < l.length) : l[i] = x := by
  subst hl
  simp

/-- **The return prior step**, with parameters given by equalities. -/
theorem ret_prior_step (r : SelectReturnRole) {side : Fin 4} {odd : Bool} {frame : NativeFrame}
    {len col : Nat} (hs : r.side = side) (ho : r.odd = odd) (hf : r.frame = frame)
    (hl : r.word.bits.length = len) (hc : r.exit.column.val = col) {extra : Bool} {k : Nat}
    (hstep : (r.extra = extra ∧ k = r.index.val+1) ∨
      (r.extra = true ∧ extra = false ∧ r.index.val+1 = r.moves.length ∧ k = 0))
    {q : Position 3} (h : q ∈ retPrior side odd frame len col extra k) :
    q ∈ retPrior r.side r.odd r.frame r.word.bits.length r.exit.column.val r.extra r.index.val ∨
      q = r.position := by
  subst hs ho hf hl hc
  rcases hstep with ⟨hx, hk⟩ | ⟨hb, hx, -, hk⟩
  · subst hx hk
    unfold retPrior at h ⊢
    rcases List.mem_append.mp h with h | h
    · exact Or.inl (List.mem_append_left _ h)
    · rcases prefix_step (retCells_length r) h with h | h
      · exact Or.inl (List.mem_append_right _ h)
      · exact Or.inr (h.trans (return_position' r).symm)
  · subst hx hk
    right
    simp only [retPrior, Bool.false_eq_true, ↓reduceIte, List.take_zero, List.map_nil,
      List.append_nil, List.mem_singleton] at h
    rw [h, return_position' r]
    congr 1
    refine (getElem_singleton_of ?_ _ _).symm
    rw [hb]
    rfl

theorem retPrior_nil {side : Fin 4} {odd : Bool} {frame : NativeFrame} {len col : Nat}
    {extra : Bool} {k : Nat} (he : extra = true) (hk : k = 0) {q : Position 3}
    (h : q ∈ retPrior side odd frame len col extra k) : False := by
  subst he hk
  simp [retPrior] at h

theorem pieces_step {l l' : List StringMove} {F F' : NativeFrame} {i j : Nat} (hi : i < l.length)
    (hj : j = i + 1) (htake : l'.take j = l.take (i+1)) (hF : F' = F) {q : Position 3}
    (h : q ∈ (l'.take j).map fun m => F'.place m.1) :
    q ∈ (l.take i).map (fun m => F.place m.1) ∨ q = F.place l[i].1 := by
  rw [htake, hF] at h
  exact prefix_step hi h

theorem dispatch_pending {parent child : Dispatch.Occurrence}
    (h : Dispatch.PendingRefinement parent child) :
    parent.frame = child.frame ∧ parent.source.moves.take (parent.index.val+1) =
      child.source.moves.take (parent.index.val+1) := by
  unfold Dispatch.PendingRefinement at h
  unfold Dispatch.Occurrence.frame
  split at h
  next root phase c before root' phase' c' after hp hc =>
    obtain ⟨hr, hph, -, -, -, -, ht⟩ := h
    refine ⟨?_, ht⟩
    rw [hp, hc]
    subst hr
    show root.phaseFrame phase.val = root.phaseFrame phase'.val
    rw [hph]
  · exact h.elim

theorem fanBranch_first {parent child : Dispatch.Occurrence} (h : Dispatch.FanBranch parent child) :
    child.index.val = 0 := by
  unfold Dispatch.FanBranch at h
  split at h
  · exact h.2.1
  · exact h.elim

theorem outgoingJoin_first {parent : Dispatch.Occurrence} {child : Occurrence}
    (h : Dispatch.OutgoingJoin parent child) : child.index.val = 0 := by
  unfold Dispatch.OutgoingJoin at h
  split at h
  · exact h.2.2.2.2.1
  · exact h.elim

theorem outgoing_pending {parent child : Occurrence} (h : PendingRefinement parent child) :
    (parent.source.moves parent.frame.turn).take (parent.index.val+1) =
      (child.source.moves child.frame.turn).take (parent.index.val+1) := by
  unfold PendingRefinement at h
  split at h
  · exact h.2.2.2.2.2.2.2
  · exact h.elim

theorem dispatch_prior_step {before after : Dispatch.Occurrence}
    (h : Dispatch.SourceSuccessor before after) {q : Position 3}
    (hq : q ∈ (AuthSource.dispatch (code := code) (hcode := hcode) (hseed := hseed) after).prior) :
    q ∈ (AuthSource.dispatch (code := code) (hcode := hcode) (hseed := hseed) before).prior ∨
      q = before.position := by
  change q ∈ (after.source.moves.take after.index.val).map (fun m => after.frame.place m.1) at hq
  change q ∈ (before.source.moves.take before.index.val).map (fun m => before.frame.place m.1) ∨
    q = before.frame.place (before.source.moves[before.index.val]'before.index.isLt).1
  rcases h.graph with ⟨source, index, -⟩ | ⟨index, refine, -⟩ | ⟨-, -, first, -⟩ | ⟨branch⟩
  · refine pieces_step before.index.isLt index ?_ ?_ hq
    · rw [index, ← source]
    · unfold Dispatch.Occurrence.frame; rw [source]
  · obtain ⟨hF, htake⟩ := dispatch_pending refine
    exact pieces_step before.index.isLt index (index ▸ htake.symm) hF.symm hq
  · rw [first] at hq; exact (take_zero_map hq).elim
  · rw [fanBranch_first branch] at hq
    exact (take_zero_map hq).elim

theorem outgoing_prior_step {before after : Occurrence} (h : SourceSuccessor before after)
    {q : Position 3}
    (hq : q ∈ (AuthSource.outgoing (code := code) (hcode := hcode) (hseed := hseed) after).prior) :
    q ∈ (AuthSource.outgoing (code := code) (hcode := hcode) (hseed := hseed) before).prior ∨
      q = before.position := by
  change q ∈ ((after.source.moves after.frame.turn).take after.index.val).map
    (fun m => after.frame.place m.1) at hq
  change q ∈ ((before.source.moves before.frame.turn).take before.index.val).map
    (fun m => before.frame.place m.1) ∨
    q = before.frame.place ((before.source.moves before.frame.turn)[before.index.val]'
      before.index.isLt).1
  rcases h.graph with ⟨source, frame, index, -⟩ | ⟨frame, index, refine, -⟩ |
      ⟨-, -, -, first, -⟩ | ⟨-, -, first, -⟩
  · refine pieces_step before.index.isLt index ?_ frame.symm hq
    rw [index, ← source, ← frame]
  · exact pieces_step before.index.isLt index (index ▸ (outgoing_pending refine).symm)
      frame.symm hq
  · rw [first] at hq; exact (take_zero_map hq).elim
  · rw [first] at hq; exact (take_zero_map hq).elim

/-- **Prior step.** Along every source edge `s₀ → s`, a source-earlier cell of `s` is a
source-earlier cell of `s₀` or the cell of `s₀`. -/
theorem prior_step {ref : EntryRef} {s₀ s : AuthSource code hcode hseed}
    (h : AuthSourceEdge ref s₀ s) {q : Position 3} (hq : q ∈ s.prior) :
    q ∈ s₀.prior ∨ q = s₀.move.1 := by
  cases h with
  | receiver context before after edge => exact receiver_prior_step edge hq
  | receiverSelect context index after last word side parity frame column first =>
    change q ∈ (after.sourcePrefix.take after.slot.val).map Prod.fst at hq
    rw [first] at hq
    exact (take_zero_map hq).elim
  | selectStation before after oldChoice newChoice edge choice =>
    change q ∈ (after.sourcePrefix.take after.slot.val).map Prod.fst at hq
    change q ∈ (before.sourcePrefix.take before.slot.val).map Prod.fst ∨ q = before.position
    rcases edge with ⟨word, side, odd, frame, column, row, -, -, next⟩ | ⟨refinement, next⟩ |
      ⟨-, -, -, -, -, first, -, -, -⟩
    · rw [station_prior, next] at hq
      exact selPre_step' before side odd frame (congrArg (fun w => w.bits.length) word) column
        row hq
    · rw [next, ← refinement.2.2.2.2.2.2.2.2, station_full] at hq
      exact selPre_step before hq
    · rw [first] at hq
      exact (take_zero_map hq).elim
  | selectReset before after choice edge =>
    rw [return_prior] at hq
    exact (retPrior_nil edge.2.2.2.2.2.2.2.2.2.1 edge.2.2.2.2.2.2.2.2.2.2 hq).elim
  | selectReturn before after choice edge =>
    obtain ⟨word, side, odd, frame, column, -, -, -, -, hstep⟩ := edge
    rw [return_prior] at hq
    change q ∈ (AuthSource.selectReturn (code := code) (hcode := hcode) (hseed := hseed)
      before choice).prior ∨ q = before.position
    rw [return_prior]
    refine ret_prior_step before side odd frame (congrArg (fun w => w.bits.length) word) column
      ?_ hq
    rcases hstep with ⟨hx, hk⟩ | ⟨hb, ha, hlast, hk⟩
    · exact Or.inl ⟨hx, hk⟩
    · exact Or.inr ⟨hb, ha, hlast, hk⟩
  | selectDispatch before choice after root phase column trace piece body last word sender job
      version anchor side parity frame phaseZero columnZero first pending =>
    change q ∈ (after.source.moves.take after.index.val).map (fun m => after.frame.place m.1) at hq
    rw [first] at hq
    exact (take_zero_map hq).elim
  | dispatch before after edge => exact dispatch_prior_step edge hq
  | dispatchOutgoing before after edge =>
    change q ∈ ((after.source.moves after.frame.turn).take after.index.val).map
      (fun m => after.frame.place m.1) at hq
    rw [outgoingJoin_first edge.graph] at hq
    exact (take_zero_map hq).elim
  | outgoing before after edge => exact outgoing_prior_step edge hq
  | outgoingReceiver before context column index target last gate firstColumn first =>
    change q ∈ receiverPrior (hcode := hcode) (hseed := hseed) context (.q6 column index) at hq
    simp only [receiverPrior] at hq
    rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨d, hd, -⟩ := mem_q6_earlier context column hq
      omega
    · exact (cellsBefore_zero first hq).elim

/-- **SeedGate.** The seed Q6 first frame places the local gate `(-1,1,0)` at the seed gate
position of the same branch. -/
theorem seed_gate (b : Fin 4) :
    (seedQ6FirstFrame code hseed b).place (Tile.Checker.TreeStock.pos (-1) 1 0) =
      seedQ6GatePosition code hseed b := by
  unfold seedQ6FirstFrame seedQ6GatePosition Tile.Construction.Seed.MacroSeedDecode.placeR5
      Tile.Construction.Seed.Columns.gateCell
  simp only [NativeFrame.place]
  funext i
  fin_cases b <;> fin_cases i <;>
    simp [Position.translate, Tile.Construction.Seed.MacroSeedCensus.rho,
        Tile.Construction.Seed.MacroSeedLane.sideIdx, Tile.Construction.Native.QT.rhoPow,
        Tile.Construction.Native.QT.rho,
      Tile.Construction.Native.QT.comp, QuarterTurn.rotatePosition, Tile.Checker.TreeStock.pos,
          Matrix.vecHead,
      Matrix.vecTail, Tile.Construction.Seed.Columns.pos,
          Tile.Construction.Seed.MacroSeedCensus.pos] <;> ring

/-- An `Initial` source has no source-earlier cell. -/
theorem initial_prior {par self : EntryRef} {s : AuthSource code hcode hseed}
    (h : s.Initial par self) {q : Position 3} (hq : q ∈ s.prior) : False := by
  cases s with
  | receiver context role =>
    cases role with
    | q6 column index =>
      obtain ⟨-, -, -, -, -, -, -, -, hc, hi⟩ := h
      change q ∈ receiverPrior (hcode := hcode) (hseed := hseed) context (.q6 column index) at hq
      simp only [receiverPrior] at hq
      rcases List.mem_append.mp hq with hq | hq
      · obtain ⟨d, hd, -⟩ := mem_q6_earlier context column hq
        omega
      · exact cellsBefore_zero hi hq
    | _ => exact (h : False).elim
  | _ => exact (h : False).elim

/-- An `Initial` source's predecessor cell is the seed gate of its anchor. -/
theorem initial_gate {par self : EntryRef} {s : AuthSource code hcode hseed}
    (h : s.Initial par self) :
    ∃ anchor : SeedQ6Anchor code hcode hseed,
      s.predCell = seedQ6GatePosition code hseed anchor.branch := by
  obtain ⟨context, role, hs, hpred⟩ := initial_predCell h
  subst hs
  cases role with
  | q6 column index =>
    obtain ⟨anchor, -, -, -, hframe, -⟩ := h
    refine ⟨anchor, ?_⟩
    rw [hpred]
    unfold ReceiverContext.gatePosition
    rw [← Tile.Construction.Tower.PredSeams.firstFrame_place, hframe, seed_gate]
  | _ => exact (h : False).elim

/-- Every recipe of a need is sited at the need: its writer's cell is the need cell, or the
need cell is a seed cell. -/
theorem recipe_site {target : Stage code} {need : Need}
    (r : Recipe code hcode hseed target need) :
    (∃ s, r.writer = some s ∧ s.move.1 = need.position) ∨
      ∃ tile, (simulator code hcode hseed).seed need.position = some tile := by
  cases r with
  | receiver context phase need writer allowed site => exact Or.inl ⟨_, rfl, site⟩
  | selectReceiver context data need writer allowed word side parity frame site =>
    exact Or.inl ⟨_, rfl, site⟩
  | incoming context phase need allowed gate writer target last gateRef sameSource frame site =>
    exact Or.inl ⟨_, rfl, site⟩
  | seed context phase need allowed anchor word receiver side frame gate tile present =>
    right
    refine ⟨tile, ?_⟩
    unfold Tile.Construction.Prefix.DecoderWitness.FullAtomAt at present
    exact present
  | dispatchPrevious root phase need writer previous site => exact Or.inl ⟨_, rfl, site⟩
  | selectPhaseZero root phase need zero final choice writer allowed word owner side parity frame
      body last site => exact Or.inl ⟨_, rfl, site⟩
  | fanOutgoing context frame need gate writer root live bay source word kind nativeFrame allowed
      site => exact Or.inl ⟨_, rfl, site⟩
  | outgoing context frame need gate writer target last sameSource sameFrame site =>
    exact Or.inl ⟨_, rfl, site⟩
  | delayFinal context frame need gate writer run deposit source target last allowed writerFrame
      site => exact Or.inl ⟨_, rfl, site⟩

section Tower

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

theorem node_move {c : history.NonseedOccurrence} (reg : AuthRegistration history c) :
    reg.source.move.1 = (history.placement c).position :=
  congrArg Prod.fst reg.node_eq

/-- An occurrence of smaller rank is placed in every finite past. -/
theorem placed_present {a c : history.NonseedOccurrence} (h : history.rank a < history.rank c)
    (past : history.FinitePast c) :
    past.state.1 (history.placement a).position = some (history.placement a).tile := by
  obtain ⟨state, prun⟩ := past
  exact prun.final_value_of_mem (simulator code hcode hseed)
    (Tile.Construction.Tower.KeptHistory.placement_mem_placementsBefore history (a := a) (b := c) h)

/-- Seed cells are occupied in every finite past. -/
theorem seed_present {c : history.NonseedOccurrence} (past : history.FinitePast c)
    {x : Position 3} {t : TileType 3 (GluePort String)}
    (h : (simulator code hcode hseed).seed x = some t) : past.state.1 x = some t := by
  obtain ⟨state, prun⟩ := past
  exact prun.isSubconfiguration (simulator code hcode hseed) x t h

/-- **PriorCellsEarlier** (the source analysis §6.2). On the corrected tower, every source-earlier
cell of a registered occurrence `p` is the cell of an occurrence of smaller rank. -/
theorem prior_cells_earlier {raw : RawSkeleton history} {N : Nat} (T : Tower raw N) :
    ∀ (k : Nat) (p : history.NonseedOccurrence) (hp : history.rank p < N),
      history.rank p = k → ∀ q ∈ (T.1 p hp).source.prior,
        ∃ a : history.NonseedOccurrence, history.rank a < history.rank p ∧
          (history.placement a).position = q := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro p hp hk q hq
    obtain ⟨-, ⟨-, hseedC, hbirthC⟩, -, -⟩ := T.2 p hp
    cases href : (raw.parent p).atom.ref with
    | seed a => exact (initial_prior (hseedC a href) hq).elim
    | birth m =>
      obtain ⟨par, hpp, -, he⟩ := hbirthC m href
      rcases prior_step he hq with h | h
      · obtain ⟨a, ha, hpos⟩ := ih (history.rank par) (hk ▸ hpp) par (lt_trans hpp hp) rfl q h
        exact ⟨a, lt_trans ha hpp, hpos⟩
      · exact ⟨par, hpp, (node_move _).symm.trans h.symm⟩

/-- **Lemma M** (`docs/r5-sender-fibre-proof.md` §2.3, the source analysis §6.2). On the corrected
tower, every blocked cell of a registered occurrence `p` is occupied in every finite past of every
later occurrence `c`. -/
theorem blk_occupied {raw : RawSkeleton history} {N : Nat} (T : Tower raw N)
    (p c : history.NonseedOccurrence) (hp : history.rank p < N)
    (hpc : history.rank p < history.rank c) (past : history.FinitePast c) (q : Position 3)
    (hq : q ∈ (T.1 p hp).source.Blk) : past.state.1 q ≠ none := by
  have occ : ∀ a : history.NonseedOccurrence, history.rank a < history.rank c →
      past.state.1 (history.placement a).position ≠ none := by
    intro a ha
    rw [placed_present ha past]
    exact Option.some_ne_none _
  have seedocc : ∀ x t, (simulator code hcode hseed).seed x = some t → past.state.1 x ≠ none := by
    intro x t h
    rw [seed_present past h]
    exact Option.some_ne_none _
  obtain ⟨-, ⟨-, hseedC, hbirthC⟩, -, hmat⟩ := T.2 p hp
  unfold AuthSource.Blk at hq
  rcases List.mem_cons.mp hq with hq | hq
  · subst hq
    cases href : (raw.parent p).atom.ref with
    | seed a =>
      obtain ⟨anchor, hg⟩ := initial_gate (hseedC a href)
      rw [hg]
      exact seedocc _ _ anchor.gate_present
    | birth m =>
      obtain ⟨par, hpp, -, he⟩ := hbirthC m href
      rw [← Tile.Construction.Tower.PredSeams.edge_predCell' he, node_move]
      exact occ par (lt_trans hpp hpc)
  rcases List.mem_append.mp hq with hq | hq
  · cases hst : stage (T.1 p hp).source with
    | none =>
      rw [hst] at hq
      simp at hq
    | some target =>
      rw [hst] at hq
      simp only [Option.elim] at hq
      obtain ⟨need, hneed, rfl⟩ := List.mem_map.mp hq
      obtain ⟨i, rfl⟩ := List.get_of_mem hneed
      obtain ⟨mp⟩ := hmat target hst
      rcases recipe_site (mp.recipe i) with ⟨s, hw, hsite⟩ | ⟨tile, hseedp⟩
      · have w := (mp.realized i).writer s hw
        rw [← hsite, ← w.source_eq, node_move]
        exact occ w.occurrence
          (lt_of_lt_of_le w.earlier (le_trans mp.at_or_before (le_of_lt hpc)))
      · exact seedocc _ _ hseedp
  · obtain ⟨a, ha, rfl⟩ := prior_cells_earlier T _ p hp rfl q hq
    exact occ a (lt_trans ha hpc)

end Tower

end

end Tile.Construction.Tower.BlockedOccupied



end

-- source: Tile.Construction.Orientation.Fan
section

set_option autoImplicit false

namespace Tile.Construction.Orientation.Fan

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Labels.Inventory

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Family.OwnedCore (HeadIn)

open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock nonblank)

open Tile.Construction.Family.OwnedFrame (turnJ turnJ_opp tile_face)

open Tile.Construction.Passes.Fan.SpellWord (fanTok bfTok)

open Tile.Construction.Passes.Fan.SpellInj (Apart apart_ne labelName_injective)

attribute [local irreducible] Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairStock.E
    Tile.Construction.Passes.Delay.DepositRepairStock.N starInventory

theorem fanTile_face (s : Fin 4) (t : PhysicalTile 3 Label) (d : Direction 3) :
    fanTile s t (turnJ (Tile.Construction.Passes.Fan.String.outerFrame s) d) =
      (t d).map fun g => Tile.Construction.Frames.Frozen.label
          (Tile.Construction.Passes.Fan.String.outerFrame s)
          (Tile.Construction.Passes.Fan.String.labelName s g) := by
  unfold fanTile
  rw [tile_face]
  change ((t d).map (Tile.Construction.Passes.Fan.String.labelName s)).map _ = _
  rw [Option.map_map]
  rfl

/-- **Every tile of the installed FAN family of side `s` is `fanTile s t`, `t` FAN-owned.** -/
theorem mem_fan_stock (s : Fin 4) (u : PhysicalTile 3 String)
    (hu : u ∈ (r5Inventory.family (Fam.fan s)).stock) :
    ∃ t ∈ Tile.Construction.Passes.Fan.String.ownFamily.stock, u = fanTile s t := by
  change u ∈ (Tile.Construction.Passes.Fan.String.family s).stock at hu
  obtain ⟨w, hw, rfl⟩ := (Tile.Construction.Passes.Fan.String.mem_family_iff s u).mp hu
  obtain ⟨t, ht, rfl⟩ := (Tile.Construction.Passes.Fan.String.mem_sourceFamily_iff s w).mp hw
  exact ⟨t, ht, rfl⟩

theorem labelName_fanHead (s : Fin 4) (g : Label) (hg : isBF g = false) :
    ∃ r, Tile.Construction.Passes.Fan.String.labelName s g = "c43-r1-" ++ (fanTok s ++ r) := by
  rw [Tile.Construction.Passes.Fan.SpellWord.labelName_eq_word]
  (open Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.Spelling Tile.Construction.Labels.ReplaceChunks in (
      
          rcases g with
            ⟨(⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ |
              ⟨⟨_, _, _, _, _⟩, _⟩ | ⟨⟨_, _, _, _, _⟩, _⟩ | ⟨⟨_, _, _, _, _⟩, _⟩ |
              ⟨⟨_, _, _, _, _⟩, _⟩ | ⟨⟨_, _, _, _, _⟩, _⟩ | ⟨⟨_, _, _, _, _⟩, _⟩ |
              ⟨⟨_, _, _, _, _⟩, _, _⟩)⟩ |
            ⟨_, _, (_ | _ | _)⟩ | ⟨_, _, _, (_ | _ | _)⟩ | ⟨_, (_ | _)⟩ | ⟨_, (_ | _ | _)⟩ |
            ⟨_, (_ | _ | _ | _ | ⟨_, _⟩ | _)⟩ | ⟨_, _⟩ | _ | _)) <;> simp only [isBF, Bool.true_eq_false] at hg <;>
    simp only [Tile.Construction.Passes.Fan.SpellWord.word,
        Tile.Construction.Passes.Fan.SpellWord.northWord,
        Tile.Construction.Passes.Fan.SpellWord.baseW,
      Tile.Construction.Passes.Fan.SpellWord.tupW, Tile.Construction.Passes.Fan.SpellWord.oneW,
          Tile.Construction.Passes.Fan.SpellWord.routeW,
      Tile.Construction.Passes.Fan.SpellWord.renderW, List.map_cons,
          Tile.Construction.Passes.Fan.SpellWord.pieceStr,
      Tile.Construction.Labels.ReplaceChunks.concat_cons] <;> exact ⟨_, rfl⟩

theorem labelName_bfHead (s : Fin 4) (g : Label) (hg : isBF g = true) :
    ∃ r, Tile.Construction.Passes.Fan.String.labelName s g = "c43-r1-" ++ (bfTok s ++ r) := by
  rw [Tile.Construction.Passes.Fan.SpellWord.labelName_eq_word]
  (open Tile.Construction.Passes Tile.Construction.Passes.Fan Tile.Construction.Passes.Fan.Spelling Tile.Construction.Labels.ReplaceChunks in (
      
          rcases g with
            ⟨(⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ |
              ⟨⟨_, _, _, _, _⟩, _⟩ | ⟨⟨_, _, _, _, _⟩, _⟩ | ⟨⟨_, _, _, _, _⟩, _⟩ |
              ⟨⟨_, _, _, _, _⟩, _⟩ | ⟨⟨_, _, _, _, _⟩, _⟩ | ⟨⟨_, _, _, _, _⟩, _⟩ |
              ⟨⟨_, _, _, _, _⟩, _, _⟩)⟩ |
            ⟨_, _, (_ | _ | _)⟩ | ⟨_, _, _, (_ | _ | _)⟩ | ⟨_, (_ | _)⟩ | ⟨_, (_ | _ | _)⟩ |
            ⟨_, (_ | _ | _ | _ | ⟨_, _⟩ | _)⟩ | ⟨_, _⟩ | _ | _)) <;> simp only [isBF, Bool.false_eq_true] at hg <;>
    simp only [Tile.Construction.Passes.Fan.SpellWord.word,
        Tile.Construction.Passes.Fan.SpellWord.renderW, List.map_cons,
      Tile.Construction.Passes.Fan.SpellWord.pieceStr,
          Tile.Construction.Labels.ReplaceChunks.concat_cons] <;> exact ⟨_, rfl⟩

theorem tok_apart : ∀ s s' : Fin 4, s ≠ s' → Apart (fanTok s) (fanTok s') ∧
    Apart (bfTok s) (bfTok s') := by
  decide +kernel

theorem fan_bf_apart : ∀ s s' : Fin 4, Apart (fanTok s) (bfTok s') ∧
    Apart (bfTok s) (fanTok s') := by
  decide +kernel

theorem head_or (s : Fin 4) (g : Label) :
    ∃ T r, Tile.Construction.Passes.Fan.String.labelName s g = "c43-r1-" ++ (T ++ r) ∧
      ((isBF g = false ∧ T = fanTok s) ∨ (isBF g = true ∧ T = bfTok s)) := by
  cases hb : isBF g
  · obtain ⟨r, hr⟩ := labelName_fanHead s g hb
    exact ⟨_, r, hr, Or.inl ⟨rfl, rfl⟩⟩
  · obtain ⟨r, hr⟩ := labelName_bfHead s g hb
    exact ⟨_, r, hr, Or.inr ⟨rfl, rfl⟩⟩

/-- **A framed FAN side spelling determines the side and the typed label.** -/
theorem framed_inj {s s' : Fin 4} {g g' : Label}
    (h : Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Fan.String.outerFrame s)
        (Tile.Construction.Passes.Fan.String.labelName s g) =
      Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Fan.String.outerFrame s')
          (Tile.Construction.Passes.Fan.String.labelName s' g')) :
    s = s' ∧ g = g' := by
  by_cases hs : s = s'
  · subst hs
    exact ⟨rfl, labelName_injective s (Tile.Construction.Frames.Frozen.label_injective _ h)⟩
  · exfalso
    obtain ⟨T, r, hr, hT⟩ := head_or s g
    obtain ⟨T', r', hr', hT'⟩ := head_or s' g'
    rw [hr, hr'] at h
    unfold Tile.Construction.Frames.Frozen.label at h
    simp only [String.append_assoc] at h
    have h2 := (String.append_right_inj _).mp h
    have hA : Apart T T' := by
      rcases hT with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rcases hT' with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact (tok_apart s s' hs).1
      · exact (fan_bf_apart s s').1
      · exact (fan_bf_apart s s').2
      · exact (tok_apart s s' hs).2
    exact apart_ne hA _ _ h2

theorem fanTok_lit (s : Fin 4) (r : String) :
    "c43-r1-" ++ (fanTok s ++ r) = "c43-r1-FAN" ++ (toString s.val ++ r) := by
  simp only [fanTok, ← String.append_assoc, String.reduceAppend]

/-- FAN-token labels lie in the FAN namespace `HA`. -/
theorem headIn_HA (s : Fin 4) (g : Label) (hg : isBF g = false) (j : Fin 4) :
    HeadIn Tile.Construction.Family.FNs.HA (Tile.Construction.Frames.Frozen.label j
        (Tile.Construction.Passes.Fan.String.labelName s g)) := by
  obtain ⟨r, hr⟩ := labelName_fanHead s g hg
  refine ⟨"c43-r1-FAN", List.Mem.head _, ?_⟩
  rw [Tile.Construction.Frames.Frozen.label, hr, fanTok_lit, String.append_assoc,
      String.toList_append]
  exact List.prefix_append _ _

theorem serial_label {xs : List Tile.Construction.Passes.Fan.StructuralGuide.Pt}
    {producer : Tile.Construction.Passes.Fan.StructuralGuide.Pt}
    {incoming : Label} {edge : Nat → Label} {finalPort : Option (Direction 3 × Label)}
    {i : Fin xs.length} {e : Direction 3} {g : Label}
    (h : Tile.Construction.Passes.Fan.Route.serialTile xs producer incoming edge finalPort i e =
        some g) :
    g = incoming ∨ (∃ k, g = edge k) ∨ ∃ d, finalPort = some (d, g) := by
  simp only [Tile.Construction.Passes.Fan.Route.serialTile] at h
  by_cases h1 : e = Tile.Construction.Passes.Fan.StructuralGuide.toward
      (Tile.Construction.Passes.Fan.Route.point xs i)
      (Tile.Construction.Passes.Fan.Route.prior xs producer i)
  · rw [if_pos h1] at h
    cases h
    split
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨_, rfl⟩)
  · rw [if_neg h1] at h
    split at h
    · rename_i hout
      split at hout
      · cases hout
        split_ifs at h
        cases h
        exact Or.inr (Or.inl ⟨_, rfl⟩)
      · split_ifs at h
        cases h
        exact Or.inr (Or.inr ⟨_, hout⟩)
    · simp at h

theorem role_shared (p : Parity) (r : Tile.Construction.Passes.Fan.StructuralRouteRoles.Role)
    (d : Direction 3) (g : Label)
    (h : Tile.Construction.Passes.Fan.StructuralRouteRoles.roleTile p r d = some g)
    (hs : Tile.Construction.Passes.Fan.OpenFaces.SharedStationLabel g) : ∃ q, g = .bfLaunch q := by
  cases r with
  | tail i =>
      dsimp only [Tile.Construction.Passes.Fan.StructuralRouteRoles.roleTile] at h
      rcases serial_label h with rfl | ⟨k, rfl⟩ | ⟨d', hd'⟩
      · ((
            first
                | (exfalso; exact hs)
                | exact ⟨_, rfl⟩))
      · ((
            first
                | (exfalso; exact hs)
                | exact ⟨_, rfl⟩))
      · cases hd'; ((
                       first
                           | (exfalso; exact hs)
                           | exact ⟨_, rfl⟩))
  | tailFork =>
      dsimp only [Tile.Construction.Passes.Fan.StructuralRouteRoles.roleTile,
          Tile.Construction.Passes.Fan.Route.tailForkTile] at h
      split_ifs at h <;> cases h <;> ((
                                         first
                                             | (exfalso; exact hs)
                                             | exact ⟨_, rfl⟩))
  | lowerFirst i =>
      dsimp only [Tile.Construction.Passes.Fan.StructuralRouteRoles.roleTile] at h
      rcases serial_label h with rfl | ⟨k, rfl⟩ | ⟨d', hd'⟩
      · ((
            first
                | (exfalso; exact hs)
                | exact ⟨_, rfl⟩))
      · ((
            first
                | (exfalso; exact hs)
                | exact ⟨_, rfl⟩))
      · cases hd'; ((
                       first
                           | (exfalso; exact hs)
                           | exact ⟨_, rfl⟩))
  | lowerMiddle i =>
      dsimp only [Tile.Construction.Passes.Fan.StructuralRouteRoles.roleTile] at h
      rcases serial_label h with rfl | ⟨k, rfl⟩ | ⟨d', hd'⟩
      · ((
            first
                | (exfalso; exact hs)
                | exact ⟨_, rfl⟩))
      · ((
            first
                | (exfalso; exact hs)
                | exact ⟨_, rfl⟩))
      · cases hd'; ((
                       first
                           | (exfalso; exact hs)
                           | exact ⟨_, rfl⟩))
  | west i =>
      dsimp only [Tile.Construction.Passes.Fan.StructuralRouteRoles.roleTile, westTile] at h
      split_ifs at h <;> cases h <;> ((
                                         first
                                             | (exfalso; exact hs)
                                             | exact ⟨_, rfl⟩))
  | middleFork =>
      dsimp only [Tile.Construction.Passes.Fan.StructuralRouteRoles.roleTile,
          Tile.Construction.Passes.Fan.Route.middleForkTile] at h
      split_ifs at h <;> cases h <;> ((
                                         first
                                             | (exfalso; exact hs)
                                             | exact ⟨_, rfl⟩))
  | head i =>
      dsimp only [Tile.Construction.Passes.Fan.StructuralRouteRoles.roleTile,
          Tile.Construction.Passes.Fan.Route.headTile] at h
      split_ifs at h
      · split at h
        · cases h; ((
                       first
                           | (exfalso; exact hs)
                           | exact ⟨_, rfl⟩))
        · rcases serial_label h with rfl | ⟨k, rfl⟩ | ⟨d', hd'⟩
          · ((
                first
                    | (exfalso; exact hs)
                    | exact ⟨_, rfl⟩))
          · ((
                first
                    | (exfalso; exact hs)
                    | exact ⟨_, rfl⟩))
          · cases hd'
      · rcases serial_label h with rfl | ⟨k, rfl⟩ | ⟨d', hd'⟩
        · ((
              first
                  | (exfalso; exact hs)
                  | exact ⟨_, rfl⟩))
        · ((
              first
                  | (exfalso; exact hs)
                  | exact ⟨_, rfl⟩))
        · cases hd'
  | gate k =>
      dsimp only [Tile.Construction.Passes.Fan.StructuralRouteRoles.roleTile, gateTile] at h
      split_ifs at h <;> cases h <;> ((
                                         first
                                             | (exfalso; exact hs)
                                             | exact ⟨_, rfl⟩))

/-- **Shared labels in a FAN-owned tile**: the FUP entry header label, only on `zm`, or the gate's
BF launch. -/
theorem own_shared (t : PhysicalTile 3 Label) (ht : t ∈
    Tile.Construction.Passes.Fan.String.ownFamily.stock)
    (d : Direction 3) (g : Label) (hd : t d = some g)
    (hs : Tile.Construction.Passes.Fan.OpenFaces.SharedStationLabel g) :
    (d = zm ∧ ∃ q, g = .north (.lo q .header 3)) ∨ ∃ q, g = .bfLaunch q := by
  rw [Tile.Construction.Passes.Fan.String.ownFamily, Tile.Construction.Family.Family.stock_union,
      Finset.mem_union] at ht
  rcases ht with ht | ht
  · obtain ⟨p, s, b, q, hq⟩ := (Tile.Construction.Passes.Fan.Station.mem_stationFamily_stock_iff
      t).mp ht
    rcases Tile.Construction.Passes.Fan.OpenFaces.station_face_private_or_entry p s b (q, t) hq d g
        hd with
      hp | ⟨-, -, hdz, hg⟩
    · exact absurd hs hp
    · exact Or.inl ⟨hdz, p, hg⟩
  · obtain ⟨⟨p, r⟩, rfl⟩ := Tile.Construction.Family.Family.mem_stock.mp ht
    exact Or.inr (role_shared p r d g hd hs)

theorem shared_header (q : Parity) :
    Tile.Construction.Passes.Fan.OpenFaces.SharedStationLabel (.north (.lo q .header 3)) := trivial

theorem shared_of_isBF {g : Label} (h : isBF g = true) :
    Tile.Construction.Passes.Fan.OpenFaces.SharedStationLabel g := by
  cases g <;> first | trivial | simp [isBF] at h

/-- The header label in a FAN-owned tile is on its input. -/
theorem header_input {t : PhysicalTile 3 Label} (ht : t ∈
    Tile.Construction.Passes.Fan.String.ownFamily.stock)
    {d : Direction 3} {q : Parity} (hd : t d = some (.north (.lo q .header 3))) :
    d = Tile.Construction.Passes.Fan.Orientation.input t := by
  rcases own_shared t ht d _ hd (shared_header q) with ⟨hz, -⟩ | ⟨q', hq'⟩
  · subst hz
    exact Tile.Construction.Passes.Fan.Orientation.input_of_recv ht hd rfl
  · cases hq'

/-- A FUP face label in the FAN namespace is a framed FAN header label of the same side. -/
theorem fup_fan_label {s s' : Fin 4} {k : Nat} {e : Direction 3} {g : Label}
    (hg : isBF g = false)
    (h : Tile.Construction.Passes.Fup.Contact.fupTile s' k e =
      some (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Fan.String.outerFrame s)
          (Tile.Construction.Passes.Fan.String.labelName s g))) :
    s' = s ∧ ∃ q, g = .north (.lo q .header 3) := by
  rw [Tile.Construction.Passes.Fup.Contact.fupTile_apply] at h
  obtain ⟨x, hx, hxl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨c, -, rfl⟩ := Option.map_eq_some_iff.mp hx
  by_cases hfan : c.val = 7884 ∨ c.val = 7885
  · have hq : ∃ q : Parity, Tile.Construction.Passes.Fup.String.labelName s' c =
        Tile.Construction.Passes.Fan.String.labelName s' (.north (.lo q .header 3)) := by
      rcases Tile.Construction.Passes.Fup.Contact.labelName_fan s' c hfan with h1 | h1
      · exact
          ⟨false, by rw [h1, Tile.Construction.Passes.Fan.Links.HeaderLabel.fan_header_label]; rfl⟩
      · exact
          ⟨true, by rw [h1, Tile.Construction.Passes.Fan.Links.HeaderLabel.fan_header_label]; rfl⟩
    obtain ⟨q, hq⟩ := hq
    rw [hq] at hxl
    obtain ⟨h1, h2⟩ := framed_inj (s := s') (hxl.trans rfl)
    exact ⟨h1, q, h2.symm⟩
  · exfalso
    have hl : Tile.Construction.Passes.Fup.String.labelName s' c = "c43-r1-FUP" ++
        (Tile.Construction.Passes.Fup.String.sideText s' ++ ":" ++
        Tile.Construction.Passes.Fup.G4Spell.tailG c) := by
      unfold Tile.Construction.Passes.Fup.String.labelName
          Tile.Construction.Passes.Fup.String.fupPrefix
      rw [if_neg (fun h => hfan (Or.inl h)), if_neg (fun h => hfan (Or.inr h))]
      simp only [String.append_assoc]
    obtain ⟨r, hr⟩ := labelName_fanHead s g hg
    rw [hl, hr, fanTok_lit] at hxl
    unfold Tile.Construction.Frames.Frozen.label at hxl
    simp only [String.append_assoc] at hxl
    exact apart_ne (by decide +kernel) _ _ hxl

theorem turn_symm_opp (j : Fin 4) (d : Direction 3) :
    (turnJ j).symm (turnJ j d).opposite = d.opposite := by
  rw [← turnJ_opp, Equiv.symm_apply_apply]

/-- **The FAN contact law, every side and every FAN-owned tile.** -/
theorem fan_case (s : Fin 4) (t : PhysicalTile 3 Label)
    (ht : t ∈ Tile.Construction.Passes.Fan.String.ownFamily.stock)
    (hmem : fanTile s t ∈ starInventory.stock) : Case (.fan s t ht hmem) := by
  intro u e hu hpos
  change 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw (fanTile s t)
      u e at hpos
  obtain ⟨L, hX, hT⟩ := Tile.Construction.Orientation.Projection.positive_faces _ _ _ hpos
  obtain ⟨d, rfl⟩ : ∃ d, turnJ (Tile.Construction.Passes.Fan.String.outerFrame s) d = e :=
    ⟨(turnJ (Tile.Construction.Passes.Fan.String.outerFrame s)).symm e, Equiv.apply_symm_apply _ _⟩
  rw [fanTile_face] at hX
  obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp hX
  by_cases hdi : d = Tile.Construction.Passes.Fan.Orientation.input t
  · exact Or.inl (by rw [hdi]; rfl)
  cases hbf : isBF g
  · rcases Tile.Construction.Family.FNs.fanNs_owner u hu _ _ hT (headIn_HA s g hbf _) with ⟨s'', hs''⟩ | ⟨s', hs'⟩
    · exfalso
      obtain ⟨k, -, rfl⟩ := Tile.Construction.Passes.Fup.Contact.mem_fup_stock s'' u hs''
      obtain ⟨-, q, rfl⟩ := fup_fan_label hbf hT
      exact hdi (header_input ht hg)
    · obtain ⟨t', ht', rfl⟩ := mem_fan_stock s' u hs'
      obtain ⟨d', hd'⟩ : ∃ d', turnJ (Tile.Construction.Passes.Fan.String.outerFrame s') d' =
          (turnJ (Tile.Construction.Passes.Fan.String.outerFrame s) d).opposite :=
        ⟨_, Equiv.apply_symm_apply _ _⟩
      rw [← hd', fanTile_face] at hT
      obtain ⟨g', hg', hgl⟩ := Option.map_eq_some_iff.mp hT
      obtain ⟨rfl, rfl⟩ := framed_inj hgl.symm
      have hdd : d' = d.opposite := by
        rw [← turn_symm_opp (Tile.Construction.Passes.Fan.String.outerFrame s) d, ← hd',
            Equiv.symm_apply_apply]
      subst hdd
      have hcl := Tile.Construction.Passes.Fan.Orientation.own_closure ht ht' d g hg hg' hdi
      refine Or.inr (Or.inl ⟨.fan s t' ht' hu, rfl, ?_⟩)
      change (turnJ (Tile.Construction.Passes.Fan.String.outerFrame s) d).opposite =
        turnJ (Tile.Construction.Passes.Fan.String.outerFrame s)
            (Tile.Construction.Passes.Fan.Orientation.input t')
      rw [← turnJ_opp, hcl]
  · rcases own_shared t ht d g hg (shared_of_isBF hbf) with ⟨-, q, rfl⟩ | ⟨q, rfl⟩
    · simp [isBF] at hbf
    · exact Or.inr (Or.inr ⟨s, q, hT⟩)

end Tile.Construction.Orientation.Fan



end

-- source: Tile.Construction.Tower.BirthStep
section

set_option autoImplicit false

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

namespace Tile.Construction.Tower.BirthStep

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.DecoderWitness

open Tile.Construction.Prefix.Source Tile.Construction.Passes.Cbp.Adm0

open Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Tower.BirthChain

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

export Tile.Construction.Tower.BirthChain (EdgeData)

/-- **B5 along a `dispatch` edge**: the parent's prior binding, moved up. -/
theorem dispatch_root {raw : RawSkeleton history} {n : Nat} (T : Tower raw n)
    {c : history.NonseedOccurrence} (hc : history.rank c = n)
    (parent : history.NonseedOccurrence) (hp : history.rank parent < history.rank c)
    (before after : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence)
    (hbefore : (prevOf T c hc parent hp).source = .dispatch before)
    (hedge : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.SourceSuccessor before after) :
    SelectedRootBindingPrior (prevOf T c hc) after.source.root := by
  have hdata := T.2 parent (hc ▸ hp)
  have hb : (T.1 parent (hc ▸ hp)).source = .dispatch before := hbefore
  have hbind := hdata.1 before hb
  rw [← Tile.Construction.Dispatch.Anchor.root_of_successor hedge]
  exact selectedRootBindingPrior_mono hp (fun _ _ => rfl) hbind

end Tile.Construction.Tower.BirthStep



end

-- source: Tile.Construction.Select.SeamLifts
section

set_option autoImplicit false

namespace Tile.Construction.Select.SeamLifts

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain

open Tile.Construction.Passes.Out.OutgoingSource (EntryRef WordVersion NativeFrame)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

section Assembly

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- A birth-parent source witness, with its bindings, gives `EdgeData`.  No total ancestry. -/
theorem admit_birth (raw : RawSkeleton history)
    (c p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (prev : Prior history c)
    (hpar : (raw.parent c).atom.ref = .birth (history.rank p))
    (s : AuthSource code hcode hseed)
    (node : s.move = ((history.placement c).position, (history.placement c).tile))
    (choice : s.ChoiceBound history c) (root : s.RootBound history c)
    (declared : s.DeclaredParent (.birth (history.rank p)))
    (edge : AuthSourceEdge (.birth (history.rank c)) (prev p hp).source s)
    (selected : ∀ d : DispatchOccurrence, s = .dispatch d →
      SelectedRootBindingPrior prev d.source.root) : Admitted raw c prev := by
  let reg : AuthRegistration history c := ⟨s, node, choice, root⟩
  refine ⟨reg, ?_, selected⟩
  refine ⟨?_, ?_, ?_⟩
  · change s.DeclaredParent (raw.parent c).atom.ref
    rw [hpar]
    exact declared
  · intro a ha
    rw [hpar] at ha
    cases ha
  · intro m hm
    have hpm : history.rank p = m := by
      rw [hpar] at hm
      exact EntryRef.birth.inj hm
    exact ⟨p, hp, hpm, edge⟩

/-- At a newly registered dispatch occurrence with no choice, the only nontrivial reference
field is its own birth ref. -/
theorem dispatch_none_bound (d : DispatchOccurrence)
    (c : history.NonseedOccurrence)
    (href : d.ref = .birth (history.rank c)) (hnone : d.choice = none) :
    (AuthSource.dispatch d : AuthSource code hcode hseed).ChoiceBound history c := by
  refine ⟨href, ?_, ?_⟩
  · cases hs : d.source <;>
      simp [Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence.ChoiceBinding, hs,
          hnone]
  · intro ref h
    rw [hnone] at h
    cases h

end Assembly

section RootOf

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}

end RootOf

section S2

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} (raw : RawSkeleton history) (n : ℕ)
  (T : Tower raw n)

end S2

section Context

variable {code : CanonicalTargetCode 2} (hcode : code.Valid)

end Context

section SeedShape

variable (code : CanonicalTargetCode 2) (hcode : code.Valid)

open Tile.Construction.Seed.MacroSeedWord (seedCB seedProbe)

end SeedShape

end

end Tile.Construction.Select.SeamLifts



end

-- source: Tile.Construction.Select.InteriorLift
section

set_option autoImplicit false

namespace Tile.Construction.Select.InteriorLift

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Select.SeamLifts

open Tile.Construction.Passes.Out.OutgoingSource (EntryRef)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

/-- Positive R5 contact is symmetric across the shared face. -/
theorem bond_flip (u v : TileType 3 (GluePort String)) (e : Direction 3)
    (h : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw u v e) :
    0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw v u
        e.opposite := by
  change 0 < Tile.Construction.Platform.TileNumbering.glue.bond (u e) (v e.opposite) at h
  change 0 < Tile.Construction.Platform.TileNumbering.glue.bond (v e.opposite)
      (u e.opposite.opposite)
  rw [Direction.opposite_opposite]
  obtain ⟨l, hu, hv, hs⟩ := (GluePhysics.bond_pos_iff _ _ _).mp h
  exact (GluePhysics.bond_pos_iff _ _ _).mpr ⟨l, hv, hu, hs⟩

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

section Birth

variable {raw : RawSkeleton history} {n : Nat} (T : Tower raw n)
  (c : history.NonseedOccurrence) (hc : history.rank c = n)
  (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
  (hpar : (raw.parent c).atom.ref = .birth (history.rank p))

include hpar in
/-- **The birth contact.** The child is the neighbour of its registered parent across the
reversed raw-parent face, a U* stock tile in positive contact with the parent's tile there, at
a cell outside the parent's blocked cells. -/
theorem birth_contact :
    (history.placement c).position =
        nbr (prevOf T c hc p hp).source.move.1 (raw.parent c).direction.opposite ∧
      (history.placement c).tile ∈
          Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock ∧
      0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
          (prevOf T c hc p hp).source.move.2
        (history.placement c).tile (raw.parent c).direction.opposite ∧
      (history.placement c).position ∉ (prevOf T c hc p hp).source.Blk := by
  have hnode := (prevOf T c hc p hp).node_eq
  obtain ⟨hpos, htile⟩ := Tile.Construction.Invariant.ParentPresent.parentOf_node raw hpar
  obtain ⟨past⟩ := history.finitePast_nonempty c
  have hatt := Tile.Construction.Invariant.ParentPresent.past_canAttach c past
  have hadj := (raw.parent c).adjacent
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hnode]
    change (history.placement c).position =
      nbr (history.placement p).position (raw.parent c).direction.opposite
    rw [← hpos, ← hadj]
    exact (nbr_nbr_opposite _ _).symm
  · have h := hatt.1
    rw [Tile.Construction.Platform.Construction.simulator_stock] at h
    exact h
  · rw [hnode]
    change 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
        (history.placement p).tile
      (history.placement c).tile (raw.parent c).direction.opposite
    have h := (raw.parent c).positive
    rw [Tile.Construction.Platform.Construction.simulator_glue, htile] at h
    exact bond_flip _ _ _ h
  · intro hq
    have hocc := Tile.Construction.Tower.BlockedOccupied.blk_occupied T p c (hc ▸ hp) hp past _ hq
    exact hocc hatt.2.1

end Birth

section Receiver

variable {raw : RawSkeleton history} {n : Nat} (T : Tower raw n)
  (c : history.NonseedOccurrence) (hc : history.rank c = n)
  (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
  (hpar : (raw.parent c).atom.ref = .birth (history.rank p))

end Receiver

end

end Tile.Construction.Select.InteriorLift



end

-- source: Tile.Construction.Return.KeyedReturnContact
section

set_option autoImplicit false

namespace Tile.Construction.Return.KeyedReturnContact

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.SelectKeyedRoute (Port Key Role sourceFaces spell)

open Tile.Construction.Passes.Out.BtermLiftJ (RT tileOf refSys refStock bodyM routeM blockers luTile standTile inDir recvR)

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame)

open Tile.Construction.Family.OwnedFrame (turnJ)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

theorem place_nbr (f : NativeFrame) (p : Position 3) (e : Direction 3) :
    nbr (f.place p) (turnJ f.turn e) = f.place (nbr p e) :=
  (Tile.Construction.Intake.DeliveryLinks.place_step f p e).symm

end Tile.Construction.Return.KeyedReturnContact



end

-- source: Tile.Construction.Passes.Fan.Registration
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.Registration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (pos xm xp ym yp zm zp)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Select.SeamLifts

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Fan.RouteComposition (occupiedAfter)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

theorem render_face (side : Fin 4) (t : PhysicalTile 3
    Tile.Construction.Passes.Fan.Core.Label)
    (d : Direction 3) :
    Dispatch.fanTile side t (Tile.Construction.Family.OwnedFrame.turnJ
        (Tile.Construction.Passes.Fan.String.outerFrame side) d) =
      (t d).map (fun g => Tile.Construction.Frames.Frozen.label
          (Tile.Construction.Passes.Fan.String.outerFrame side)
          (Tile.Construction.Passes.Fan.String.labelName side g)) :=
  Tile.Construction.Orientation.Fan.fanTile_face side t d

/-- Whole-inventory contact retains the entire native child tile. The
source-derived absence of a BF launch excludes the external gate branch. -/
theorem native_partner (side : Fin 4)
    (t : PhysicalTile 3 Tile.Construction.Passes.Fan.Core.Label)
    (owned : t ∈ Tile.Construction.Passes.Fan.String.ownFamily.stock)
        (noLaunch : Tile.Construction.Passes.Fan.StructuralLaunchFibre.NoLaunch t)
    (currentStock : Dispatch.fanTile side t ∈
        Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (u : PhysicalTile 3 String) (d : Direction 3)
    (stock : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (positive : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
      (Dispatch.fanTile side t) u (Tile.Construction.Family.OwnedFrame.turnJ
          (Tile.Construction.Passes.Fan.String.outerFrame side) d))
    (notInput : d ≠ Tile.Construction.Passes.Fan.Orientation.input t) :
    ∃ child ∈ Tile.Construction.Passes.Fan.String.ownFamily.stock, u = Dispatch.fanTile side child ∧
      ∃ g, t d = some g ∧ child d.opposite = some g := by
  have contact := Tile.Construction.Orientation.Fan.fan_case side t owned currentStock u
    (Tile.Construction.Family.OwnedFrame.turnJ (Tile.Construction.Passes.Fan.String.outerFrame side)
        d) stock positive
  rcases contact with input | ⟨child,tile,_⟩ | ⟨other,q,face⟩
  · exact False.elim (notInput ((Tile.Construction.Family.OwnedFrame.turnJ _).injective input))
  · cases child with
    | fan other child childOwned childStock =>
      change Dispatch.fanTile other child = u at tile
      obtain ⟨label,parentFace,childFace⟩ :=
        Tile.Construction.Orientation.Projection.positive_faces _ _ _ positive
      rw [render_face] at parentFace
      obtain ⟨g,hg,hlabel⟩ := Option.map_eq_some_iff.mp parentFace
      let d' := (Tile.Construction.Family.OwnedFrame.turnJ
          (Tile.Construction.Passes.Fan.String.outerFrame other)).symm
        (Tile.Construction.Family.OwnedFrame.turnJ (Tile.Construction.Passes.Fan.String.outerFrame
            side) d).opposite
      have direction : Tile.Construction.Family.OwnedFrame.turnJ
          (Tile.Construction.Passes.Fan.String.outerFrame other) d' =
          (Tile.Construction.Family.OwnedFrame.turnJ (Tile.Construction.Passes.Fan.String.outerFrame
              side) d).opposite :=
        Equiv.apply_symm_apply _ _
      rw [← tile,← direction,render_face] at childFace
      obtain ⟨g',hg',hlabel'⟩ := Option.map_eq_some_iff.mp childFace
      obtain ⟨sameSide,sameLabel⟩ := Tile.Construction.Orientation.Fan.framed_inj
        (hlabel.trans hlabel'.symm)
      subst other
      subst g'
      have dd : d' = d.opposite := by
        apply
            (Tile.Construction.Family.OwnedFrame.turnJ
            (Tile.Construction.Passes.Fan.String.outerFrame side)).injective
        rw [direction,Tile.Construction.Family.OwnedFrame.turnJ_opp]
      rw [dd] at hg'
      exact ⟨child,childOwned,tile.symm,g,hg,hg'⟩
  · obtain ⟨label,parentFace,childFace⟩ :=
      Tile.Construction.Orientation.Projection.positive_faces _ _ _ positive
    rw [render_face] at parentFace
    obtain ⟨g,hg,hlabel⟩ := Option.map_eq_some_iff.mp parentFace
    have names := Option.some.inj (childFace.symm.trans face)
    obtain ⟨_,equal⟩ := Tile.Construction.Orientation.Fan.framed_inj (hlabel.trans names)
    subst g
    exact False.elim (noLaunch d q hg)

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history} {N : Nat}

attribute [local irreducible] NativeSteps RouteOK
  Tile.Construction.Passes.Fan.Route.lowerPoints Tile.Construction.Passes.Fan.Route.headPoints
  Tile.Construction.Passes.Fan.StructuralRouteRoles.roleTile
      Tile.Construction.Passes.Fan.LowerWestRoute.lowerWestRoute
  Tile.Construction.Passes.Fan.LowerSteps.lowerMoveNat

attribute [local irreducible] resetNative nativeSource

end

end Tile.Construction.Passes.Fan.Registration



end

-- source: Tile.Construction.Passes.Fan.HeadRegistration
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.HeadRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (pos xm xp ym yp zm zp)

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.HeadSegments Tile.Construction.Passes.Fan.HeadBays

open Tile.Construction.Passes.Fan.HeadLocal

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Select.SeamLifts

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Out.OutgoingSource

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

theorem head_owned (p : Bool) (i : Fin (headPoints (-1)).length) :
    headTile p (-1) i ∈ Tile.Construction.Passes.Fan.String.ownFamily.stock := by
  rw [Tile.Construction.Passes.Fan.String.ownFamily,Tile.Construction.Family.Family.stock_union]
  apply Finset.mem_union_right
  exact Tile.Construction.Passes.Fan.StructuralRouteCoverage.role_mem p (.head i)

theorem head_input (p : Bool) (i : Fin (headPoints (-1)).length) :
    Tile.Construction.Passes.Fan.Orientation.input (headTile p (-1) i) =
      Tile.Construction.Passes.Fan.StructuralGuide.toward (point (headPoints (-1)) i)
        (prior (headPoints (-1)) (-1,8,5) i) := by
  obtain ⟨g,face,recv⟩ := (Tile.Construction.Passes.Fan.Orientation.head_oriented p i).1
  exact (Tile.Construction.Passes.Fan.Orientation.input_of_recv (head_owned p i) face recv).symm

/-- A source head face other than its assigned input is exactly a private
next-head edge or its actual same-bay gate wire. -/
theorem head_output (p : Bool) (i : Fin (headPoints (-1)).length)
    (d : Direction 3) (g : Label)
    (notInput : d ≠ Tile.Construction.Passes.Fan.Orientation.input (headTile p (-1) i))
    (face : headTile p (-1) i d = some g) :
    (∃ h : i.val+1 < (headPoints (-1)).length,
      d = headDirection i h ∧ g = .route p (.headEdge i.val)) ∨
    (∃ bay : Bay, forkBay (-1) (point (headPoints (-1)) i) = some bay ∧
      d = zp ∧ g = .gateWire p bay) := by
  rw [head_input] at notInput
  by_cases gate : ∃ bay : Bay, forkBay (-1) (point (headPoints (-1)) i) = some bay ∧ d = zp
  · obtain ⟨bay,fork,rfl⟩ := gate
    right
    refine ⟨bay,fork,rfl,?_⟩
    have equal : .gateWire p bay = g := by
      simpa only [headTile,fork,ite_true,Option.some.injEq] using face
    exact equal.symm
  have serial : serialTile (headPoints (-1)) (-1,8,5) (.route p .upperStart)
      (fun k => .route p (.headEdge k)) none i d = some g := by
    by_cases up : d = zp
    · subst d
      cases hb : forkBay (-1) (point (headPoints (-1)) i) with
      | some bay => exact False.elim (gate ⟨bay,hb,rfl⟩)
      | none => simpa only [headTile,hb,ite_true] using face
    · simpa only [headTile,if_neg up] using face
  left
  by_cases more : i.val+1 < (headPoints (-1)).length
  · simp only [serialTile,if_neg notInput,dif_pos more] at serial
    split at serial
    next direction => exact ⟨more,direction,(Option.some.inj serial).symm⟩
    next => simp at serial
  · simp only [serialTile,if_neg notInput,dif_neg more] at serial
    cases serial

theorem head_receiver (p : Bool) (i : Fin (headPoints (-1)).length)
    (child : PhysicalTile 3 Label)
        (owned : child ∈ Tile.Construction.Passes.Fan.String.ownFamily.stock)
    (d : Direction 3) (g : Label)
    (notInput : d ≠ Tile.Construction.Passes.Fan.Orientation.input (headTile p (-1) i))
    (face : headTile p (-1) i d = some g) (receives : child d.opposite = some g) :
    (∃ h : i.val+1 < (headPoints (-1)).length,
      d = headDirection i h ∧ child = headTile p (-1) (headNext i h)) ∨
    (∃ bay : Bay, forkBay (-1) (point (headPoints (-1)) i) = some bay ∧
      d = zp ∧ child = gateTile p bay) := by
  have canonical : child ∈
      Tile.Construction.Passes.Fan.StructuralCanonicalInventory.canonicalFanFamily.stock := by
    rw [Tile.Construction.Passes.Fan.String.own_stock_union_launchers]
    exact Finset.mem_union_left _ owned
  rcases head_output p i d g notInput face with ⟨more,direction,rfl⟩ | ⟨bay,fork,direction,rfl⟩
  · left
    refine ⟨more,direction,?_⟩
    rw [direction] at receives
    have member := Tile.Construction.Family.Family.mem_fibre.mpr ⟨canonical,receives⟩
    rw [Tile.Construction.Passes.Fan.HeadFibre.canonical_headEdge_fibre p i more] at member
    exact Finset.mem_singleton.mp member
  · right
    refine ⟨bay,fork,direction,?_⟩
    rw [direction] at receives
    change child zm = some (.gateWire p bay) at receives
    have member := Tile.Construction.Family.Family.mem_fibre.mpr ⟨canonical,receives⟩
    rw [Tile.Construction.Passes.Fan.HeadGateFibre.canonical_gateWire_fibre p bay] at member
    exact Finset.mem_singleton.mp member

theorem fork_index (i : Fin (headPoints (-1)).length) (bay : Bay)
    (fork : forkBay (-1) (point (headPoints (-1)) i) = some bay) : i = bayForkIndex bay := by
  have equal : point (headPoints (-1)) i = point (headPoints (-1)) (bayForkIndex bay) := by
    unfold forkBay at fork
    split_ifs at fork with h0 h1 h2
    · have hb : bay = 0 := (Option.some.inj fork).symm
      subst bay
      exact h0.trans (bay_source_point 0).1.symm
    · have hb : bay = 1 := (Option.some.inj fork).symm
      subst bay
      exact h1.trans (bay_source_point 1).1.symm
    · have hb : bay = 2 := (Option.some.inj fork).symm
      subst bay
      exact h2.trans (bay_source_point 2).1.symm
  exact headPosition_injective i _ (congrArg (fun q :
      Tile.Construction.Passes.Fan.StructuralGuide.Pt => pos q.1 q.2.1 q.2.2) equal)

theorem head_move (root : Dispatch.Root) (live : root.fanFinalState = .done)
    (r : Dispatch.Occurrence) (source : r.source = .fanHead root live) :
    r.localMove = (headPosition (headIndex root live r source),
      Dispatch.fanTile root.side (headTile root.fanParity (-1)
          (headIndex root live r source))) := by
  unfold Dispatch.Occurrence.localMove
  simp only [source,Dispatch.SourcePiece.moves,Dispatch.fanHead,List.getElem_map,
      List.getElem_finRange]
  rfl

/-- The source projection is proved before packing its dependent occurrence
index, so rewriting the source never transports a live Fin binder. -/
theorem head_previous (root : Dispatch.Root) (live : root.fanFinalState = .done)
    (s : Dispatch.SourcePiece) (source : s = .fanHead root live)
    (k : Nat) (bound : k < s.moves.length) :
    (if h : k = 0 then s.producer else (s.moves[k-1]'(by omega)).1) =
      headPriorPosition ⟨k,by
        have length := congrArg (fun s : Dispatch.SourcePiece => s.moves.length) source
        rw [head_length] at length
        exact lt_of_lt_of_eq bound length⟩ := by
  subst s
  by_cases zero : k = 0
  · simp only [dif_pos zero,headPriorPosition,Fin.val_mk,Dispatch.SourcePiece.producer]
  · simp only [dif_neg zero,headPriorPosition,Fin.val_mk]
    simp only [Dispatch.SourcePiece.moves,Dispatch.fanHead,List.getElem_map,List.getElem_finRange]
    rfl

theorem head_predecessor (root : Dispatch.Root) (live : root.fanFinalState = .done)
    (r : Dispatch.Occurrence) (source : r.source = .fanHead root live) :
    r.predecessorLocal = headPriorPosition (headIndex root live r source) :=
  head_previous root live r.source source r.index.val r.index.isLt

theorem head_frame (root : Dispatch.Root) (live : root.fanFinalState = .done)
    (r : Dispatch.Occurrence) (source : r.source = .fanHead root live) : r.frame = root.fanFrame :=
  congrArg Dispatch.SourcePiece.frame source

theorem head_direction (root : Dispatch.Root) (live : root.fanFinalState = .done)
    (r : Dispatch.Occurrence) (source : r.source = .fanHead root live) (d : Direction 3) :
    r.frame.direction d = Tile.Construction.Family.OwnedFrame.turnJ
        (Tile.Construction.Passes.Fan.String.outerFrame root.side) d := by
  rw [head_frame root live r source]
  change Tile.Construction.Family.OwnedFrame.turnJ root.fanFrame.turn d = _
  rw [Tile.Construction.Passes.Fan.Links.fanFrame_turn root]

/-- Construct the original serial child without changing its source or choice. -/
theorem serial_target (root : Dispatch.Root) (live : root.fanFinalState = .done)
    (r : Dispatch.Occurrence) (source : r.source = .fanHead root live)
    (ref : EntryRef) (more : (headIndex root live r source).val+1 < (headPoints (-1)).length) :
    ∃ after : Dispatch.Occurrence, Dispatch.SourceGraph r after ∧
      after.ref = ref ∧ after.parent = r.ref ∧ after.choice = none ∧ after.frame = r.frame ∧
      after.predecessorLocal = r.localMove.1 ∧
      after.localMove = (headPosition (headNext (headIndex root live r source) more),
        Dispatch.fanTile root.side (headTile root.fanParity (-1)
            (headNext (headIndex root live r source) more))) := by
  have bound : r.index.val+1 < r.source.moves.length := by
    have length := congrArg (fun s : Dispatch.SourcePiece => s.moves.length) source
    rw [head_length] at length
    exact lt_of_lt_of_eq more length.symm
  let after : Dispatch.Occurrence := ⟨ref,r.ref,r.source,⟨r.index.val+1,bound⟩,none,
    by simp only [Option.isSome_none,source,Dispatch.SourcePiece.choiceReached]⟩
  have choiceNone : r.choice = none := by
    have h := r.choice_eq
    have zero : r.source.choiceReached r.index.val = false := by
      generalize r.index.val = j
      rw [source]
      rfl
    rw [zero] at h
    cases chosen : r.choice with
    | none => rfl
    | some v => rw [chosen] at h; cases h
  refine ⟨after,Dispatch.SourceGraph.serial r after rfl rfl ?_,rfl,rfl,rfl,rfl,?_,?_⟩
  · unfold Dispatch.ChoiceStep
    rw [choiceNone]
    exact Or.inl rfl
  · change (if h : r.index.val+1 = 0 then r.source.producer else
        (r.source.moves[r.index.val+1-1]'(by omega)).1) = _
    rw [dif_neg (by omega)]
    simp only [Nat.add_sub_cancel]
    rfl
  · have hs : after.source = .fanHead root live := source
    exact head_move root live after hs

/-- Each gate is a branch of its actual indexed head fork, with the original
root, live proof, bay, frame and predecessor preserved. -/
theorem gate_target (root : Dispatch.Root) (live : root.fanFinalState = .done)
    (r : Dispatch.Occurrence) (source : r.source = .fanHead root live)
    (ref : EntryRef) (bay : Bay)
    (fork : forkBay (-1) (point (headPoints (-1)) (headIndex root live r source)) = some bay) :
    ∃ after : Dispatch.Occurrence, Dispatch.SourceGraph r after ∧
      after.ref = ref ∧ after.parent = r.ref ∧ after.choice = none ∧ after.frame = r.frame ∧
      after.predecessorLocal = r.localMove.1 ∧
      after.localMove = (nbr (headPosition (headIndex root live r source)) zp,
        Dispatch.fanTile root.side (gateTile root.fanParity bay)) := by
  let after : Dispatch.Occurrence := ⟨ref,r.ref,.fanGate root live bay,
      ⟨0,by simp [Dispatch.SourcePiece.moves]⟩,none,rfl⟩
  have index := fork_index (headIndex root live r source) bay fork
  have pointEq := (bay_source_point bay).1
  have gatePos : nbr (headPosition (headIndex root live r source)) zp = pos (-1) 18 (bayZ bay) := by
    rw [index]
    have h := Tile.Construction.Passes.Fan.HeadForkSteps.gatePosition_eq bay
    change nbr (headPosition (bayForkIndex bay)) zp = _ at h
    rw [h]
    congr 1
    fin_cases bay <;> rfl
  refine ⟨after,Dispatch.SourceGraph.fanBranch r after ?_,rfl,rfl,rfl,?_,?_,?_⟩
  · change Dispatch.FanBranch r after
    simp only [Dispatch.FanBranch,source]
    exact ⟨rfl,rfl,headIndex root live r source,rfl,fork⟩
  · exact (head_frame root live r source).symm
  · rw [head_move root live r source,index]
    change pos (-1) 18 (bayZ bay-1) = headPosition (bayForkIndex bay)
    rw [headPosition,pointEq]
    congr 1
    fin_cases bay <;> rfl
  · change (pos (-1) 18 (bayZ bay),Dispatch.fanTile root.side (gateTile root.fanParity bay)) = _
    rw [gatePos]

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history} {N : Nat}

/-- Every original head ordinal gives its full next head tile or its genuine
same-bay gate. The actual registered predecessor blocks the assigned input. -/
theorem raw_fan_head_node (T : Tower raw N) (c : history.NonseedOccurrence)
    (hc : history.rank c = N) (a : history.NonseedOccurrence)
    (ha : history.rank a < history.rank c)
    (parent : (raw.parent c).atom.ref = .birth (history.rank a))
    (r : Dispatch.Occurrence) (registered : (prevOf T c hc a ha).source = .dispatch r)
    (root : Dispatch.Root) (live : root.fanFinalState = .done)
    (source : r.source = .fanHead root live) :
    ∃ after : Dispatch.Occurrence, Dispatch.SourceSuccessor r after ∧
      after.ref = .birth (history.rank c) ∧ after.parent = r.ref ∧ after.choice = none ∧
      ((history.placement c).position,(history.placement c).tile) =
          (after.position,after.tile) := by
  obtain ⟨position,stock,positive,fresh⟩ := Tile.Construction.Select.InteriorLift.birth_contact T c
      hc a ha parent
  rw [registered] at position positive fresh
  have haN : history.rank a < N := hc ▸ ha
  have reg : (T.1 a haN).source = .dispatch r := registered
  let i := headIndex root live r source
  let current := headTile root.fanParity (-1) i
  have move := head_move root live r source
  have tile : r.tile = Dispatch.fanTile root.side current := congrArg Prod.snd move
  have owned : current ∈ Tile.Construction.Passes.Fan.String.ownFamily.stock :=
      head_owned root.fanParity i
  let e := (raw.parent c).direction.opposite
  let d := (Tile.Construction.Family.OwnedFrame.turnJ
      (Tile.Construction.Passes.Fan.String.outerFrame root.side)).symm e
  have de : Tile.Construction.Family.OwnedFrame.turnJ
      (Tile.Construction.Passes.Fan.String.outerFrame root.side) d = e := Equiv.apply_symm_apply _ _
  have direction : r.frame.direction d = e := (head_direction root live r source d).trans de
  change (history.placement c).position = nbr r.position e at position
  change 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw r.tile
      (history.placement c).tile e at positive
  have placed : (history.placement c).position = r.frame.place (nbr (headPosition i) d) := by
    rw [position]
    change nbr (r.frame.place r.localMove.1) e = _
    rw [congrArg Prod.fst move,← direction]
    exact Tile.Construction.Return.KeyedReturnContact.place_nbr _ _ _
  have notInput : d ≠ Tile.Construction.Passes.Fan.Orientation.input current := by
    intro equal
    apply fresh
    have localInput : nbr (headPosition i) d = headPriorPosition i := by
      rw [equal,head_input]
      exact head_prior_neighbor i
    rw [placed,localInput]
    rw [← head_predecessor root live r source]
    exact Tile.Construction.Tower.PredCell.predCell_mem_Blk
        (AuthSource.dispatch r : AuthSource code hcode hseed)
  have currentStock : Dispatch.fanTile root.side current ∈
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
    have member := history.placement_mem a
    have node := congrArg Prod.snd (T.1 a haN).node_eq
    rw [reg] at node
    change r.tile = (history.placement a).tile at node
    rw [← node,tile] at member
    exact member
  have nativePositive := positive
  rw [tile,← de] at nativePositive
  obtain ⟨child,childOwned,childTile,g,face,receives⟩ :=
      Tile.Construction.Passes.Fan.Registration.native_partner
    root.side current owned (Tile.Construction.Passes.Fan.StructuralLaunchRoute.noLaunch_headTile
        root.fanParity (-1) i)
    currentStock (history.placement c).tile d stock nativePositive notInput
  have classified := head_receiver root.fanParity i child childOwned d g notInput face receives
  have target : ∃ after : Dispatch.Occurrence, Dispatch.SourceGraph r after ∧
      after.ref = .birth (history.rank c) ∧ after.parent = r.ref ∧ after.choice = none ∧
      after.frame = r.frame ∧ after.predecessorLocal = r.localMove.1 ∧
      after.localMove = (nbr (headPosition i) d,Dispatch.fanTile root.side child) := by
    rcases classified with ⟨more,forward,rfl⟩ | ⟨bay,fork,forward,rfl⟩
    · obtain ⟨after,graph,href,hparent,hnone,frame,predecessor,afterMove⟩ :=
        serial_target root live r source (.birth (history.rank c)) more
      refine ⟨after,graph,href,hparent,hnone,frame,predecessor,?_⟩
      rw [afterMove,forward,head_neighbor i more]
    · obtain ⟨after,graph,href,hparent,hnone,frame,predecessor,afterMove⟩ :=
        gate_target root live r source (.birth (history.rank c)) bay fork
      exact ⟨after,graph,href,hparent,hnone,frame,predecessor,by rw [forward]; exact afterMove⟩
  obtain ⟨after,graph,href,hparent,hnone,frame,predecessor,afterMove⟩ := target
  have childPosition : (history.placement c).position = after.position := by
    rw [placed]
    change _ = after.frame.place after.localMove.1
    rw [frame,afterMove]
  have childTile' : (history.placement c).tile = after.tile :=
    childTile.trans (congrArg Prod.snd afterMove).symm
  have incoming : after.inputFace = e.opposite := by
    have reverse : nbr (nbr (headPosition i) d) d.opposite = headPosition i := nbr_nbr_opposite _ _
    change after.frame.direction (Tile.Construction.Select.Select.routeDirection after.localMove.1
        after.predecessorLocal) = _
    rw [frame,afterMove,predecessor,move,
      Tile.Construction.Orientation.SelectInput.routeDirection_eq_of_nbr _ _ _ reverse]
    rw [head_direction root live r source,Tile.Construction.Family.OwnedFrame.turnJ_opp,de]
  have successor : Dispatch.SourceSuccessor r after := by
    refine ⟨graph,hparent,?_,?_,?_⟩
    · change r.frame.place r.localMove.1 = after.frame.place after.predecessorLocal
      rw [frame,predecessor]
    · rw [incoming,← childPosition,position,nbr_nbr_opposite]
    · obtain ⟨label,parentFace,childFace⟩ := Tile.Construction.Orientation.Projection.positive_faces
        _ _ _ positive
      refine ⟨label,?_,?_⟩
      · rw [incoming,← childTile']; exact childFace
      · rw [incoming,Direction.opposite_opposite]; exact parentFace
  exact ⟨after,successor,href,hparent,hnone,Prod.ext childPosition childTile'⟩

/-- Complete original FAN head-parent source group, including all three
fork branches, with no caller receiver or geometry hypotheses. -/
theorem raw_fan_head_admitted_proof (raw : RawSkeleton history) {N : Nat} (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (a : history.NonseedOccurrence) (ha : history.rank a < history.rank c)
    (parent : (raw.parent c).atom.ref = .birth (history.rank a))
    (r : Dispatch.Occurrence) (registered : (prevOf T c hc a ha).source = .dispatch r)
    (root : Dispatch.Root) (live : root.fanFinalState = .done)
    (source : r.source = .fanHead root live) : Admitted raw c (prevOf T c hc) := by
  obtain ⟨after,successor,href,hparent,hnone,node⟩ :=
    raw_fan_head_node T c hc a ha parent r registered root live source
  have binding := (prevOf T c hc a ha).choice_bound
  rw [registered] at binding
  refine admit_birth raw c a ha (prevOf T c hc) parent (.dispatch after) node.symm
    (Tile.Construction.Select.SeamLifts.dispatch_none_bound after c href hnone) trivial ?_ ?_ ?_
  · change after.parent = .birth (history.rank a)
    exact hparent.trans binding.1
  · rw [registered]
    exact AuthSourceEdge.dispatch r after successor
  · intro d hd
    cases hd
    exact Tile.Construction.Tower.BirthStep.dispatch_root T hc a ha r after registered successor

end

end Tile.Construction.Passes.Fan.HeadRegistration



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Fan in
open Tile.Construction.Passes.Fan.HeadRegistration in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Simulation in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock (pos xm xp ym yp zm zp) in
open Tile.Construction.Passes.Fan.Core in
open Tile.Construction.Passes.Fan.Route in
open Tile.Construction.Passes.Fan.StructuralRouteRoles in
open Tile.Construction.Passes.Fan.HeadSegments in
open Tile.Construction.Passes.Fan.HeadBays in
open Tile.Construction.Passes.Fan.HeadLocal in
open Tile.Construction.Tower.History in
open Tile.Construction.Prefix.Source in
open Tile.Construction.Tower.BirthChain in
open Tile.Construction.Tower.BirthStep in
open Tile.Construction.Select.SeamLifts in
open Tile.Construction.Passes.Cbp.Adm0 in
open Tile.Construction.Passes.Cbp.Adm0.SourceMaterial in
open Tile.Construction.Passes.Out.OutgoingSource in
theorem solution :
    ∀ {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1} {finish : (simulator code hcode hseed).State} {history : SourceHistory code hcode hseed finish} (raw : RawSkeleton history) {N : Nat} (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (a : history.NonseedOccurrence) (ha : history.rank a < history.rank c)
    (parent : (raw.parent c).atom.ref = .birth (history.rank a))
    (r : Dispatch.Occurrence) (registered : (prevOf T c hc a ha).source = .dispatch r)
    (root : Dispatch.Root) (live : root.fanFinalState = .done)
    (source : r.source = .fanHead root live),
    Admitted raw c (prevOf T c hc) :=
  @Tile.Construction.Passes.Fan.HeadRegistration.raw_fan_head_admitted_proof
end
