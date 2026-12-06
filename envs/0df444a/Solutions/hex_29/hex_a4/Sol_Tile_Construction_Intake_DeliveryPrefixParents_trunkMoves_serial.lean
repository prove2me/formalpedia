-- Prove2me | solution 1 for Tile.Construction.Intake.DeliveryPrefixParents.trunkMoves_serial
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-27T21:26:01.930433+00:00
-- url     : https://prove2.me/submissions/49595efd-b844-45da-8289-86303073f4ec

import Definitions.hex_95.hex_d5.Def_Tile_Construction_Intake_ProspectiveReceiver_grp
import Definitions.hex_7b.hex_ee.Def_Tile_Construction_Passes_Fup_RouteShiftBase
import Theorems.hex_5a.hex_a4.Thm_Tile_Construction_Passes_Fup_G4Codec_enc0_spec
import Theorems.hex_58.hex_0b.Thm_Tile_Construction_Passes_Fan_Links_fan_serial
import Theorems.hex_8b.hex_e5.Thm_Tile_Construction_Passes_Fan_Links_fup_fan_seam
import Theorems.hex_25.hex_97.Thm_Tile_Construction_Passes_Fup_StationCheckO_route_o
import Theorems.hex_59.hex_5f.Thm_Tile_Construction_Passes_Fup_StationCheckE_route_e
import Theorems.hex_7a.hex_5a.Thm_Tile_Construction_Passes_Fup_Links_segments_path
import Theorems.hex_eb.hex_6a.Thm_Tile_Construction_Passes_Fup_TemplateTables_head_route0
import Theorems.hex_97.hex_09.Thm_Tile_Construction_Return_KeyedReturnLinks_fup_seam
import Theorems.hex_30.hex_87.Thm_Tile_Construction_Passes_Fup_Tables_stationTable_head
import Theorems.hex_4e.hex_70.Thm_Tile_Construction_Passes_Fup_HandoffCheck_handoff_check
import Theorems.hex_f2.hex_ea.Thm_Tile_Construction_Passes_Fup_TemplateTables_prefix_route0
import Theorems.hex_24.hex_64.Thm_Tile_Construction_Return_KeyedReturnLinks_body_chain
import Theorems.hex_1a.hex_a2.Thm_Tile_Construction_Passes_Fup_G4Faces_handover
import Theorems.hex_0e.hex_99.Thm_Tile_Construction_Passes_Fup_G4Rows_bucketG_shift
import Theorems.hex_7b.hex_71.Thm_Tile_Construction_Passes_Cbp_StationLinks_odd_wf
import Theorems.hex_4e.hex_19.Thm_Tile_Construction_Passes_Fup_RouteTables_prefixTable_head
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
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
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
import Mathlib.Data.List.Basic
import Mathlib.Tactic
import Std.Http.Protocol.H1
import Std.Http.Test.Helpers
import Aesop.Search.Queue
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.List.Infix
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Size
import Mathlib.Data.PNat.Xgcd
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Tactic.Linarith
import Mathlib.Topology.MetricSpace.Antilipschitz
import Std.Data.String.ToNat
import Init.Data.Nat.Lemmas
import Init.Data.List.Lemmas
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat
import Mathlib.Algebra.CharZero.Defs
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
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.List.Chain
import Init.Control.Id
import Init.Data.Int.DivMod.Basic
import Init.Data.Nat.Bitwise.Basic
import Init.Omega.Coeffs
import Init.Omega.Constraint
import Init.Omega.IntList
import Init.Omega.LinearCombo
import Init.PropLemmas
import Init.WF
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Init.Classical
import Init.Data.Fin.Lemmas
import Init.Data.Function
import Init.Data.List.Attach
import Init.Data.List.Perm
import Init.Data.Option.Basic
import Init.Data.Ord.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Option
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.List.Defs
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Dedup
import Mathlib.Data.Multiset.Defs
import Mathlib.Data.Multiset.FinsetOps
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Data.Nat.Find
import Mathlib.Data.SProd
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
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
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Ring.Nat
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Tactic.NormNum.Result
import Init.Data.ByteArray.Basic
import Init.Data.ByteArray.Bootstrap
import Init.Data.List.Zip
import Init.Data.Nat.Basic
import Init.Ext
import Init.SizeOf
import Mathlib
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Notation.Prod
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Multiset.Sum
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.SuccPred
import Mathlib.Data.Set.CoeSort
import Mathlib.Data.ZMod.Defs
import Mathlib.Order.SuccPred.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.IntervalCases
import Batteries.Data.Fin.Lemmas
import Init.Control.Basic
import Init.Data.BitVec.Basic
import Init.Data.Iterators.Basic
import Init.Data.Iterators.Consumers.Collect
import Init.Data.Iterators.Consumers.Loop
import Init.Data.Iterators.Consumers.Monadic.Collect
import Init.Data.Iterators.Consumers.Monadic.Loop
import Init.Data.Iterators.Lemmas.Consumers.Loop
import Init.Data.List.BasicAux
import Init.Data.List.Sort.Basic
import Init.Data.List.Sublist
import Init.Data.Nat.Coprime
import Init.Data.Nat.Div.Basic
import Init.Data.Nat.Gcd
import Init.Data.Nat.Internal.Linear
import Init.Data.Nat.Log2
import Init.Data.Nat.ToString
import Init.Data.Option.Lemmas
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
import Init.Tactics
import Init.Util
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
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Int.Init
import Mathlib.Data.Int.SuccPred
import Mathlib.Data.List.Monad
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Sort
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Multiset.Pi
import Mathlib.Data.Multiset.Range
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
import Mathlib.Order.PiLex
import Mathlib.Order.RelClasses
import Mathlib.Order.SetNotation
import Mathlib.Order.TypeTags
import Mathlib.Order.WithBot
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
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Tauto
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

-- source: Tile.ATAM.Frontier
section

namespace Tile

namespace ATAM

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

variable [DecidableEq (Geometry.Position d)]

omit [DecidableEq (Geometry.Position d)] in
theorem mem_incomingTiles {S : System d Label} {u t : TileType d (GluePort Label)}
    {e : Geometry.Direction d} :
    t ∈ incomingTiles S u e ↔
      t ∈ S.tileSet ∧ 0 < S.glue.interactionLaw.strength (t e.opposite) (u e) := by
  simp [incomingTiles]

variable [DecidableEq (TileType d (GluePort Label))]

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

@[simp]
theorem mem_expectedPortEntries_iff
    (tileSet : Finset (PhysicalTile (d := d) (Label := Label)))
    (direction : Geometry.Direction d) (port : GluePort Label)
    (tile : PhysicalTile (d := d) (Label := Label)) :
    ((direction, port), tile) ∈ expectedPortEntries tileSet ↔
      tile ∈ tileSet ∧ tile direction = port := by
  simp [expectedPortEntries, and_comm]

/-- A checked lookup is exactly the physical inventory fibre at that face
direction and port value. -/
theorem mem_lookup_iff
    (tileSet : Finset (PhysicalTile (d := d) (Label := Label)))
    (hcheck : index.checkB tileSet = true)
    (key : PortKey (d := d) (Label := Label))
    (tile : PhysicalTile (d := d) (Label := Label)) :
    tile ∈ index.lookup key ↔
      tile ∈ tileSet ∧ tile key.1 = key.2 := by
  have htable : index.proposedEntries = expectedPortEntries tileSet :=
    of_decide_eq_true hcheck
  constructor
  · intro htile
    by_cases hkey : key ∈ index.keys
    · have hfiber : tile ∈ index.fiber key := by
        simpa [lookup, hkey] using htile
      have hentry : (key, tile) ∈ index.proposedEntries := by
        apply Finset.mem_biUnion.mpr
        refine ⟨key, hkey, ?_⟩
        exact Finset.mem_image.mpr ⟨tile, hfiber, rfl⟩
      rw [htable] at hentry
      exact (mem_expectedPortEntries_iff tileSet key.1 key.2 tile).mp hentry
    · simp [lookup, hkey] at htile
  · intro hphysical
    have hentry : (key, tile) ∈ expectedPortEntries tileSet :=
      (mem_expectedPortEntries_iff tileSet key.1 key.2 tile).mpr hphysical
    rw [← htable] at hentry
    rcases Finset.mem_biUnion.mp hentry with ⟨key', hkey', himage⟩
    rcases Finset.mem_image.mp himage with ⟨tile', htile', heq⟩
    have hkeyEq : key' = key := congrArg Prod.fst heq
    have htileEq : tile' = tile := congrArg Prod.snd heq
    subst key'
    subst tile'
    simpa [lookup, hkey'] using htile'

end PortIndex

namespace ExactSupport

variable {S : System d Label} {st : S.State}

variable {occupied : Finset (Geometry.Position d)}

end ExactSupport

namespace KernelSnapshot

end KernelSnapshot

namespace Move

end Move

namespace CertifiedTrace

variable {S : System d Label} {start : S.State}

variable {snapshot : KernelSnapshot d Label}

variable {rows : List (SingletonRow d Label)}

end CertifiedTrace

end Tile.Checker.FiniteSingletonTrace



end

-- source: Tile.Checker.RowBuckets
section

set_option autoImplicit false

namespace Tile.Checker.FiniteSingletonTrace

open Tile.ATAM Tile.Geometry

theorem codeBucketFrom_nil (c k : Nat) : codeBucketFrom c k [] = [] := rfl

theorem codeBucketFrom_cons (c k a : Nat) (as : List Nat) :
    codeBucketFrom c k (a :: as) =
      if a = c then k :: codeBucketFrom c (k + 1) as else codeBucketFrom c (k + 1) as := rfl

/-- Membership in a bucket: position `i` holds `c`. -/
theorem mem_codeBucketFrom (c : Nat) : ∀ (l : List Nat) (k i : Nat),
    i ∈ codeBucketFrom c k l ↔ k ≤ i ∧ l[i - k]? = some c
  | [], k, i => by
    rw [codeBucketFrom_nil]
    constructor
    · intro h
      simp at h
    · rintro ⟨_, h⟩
      simp at h
  | a :: as, k, i => by
    have ih := mem_codeBucketFrom c as (k + 1) i
    have key : (k ≤ i ∧ (a :: as)[i - k]? = some c) ↔
        ((i = k ∧ a = c) ∨ (k + 1 ≤ i ∧ as[i - (k + 1)]? = some c)) := by
      constructor
      · rintro ⟨hki, h⟩
        rcases Nat.lt_or_ge k i with hlt | hge
        · right
          refine ⟨hlt, ?_⟩
          have e : i - k = (i - (k + 1)) + 1 := by omega
          rw [e, List.getElem?_cons_succ] at h
          exact h
        · left
          have e : i - k = 0 := by omega
          rw [e, List.getElem?_cons_zero] at h
          exact ⟨by omega, Option.some.inj h⟩
      · rintro (⟨hik, hac⟩ | ⟨hlt, h⟩)
        · refine ⟨by omega, ?_⟩
          have e : i - k = 0 := by omega
          rw [e, List.getElem?_cons_zero, hac]
        · refine ⟨by omega, ?_⟩
          have e : i - k = (i - (k + 1)) + 1 := by omega
          rw [e, List.getElem?_cons_succ]
          exact h
    rw [key, codeBucketFrom_cons]
    by_cases hac : a = c
    · rw [if_pos hac, List.mem_cons, ih]
      constructor
      · rintro (hik | h)
        · exact Or.inl ⟨hik, hac⟩
        · exact Or.inr h
      · rintro (⟨hik, _⟩ | h)
        · exact Or.inl hik
        · exact Or.inr h
    · rw [if_neg hac, ih]
      constructor
      · intro h
        exact Or.inr h
      · rintro (⟨_, h⟩ | h)
        · exact absurd h hac
        · exact h

theorem indexBucket_bucketsOf (codes : Array Nat) {n c : Nat} (hc : c < n) :
    indexBucket (bucketsOf codes n) c = (codeBucketFrom c 0 codes.toList).toArray := by
  unfold indexBucket bucketsOf
  rw [List.getElem?_toArray, List.getElem?_map, List.getElem?_range hc]
  rfl

theorem indexBucket_bucketsOf_of_le (codes : Array Nat) {n c : Nat} (hc : n ≤ c) :
    indexBucket (bucketsOf codes n) c = #[] := by
  unfold indexBucket bucketsOf
  have hlen : ((List.range n).map fun c => (codeBucketFrom c 0 codes.toList).toArray).length ≤
      c := by
    rw [List.length_map, List.length_range]
    exact hc
  rw [List.getElem?_toArray, List.getElem?_eq_none hlen]
  rfl

/-- **Membership in a computed bucket.** -/
theorem mem_bucketsOf (codes : Array Nat) (n c i : Nat) :
    i ∈ indexBucket (bucketsOf codes n) c ↔ c < n ∧ codes[i]? = some c := by
  rcases Nat.lt_or_ge c n with hc | hc
  · have hm : i ∈ (codeBucketFrom c 0 codes.toList).toArray ↔
        i ∈ codeBucketFrom c 0 codes.toList := by simp
    rw [indexBucket_bucketsOf codes hc, hm, mem_codeBucketFrom, Nat.sub_zero,
      Array.getElem?_toList]
    constructor
    · intro h
      exact ⟨hc, h.2⟩
    · intro h
      exact ⟨Nat.zero_le i, h.2⟩
  · rw [indexBucket_bucketsOf_of_le codes hc]
    constructor
    · intro h
      simp at h
    · rintro ⟨h, _⟩
      omega

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- A bucket lists its positions in increasing order. -/
theorem codeBucketFrom_sorted (c : Nat) : ∀ (l : List Nat) (k : Nat),
    (codeBucketFrom c k l).Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | a :: as, k => by
      rw [codeBucketFrom_cons]
      have ih := codeBucketFrom_sorted c as (k + 1)
      split
      · exact List.Pairwise.cons
          (fun j hj => by have := ((mem_codeBucketFrom c as (k + 1) j).mp hj).1; omega) ih
      · exact ih

/-- **Every bucket is strictly increasing.** -/
theorem indexBucket_bucketsOf_sorted (codes : Array Nat) (n c : Nat) :
    (indexBucket (bucketsOf codes n) c).toList.Pairwise (· < ·) := by
  by_cases hc : c < n
  · rw [indexBucket_bucketsOf codes hc]
    exact codeBucketFrom_sorted c codes.toList 0
  · rw [indexBucket_bucketsOf_of_le codes (by omega)]
    exact List.Pairwise.nil

end Tile.Checker.FiniteSingletonTrace



end

-- source: Tile.Construction.Family.SelectKeyedRoute
section

set_option autoImplicit false

namespace Tile.Construction.Family.SelectKeyedRoute

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

/-- Nonblank faces of a serial cell have one of its two endpoint provenances. -/
theorem serial_elim (a b : Direction 3 × Port) (d : Direction 3) (p : Port)
    (h : serial a b d = some p) :
    (d = a.1 ∧ p = a.2) ∨ (d = b.1 ∧ p = b.2) := by
  unfold serial at h
  split_ifs at h with ha hb
  · exact Or.inl ⟨ha, (Option.some.inj h).symm⟩
  · exact Or.inr ⟨hb, (Option.some.inj h).symm⟩

end Tile.Construction.Family.SelectKeyedRoute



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

theorem tile_face_opp (j : Fin 4) (t : PhysicalTile 3 String) (e : Direction 3) :
    tile j t (turnJ j e).opposite = (t e.opposite).map (label j) := by
  rw [← turnJ_opp, tile_face]

end Tile.Construction.Family.OwnedFrame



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

/-- A prefix admitting no start, followed by a string avoiding the first byte. -/
theorem noStartIn_append {p q pat : String} (h0 : 0 < pat.toByteArray.size)
    (hp : NoStartIn p pat) (hq : NoByte (pat.toByteArray[0]'h0) q) :
    NoStartIn (p ++ q) pat := by
  intro i hi
  simp only [String.toByteArray_append, ByteArray.size_append] at hi ⊢
  by_cases h : i < p.toByteArray.size
  · obtain ⟨k, hk, hik, hne⟩ := hp i h
    refine ⟨k, hk, by omega, ?_⟩
    rw [getElem?_pos (p.toByteArray ++ q.toByteArray) _ (by rw [ByteArray.size_append]; omega),
      ByteArray.getElem_append_left hik]
    rwa [getElem?_pos p.toByteArray _ hik] at hne
  · refine ⟨0, h0, by omega, ?_⟩
    rw [getElem?_pos (p.toByteArray ++ q.toByteArray) _ (by rw [ByteArray.size_append]; omega),
      getElem?_pos pat.toByteArray _ h0, ByteArray.getElem_append_right (by omega)]
    intro he
    exact hq _ _ (by simpa using Option.some.inj he)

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

/-- **Exactly one match.** If no match of `pat` starts in `A` or in `B`, then
`(A ++ (pat ++ B)).replace pat r = A ++ (r ++ B)`. -/
theorem replace_one (A pat B r : String) (hpat : pat ≠ "")
    (hA0 : 0 < A.utf8ByteSize) (hB0 : 0 < B.utf8ByteSize)
    (hA : NoStartIn A pat) (hB : NoStartIn B pat) :
    (A ++ (pat ++ B)).replace pat r = A ++ (r ++ B) := by
  let s := (A ++ (pat ++ B)).toSlice
  have he : s.copy = A ++ (pat ++ B) := String.copy_toSlice
  let bound := Slice.Pos.ofEqAppend he
  have he' : s.copy = (A ++ pat) ++ B := he.trans (String.append_assoc ..).symm
  let finish := Slice.Pos.ofEqAppend he'
  have hbf : bound ≤ finish := by
    change A.utf8ByteSize ≤ (A ++ pat).utf8ByteSize
    simp
  have hm : IsLongestMatchAt pat bound finish := by
    apply (ForwardStringSearcher.isLongestMatchAt_iff_extract hpat).mpr
    have hsplit := Slice.Pos.splits_ofEqAppend he'
    have hsplit0 := Slice.Pos.splits_ofEqAppend he
    have hc : (s.slice bound finish hbf).copy = pat := by
      have hh := slice_concat s s.startPos bound finish (Slice.Pos.startPos_le _) hbf
      rw [Slice.slice_startPos, Slice.slice_startPos, hsplit.copy_sliceTo_eq,
        hsplit0.copy_sliceTo_eq] at hh
      exact (String.append_right_inj A).mp hh
    simpa only [Slice.toByteArray_copy_slice] using congrArg String.toByteArray hc
  have hpre : s.startPos < bound := by
    change 0 < A.utf8ByteSize
    exact hA0
  have hpost : finish < s.endPos := by
    change (A ++ pat).utf8ByteSize < (A ++ (pat ++ B)).utf8ByteSize
    simp only [String.utf8ByteSize_append]
    omega
  have key0 : s.copy.toByteArray = A.toByteArray ++ (pat ++ B).toByteArray := by
    rw [he, String.toByteArray_append]
  have key1 : s.copy.toByteArray = (A ++ pat).toByteArray ++ B.toByteArray := by
    rw [he', String.toByteArray_append]
  have hno1 : ∀ q : s.Pos, s.startPos ≤ q → q < bound → ¬ MatchesAt pat q := by
    intro q _ hq
    have hq' : q.offset.byteIdx < A.toByteArray.size := hq
    apply noMatch_of_noStartIn pat hpat s A 0 hA _ q (Nat.zero_le _) (by omega)
    intro i hi
    rw [key0, Nat.zero_add,
      getElem?_pos (A.toByteArray ++ (pat ++ B).toByteArray) i
        (by rw [ByteArray.size_append]; omega),
      getElem?_pos A.toByteArray i hi, ByteArray.getElem_append_left hi]
  have hno2 : ∀ q : s.Pos, finish ≤ q → q < s.endPos → ¬ MatchesAt pat q := by
    intro q hq hqe
    have hqi : (A ++ pat).toByteArray.size ≤ q.offset.byteIdx := hq
    have hqe' : q.offset.byteIdx < (A ++ pat).toByteArray.size + B.toByteArray.size := by
      have : q.offset.byteIdx < (A ++ (pat ++ B)).utf8ByteSize := hqe
      simp only [String.utf8ByteSize_append, String.size_toByteArray] at this ⊢
      omega
    apply noMatch_of_noStartIn pat hpat s B _ hB _ q hqi hqe'
    intro i hi
    rw [key1, getElem?_pos ((A ++ pat).toByteArray ++ B.toByteArray) _
        (by rw [ByteArray.size_append]; omega),
      getElem?_pos B.toByteArray i hi, ByteArray.getElem_append_right (by omega)]
    congr 2
    omega
  have hv : IsValidSearchFrom pat s.startPos
      [.rejected s.startPos bound, .matched bound finish, .rejected finish s.endPos] := by
    apply IsValidSearchFrom.mismatched hpre
    · exact hno1
    · apply IsValidSearchFrom.matched hm
      apply IsValidSearchFrom.mismatched hpost
      · exact hno2
      · exact .endPos
  rw [replace_of_certificate (A ++ (pat ++ B)) pat r hpat _ hv]
  simp only [output, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
    chunk, String.append_empty]
  rw [← Slice.slice_eq_slice! (h := Std.le_of_lt hpre),
    ← Slice.slice_eq_slice! (h := Std.le_of_lt hpost), Slice.slice_startPos,
    Slice.slice_endPos, (Slice.Pos.splits_ofEqAppend he).copy_sliceTo_eq,
    (Slice.Pos.splits_ofEqAppend he').copy_sliceFrom_eq]

/-- **No match.** -/
theorem replace_none (s pat r : String) (hpat : pat ≠ "") (hs0 : 0 < s.utf8ByteSize)
    (hn : NoStartIn s pat) : s.replace pat r = s := by
  have hlt : s.toSlice.startPos < s.toSlice.endPos := by
    simpa [Slice.Pos.lt_iff, Pos.Raw.lt_iff] using hs0
  have valid : IsValidSearchFrom pat s.toSlice.startPos
      [.rejected s.toSlice.startPos s.toSlice.endPos] := by
    apply IsValidSearchFrom.mismatched hlt
    · intro q _ hq
      have hq' : q.offset.byteIdx < s.utf8ByteSize := hq
      apply noMatch_of_noStartIn pat hpat s.toSlice s 0 hn _ q (Nat.zero_le _)
        (by simp only [String.size_toByteArray]; omega)
      intro i hi
      rw [String.copy_toSlice, Nat.zero_add]
    · exact .endPos
  rw [replace_of_certificate s pat r hpat _ valid]
  simp only [output, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
    chunk, String.append_empty]
  rw [← Slice.slice_eq_slice! (h := Std.le_of_lt hlt)]
  simp

end Replace

end Tile.Construction.Select.StoreSpelling



end

-- source: Tile.Construction.Passes.Fan.Driver
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.Driver

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

open Tile.Construction.Passes.Fan.StructuralReader

open Tile.Construction.Passes.Fan.StructuralGuide

open Tile.Construction.Passes.Fan.StructuralExcursion

open Tile.Construction.Passes.Fan.StructuralStore

open Tile.Construction.Passes.Fan.StructuralReturn

open Tile.Construction.Passes.Fan.Station

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Driver

theorem template_head (p : Parity) (s : Tile.Construction.Passes.Fan.Core.State) (b : Bool) :
    ((fanDriver p).template s b).head? = some ((fanDriver p).first s b) := by
  rfl

end Tile.Construction.Passes.Fan.Driver

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.StructuralWord

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Encoding.SideEncoder (Mark)

open Tile.Construction.Select.Select (encF)

open Tile.Construction.Select.SiteIndex (bits bits_nil bits_cons bits_append)

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Passes.Fan.StructuralMachine

end Tile.Construction.Passes.Fan.StructuralWord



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

/-- A station name carries no `{`, `B` or `F` byte. -/
theorem stateText_noByte (s : StateName) :
    NoByte 123 s.text ∧ NoByte 66 s.text ∧ NoByte 70 s.text := by
  cases s with
  | q n =>
    exact ⟨NoByte.append (by decide) (noByte_toString 123 (by decide) n),
      NoByte.append (by decide) (noByte_toString 66 (by decide) n),
      NoByte.append (by decide) (noByte_toString 70 (by decide) n)⟩
  | sel | al | pa | out => exact ⟨by decide, by decide, by decide⟩

theorem noStartIn_of_noByte' {p pat : String} (b : UInt8) (h0 : 0 < pat.toByteArray.size)
    (hb : pat.toByteArray[0]'h0 = b) (hp : NoByte b p) : NoStartIn p pat :=
  noStartIn_of_noByte h0 (hb ▸ hp)

theorem noStartIn_append' {p q pat : String} (b : UInt8) (h0 : 0 < pat.toByteArray.size)
    (hb : pat.toByteArray[0]'h0 = b) (hp : NoStartIn p pat) (hq : NoByte b q) :
    NoStartIn (p ++ q) pat :=
  noStartIn_append h0 hp (hb ▸ hq)

theorem h0BF : 0 < "BF0".toByteArray.size := by decide

theorem hbBF : "BF0".toByteArray[0]'h0BF = 66 := by decide

theorem h0FUP : 0 < "FUP0".toByteArray.size := by decide

theorem hbFUP : "FUP0".toByteArray[0]'h0FUP = 70 := by decide

theorem h0P0 : 0 < "{0}".toByteArray.size := by decide

theorem hbP0 : "{0}".toByteArray[0]'h0P0 = 123 := by decide

/-- The side prefix `c43-r1-BFd` admits no start of `FUP0`. -/
theorem prefix_noFUP : ∀ n < 4, NoStartIn ("c43-r1-" ++ ("BF" ++ toString n)) "FUP0" := by
  decide +kernel

theorem pos_append_left {a : String} (b : String) (h : 0 < a.utf8ByteSize) :
    0 < (a ++ b).utf8ByteSize := by
  rw [String.utf8ByteSize_append]
  omega

theorem NoB.append {x y : String} (hx : NoB x) (hy : NoB y) : NoB (x ++ y) :=
  ⟨NoByte.append hx.1 hy.1, NoByte.append hx.2.1 hy.2.1, NoByte.append hx.2.2 hy.2.2⟩

end Tile.Construction.Select.StoreSpelling



end

-- source: Tile.Construction.Passes.Lift.CopyFamily
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.CopyFamily

open Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Spelling

open Tile.Construction.Passes.Lift.Lft1Shear

@[simp] theorem identity_written (b : Bool) :
    written identityState b = b := by cases b <;> decide

end Tile.Construction.Passes.Lift.CopyFamily



end

-- source: Tile.Construction.Passes.Out.BtermLiftJCell
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.BtermLiftJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.SelectKeyedRoute (xp xm yp ym zp zm)

theorem P_injective : Function.Injective P := by
  intro a b h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp [P] at h0 h1 h2
  exact Prod.ext h0 (Prod.ext h1 h2)

/-- Neighbours are unit steps. -/
theorem nbr_P (c : Pt) (d : Direction 3) : nbr (P c) d = P (mv c d) := by
  obtain ⟨a, s⟩ := d
  funext i
  simp only [nbr, Position.translate, Direction.step, P, mv, dv]
  fin_cases a <;> cases s <;> fin_cases i <;>
    simp [AxisSign.coefficient, add_comm]

theorem mem_dirs (d : Direction 3) : d ∈ dirs := by
  obtain ⟨a, s⟩ := d
  fin_cases a <;> cases s <;> simp [dirs, xp, xm, yp, ym, zp, zm]

end Tile.Construction.Passes.Out.BtermLiftJ



end

-- source: Tile.Construction.Select.LaunchHeadSep
section

set_option autoImplicit false

namespace Tile.Construction.Select.StoreSpelling

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Select.Select (Label)

open Tile.Construction.Native.CommonSelectSourceDecoder (StateName)

theorem stationName_noB (n : Nat) (h : n < stationNames.size) : NoB (stationNames[n]'h) := by
  simp only [stationNames, Array.getElem_map]
  exact stateText_noByte _

/-- `nativeSpell_one` with station names. -/
theorem nativeSpell_one_station (odd : Bool) (c a : ℕ) (t : String)
    (ht : (if odd then oddTemplates else evenTemplates)[c]? = some (1, false, t))
    (ha : a < stationNames.size) :
    nativeSpell? odd (c, [a]) = some (t.replace "{0}" (stationNames[a]'ha)) := by
  unfold nativeSpell?
  generalize (if odd then oddTemplates else evenTemplates) = T at ht ⊢
  generalize (if odd then oddPrivate else evenPrivate) = P
  dsimp only
  rw [ht]
  simp only [Bool.false_eq_true, ↓reduceIte]
  generalize stationNames = N at ha ⊢
  simp [Array.getElem?_eq_getElem ha]

/-- The side spelling of `c43-r1-BF0` + `P` + `y` (no `B`, `F` in `P`, `y`). -/
theorem side_exact (d : Fin 4) (P y : String) (hP : NoB P) (hy : NoB y)
    (hP0 : 0 < P.utf8ByteSize) :
    sideSpell d ("c43-r1-BF0" ++ (P ++ y)) =
      "c43-r1-" ++ (("BF" ++ toString d.val) ++ (P ++ y)) := by
  unfold sideSpell
  rw [show ("c43-r1-BF0" : String) = "c43-r1-" ++ "BF0" by decide, String.append_assoc,
    replace_one "c43-r1-" "BF0" _ _ (by decide) (by decide) (pos_append_left _ hP0)
      (by decide +kernel) (noStartIn_of_noByte' 66 h0BF hbBF (hP.append hy).2.1)]
  apply replace_none _ "FUP0" _ (by decide) (pos_append_left _ (by decide))
  rw [← String.append_assoc]
  exact noStartIn_append' 70 h0FUP hbFUP (prefix_noFUP d.val d.isLt) (hP.append hy).2.2

/-- The side spelling of an arity-one template `c43-r1-BF0` + `P` + `{0}` + `B` at `x`. -/
theorem spell_one_exact (d : Fin 4) (P B x : String) (hP : NoB P) (hB : NoB B) (hx : NoB x)
    (hP0 : 0 < P.utf8ByteSize) (hB0 : 0 < B.utf8ByteSize) :
    sideSpell d ((("c43-r1-BF0" ++ P) ++ ("{0}" ++ B)).replace "{0}" x) =
      "c43-r1-" ++ (("BF" ++ toString d.val) ++ (P ++ (x ++ B))) := by
  rw [replace_one _ "{0}" B x (by decide) (pos_append_left _ (by decide)) hB0
    (noStartIn_of_noByte' 123 h0P0 hbP0 (NoByte.append (by decide) hP.1))
    (noStartIn_of_noByte' 123 h0P0 hbP0 hB.1), String.append_assoc]
  exact side_exact d P (x ++ B) hP (hx.append hB) hP0

end Tile.Construction.Select.StoreSpelling



end

-- source: Tile.Construction.Select.SpellInj
section

set_option autoImplicit false

namespace Tile.Construction.Select.SpellInj

open String String.Slice String.Slice.Pattern String.Slice.Pattern.Model

open Tile.Construction.Labels.StringReplaceCertificate

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Select.StoreSpelling

open Tile.Construction.Prefix.Q6ECodebook (asciiDecode)

open Tile.Construction.Select.Select (Label)

open Tile.Construction.Native.CommonSelectSourceDecoder (StateName)

/-- A piece admitting no start, then a piece with no occurrence. -/
theorem noOcc_append {p q pat : String} (hp : NoStartIn p pat) (hq : NoOcc q pat) :
    NoOcc (p ++ q) pat := by
  intro i hi hlen
  simp only [String.toByteArray_append, ByteArray.size_append] at hi hlen ⊢
  by_cases h : i < p.toByteArray.size
  · obtain ⟨k, hk, hik, hne⟩ := hp i h
    refine ⟨k, hk, ?_⟩
    rw [getElem?_pos (p.toByteArray ++ q.toByteArray) _ (by rw [ByteArray.size_append]; omega),
      ByteArray.getElem_append_left hik]
    rwa [getElem?_pos p.toByteArray _ hik] at hne
  · obtain ⟨k, hk, hne⟩ := hq (i - p.toByteArray.size) (by omega) (by omega)
    refine ⟨k, hk, ?_⟩
    have hik : i - p.toByteArray.size + k < q.toByteArray.size := by omega
    rw [getElem?_pos (p.toByteArray ++ q.toByteArray) _ (by rw [ByteArray.size_append]; omega),
      ByteArray.getElem_append_right (by omega)]
    rw [getElem?_pos q.toByteArray _ hik] at hne
    have he : i + k - p.toByteArray.size = i - p.toByteArray.size + k := by omega
    simp only [he]
    exact hne

/-- **No match** (weak form of `replace_none`). -/
theorem replace_none_occ (s pat r : String) (hpat : pat ≠ "") (hs0 : 0 < s.utf8ByteSize)
    (hn : NoOcc s pat) : s.replace pat r = s := by
  have hlt : s.toSlice.startPos < s.toSlice.endPos := by
    simpa [Slice.Pos.lt_iff, Pos.Raw.lt_iff] using hs0
  have valid : IsValidSearchFrom pat s.toSlice.startPos
      [.rejected s.toSlice.startPos s.toSlice.endPos] := by
    apply IsValidSearchFrom.mismatched hlt
    · intro q _ hq hm
      have hq' : q.offset.byteIdx < s.utf8ByteSize := hq
      obtain ⟨hlen, hb⟩ := (ForwardStringSearcher.matchesAt_iff_getElem hpat).mp hm
      have hlen' : q.offset.byteIdx + pat.toByteArray.size ≤ s.toByteArray.size := by
        simpa using hlen
      obtain ⟨k, hk, hne⟩ := hn q.offset.byteIdx (by simpa using hq') hlen'
      have h2 : s.toSlice.copy.toByteArray[q.offset.byteIdx + k]? = pat.toByteArray[k]? := by
        rw [getElem?_pos s.toSlice.copy.toByteArray _ (by omega),
          getElem?_pos pat.toByteArray _ hk, hb k hk]
      rw [String.copy_toSlice] at h2
      exact hne h2
    · exact .endPos
  rw [replace_of_certificate s pat r hpat _ valid]
  simp only [output, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
    chunk, String.append_empty]
  rw [← Slice.slice_eq_slice! (h := Std.le_of_lt hlt)]
  simp

/-- The side spelling of `c43-r1-BF0 ++ T`. -/
theorem side_tail (k : Fin 4) (T : String) (hT0 : 0 < T.utf8ByteSize) (hB : NoByte 66 T)
    (hF : NoOcc T "FUP0") :
    sideSpell k ("c43-r1-BF0" ++ T) = "c43-r1-" ++ (("BF" ++ toString k.val) ++ T) := by
  unfold sideSpell
  rw [show ("c43-r1-BF0" : String) = "c43-r1-" ++ "BF0" by decide, String.append_assoc,
    replace_one "c43-r1-" "BF0" T _ (by decide) (by decide) hT0 (by decide +kernel)
      (noStartIn_of_noByte' 66 h0BF hbBF hB)]
  apply replace_none_occ _ "FUP0" _ (by decide) (pos_append_left _ (by decide))
  rw [← String.append_assoc]
  exact noOcc_append (prefix_noFUP k.val k.isLt) hF

end Tile.Construction.Select.SpellInj



end

-- source: Tile.Construction.Passes.Fup.IdentityTiles
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.IdentityTiles

open Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Lift.Lft1Control (step written)

open Tile.Construction.Passes.Lift.Lift1J (Parity LL tag' relabel stationL)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR tagR TR LoR WR HR)

open Tile.Construction.Passes.Fup.TemplateTables (FLab stL rtL idS)

open Tile.Construction.Passes.Fup.TypedFamily (stationTiles routeTiles)

/-- The identity transition writes the bit it reads. -/
theorem written_idS (b : Bool) : written idS b = b :=
  Tile.Construction.Passes.Lift.CopyFamily.identity_written b

theorem rtL_eq (p : Parity) : rtL p = routeLab p := by
  funext l
  change (if l = .resetStart then Sum.inl (tag' p idS false (step idS false) .reset)
      else Sum.inr (tagR p .D l)) =
    (if l = .resetStart then Sum.inl (tag' p idS false idS .reset) else Sum.inr (tagR p .D l))
  rw [step_idS]

theorem routeTiles_eq (p : Parity) : routeTiles p = idRouteTiles p := by
  unfold routeTiles idRouteTiles
  rw [rtL_eq]

theorem routeLab_state (p : Parity) (l : LR) : IdState (routeLab p l) := by
  unfold routeLab
  split
  · exact True.intro
  · exact True.intro

end Tile.Construction.Passes.Fup.IdentityTiles



end

-- source: Tile.Construction.Passes.Fup.TypedTables
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.TypedTables

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Lift.Lift1J (Parity relabel stationL MoveL)

open Tile.Construction.Passes.Lift.Lift1RouteJ (TR LoR WR HR MoveR)

open Tile.Construction.Passes.Fup.TemplateTables (FLab stL rtL)

open Tile.Construction.Passes.Fup.TypedFamily (templates0 templatesP stationTiles routeTiles tileBitDep faces)

theorem rowOf_lt (t : PhysicalTile 3 FLab) (h : faces t ∈ templates0) :
    rowOf t < templates0.length :=
  List.findIdx_lt_length_of_exists ⟨faces t, h, decide_eq_true rfl⟩

/-- **The link**: a tile of the pass sits at its row. -/
theorem rowOf_link (t : PhysicalTile 3 FLab) (h : faces t ∈ templates0) :
    templates0[rowOf t]? = some (faces t) := by
  have hl := rowOf_lt t h
  unfold rowOf at hl ⊢
  rw [List.getElem?_eq_getElem hl]
  exact congrArg some (of_decide_eq_true (List.findIdx_getElem (w := hl)))

theorem mem_templatesP_station0 (p : Parity) (m : MoveL)
    (hm : m ∈ stationL p false false) : faces (relabel (stL p false) m.2) ∈ templatesP p := by
  unfold templatesP stationTiles
  exact List.mem_map_of_mem (List.mem_append_left _ (List.mem_append_left _
    (List.mem_map_of_mem (f := fun m => relabel (stL p false) m.2) hm)))

theorem mem_templatesP_route (p : Parity) (m : MoveR)
    (hm : m ∈ TR ++ LoR true ++ WR ++ LoR false ++ HR) : faces (relabel (rtL p) m.2) ∈
        templatesP p := by
  unfold templatesP routeTiles
  exact List.mem_map_of_mem (List.mem_append_right _
    (List.mem_map_of_mem (f := fun m => relabel (rtL p) m.2) hm))

theorem station1B_even : station1B .even = true := by decide +kernel

theorem station1B_odd : station1B .odd = true := by decide +kernel

theorem station1B_all (p : Parity) : station1B p = true := by
  cases p
  · exact station1B_even
  · exact station1B_odd

theorem mem_templatesP_station1 (p : Parity) (m : MoveL)
    (hm : m ∈ stationL p true true) : faces (relabel (stL p true) m.2) ∈ templatesP p := by
  have ht : relabel (stL p true) m.2 ∈ stationTiles p true :=
    List.mem_map_of_mem (f := fun m => relabel (stL p true) m.2) hm
  have h := List.all_eq_true.mp (station1B_all p) _ ht
  unfold templatesP
  rcases Bool.or_eq_true_iff.mp h with hb | hc
  · exact List.mem_map_of_mem
      (List.mem_append_left _ (List.mem_append_right _ (List.mem_filter.mpr ⟨ht, hb⟩)))
  · obtain ⟨u, hu, he⟩ := List.any_eq_true.mp hc
    rw [← of_decide_eq_true he]
    exact List.mem_map_of_mem (List.mem_append_left _ (List.mem_append_left _ hu))

theorem mem_templates0_of {p : Parity} {r : List (Option FLab)} (h : r ∈ templatesP p) : r ∈
    templates0 := by
  unfold templates0
  cases p
  · exact List.mem_append_left _ h
  · exact List.mem_append_right _ h

theorem stationT_mem (p : Parity) (b : Bool) (m : MoveL)
    (hm : m ∈ stationL p b b) : faces (relabel (stL p b) m.2) ∈ templates0 := by
  cases b
  · exact mem_templates0_of (mem_templatesP_station0 p m hm)
  · exact mem_templates0_of (mem_templatesP_station1 p m hm)

theorem route_mem (p : Parity) (m : MoveR)
    (hm : m ∈ TR ++ LoR true ++ WR ++ LoR false ++ HR) : faces (relabel (rtL p) m.2) ∈ templates0 :=
  mem_templates0_of (mem_templatesP_route p m hm)

/-- **The station link**: entry `e` of station `b` is the move `m`, and its row holds `m`'s tile. -/
theorem stationT_link (p : Parity) (b : Bool) (e : ℤ × ℤ × ℤ × ℕ) (he : e ∈ stationT p b) :
    ∃ m ∈ stationL p b b, e = entOf 0 (stL p b) m ∧
      templates0[e.2.2.2]? = some (faces (relabel (stL p b) m.2)) := by
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp he
  exact ⟨m, hm, rfl, rowOf_link _ (stationT_mem p b m hm)⟩

theorem firstT_link (p : Parity) (e : ℤ × ℤ × ℤ × ℕ) (he : e ∈ firstT p) :
    ∃ m ∈ TR, e = entOf (-31) (rtL p) m ∧ templates0[e.2.2.2]? =
        some (faces (relabel (rtL p) m.2)) := by
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp he
  refine ⟨m, hm, rfl, rowOf_link _ (route_mem p m ?_)⟩
  simp only [List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl hm)))

theorem segT_link (p : Parity) (east : Bool) (e : ℤ × ℤ × ℤ × ℕ) (he : e ∈ segT p east) :
    ∃ m ∈ LoR east ++ WR, e = entOf (-31) (rtL p) m ∧
      templates0[e.2.2.2]? = some (faces (relabel (rtL p) m.2)) := by
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp he
  refine ⟨m, hm, rfl, rowOf_link _ (route_mem p m ?_)⟩
  simp only [List.mem_append] at hm ⊢
  cases east <;> rcases hm with hm | hm <;> simp [hm]

theorem headT_link (p : Parity) (e : ℤ × ℤ × ℤ × ℕ) (he : e ∈ headT p) :
    ∃ m ∈ HR, e = entOf 1 (rtL p) m ∧ templates0[e.2.2.2]? =
        some (faces (relabel (rtL p) m.2)) := by
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp he
  refine ⟨m, hm, rfl, rowOf_link _ (route_mem p m ?_)⟩
  simp only [List.mem_append]
  exact Or.inr hm

end Tile.Construction.Passes.Fup.TypedTables



end

-- source: Tile.Construction.Passes.Fup.G4Codec
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.G4Codec

open Tile.Construction.Passes.Lift.Lift1J (Parity LL GLab tag')

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR tagR)

open Tile.Construction.Passes.Fup.TemplateTables (FLab idS stL rtL)

open Tile.Construction.Passes.Fup.TypedFamily (FupLab templates0 passLab bitDep fanRowT)

open Tile.Construction.Passes.Lift.Lft1Spelling (StoreEdge GuidePort)

open Tile.Construction.Passes.Lift.Lft1Control (step)

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey)

open Tile.Construction.Passes.Fup.G4CensusStation (northTop northShear returnCount returnBridgeHole returnShearHole readerLabs storeLabs returnLabs loLabs guideLabs forkLabs stationLabs)

open Tile.Construction.Passes.Fup.G4CensusShear (stationShearLabs stationAllLabs)

open Tile.Construction.Passes.Fup.G4CensusRoute (rangeBut tailLabs lowerLabs westLabs headLabs routeLabs)

open Tile.Construction.Passes.Fup.G4LabCensus (OccF flabsP)

/-- A non-launch label in pass `j` is `pass j` of it. -/
theorem passLab_of (j : Fin 9) (x : FLab) (hl : isLaunch x = false) : passLab j x = .pass j x := by
  rcases x with g | ⟨p, k, l⟩
  · rfl
  · cases l <;> first | rfl | (cases hl)

end Tile.Construction.Passes.Fup.G4Codec



end

-- source: Tile.Construction.Passes.Fup.G4Rows
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.G4Rows

open Tile.Construction.Passes.Lift.Lift1J (Parity)

open Tile.Construction.Passes.Fup.TemplateTables (FLab idS)

open Tile.Construction.Passes.Fup.TypedFamily (FupLab templates0 fupRows passLab nextLab fanRowT)

open Tile.Construction.Passes.Fup.G4Codec (enc enc0 dec0 isLaunch passLab_of parityBit enc0_spec)

open Tile.Construction.Passes.Fup.G4LabCensus (OccF)

open Tile.Construction.Passes.Fup.G4Length (templates0_length)

open Tile.Construction.Passes.Fup.PieceGenerated (TileRow)

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey)

theorem getD_eq' {α : Type} (L : List α) (s : ℕ) (d : α) : L.getD s d = (L[s]?).getD d := by
  rw [List.getD_eq_getElem?_getD]

theorem getD_of_lt {α : Type} (L : List α) (d : α) (s : ℕ) (h : s < L.length) : L.getD s d =
    L[s] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

theorem getD_map_opt {α β : Type} (f : α → β) (L : List (Option α)) (i : ℕ) :
    (L.map (Option.map f)).getD i none = (L.getD i none).map f := by
  rw [getD_eq', getD_eq', List.getElem?_map]
  cases L[i]? with
  | none => rfl
  | some a => rfl

theorem mem_of_getD_some {α : Type} (L : List (Option α)) (i : ℕ) (x : α)
    (h : L.getD i none = some x) :
    some x ∈ L := by
  rw [getD_eq'] at h
  cases hL : L[i]? with
  | none =>
    rw [hL] at h
    simp at h
  | some y =>
    rw [hL, Option.getD_some] at h
    rw [← h]
    exact List.mem_of_getElem? hL

/-- Entry `n i + r` of a `flatMap` of lists of length `n` is entry `r` of block `i`. -/
theorem getElem?_flatMap_const {α β : Type} (n : ℕ) (f : α → List β) (hf : ∀ a, (f a).length = n) :
    ∀ (L : List α) (i r : ℕ), r < n → (L.flatMap f)[n * i + r]? = L[i]?.bind fun a => (f a)[r]?
  | [], _, _, _ => by simp
  | a :: L, 0, r, hr => by
      rw [List.flatMap_cons, List.getElem?_append_left (by
          rw [hf, Nat.mul_zero, Nat.zero_add]; exact hr)]
      simp
  | a :: L, i + 1, r, hr => by
      rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf, Nat.left_distrib]; omega), hf,
        show n * (i + 1) + r - n = n * i + r by rw [Nat.left_distrib]; omega,
        getElem?_flatMap_const n f hf L i r hr]
      simp

theorem finRange9 : List.finRange 9 = [0, 1, 2, 3, 4, 5, 6, 7, 8] := by decide +kernel

theorem finRange9_get : ∀ (j : ℕ) (hj : j < 9), (List.finRange 9)[j]? = some ⟨j, hj⟩
  | 0, _ => by rw [finRange9]; rfl
  | 1, _ => by rw [finRange9]; rfl
  | 2, _ => by rw [finRange9]; rfl
  | 3, _ => by rw [finRange9]; rfl
  | 4, _ => by rw [finRange9]; rfl
  | 5, _ => by rw [finRange9]; rfl
  | 6, _ => by rw [finRange9]; rfl
  | 7, _ => by rw [finRange9]; rfl
  | 8, _ => by rw [finRange9]; rfl
  | _ + 9, h => absurd h (by omega)

/-- **The fields of an encoded row are its face codes.** -/
theorem tileRowsG_get? (s : ℕ) (h : s < 7886) :
    tileRowsG[s]? = some ⟨codeG s 0, codeG s 1, codeG s 2, codeG s 3, codeG s 4, codeG s 5⟩ := by
  have h' : s < stockRowsT.length := by rw [stockRowsT_length]; exact h
  unfold tileRowsG
  rw [List.getElem?_map, List.getElem?_eq_getElem h', ← getD_of_lt stockRowsT [] s h'] <;> rfl

/-- Row `876 j + r` of the FUP rows is template `r` in pass `j`. -/
theorem fupRows_get (j : ℕ) (hj : j < 9) (r : ℕ) (hr : r < 876) :
    fupRows[876 * j + r]? = (templates0[r]?).map fun t => t.map (Option.map (passLab ⟨j, hj⟩)) := by
  rw [fupRows_eq, getElem?_flatMap_const 876 passBlock passBlock_length (List.finRange 9) j r hr,
    finRange9_get j hj, Option.bind_some]
  unfold passBlock
  rw [List.getElem?_map]

theorem stockRowsT_pass (j : ℕ) (hj : j < 9) (r : ℕ) (hr : r < 876) :
    stockRowsT.getD (876 * j + r) [] = (templates0.getD r []).map
        (Option.map (passLab ⟨j, hj⟩)) := by
  have hlt : 876 * j + r < fupRows.length := by rw [fupRows_length]; omega
  have hr' : r < templates0.length := by rw [templates0_length]; exact hr
  rw [getD_eq' stockRowsT, getD_eq' templates0, stockRowsT_def, List.getElem?_append_left hlt,
    fupRows_get j hj r hr, List.getElem?_eq_getElem hr'] <;> rfl

theorem stockRowsT_fan (k : ℕ) :
    stockRowsT.getD (7884 + k) [] = [fanRowT .even, fanRowT .odd].getD k [] := by
  have hle : fupRows.length ≤ 7884 + k := by rw [fupRows_length]; omega
  rw [getD_eq' stockRowsT, getD_eq' [fanRowT .even, fanRowT .odd], stockRowsT_def,
    List.getElem?_append_right hle, fupRows_length, Nat.add_sub_cancel_left]

theorem stockRowsT_out (s : ℕ) (hs : 7886 ≤ s) : stockRowsT.getD s [] = [] :=
  List.getD_eq_default _ _ (by rw [stockRowsT_length]; exact hs)

/-- **The labels of a pass row**: pass `j` of the template's labels. -/
theorem labG_pass (j : ℕ) (hj : j < 9) (r i : ℕ) (hr : r < 876) :
    labG (876 * j + r) i = (tlab r i).map (passLab ⟨j, hj⟩) := by
  unfold labG faceAt tlab
  rw [stockRowsT_pass j hj r hr, getD_map_opt]

theorem tlab_occ (r i : ℕ) (hr : r < 876) (x : FLab) (h : tlab r i = some x) :
    OccF x templates0 := by
  have hr' : r < templates0.length := by rw [templates0_length]; exact hr
  show ∃ row ∈ templates0, some x ∈ row
  refine ⟨templates0.getD r [], ?_, mem_of_getD_some _ i x h⟩
  rw [getD_of_lt templates0 [] r hr']
  exact List.getElem_mem hr'

theorem nextLab_lt (j : ℕ) (hj : j < 8) (p : Parity) :
    nextLab ⟨j, by omega⟩ p = .pass ⟨j + 1, by omega⟩ (luLab p.flip) := by
  unfold nextLab
  split
  · rfl
  · rename_i h
    exact absurd (show j + 1 < 9 by omega) h

theorem nextLab_zero (p : Parity) : nextLab 0 p = .pass ⟨1, by decide⟩ (luLab p.flip) := by
  unfold nextLab
  split
  · rfl
  · rename_i h
    exact absurd (by decide) h

theorem nextLab_last (p : Parity) : nextLab ⟨8, by decide⟩ p = .fan p.flip := by
  unfold nextLab
  split
  · rename_i h
    exact absurd h (by decide)
  · rfl

theorem enc0_lu_lt (q : Parity) : enc0 (luLab q) < 876 := by
  cases q <;> decide +kernel

theorem K_nonlaunch (x : FLab) (hl : isLaunch x = false) : enc (passLab 0 x) = enc0 x := by
  rw [passLab_of 0 x hl]
  show 876 * (0 : Fin 9).val + enc0 x = enc0 x
  have h0 : ((0 : Fin 9) : ℕ) = 0 := rfl
  omega

theorem K_launch (p : Parity) (k : RouteKey) :
    enc (passLab 0 (.inr (p, k, .launch))) = 876 + enc0 (luLab p.flip) := by
  show enc (nextLab 0 p) = 876 + enc0 (luLab p.flip)
  rw [nextLab_zero]
  show 876 * 1 + enc0 (luLab p.flip) = 876 + enc0 (luLab p.flip)
  omega

/-- **The pass-`0` code of a face**: blank, a non-launch label (`enc0 x + 1 ≤ 876`), or a launch,
which carries pass `1`'s LU code (`877 + enc0 (luLab p.flip)`). -/
theorem c0_cases (r i : ℕ) (hr : r < 876) :
    (tlab r i = none ∧ c0 r i = 0) ∨
    (∃ x, tlab r i = some x ∧ isLaunch x = false ∧ c0 r i = enc0 x + 1 ∧ enc0 x < 876) ∨
    (∃ (p : Parity) (k : RouteKey), tlab r i = some (.inr (p, k, .launch)) ∧
      c0 r i = 877 + enc0 (luLab p.flip)) := by
  cases ht : tlab r i with
  | none =>
    left
    refine ⟨rfl, ?_⟩
    unfold c0
    rw [ht] <;> rfl
  | some x =>
    right
    cases hl : isLaunch x with
    | false =>
      left
      have hs := enc0_spec x (tlab_occ r i hr x ht) hl
      refine ⟨x, rfl, hl, ?_, hs.1⟩
      unfold c0
      rw [ht]
      show enc (passLab 0 x) + 1 = enc0 x + 1
      rw [K_nonlaunch x hl]
    | true =>
      right
      rcases x with g | ⟨p, k, l⟩
      · cases hl
      · cases l
        all_goals try (cases hl; done)
        refine ⟨p, k, rfl, ?_⟩
        unfold c0
        rw [ht]
        show enc (passLab 0 (.inr (p, k, .launch))) + 1 = 877 + enc0 (luLab p.flip)
        rw [K_launch p k]
        omega

theorem c0_le (r i : ℕ) (hr : r < 876) : c0 r i ≤ 1752 := by
  rcases c0_cases r i hr with ⟨-, h⟩ | ⟨x, -, -, h, hlt⟩ | ⟨p, k, -, h⟩
  · omega
  · omega
  · have := enc0_lu_lt p.flip
    omega

/-- **A pass row carries the pass-`0` code shifted by `876` per pass** (except a launch face in the
last pass). -/
theorem codeG_shift (j : ℕ) (hj : j < 9) (r i : ℕ) (hr : r < 876) (h : j < 8 ∨ c0 r i ≤ 876) :
    codeG (876 * j + r) i = if c0 r i = 0 then 0 else c0 r i + 876 * j := by
  have hL : codeG (876 * j + r) i = portCode ((tlab r i).map (passLab ⟨j, hj⟩)) := by
    unfold codeG
    rw [labG_pass j hj r i hr]
  rw [hL]
  rcases c0_cases r i hr with ⟨ht, h0⟩ | ⟨x, ht, hl, h0, -⟩ | ⟨p, k, ht, h0⟩
  · rw [ht, if_pos h0] <;> rfl
  · have hne : c0 r i ≠ 0 := by omega
    rw [ht, if_neg hne, h0]
    show enc (passLab ⟨j, hj⟩ x) + 1 = enc0 x + 1 + 876 * j
    rw [passLab_of ⟨j, hj⟩ x hl]
    show 876 * j + enc0 x + 1 = enc0 x + 1 + 876 * j
    omega
  · have hj8 : j < 8 := by omega
    have hne : c0 r i ≠ 0 := by omega
    rw [ht, if_neg hne, h0]
    show enc (nextLab ⟨j, hj⟩ p) + 1 = 877 + enc0 (luLab p.flip) + 876 * j
    rw [nextLab_lt j hj8 p]
    show 876 * (j + 1) + enc0 (luLab p.flip) + 1 = 877 + enc0 (luLab p.flip) + 876 * j
    omega

/-- Pass `0` reads its own codes. -/
theorem codeG_base (r i : ℕ) (hr : r < 876) : codeG r i = c0 r i := by
  have h := codeG_shift 0 (by decide) r i hr (Or.inl (by decide))
  rw [Nat.mul_zero, Nat.zero_add] at h
  rw [h]
  split_ifs with h0 <;> omega

/-- A launch face in the last pass carries FAN's launch code. -/
theorem codeG_last_launch (r i : ℕ) (hr : r < 876) (hl : 877 ≤ c0 r i) :
    7885 ≤ codeG (876 * 8 + r) i ∧ codeG (876 * 8 + r) i ≤ 7886 := by
  have hL : codeG (876 * 8 + r) i = portCode ((tlab r i).map (passLab ⟨8, by decide⟩)) := by
    unfold codeG
    rw [labG_pass 8 (by omega) r i hr]
  rw [hL]
  rcases c0_cases r i hr with ⟨-, h0⟩ | ⟨x, -, -, h0, hlt⟩ | ⟨p, k, ht, -⟩
  · omega
  · omega
  · rw [ht]
    show 7885 ≤ enc (nextLab ⟨8, by decide⟩ p) + 1 ∧ enc (nextLab ⟨8, by decide⟩ p) + 1 ≤ 7886
    rw [nextLab_last p]
    cases p <;> decide

/-- FAN's launch rows carry blank faces and FAN codes only. -/
theorem fanRow_code (p : Parity) : ∀ i : ℕ,
    portCode ((fanRowT p).getD i none) = 0 ∨
      (7885 ≤ portCode ((fanRowT p).getD i none) ∧ portCode ((fanRowT p).getD i none) ≤ 7888)
  | 0 => by cases p <;> decide
  | 1 => by cases p <;> decide
  | 2 => by cases p <;> decide
  | 3 => by cases p <;> decide
  | 4 => by cases p <;> decide
  | 5 => by cases p <;> decide
  | i + 6 => by
      rw [List.getD_eq_default _ _ (show (fanRowT p).length ≤ i + 6 by show 6 ≤ i + 6; omega)]
      left
      rfl

theorem codeG_fan (k i : ℕ) (hk : k < 2) :
    codeG (7884 + k) i = 0 ∨ (7885 ≤ codeG (7884 + k) i ∧ codeG (7884 + k) i ≤ 7888) := by
  unfold codeG labG faceAt
  rw [stockRowsT_fan k]
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
  · exact fanRow_code .even i
  · exact fanRow_code .odd i

/-- **A stock row's code, from its pass and template.** -/
theorem codeG_decomp (s e : ℕ) (hs : s < 7884) :
    (c0 (s % 876) e = 0 ∧ codeG s e = 0) ∨
    (c0 (s % 876) e ≠ 0 ∧ (s / 876 < 8 ∨ c0 (s % 876) e ≤ 876) ∧
      codeG s e = c0 (s % 876) e + 876 * (s / 876)) ∨
    (s / 876 = 8 ∧ 877 ≤ c0 (s % 876) e ∧ 7885 ≤ codeG s e ∧ codeG s e ≤ 7886) := by
  have hr : s % 876 < 876 := Nat.mod_lt _ (by decide)
  have hj : s / 876 < 9 := by omega
  have hdm : 876 * (s / 876) + s % 876 = s := Nat.div_add_mod s 876
  by_cases hc : s / 876 < 8 ∨ c0 (s % 876) e ≤ 876
  · have h := codeG_shift (s / 876) hj (s % 876) e hr hc
    rw [hdm] at h
    by_cases h0 : c0 (s % 876) e = 0
    · left
      exact ⟨h0, by rw [h, if_pos h0]⟩
    · right
      left
      exact ⟨h0, hc, by rw [h, if_neg h0]⟩
  · right
    right
    have h8 : s / 876 = 8 := by omega
    have hl : 877 ≤ c0 (s % 876) e := by omega
    have h := codeG_last_launch (s % 876) e hr hl
    rw [show 876 * 8 + s % 876 = s by omega] at h
    exact ⟨h8, hl, h.1, h.2⟩

/-- Every face code is below `7889` (the codes `0 … 7888` of `Label = Fin 7888` plus blank). -/
theorem codeG_lt (s i : ℕ) : codeG s i < 7889 := by
  by_cases hs : s < 7884
  · rcases codeG_decomp s i hs with ⟨-, h⟩ | ⟨-, hc, h⟩ | ⟨-, -, -, h⟩
    · omega
    · have := c0_le (s % 876) i (Nat.mod_lt _ (by decide))
      omega
    · omega
  · by_cases hs' : s < 7886
    · have h := codeG_fan (s - 7884) i (by omega)
      rw [show 7884 + (s - 7884) = s by omega] at h
      omega
    · have h0 : ([] : List (Option FupLab)).getD i none = none :=
        List.getD_eq_default _ _ (by simp)
      unfold codeG labG faceAt
      rw [stockRowsT_out s (by omega), h0]
      show 0 < 7889
      decide

theorem mem_bucketG (e u s : ℕ) : s ∈ bucketG e u ↔ s < 7886 ∧ codeG s e = u := by
  simp [bucketG]

theorem bucketG_sorted (e u : ℕ) : (bucketG e u).Pairwise (· < ·) := by
  unfold bucketG
  exact (List.pairwise_lt_range (n := _)).filter _

end Tile.Construction.Passes.Fup.G4Rows



end

-- source: Tile.Construction.Passes.Fup.G4Faces
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.G4Faces

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (Parity)

open Tile.Construction.Passes.Fup.TemplateTables (FLab)

open Tile.Construction.Passes.Fup.TypedFamily (templates0 stationTiles routeTiles tileBitDep faces)

open Tile.Construction.Passes.Fup.G4Codec (enc0 dec0 isLaunch enc0_spec)

open Tile.Construction.Passes.Fup.G4Length (stationTiles_length stationL_length_even stationL_length_odd stationBitDep_length_even stationBitDep_length_odd routeTiles_length)

open Tile.Construction.Passes.Fup.G4Rows (tlab c0 c0_cases luLab codeG codeG_shift codeG_base bucketG bucketG_shift getD_of_lt tlab_occ enc0_lu_lt)

theorem templates0_eq : templates0 = allT.map faces := by
  unfold allT
  rw [List.map_append] <;> rfl

theorem len_s0e : (stationTiles .even false).length = 142 := by
  rw [stationTiles_length, stationL_length_even]

theorem len_s0o : (stationTiles .odd false).length = 146 := by
  rw [stationTiles_length, stationL_length_odd]

theorem tilesP_length_even : (tilesP .even).length = 433 := by
  unfold tilesP
  rw [List.length_append, List.length_append, len_s0e, stationBitDep_length_even, routeTiles_length]
    <;> omega

theorem tilesP_length_odd : (tilesP .odd).length = 443 := by
  unfold tilesP
  rw [List.length_append, List.length_append, len_s0o, stationBitDep_length_odd, routeTiles_length]
    <;> omega

theorem allT_length : allT.length = 876 := by
  unfold allT
  rw [List.length_append, tilesP_length_even, tilesP_length_odd] <;> omega

theorem tlab_eq (r i : ℕ) (hr : r < allT.length) : tlab r i = (faces allT[r]).getD i none := by
  unfold tlab
  have h' : r < (allT.map faces).length := by rw [List.length_map]; exact hr
  rw [templates0_eq, getD_of_lt (allT.map faces) [] r h', List.getElem_map]

theorem checkIdx_append (P : ℕ → PhysicalTile 3 FLab → Bool) :
    ∀ (k : ℕ) (A B : List (PhysicalTile 3 FLab)),
      checkIdx P k (A ++ B) = (checkIdx P k A && checkIdx P (k + A.length) B)
  | k, [], B => by simp [checkIdx]
  | k, a :: A, B => by
      have e : k + (A.length + 1) = k + 1 + A.length := by omega
      simp only [List.cons_append, checkIdx, List.length_cons, e, checkIdx_append P (k + 1) A B,
        Bool.and_assoc]

theorem checkIdx_get (P : ℕ → PhysicalTile 3 FLab → Bool) :
    ∀ (k : ℕ) (L : List (PhysicalTile 3 FLab)), checkIdx P k L = true →
      ∀ (m : ℕ) (h : m < L.length), P (k + m) L[m] = true
  | _, [], _, m, h => absurd h (by simp)
  | k, t :: ts, hc, 0, _ => by
      simp only [checkIdx, Bool.and_eq_true] at hc
      simpa using hc.1
  | k, t :: ts, hc, m + 1, h => by
      simp only [checkIdx, Bool.and_eq_true] at hc
      have := checkIdx_get P (k + 1) ts hc.2 m (by simpa using h)
      rw [show k + (m + 1) = k + 1 + m by omega]
      simpa using this

theorem okL_spec {k i : ℕ} {x : FLab} (h : okL k i x = true) (hl : isLaunch x = true) :
    i = 5 ∧ (k = 432 ∨ k = 875) := by
  unfold okL at h
  rw [hl] at h
  simpa using h

theorem idCk_e0 :
    checkIdx Q 0 (Tile.Construction.Passes.Fup.IdentityTiles.idStationTiles .even false) =
        true := by
  decide +kernel

theorem idCk_e1 :
    checkIdx Q 142
      ((Tile.Construction.Passes.Fup.IdentityTiles.idStationTiles .even true).filter tileBitDep) =
        true := by
  decide +kernel

theorem idCk_eR :
    checkIdx Q 208 (Tile.Construction.Passes.Fup.IdentityTiles.idRouteTiles .even) = true := by
  decide +kernel

theorem idCk_o0 :
    checkIdx Q 433 (Tile.Construction.Passes.Fup.IdentityTiles.idStationTiles .odd false) =
        true := by
  decide +kernel

theorem idCk_o1 :
    checkIdx Q 579
      ((Tile.Construction.Passes.Fup.IdentityTiles.idStationTiles .odd true).filter tileBitDep) =
        true := by
  decide +kernel

theorem idCk_oR :
    checkIdx Q 651 (Tile.Construction.Passes.Fup.IdentityTiles.idRouteTiles .odd) = true := by
  decide +kernel

theorem ck_e0 : checkIdx Q 0 (stationTiles .even false) = true := by
  rw [Tile.Construction.Passes.Fup.IdentityTiles.stationTiles_eq]
  exact idCk_e0

theorem ck_e1 : checkIdx Q 142 ((stationTiles .even true).filter tileBitDep) = true := by
  rw [Tile.Construction.Passes.Fup.IdentityTiles.stationTiles_eq]
  exact idCk_e1

theorem ck_eR : checkIdx Q 208 (routeTiles .even) = true := by
  rw [Tile.Construction.Passes.Fup.IdentityTiles.routeTiles_eq]
  exact idCk_eR

theorem ck_o0 : checkIdx Q 433 (stationTiles .odd false) = true := by
  rw [Tile.Construction.Passes.Fup.IdentityTiles.stationTiles_eq]
  exact idCk_o0

theorem ck_o1 : checkIdx Q 579 ((stationTiles .odd true).filter tileBitDep) = true := by
  rw [Tile.Construction.Passes.Fup.IdentityTiles.stationTiles_eq]
  exact idCk_o1

theorem ck_oR : checkIdx Q 651 (routeTiles .odd) = true := by
  rw [Tile.Construction.Passes.Fup.IdentityTiles.routeTiles_eq]
  exact idCk_oR

theorem ck_even : checkIdx Q 0 (tilesP .even) = true := by
  unfold tilesP
  rw [checkIdx_append, checkIdx_append, Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨ck_e0, ?_⟩, ?_⟩
  · rw [len_s0e]
    exact ck_e1
  · rw [List.length_append, len_s0e, stationBitDep_length_even]
    exact ck_eR

theorem ck_odd : checkIdx Q 433 (tilesP .odd) = true := by
  unfold tilesP
  rw [checkIdx_append, checkIdx_append, Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨ck_o0, ?_⟩, ?_⟩
  · rw [len_s0o]
    exact ck_o1
  · rw [List.length_append, len_s0o, stationBitDep_length_odd]
    exact ck_oR

theorem checkAll : checkIdx Q 0 allT = true := by
  unfold allT
  rw [checkIdx_append, Bool.and_eq_true]
  refine ⟨ck_even, ?_⟩
  rw [tilesP_length_even]
  exact ck_odd

theorem okFace_at (r i : ℕ) (hr : r < 876) (hi : i < 6) : okFace r i (tlab r i) = true := by
  have hlen : r < allT.length := by rw [allT_length]; exact hr
  have hq := checkIdx_get Q 0 allT checkAll r hlen
  rw [Nat.zero_add] at hq
  rw [tlab_eq r i hlen]
  unfold Q at hq
  exact List.all_eq_true.mp hq i (List.mem_range.mpr hi)

/-- **A launch sits only on face `5` of the head's last tile** (templates `432`, `875`). -/
theorem launch_face (r i : ℕ) (hr : r < 876) (x : FLab) (ht : tlab r i = some x)
    (hl : isLaunch x = true) :
    i = 5 ∧ (r = 432 ∨ r = 875) := by
  have hlen : r < allT.length := by rw [allT_length]; exact hr
  have hi : i < 6 := by
    by_cases hi6 : i < 6
    · exact hi6
    · rw [tlab_eq r i hlen, List.getD_eq_default _ _ (by show 6 ≤ i; omega)] at ht
      cases ht
  have h := okFace_at r i hr hi
  rw [ht] at h
  simp only [okFace, Bool.and_eq_true] at h
  exact okL_spec h.1 hl

/-- **The row condition of every pass-`0` face** (`PassDriverFupRowShift.rowShift_census` on the
encoded stock): the LU tile's `zm` face is the designed exception; the head's last `zp` face keeps
its receivers before the last pass. -/
theorem rowShiftG_census (j r : ℕ) (hr : r < 876) (hj : j ≤ 7 ∨ (j ≤ 8 ∧ r ≠ 432 ∧ r ≠ 875))
    (i : ℕ) :
    (i = 4 ∧ (r = 0 ∨ r = 433)) ∨ RowShiftG (876 * j) r i := by
  by_cases hex : i = 4 ∧ (r = 0 ∨ r = 433)
  · exact Or.inl hex
  right
  have hj9 : j < 9 := by omega
  unfold RowShiftG recvG
  rw [Nat.add_comm r (876 * j)]
  by_cases h0 : c0 r i = 0
  · have h1 : codeG (876 * j + r) i = 0 := by
      rw [codeG_shift j hj9 r i hr (Or.inr (by omega)), if_pos h0]
    have h2 : codeG r i = 0 := by rw [codeG_base r i hr, h0]
    rw [h1, h2]
    simp
  · have hju : j < 8 ∨ c0 r i ≤ 876 := by
      by_cases hl : 877 ≤ c0 r i
      · left
        rcases c0_cases r i hr with ⟨-, h⟩ | ⟨x, -, -, h, hlt⟩ | ⟨p, k, ht, -⟩
        · omega
        · omega
        · have := (launch_face r i hr _ ht rfl).2
          omega
      · right
        omega
    have hexc : ∀ r', r' < 876 → c0 r' (oppI i) ≠ c0 r i + 876 :=
      fun r' hr' heq => hex (handover r r' i hr hr' h0 heq)
    have hw : codeG (876 * j + r) i = c0 r i + 876 * j := by
      rw [codeG_shift j hj9 r i hr hju, if_neg h0]
    have hv := codeG_base r i hr
    rw [hw, hv, if_neg (show c0 r i + 876 * j ≠ 0 by omega), if_neg h0]
    exact bucketG_shift j r i (oppI i) hj9 hr h0 hju hexc

end Tile.Construction.Passes.Fup.G4Faces



end

-- source: Tile.Construction.Passes.Fup.StockBase
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.PieceGenerated

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

theorem faceCode_injective : Function.Injective faceCode := by
  intro a b hab
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some y => exact False.elim (Nat.noConfusion hab)
  | some x =>
    cases b with
    | none => exact False.elim (Nat.noConfusion hab)
    | some y =>
      apply congrArg some
      exact Fin.ext (Nat.add_right_cancel hab)

theorem tileSet_inventory_iff (tile : PhysicalTile) :
    tile ∈ tileSet ↔ ∃ i, i < stockCount ∧ inventoryTileAt i = tile := by
  constructor
  · intro h
    have h' : tile ∈ (tileRows.map TileRow.toPhysical).toFinset := h
    obtain ⟨r, hrow, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h')
    obtain ⟨i, hi, hieq⟩ := List.getElem_of_mem hrow
    refine ⟨i, by rwa [tileRows_length] at hi, ?_⟩
    rw [inventoryTileAt_eq_get i hi, hieq]
  · rintro ⟨i, hi, rfl⟩
    exact inventoryTileAt_mem i hi

/-- Face codes are below `labelCount + 1`: the code range of the receiver buckets. -/
theorem faceCode_lt (port : GluePort Label) : faceCode port < labelCount + 1 := by
  cases port with
  | none => exact Nat.zero_lt_succ _
  | some label => exact Nat.succ_lt_succ label.isLt

theorem directionCodes_length (direction : Direction 3) :
    (directionCodes direction).length = stockCount := by
  unfold directionCodes
  rw [List.length_map, tileRows_length]

theorem directionCodes_get (direction : Direction 3) (i : Nat) (hi : i < stockCount) :
    (directionCodes direction)[i]? = some (faceCode (inventoryTileAt i direction)) := by
  have hil : i < tileRows.length := by rw [tileRows_length]; exact hi
  rw [inventoryTileAt_eq_get i hil]
  unfold directionCodes
  rw [List.getElem?_map, List.getElem?_eq_getElem hil]
  rfl

/-- A receiver fibre from the bucket law alone: a row is in the bucket of a code exactly when its
face in the direction carries that code.  No Bool check of the buckets is involved. -/
theorem mem_rowBucketFiber_iff_of_spec (direction : Direction 3) (buckets : Array (Array Nat))
    (hspec : ∀ code i, i ∈ indexBucket buckets code ↔
      i < stockCount ∧ faceCode (inventoryTileAt i direction) = code)
    (port : GluePort Label) (tile : PhysicalTile) :
    tile ∈ rowBucketFiber inventoryTileAt faceCode buckets port ↔
      tile ∈ tileSet ∧ tile direction = port := by
  simp only [rowBucketFiber, List.mem_toFinset, List.mem_map, Array.mem_toList_iff]
  constructor
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨hc, hb⟩ := (hspec _ i).1 hi
    exact ⟨inventoryTileAt_mem i hc, faceCode_injective hb⟩
  · rintro ⟨htile, hport⟩
    obtain ⟨i, hi, rfl⟩ := (tileSet_inventory_iff _).1 htile
    exact ⟨i, (hspec _ i).2 ⟨hi, by rw [hport]⟩, rfl⟩

/-- The port graph of one direction from the bucket law of a bucket array. -/
theorem directionEntries_of_spec (direction : Direction 3) (buckets : Array (Array Nat))
    (hspec : ∀ code i, i ∈ indexBucket buckets code ↔
      i < stockCount ∧ faceCode (inventoryTileAt i direction) = code) :
    indexedDirectionEntries direction (rowBucketFiber inventoryTileAt faceCode buckets) =
      expectedDirectionEntries direction := by
  have hf := mem_rowBucketFiber_iff_of_spec direction buckets hspec
  ext entry
  simp only [indexedDirectionEntries, expectedDirectionEntries, Finset.mem_biUnion,
    Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro ⟨port, tile, ht, rfl⟩
    obtain ⟨hm, hp⟩ := (hf port tile).1 ht
    exact ⟨tile, hm, by rw [hp]⟩
  · rintro ⟨tile, ht, rfl⟩
    exact ⟨tile direction, tile, (hf _ _).2 ⟨ht, rfl⟩, rfl⟩

end Tile.Construction.Passes.Fup.PieceGenerated



end

-- source: Tile.Construction.Passes.Fup.Stock
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.PieceGenerated

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

theorem directionRows_eq (d : Direction 3) :
    directionRows d = bucketsOf (directionCodes d).toArray (labelCount + 1) := by
  rcases d with ⟨axis, sign⟩
  fin_cases axis <;> cases sign <;> rfl

/-- **The bucket law of the receiver index.**  A row is in the bucket of a code in one direction
exactly when its face in that direction carries the code. -/
theorem mem_directionRows (d : Direction 3) (code i : Nat) :
    i ∈ indexBucket (directionRows d) code ↔
      i < stockCount ∧ faceCode (inventoryTileAt i d) = code := by
  rw [directionRows_eq, mem_bucketsOf, List.getElem?_toArray]
  constructor
  · rintro ⟨-, hi⟩
    have hlt : i < stockCount := by
      have h := (List.getElem?_eq_some_iff.mp hi).1
      rwa [directionCodes_length] at h
    refine ⟨hlt, ?_⟩
    rw [directionCodes_get d i hlt] at hi
    exact Option.some.inj hi
  · rintro ⟨hlt, rfl⟩
    exact ⟨faceCode_lt _, directionCodes_get d i hlt⟩

/-- Every receiver bucket is strictly increasing. -/
theorem directionRows_sorted (d : Direction 3) (code : Nat) :
    (indexBucket (directionRows d) code).toList.Pairwise (· < ·) := by
  rw [directionRows_eq]
  exact indexBucket_bucketsOf_sorted _ _ _

theorem portDirectionEntries_eq (direction : Direction 3) :
    indexedDirectionEntries direction (fun port => portFiber (direction, port)) =
      expectedDirectionEntries direction := by
  have h := directionEntries_of_spec direction (directionRows direction)
    (mem_directionRows direction)
  have hf : (fun port => portFiber (direction, port)) =
      rowBucketFiber inventoryTileAt faceCode (directionRows direction) := by
    funext port
    rfl
  rw [hf]
  exact h

theorem mem_proposedEntries (direction : Direction 3) (port : GluePort Label)
    (tile : PhysicalTile) :
    ((direction, port), tile) ∈ portIndex.proposedEntries ↔ tile ∈ portFiber (direction, port) := by
  unfold PortIndex.proposedEntries
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨key, -, hk⟩
    obtain ⟨t', ht', heq⟩ := Finset.mem_image.mp hk
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    exact ht'
  · intro ht
    exact ⟨(direction, port), Finset.mem_univ _, Finset.mem_image.mpr ⟨tile, ht, rfl⟩⟩

theorem mem_indexedDirectionEntries (direction : Direction 3)
    (fiber : GluePort Label → Finset PhysicalTile) (port : GluePort Label) (tile : PhysicalTile) :
    ((direction, port), tile) ∈ indexedDirectionEntries direction fiber ↔ tile ∈ fiber port := by
  unfold indexedDirectionEntries
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨port', -, hk⟩
    obtain ⟨t', ht', heq⟩ := Finset.mem_image.mp hk
    have h1 := (Prod.mk.inj heq).1
    have h2 := (Prod.mk.inj heq).2
    subst h2
    rw [← (Prod.mk.inj h1).2]
    exact ht'
  · intro ht
    exact ⟨port, Finset.mem_univ _, Finset.mem_image.mpr ⟨tile, ht, rfl⟩⟩

theorem mem_expectedDirectionEntries (direction : Direction 3) (port : GluePort Label)
    (tile : PhysicalTile) :
    ((direction, port), tile) ∈ expectedDirectionEntries direction ↔
      tile ∈ tileSet ∧ tile direction = port := by
  unfold expectedDirectionEntries
  rw [Finset.mem_image]
  constructor
  · rintro ⟨t', ht', heq⟩
    have h1 := (Prod.mk.inj heq).1
    have h2 := (Prod.mk.inj heq).2
    subst h2
    exact ⟨ht', (Prod.mk.inj h1).2⟩
  · rintro ⟨ht, hp⟩
    exact ⟨tile, ht, by rw [hp]⟩

/-- **The receiver index is exactly the port graph of the FUP stock.** -/
theorem portIndex_check : portIndex.checkB tileSet = true := by
  unfold PortIndex.checkB
  apply decide_eq_true
  ext ⟨⟨direction, port⟩, tile⟩
  have h := Finset.ext_iff.mp (portDirectionEntries_eq direction) ((direction, port), tile)
  rw [mem_indexedDirectionEntries, mem_expectedDirectionEntries] at h
  rw [mem_proposedEntries, PortIndex.mem_expectedPortEntries_iff]
  exact h

theorem portIndex_lookup (key : PortKey 3 Label) :
    portIndex.lookup key = portFiber key := by
  unfold PortIndex.lookup
  exact if_pos (show key ∈ portIndex.keys from Finset.mem_univ key)

theorem receivers_indices (tile : PhysicalTile) (out : Direction 3) :
    receivers tile out = ((receiverIndices tile out).toList.map inventoryTileAt).toFinset := by
  unfold receivers receiverIndices
  rcases h : tile out with _ | label
  · simp
  · rfl

theorem cellPos_nbr (c : Cell) (d : Direction 3) : nbr (cellPos c) d = cellPos (cellNbr c d) := by
  rcases d with ⟨axis, sign⟩
  funext i
  fin_cases axis <;> fin_cases i <;>
    simp [nbr, Position.translate_apply, Direction.step, Pi.single_apply, cellNbr, cellStep,
      cellPos, pos] <;> ring

end Tile.Construction.Passes.Fup.PieceGenerated



end

-- source: Tile.Construction.Passes.Fup.TypedRows
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.TypedRows

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (Parity relabel stationL MoveL)

open Tile.Construction.Passes.Lift.Lift1RouteJ (TR LoR WR HR MoveR LR)

open Tile.Construction.Passes.Fup.TemplateTables (FLab stL rtL)

open Tile.Construction.Passes.Fup.TypedFamily (templates0 stationTiles routeTiles tileBitDep faces passLab)

open Tile.Construction.Passes.Fup.G4Rows (portCode luLab)

open Tile.Construction.Passes.Fup.G4Codec (isLaunch)

open Tile.Construction.Passes.Fup.G4Length (stationBitDep_length_even stationBitDep_length_odd templates0_length)

open Tile.Construction.Passes.Fup.G4Faces (tilesP allT templates0_eq len_s0e len_s0o tilesP_length_even)

open Tile.Construction.Passes.Fup.G4Anchor (keyT rk afdC)

open Tile.Construction.Passes.Fup.TypedTables (rowOf rowOf_lt rowOf_link entOf stationT firstT segT headT stationT_link firstT_link segT_link headT_link stationT_mem route_mem)

theorem s0e_lt (i : ℕ) (h : i < 142) :
    (stationTiles .even false ++ (stationTiles .even true).filter tileBitDep)[i]? =
      (stationTiles .even false)[i]? :=
  List.getElem?_append_left (by rw [len_s0e]; exact h)

theorem s0o_lt (i : ℕ) (h : i < 146) :
    (stationTiles .odd false ++ (stationTiles .odd true).filter tileBitDep)[i]? =
      (stationTiles .odd false)[i]? :=
  List.getElem?_append_left (by rw [len_s0o]; exact h)

theorem allT_even (i : ℕ) (h : i < 433) : allT[i]? = (tilesP .even)[i]? :=
  List.getElem?_append_left (by rw [tilesP_length_even]; exact h)

theorem allT_odd (i : ℕ) : allT[433 + i]? = (tilesP .odd)[i]? := by
  unfold allT
  rw [List.getElem?_append_right (by rw [tilesP_length_even]; exact Nat.le_add_right 433 i),
    tilesP_length_even, Nat.add_sub_cancel_left]

/-- `allT` at an odd offset, with the index given as an equation (no numeral is unfolded). -/
theorem allT_odd' (i k : ℕ) (h : k = 433 + i) : allT[k]? = (tilesP .odd)[i]? := by
  subst h
  exact allT_odd i

theorem tilesP_station0 (p : Parity) (i : ℕ)
    (h : i < (stationTiles p false ++ (stationTiles p true).filter tileBitDep).length) :
    (tilesP p)[i]? = (stationTiles p false ++ (stationTiles p true).filter tileBitDep)[i]? :=
  List.getElem?_append_left h

theorem len_e01 : (stationTiles .even false ++ (stationTiles .even true).filter tileBitDep).length =
    208 := by
  rw [List.length_append, len_s0e, stationBitDep_length_even]

theorem len_o01 : (stationTiles .odd false ++ (stationTiles .odd true).filter tileBitDep).length =
    218 := by
  rw [List.length_append, len_s0o, stationBitDep_length_odd]

theorem allT_launch : ∀ p : Parity, allT[launchIdx p]? = (stationTiles p false)[0]?
  | .even => by
    show allT[0]? = _
    rw [allT_even 0 (by decide),
      tilesP_station0 .even 0 (by rw [len_e01]; decide), s0e_lt 0 (by decide)]
  | .odd => by
    show allT[433]? = _
    rw [allT_odd' 0 433 (by omega),
      tilesP_station0 .odd 0 (by rw [len_o01]; decide), s0o_lt 0 (by decide)]

theorem row_lt_of_get {r : ℕ} {x : List (Option FLab)} (h : templates0[r]? = some x) : r < 876 := by
  rw [← templates0_length]
  refine Nat.lt_of_not_le fun hc => ?_
  rw [List.getElem?_eq_none hc] at h
  cases h

theorem stationT_row_lt (p : Parity) (b : Bool) : ∀ e ∈ stationT p b, e.2.2.2 < 876 := by
  intro e he
  obtain ⟨_, _, _, h⟩ := stationT_link p b e he
  exact row_lt_of_get h

theorem firstT_row_lt (p : Parity) : ∀ e ∈ firstT p, e.2.2.2 < 876 := by
  intro e he
  obtain ⟨_, _, _, h⟩ := firstT_link p e he
  exact row_lt_of_get h

theorem segT_row_lt (p : Parity) (east : Bool) : ∀ e ∈ segT p east, e.2.2.2 < 876 := by
  intro e he
  obtain ⟨_, _, _, h⟩ := segT_link p east e he
  exact row_lt_of_get h

theorem headT_row_lt (p : Parity) : ∀ e ∈ headT p, e.2.2.2 < 876 := by
  intro e he
  obtain ⟨_, _, _, h⟩ := headT_link p e he
  exact row_lt_of_get h

theorem rowOf_faces {t u : PhysicalTile 3 FLab} {k : ℕ} (hmem : faces t ∈ templates0)
    (h : rowOf t = k) (hu : allT[k]? = some u) : faces u = faces t := by
  have h1 := rowOf_link t hmem
  rw [h, templates0_eq, List.getElem?_map, hu] at h1
  exact Option.some.inj h1

theorem rowOf_ne_of {t u : PhysicalTile 3 FLab} {k i : ℕ} (hmem : faces t ∈ templates0)
    (hu : allT[k]? = some u) (hne : (faces t).getD i none ≠ (faces u).getD i none) : rowOf t ≠ k :=
  fun h => hne (by rw [rowOf_faces hmem h hu])

theorem allT_route (p : Parity) (i : ℕ) (hi : i < 225) : allT[resetIdx p + i]? =
    (routeTiles p)[i]? := by
  cases p
  · show allT[208 + i]? = _
    rw [allT_even (208 + i) (by omega)]
    unfold tilesP
    rw [List.getElem?_append_right (by rw [len_e01]; omega), len_e01, Nat.add_sub_cancel_left]
  · rw [show resetIdx .odd + i = 433 + (218 + i) by show 651 + i = 433 + (218 + i); omega, allT_odd]
    unfold tilesP
    rw [List.getElem?_append_right (by rw [len_o01]; omega), len_o01, Nat.add_sub_cancel_left]

theorem faceB_spec {i : ℕ} {f : FLab → Bool} {o : Option (PhysicalTile 3 FLab)}
    (h : faceB i f o = true) :
    ∃ u, o = some u ∧ ∃ x, (faces u).getD i none = some x ∧ f x = true := by
  match o, h with
  | some u, h =>
    refine ⟨u, rfl, ?_⟩
    cases hx : (faces u).getD i none with
    | none => simp only [faceB, hx, Bool.false_eq_true] at h
    | some x =>
      simp only [faceB, hx] at h
      exact ⟨x, rfl, h⟩
  | none, h => cases h

theorem lastCk (p : Parity) : faceB 5 isLaunch (routeTiles p)[224]? = true := by
  cases p <;> decide +kernel

theorem launchCkLU (p : Parity) : faceB 4 isLUd (stationTiles p false)[0]? = true := by
  cases p <;> decide +kernel

theorem isLaunch_rtL (p : Parity) (l : LR) (hl : l ≠ .launch) : isLaunch (rtL p l) = false := by
  unfold rtL
  split
  · rfl
  · cases l <;> first | rfl | exact absurd rfl hl

theorem rtL_ne_lu (p : Parity) (l : LR) : isLUd (rtL p l) = false := by
  have hlo : isLoLab (rtL p l) = false := by
    unfold rtL
    split
    · rfl
    · rfl
  have hne : ∀ q : Parity, rtL p l ≠ luLab q := fun q h => by
    have h' := congrArg isLoLab h
    rw [hlo] at h'
    cases h'
  unfold isLUd
  rw [decide_eq_false (hne .even), decide_eq_false (hne .odd)]
  rfl

theorem noLaunch_TR : noLaunchB TR = true := by decide +kernel

theorem noLaunch_LoR (east : Bool) : noLaunchB (LoR east) = true := by cases east <;> decide +kernel

theorem noLaunch_WR : noLaunchB WR = true := by decide +kernel

theorem noLaunch_HR : noLaunchB HR.dropLast = true := by decide +kernel

theorem noLaunch_of {l : List MoveR} (h : noLaunchB l = true) {m : MoveR} (hm : m ∈ l) :
    m.2 zp ≠ some LR.launch :=
  of_decide_eq_true (List.all_eq_true.mp h m hm)

/-- A launch template's `zp` face is not that of a tile without launch labels. -/
theorem rowOf_ne_last {t : PhysicalTile 3 FLab} (p : Parity) (hmem : faces t ∈ templates0)
    (ht : ∀ y, (faces t).getD 5 none = some y → isLaunch y = false) : rowOf t ≠ lastIdx p := by
  obtain ⟨u, hu, x, hx, hl⟩ := faceB_spec (lastCk p)
  rw [← allT_route p 224 (by decide)] at hu
  refine rowOf_ne_of (i := 5) hmem hu ?_
  rw [hx]
  intro h
  rw [ht x h] at hl
  cases hl

theorem rowOf_ne_launch {t : PhysicalTile 3 FLab} (p : Parity) (hmem : faces t ∈ templates0)
    (ht : ∀ y, (faces t).getD 4 none = some y → isLUd y = false) : rowOf t ≠ launchIdx p := by
  obtain ⟨u, hu, x, hx, hl⟩ := faceB_spec (launchCkLU p)
  rw [← allT_launch p] at hu
  refine rowOf_ne_of (i := 4) hmem hu ?_
  rw [hx]
  intro h
  rw [ht x h] at hl
  cases hl

theorem st_noLaunch (p : Parity) (b : Bool) (t' : PhysicalTile 3
    Tile.Construction.Passes.Lift.Lift1J.LL) :
    ∀ y, (faces (relabel (stL p b) t')).getD 5 none = some y → isLaunch y = false := by
  intro y hy
  change (t' zp).map (stL p b) = some y at hy
  cases hl : t' zp with
  | none => rw [hl] at hy; cases hy
  | some l => rw [hl] at hy; cases hy; rfl

theorem rt_noLaunch (p : Parity) (m : MoveR) (hm : m.2 zp ≠ some LR.launch) :
    ∀ y, (faces (relabel (rtL p) m.2)).getD 5 none = some y → isLaunch y = false := by
  intro y hy
  change (m.2 zp).map (rtL p) = some y at hy
  cases hl : m.2 zp with
  | none => rw [hl] at hy; cases hy
  | some l =>
    rw [hl] at hy
    cases hy
    exact isLaunch_rtL p l fun h => hm (by rw [hl, h])

theorem rt_noLU (p : Parity) (t' : PhysicalTile 3 LR) :
    ∀ y, (faces (relabel (rtL p) t')).getD 4 none = some y → isLUd y = false := by
  intro y hy
  change (t' zm).map (rtL p) = some y at hy
  cases hl : t' zm with
  | none => rw [hl] at hy; cases hy
  | some l => rw [hl] at hy; cases hy; exact rtL_ne_lu p l

/-- Both launch rows, for a tile without launch labels on `zp`. -/
theorem rowOf_ne_lasts {t : PhysicalTile 3 FLab} (hmem : faces t ∈ templates0)
    (ht : ∀ y, (faces t).getD 5 none = some y → isLaunch y = false) :
    rowOf t ≠ 432 ∧ rowOf t ≠ 875 :=
  ⟨rowOf_ne_last .even hmem ht, rowOf_ne_last .odd hmem ht⟩

theorem stationT_row_ne (p : Parity) (b : Bool) :
    ∀ e ∈ stationT p b, e.2.2.2 ≠ 432 ∧ e.2.2.2 ≠ 875 := by
  intro e he
  obtain ⟨m, hm, rfl, _⟩ := stationT_link p b e he
  exact rowOf_ne_lasts (stationT_mem p b m hm) (st_noLaunch p b m.2)

theorem route_mem_TR (p : Parity) {m : MoveR} (hm : m ∈ TR) : faces (relabel (rtL p) m.2) ∈
    templates0 :=
  route_mem p m (by simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl hm))))

theorem route_mem_seg (p : Parity) (east : Bool) {m : MoveR} (hm : m ∈ LoR east ++ WR) :
    faces (relabel (rtL p) m.2) ∈ templates0 :=
  route_mem p m (by
    simp only [List.mem_append] at hm ⊢
    cases east <;> rcases hm with hm | hm <;> simp [hm])

theorem route_mem_HR (p : Parity) {m : MoveR} (hm : m ∈ HR) : faces (relabel (rtL p) m.2) ∈
    templates0 :=
  route_mem p m (by simp only [List.mem_append]; exact Or.inr hm)

theorem firstT_row_ne (p : Parity) : ∀ e ∈ firstT p, e.2.2.2 ≠ 432 ∧ e.2.2.2 ≠ 875 := by
  intro e he
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp he
  exact rowOf_ne_lasts (route_mem_TR p hm) (rt_noLaunch p m (noLaunch_of noLaunch_TR hm))

theorem segT_row_ne (p : Parity) (east : Bool) : ∀ e ∈ segT p east, e.2.2.2 ≠ 432 ∧ e.2.2.2 ≠
    875 := by
  intro e he
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp he
  have hn : m.2 zp ≠ some LR.launch := by
    rcases List.mem_append.mp hm with h | h
    · exact noLaunch_of (noLaunch_LoR east) h
    · exact noLaunch_of noLaunch_WR h
  exact rowOf_ne_lasts (route_mem_seg p east hm) (rt_noLaunch p m hn)

theorem mem_dropLast_map {α β : Type} (f : α → β) :
    ∀ (l : List α) {b : β}, b ∈ (l.map f).dropLast → ∃ a ∈ l.dropLast, f a = b
  | [], b, h => by
    change b ∈ [] at h
    cases h
  | [_], b, h => by
    change b ∈ [] at h
    cases h
  | a :: a' :: l, b, h => by
    change b ∈ f a :: ((a' :: l).map f).dropLast at h
    rcases List.mem_cons.mp h with rfl | h
    · refine ⟨a, ?_, rfl⟩
      show a ∈ a :: (a' :: l).dropLast
      exact List.mem_cons.mpr (Or.inl rfl)
    · obtain ⟨c, hc, rfl⟩ := mem_dropLast_map f (a' :: l) h
      refine ⟨c, ?_, rfl⟩
      show c ∈ a :: (a' :: l).dropLast
      exact List.mem_cons_of_mem _ hc

theorem headT_dropLast_row_ne (p : Parity) :
    ∀ e ∈ (headT p).dropLast, e.2.2.2 ≠ 432 ∧ e.2.2.2 ≠ 875 := by
  intro e he
  unfold headT at he
  obtain ⟨m, hm, rfl⟩ := mem_dropLast_map _ HR he
  exact rowOf_ne_lasts (route_mem_HR p (List.dropLast_subset _ hm))
    (rt_noLaunch p m (noLaunch_of noLaunch_HR hm))

/-- No route tile sits at an LU row. -/
theorem route_row_ne_lu (p : Parity) (m : MoveR) (hmem : faces (relabel (rtL p) m.2) ∈ templates0) :
    rowOf (relabel (rtL p) m.2) ≠ 0 ∧ rowOf (relabel (rtL p) m.2) ≠ 433 :=
  ⟨rowOf_ne_launch .even hmem (rt_noLU p m.2), rowOf_ne_launch .odd hmem (rt_noLU p m.2)⟩

theorem firstT_row_ne_lu (p : Parity) : ∀ e ∈ firstT p, e.2.2.2 ≠ 0 ∧ e.2.2.2 ≠ 433 := by
  intro e he
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp he
  exact route_row_ne_lu p m (route_mem_TR p hm)

theorem segT_row_ne_lu (p : Parity) (east : Bool) : ∀ e ∈ segT p east, e.2.2.2 ≠ 0 ∧ e.2.2.2 ≠
    433 := by
  intro e he
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp he
  exact route_row_ne_lu p m (route_mem_seg p east hm)

theorem headT_row_ne_lu (p : Parity) : ∀ e ∈ headT p, e.2.2.2 ≠ 0 ∧ e.2.2.2 ≠ 433 := by
  intro e he
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp he
  exact route_row_ne_lu p m (route_mem_HR p hm)

theorem luPos_all (p : Parity) (b : Bool) : luPosB p b = true := by
  cases p <;> cases b <;> decide +kernel

/-- A station entry at an LU row is the launch tile `(-1,1,1)`. -/
theorem stationT_lu_cell (p : Parity) (b : Bool) (e : ℤ × ℤ × ℤ × ℕ) (he : e ∈ stationT p b)
    (hr : e.2.2.2 = 0 ∨ e.2.2.2 = 433) : e.1 = -1 ∧ e.2.1 = 1 ∧ e.2.2.1 = 1 := by
  obtain ⟨m, hm, rfl, _⟩ := stationT_link p b e he
  have hmem := stationT_mem p b m hm
  -- the tile's `zm` face is the LU input of the template at its row
  have hlu : ∃ y, (faces (relabel (stL p b) m.2)).getD 4 none = some y ∧ isLUd y = true := by
    have key : ∀ q : Parity, rowOf (relabel (stL p b) m.2) = launchIdx q →
        ∃ y, (faces (relabel (stL p b) m.2)).getD 4 none = some y ∧ isLUd y = true := by
      intro q hq
      obtain ⟨u, hu, x, hx, hl⟩ := faceB_spec (launchCkLU q)
      rw [← allT_launch q] at hu
      rw [← rowOf_faces hmem hq hu]
      exact ⟨x, hx, hl⟩
    rcases hr with h | h
    · exact key .even h
    · exact key .odd h
  obtain ⟨y, hy, hl⟩ := hlu
  change (m.2 zm).map (stL p b) = some y at hy
  have hc := List.all_eq_true.mp (luPos_all p b) m hm
  cases hz : m.2 zm with
  | none => rw [hz] at hy; cases hy
  | some l =>
    rw [hz] at hy
    cases hy
    rw [hz] at hc
    simp only [hl, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hc
    refine ⟨?_, hc.2.1, hc.2.2⟩
    show m.1 0 + 0 = -1
    rw [Int.add_zero]
    exact hc.1

end Tile.Construction.Passes.Fup.TypedRows



end

-- source: Tile.Construction.Passes.Fup.Tables
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.Tables

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Fup.PieceGenerated

open Tile.Construction.Passes.Fup.Fup

theorem shiftEntries_zero : ∀ l : List Entry, shiftEntries 0 l = l
  | [] => rfl
  | e :: l => congrArg (e :: ·) (shiftEntries_zero l)

theorem shiftEntries_eq_map (n : ℕ) (l : List Entry) :
    shiftEntries n l = l.map (shiftEntry n) := (rfl)

theorem head?_shiftEntries (n : ℕ) (l : List Entry) :
    (shiftEntries n l).head? = l.head?.map (shiftEntry n) := by
  rw [shiftEntries_eq_map, List.head?_map]

theorem firstTable_shift (j : Fin 9) (p : Bool) :
    firstTable j p = shiftEntries (876 * j.val) (firstTable 0 p) := by
  obtain ⟨j, hj⟩ := j
  cases p <;>
  match j, hj with
  | 0, _ => exact (shiftEntries_zero _).symm
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl
  | 6, _ => rfl
  | 7, _ => rfl
  | 8, _ => rfl
  | n + 9, h => exact absurd h (by omega)

end Tile.Construction.Passes.Fup.Tables



end

-- source: Tile.Construction.Passes.Fup.RouteTables
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.RouteTables

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Fup.PieceGenerated

open Tile.Construction.Passes.Fup.Fup

open Tile.Construction.Passes.Fup.Tables

theorem segEastRaw_shift (j : Fin 9) (p : Bool) :
    segEastRaw j p = shiftEntries (876 * j.val) (segEastRaw 0 p) := by
  obtain ⟨j, hj⟩ := j
  cases p <;>
  match j, hj with
  | 0, _ => exact (shiftEntries_zero _).symm
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl
  | 6, _ => rfl
  | 7, _ => rfl
  | 8, _ => rfl
  | n + 9, h => exact absurd h (by omega)

theorem segWestRaw_shift (j : Fin 9) (p : Bool) :
    segWestRaw j p = shiftEntries (876 * j.val) (segWestRaw 0 p) := by
  obtain ⟨j, hj⟩ := j
  cases p <;>
  match j, hj with
  | 0, _ => exact (shiftEntries_zero _).symm
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl
  | 6, _ => rfl
  | 7, _ => rfl
  | 8, _ => rfl
  | n + 9, h => exact absurd h (by omega)

theorem headRaw_shift (j : Fin 9) (p : Bool) :
    headRaw j p = shiftEntries (876 * j.val) (headRaw 0 p) := by
  obtain ⟨j, hj⟩ := j
  cases p <;>
  match j, hj with
  | 0, _ => exact (shiftEntries_zero _).symm
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl
  | 6, _ => rfl
  | 7, _ => rfl
  | 8, _ => rfl
  | n + 9, h => exact absurd h (by omega)

theorem shiftEntries_map_shiftX (n : ℕ) (dx : ℤ) (l : List Entry) :
    (shiftEntries n l).map (shiftX dx) = shiftEntries n (l.map (shiftX dx)) := by
  rw [shiftEntries_eq_map, shiftEntries_eq_map, List.map_map, List.map_map]
  rfl

theorem prefixTable_shift (j : Fin 9) (p : Bool) :
    prefixTable j p = shiftEntries (876 * j.val) (prefixTable 0 p) := by
  unfold prefixTable
  rw [firstTable_shift j p, shiftEntries_map_shiftX]

theorem segTable_shift (j : Fin 9) (p east : Bool) :
    segTable j p east = shiftEntries (876 * j.val) (segTable 0 p east) := by
  cases east
  · show (segWestRaw j p).map (shiftX 31) = shiftEntries _ ((segWestRaw 0 p).map (shiftX 31))
    rw [segWestRaw_shift j p, shiftEntries_map_shiftX]
  · show (segEastRaw j p).map (shiftX 31) = shiftEntries _ ((segEastRaw 0 p).map (shiftX 31))
    rw [segEastRaw_shift j p, shiftEntries_map_shiftX]

theorem headTable_shift (j : Fin 9) (p : Bool) :
    headTable j p = shiftEntries (876 * j.val) (headTable 0 p) := by
  unfold headTable
  rw [headRaw_shift j p, shiftEntries_map_shiftX]

theorem headD_row_shift (n : ℕ) : ∀ l : List Entry, l ≠ [] →
    ((shiftEntries n l).headD (0, 0, 0, 0)).row = (l.headD (0, 0, 0, 0)).row + n
  | [], h => absurd rfl h
  | _ :: _, _ => rfl

theorem ne_nil_of_isEmpty {l : List Entry} (h : l.isEmpty = false) : l ≠ [] := by
  rintro rfl
  cases h

/-- Only the spine of the piece is read (no row). -/
theorem segTable_ne_nil (p east : Bool) : segTable 0 p east ≠ [] := by
  apply ne_nil_of_isEmpty
  cases p <;> cases east <;> decide +kernel

theorem headTable_zero_ne_nil (p : Bool) : headTable 0 p ≠ [] := by
  apply ne_nil_of_isEmpty
  cases p <;> decide +kernel

theorem segRow_shift (j : Fin 9) (p east : Bool) :
    segRow j p east = segRow 0 p east + 876 * j.val := by
  unfold segRow
  rw [segTable_shift j p east]
  exact headD_row_shift _ _ (segTable_ne_nil p east)

theorem headRow_shift (j : Fin 9) (p : Bool) :
    headRow j p = headRow 0 p + 876 * j.val := by
  unfold headRow
  rw [headTable_shift j p]
  exact headD_row_shift _ _ (headTable_zero_ne_nil p)

/-- `l.dropLast ++ [l.getLastD d] = l` for a nonempty list, whatever the default. -/
theorem dropLast_append_getLastD {α : Type} :
    ∀ (l : List α) (d : α), l ≠ [] → l.dropLast ++ [l.getLastD d] = l
  | [], _, h => absurd rfl h
  | [_], _, _ => rfl
  | a :: b :: l, d, _ => by
    have ih := dropLast_append_getLastD (b :: l) d (List.cons_ne_nil _ _)
    show a :: ((b :: l).dropLast ++ [(b :: l).getLastD d]) = a :: b :: l
    rw [ih]

/-- A list's head is its head cell with its own row. -/
theorem head?_of_cell {l : List Entry} {c : ℤ × ℤ × ℤ} (h : l.head?.map Entry.cell = some c) :
    l.head? = some (c.1, c.2.1, c.2.2, (l.headD (0, 0, 0, 0)).row) := by
  cases l with
  | nil => cases h
  | cons e l =>
    have h' : e.cell = c := Option.some.inj h
    subst h'
    rfl

theorem segTable_head_cell_one : ∀ (p east : Bool),
    (segTable 0 p east).head?.map Entry.cell = some ((31 : ℤ), (8 : ℤ), (4 : ℤ)) := by
  decide +kernel

theorem segTable_head_one (p east : Bool) :
    (segTable 0 p east).head? = some ((31 : ℤ), (8 : ℤ), (4 : ℤ), segRow 0 p east) :=
  head?_of_cell (segTable_head_cell_one p east)

theorem segTable_head : ∀ (j : Fin 9) (p east : Bool),
    (segTable j p east).head? = some ((31 : ℤ), (8 : ℤ), (4 : ℤ), segRow j p east) := by
  intro j p east
  rw [segTable_shift j p east, head?_shiftEntries, segTable_head_one p east, segRow_shift j p east]
  rfl

theorem headTable_head_cell_one : ∀ p : Bool,
    (headTable 0 p).head?.map Entry.cell = some ((-1 : ℤ), (8 : ℤ), (6 : ℤ)) := by
  decide +kernel

theorem headTable_head_one (p : Bool) :
    (headTable 0 p).head? = some ((-1 : ℤ), (8 : ℤ), (6 : ℤ), headRow 0 p) :=
  head?_of_cell (headTable_head_cell_one p)

theorem headTable_head : ∀ (j : Fin 9) (p : Bool),
    (headTable j p).head? = some ((-1 : ℤ), (8 : ℤ), (6 : ℤ), headRow j p) := by
  intro j p
  rw [headTable_shift j p, head?_shiftEntries, headTable_head_one p, headRow_shift j p]
  rfl

theorem headTable_ne_nil (j : Fin 9) (p : Bool) : headTable j p ≠ [] := by
  intro h
  have hh := headTable_head j p
  rw [h] at hh
  cases hh

theorem headBody_append : ∀ (j : Fin 9) (p : Bool),
    headBody j p ++ [headLast j p] = headTable j p := by
  intro j p
  exact dropLast_append_getLastD _ _ (headTable_ne_nil j p)

end Tile.Construction.Passes.Fup.RouteTables



end

-- source: Tile.Construction.Passes.Fup.RouteShiftBase
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.RouteShift

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Fup.PieceGenerated

open Tile.Construction.Passes.Fup.Fup

open Tile.Construction.Passes.Fup.Tables

open Tile.Construction.Passes.Fup.RouteTables

open Tile.Construction.Passes.Fup.SeamTables

open Tile.Construction.Passes.Fup.TypedRows (stationT_row_lt firstT_row_lt segT_row_lt headT_row_lt stationT_row_ne firstT_row_ne segT_row_ne headT_dropLast_row_ne mem_dropLast_map)

theorem rawRouteCheck_eq : ∀ (occupied : List Cell) (route : List Entry),
    rawRouteCheck occupied route = rawRouteCheckG stockR occupied route
  | _, [] => rfl
  | _, [_] => rfl
  | occupied, current :: next :: rest => by
      simp only [rawRouteCheck, rawRouteCheckG]
      rw [rawRouteCheck_eq (current.cell :: occupied) (next :: rest)]
      rfl

theorem list_map_add_inj (n : ℕ) : ∀ {a b : List ℕ}, a.map (· + n) = b.map (· + n) → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | x :: a, y :: b, h => by
      simp only [List.map_cons, List.cons.injEq] at h
      rw [Nat.add_right_cancel h.1, list_map_add_inj n h.2]

theorem map_add_inj (n : ℕ) {a b : Array ℕ} (h : a.map (· + n) = b.map (· + n)) : a = b := by
  apply Array.toList_inj.mp
  have h' := congrArg Array.toList h
  simp only [Array.toList_map] at h'
  exact list_map_add_inj n h'

theorem map_add_singleton (n k : ℕ) : (#[k] : Array ℕ).map (· + n) = #[k + n] := by simp

theorem map_add_empty (n : ℕ) : (#[] : Array ℕ).map (· + n) = #[] := by simp

theorem decide_map_add_singleton (n k : ℕ) (a : Array ℕ) :
    decide (a.map (· + n) = #[k + n]) = decide (a = #[k]) :=
  decide_eq_decide.mpr ⟨fun h => map_add_inj n (by rw [h, map_add_singleton]),
    fun h => by rw [h, map_add_singleton]⟩

theorem decide_map_add_empty (n : ℕ) (a : Array ℕ) :
    decide (a.map (· + n) = #[]) = decide (a = #[]) :=
  decide_eq_decide.mpr ⟨fun h => map_add_inj n (by rw [h, map_add_empty]),
    fun h => by rw [h, map_add_empty]⟩

theorem ShiftOKG.mono {R : ℕ → Direction 3 → Array ℕ} {n : ℕ} {occ occ' : List Cell}
    {e : Entry}
    (hs : ∀ c ∈ occ, c ∈ occ') (h : ShiftOKG R n occ e) : ShiftOKG R n occ' e :=
  fun d => (h d).imp (hs _) id

theorem step_shiftG (R : ℕ → Direction 3 → Array ℕ) (n : ℕ) (occupied : List Cell)
    (c x c' x' : Entry) (hc : c'.cell = c.cell) (hcr : c'.row = c.row + n)
    (hx : x'.cell = x.cell) (hxr : x'.row = x.row + n) (h : ShiftOKG R n occupied c) :
    (decide (cellNbr c'.cell (cellDir c'.cell x'.cell) = x'.cell) &&
      decide (x'.cell ∉ occupied) &&
      decide (R c'.row (cellDir c'.cell x'.cell) = #[x'.row])) =
    (decide (cellNbr c.cell (cellDir c.cell x.cell) = x.cell) &&
      decide (x.cell ∉ occupied) &&
      decide (R c.row (cellDir c.cell x.cell) = #[x.row])) := by
  rw [hc, hcr, hx, hxr]
  rcases h (cellDir c.cell x.cell) with h | h
  · by_cases hn : cellNbr c.cell (cellDir c.cell x.cell) = x.cell
    · have hm : x.cell ∈ occupied := hn ▸ h
      simp only [hm, not_true_eq_false, decide_false, Bool.and_false, Bool.false_and]
    · simp only [hn, decide_false, Bool.false_and]
  · rw [h, decide_map_add_singleton]

theorem faces_shiftG (R : ℕ → Direction 3 → Array ℕ) (n : ℕ) (occupied : List Cell)
    (c c' : Entry) (dir : Direction 3) (hcell : c'.cell = c.cell) (hrow : c'.row = c.row + n)
    (h : ShiftOKG R n occupied c) :
    ((directions 3).all fun d => decide (d = dir) || decide (cellNbr c'.cell d ∈ occupied) ||
        decide (R c'.row d = #[])) =
    ((directions 3).all fun d => decide (d = dir) || decide (cellNbr c.cell d ∈ occupied) ||
        decide (R c.row d = #[])) := by
  rw [hcell, hrow]
  refine congrArg (List.all (directions 3)) (funext fun d => ?_)
  rcases h d with h | h
  · simp only [decide_eq_true h, Bool.or_true, Bool.true_or]
  · rw [h, decide_map_add_empty]

/-- **Route checks transport along a row shift.**  Shifting every stock row of a route by
`n` keeps its cells, so the check of the shifted route reads the same cells and, at every
tile but the last, the receivers shifted by `n` on the faces it reads. -/
theorem rawRouteCheckG_shiftEntries (R : ℕ → Direction 3 → Array ℕ) (n : ℕ) :
    ∀ (occupied : List Cell) (route : List Entry),
    (∀ e ∈ route.dropLast, ShiftOKG R n occupied e) →
    rawRouteCheckG R occupied (shiftEntries n route) = rawRouteCheckG R occupied route
  | _, [], _ => rfl
  | _, [_], _ => rfl
  | occupied, current :: next :: rest, h => by
      have hc : ShiftOKG R n occupied current := h current (by simp)
      have hr : ∀ e ∈ (next :: rest).dropLast, ShiftOKG R n (current.cell :: occupied) e :=
        fun e he => (h e (by rw [List.dropLast_cons_cons]; exact List.mem_cons_of_mem _ he)).mono
          (fun _ hm => List.mem_cons_of_mem _ hm)
      have ih := rawRouteCheckG_shiftEntries R n (current.cell :: occupied) (next :: rest) hr
      change rawRouteCheckG R occupied
        (shiftEntry n current :: shiftEntry n next :: shiftEntries n rest) = _
      simp only [rawRouteCheckG]
      rw [step_shiftG R n occupied current next (shiftEntry n current) (shiftEntry n next)
          rfl rfl rfl rfl hc,
        faces_shiftG R n occupied current (shiftEntry n current) _ rfl rfl hc, ← ih]
      rfl

/-- A route that ends in an exit, shifted. -/
theorem rawRouteCheck_shift_append (n : ℕ) (occupied : List Cell) (t : List Entry) (x : Entry)
    (h : ∀ e ∈ t, ShiftOK n occupied e) (h0 : rawRouteCheck occupied (t ++ [x]) = true) :
    rawRouteCheck occupied (shiftEntries n t ++ [shiftEntry n x]) = true := by
  have hs : shiftEntries n t ++ [shiftEntry n x] = shiftEntries n (t ++ [x]) := by
    simp only [shiftEntries, List.map_append, List.map_cons, List.map_nil]
  rw [rawRouteCheck_eq] at h0 ⊢
  rw [hs, rawRouteCheckG_shiftEntries stockR n occupied (t ++ [x])
    (by rw [List.dropLast_concat]; exact h), h0]

/-- A route without an exit, shifted. -/
theorem rawRouteCheck_shift (n : ℕ) (occupied : List Cell) (t : List Entry)
    (h : ∀ e ∈ t.dropLast, ShiftOK n occupied e) (h0 : rawRouteCheck occupied t = true) :
    rawRouteCheck occupied (shiftEntries n t) = true := by
  rw [rawRouteCheck_eq] at h0 ⊢
  rw [rawRouteCheckG_shiftEntries stockR n occupied t h, h0]

theorem prefixExit_shift (j : Fin 9) (p : Bool) :
    prefixExit j p = shiftEntry (876 * j.val) (prefixExit 0 p) := by
  change ((31 : ℤ), (8 : ℤ), (4 : ℤ), segRow j p true) =
    ((31 : ℤ), (8 : ℤ), (4 : ℤ), segRow 0 p true + 876 * j.val)
  rw [segRow_shift]

/-- A fact about every body entry, from the four families (rows are kept by the `x` shifts). -/
theorem bodyEntries_forall {P : Entry → Prop}
    (hst : ∀ p b : Bool, ∀ e ∈ stationTable 0 p b, P e)
    (hseg : ∀ p east : Bool, ∀ e ∈ segTable 0 p east, P e)
    (hpre : ∀ p : Bool, ∀ e ∈ prefixTable 0 p, P e)
    (hhd : ∀ p : Bool, ∀ e ∈ headBody 0 p, P e) : ∀ e ∈ bodyEntries, P e := by
  have app : ∀ l₁ l₂ : List Entry, (∀ e ∈ l₁, P e) → (∀ e ∈ l₂, P e) → ∀ e ∈ l₁ ++ l₂, P e :=
    fun _ _ h₁ h₂ e he => (List.mem_append.mp he).elim (h₁ e) (h₂ e)
  unfold bodyEntries
  exact (app _ _ (app _ _ (app _ _ (app _ _ (app _ _
      (app _ _ (app _ _ (app _ _ (app _ _ (app _ _ (app _ _ (hst false false) (hst false true))
      (hseg false true)) (hseg false false)) (hpre false)) (hhd false)) (hst true false))
      (hst true true)) (hseg true true)) (hseg true false)) (hpre true)) (hhd true))

/-- Every body row is a template row (`Tile.Construction.Passes.Fup.TypedRows`: each entry is linked
to its template), so below `876`. -/
theorem bodyEntries_row_lt : ∀ e ∈ bodyEntries, e.row < 876 := by
  refine bodyEntries_forall ?_ ?_ ?_ ?_
  · intro p b e he
    cases p <;> cases b
    · exact stationT_row_lt .even false e he
    · exact stationT_row_lt .even true e he
    · exact stationT_row_lt .odd false e he
    · exact stationT_row_lt .odd true e he
  · intro p east e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    cases p <;> cases east
    · exact segT_row_lt .even false e' he'
    · exact segT_row_lt .even true e' he'
    · exact segT_row_lt .odd false e' he'
    · exact segT_row_lt .odd true e' he'
  · intro p e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    cases p
    · exact firstT_row_lt .even e' he'
    · exact firstT_row_lt .odd e' he'
  · intro p e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp (List.dropLast_subset _ he)
    cases p
    · exact headT_row_lt .even e' he'
    · exact headT_row_lt .odd e' he'

/-- No body entry sits at a launch row (`432`, `875`: the head's last tile, the only template with
a launch label). -/
theorem bodyEntries_row_ne : ∀ e ∈ bodyEntries, e.row ≠ 432 ∧ e.row ≠ 875 := by
  refine bodyEntries_forall ?_ ?_ ?_ ?_
  · intro p b e he
    cases p <;> cases b
    · exact stationT_row_ne .even false e he
    · exact stationT_row_ne .even true e he
    · exact stationT_row_ne .odd false e he
    · exact stationT_row_ne .odd true e he
  · intro p east e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    cases p <;> cases east
    · exact segT_row_ne .even false e' he'
    · exact segT_row_ne .even true e' he'
    · exact segT_row_ne .odd false e' he'
    · exact segT_row_ne .odd true e' he'
  · intro p e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    cases p
    · exact firstT_row_ne .even e' he'
    · exact firstT_row_ne .odd e' he'
  · intro p e he
    obtain ⟨e', he', rfl⟩ := mem_dropLast_map (shiftX (-1)) (headRaw 0 p) he
    cases p
    · exact headT_dropLast_row_ne .even e' he'
    · exact headT_dropLast_row_ne .odd e' he'

end Tile.Construction.Passes.Fup.RouteShift



end

-- source: Tile.Construction.Passes.Fup.StockCodes
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.RouteShift

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Fup.PieceGenerated

/-- Strictly increasing lists with the same members are equal. -/
theorem eq_of_mem_iff : ∀ {a b : List ℕ}, a.Pairwise (· < ·) → b.Pairwise (· < ·) →
    (∀ x, x ∈ a ↔ x ∈ b) → a = b
  | [], [], _, _, _ => rfl
  | [], y :: _, _, _, h => absurd ((h y).2 (List.mem_cons_self ..)) List.not_mem_nil
  | x :: _, [], _, _, h => absurd ((h x).1 (List.mem_cons_self ..)) List.not_mem_nil
  | x :: as, y :: bs, ha, hb, h => by
      rw [List.pairwise_cons] at ha hb
      have hxy : x = y := by
        rcases List.mem_cons.mp ((h x).1 (List.mem_cons_self ..)) with e | hx
        · exact e
        rcases List.mem_cons.mp ((h y).2 (List.mem_cons_self ..)) with e | hy
        · exact e.symm
        exact absurd (Nat.lt_trans (hb.1 x hx) (ha.1 y hy)) (Nat.lt_irrefl y)
      subst hxy
      rw [eq_of_mem_iff ha.2 hb.2 fun z => ⟨fun hz => ?_, fun hz => ?_⟩]
      · rcases List.mem_cons.mp ((h z).1 (List.mem_cons_of_mem _ hz)) with e | e
        · exact absurd (e ▸ ha.1 z hz) (Nat.lt_irrefl x)
        · exact e
      · rcases List.mem_cons.mp ((h z).2 (List.mem_cons_of_mem _ hz)) with e | e
        · exact absurd (e ▸ hb.1 z hz) (Nat.lt_irrefl x)
        · exact e

theorem stockR_fcode (s : ℕ) (d : Direction 3) :
    stockR s d = if fcode s d = 0 then #[] else
      indexBucket (directionRows d.opposite) (fcode s d) := by
  unfold stockR receiverIndices fcode
  rcases h : inventoryTileAt s d with _ | l <;> simp [faceCode]

/-- The bucket law of the computed receiver buckets
(`Tile.Construction.Passes.Fup.Stock.mem_directionRows`). -/
theorem mem_bucket (e : Direction 3) (u s : ℕ) :
    s ∈ (indexBucket (directionRows e) u).toList ↔ s < stockCount ∧ fcode s e = u := by
  rw [Array.mem_toList_iff]
  exact mem_directionRows e u s

/-- Every computed receiver bucket is increasing
(`Tile.Construction.Passes.Fup.Stock.directionRows_sorted`). -/
theorem bucket_inc (e : Direction 3) (u : ℕ) :
    (indexBucket (directionRows e) u).toList.Pairwise (· < ·) :=
  directionRows_sorted e u

end Tile.Construction.Passes.Fup.RouteShift



end

-- source: Tile.Construction.Passes.Fup.StockG
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.StockG

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Fup.PieceGenerated

open Tile.Construction.Passes.Fup.RouteShift

open Tile.Construction.Passes.Fup.Check (idx)

open Tile.Construction.Passes.Fup.G4Rows (codeG labG faceAt portCode codeG_lt stockRowsT_out tileRowsG tileRowsG_get? tileRowsG_length bucketG mem_bucketG bucketG_sorted)

open Tile.Construction.Passes.Fup.G4Faces (oppI recvG RowShiftG rowShiftG_census)

theorem faceCode_decodePort (c : ℕ) (h : c < 7889) : faceCode (decodePort c) = c := by
  cases c with
  | zero => rfl
  | succ n =>
    simp only [decodePort, dif_pos (show n < 7888 by omega)]
    rfl

theorem codeG_out (s i : ℕ) (hs : 7886 ≤ s) : codeG s i = 0 := by
  unfold codeG labG
  rw [stockRowsT_out s hs]
  cases i <;> rfl

/-- **The stock code of row `s` on `d` is the generator's code.** -/
theorem fcode_eq_codeG (s : ℕ) (d : Direction 3) : fcode s d = codeG s (idx d) := by
  unfold fcode inventoryTileAt tileRowArray
  rw [List.getElem?_toArray]
  by_cases hs : s < 7886
  · rw [tileRows, tileRowsG_get? s hs, Option.getD_some]
    unfold TileRow.toPhysical mk idx
    try dsimp only
    split_ifs <;> exact faceCode_decodePort _ (codeG_lt _ _)
  · rw [List.getElem?_eq_none (by rw [tileRows, tileRowsG_length]; omega),
      Option.getD_none, codeG_out s _ (by omega)]
    unfold TileRow.toPhysical mk blankTileRow
    try dsimp only
    split_ifs <;> rfl

theorem oppI_idx : ∀ d : Direction 3, oppI (idx d) = idx d.opposite := by decide

theorem idx_four : ∀ d : Direction 3, idx d = 4 → d = zm := by decide

/-- **The receivers of a face are the generator bucket.** -/
theorem stockR_toList (s : ℕ) (d : Direction 3) : (stockR s d).toList = recvG s (idx d) := by
  rw [stockR_fcode, fcode_eq_codeG]
  unfold recvG
  by_cases h : codeG s (idx d) = 0
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]
    apply eq_of_mem_iff (bucket_inc _ _) (bucketG_sorted _ _)
    intro x
    rw [mem_bucket, mem_bucketG, fcode_eq_codeG, oppI_idx]

/-- `RowShiftG` on the face index is the stock's `RowShiftDir`. -/
theorem rowShiftDir_of_G (n r : ℕ) (d : Direction 3) (h : RowShiftG n r (idx d)) :
    RowShiftDir n r d := by
  unfold RowShiftDir
  apply Array.toList_inj.mp
  rw [Array.toList_map, stockR_toList, stockR_toList]
  exact h

/-- **The row condition of every pass-`0` face**, from the generator (`rowShiftG_census`): the
launch tile's `zm` face is the designed exception; the head's last `zp` face keeps its receivers
before the last pass. -/
theorem rowShift_censusG (j r : ℕ) (hr : r < 876) (hj : j ≤ 7 ∨ (j ≤ 8 ∧ r ≠ 432 ∧ r ≠ 875))
    (d : Direction 3) : launchZmB r d = true ∨ RowShiftDir (876 * j) r d := by
  rcases rowShiftG_census j r hr hj (idx d) with ⟨h4, hr0⟩ | h
  · left
    have hd := idx_four d h4
    subst hd
    rcases hr0 with rfl | rfl <;> rfl
  · exact Or.inr (rowShiftDir_of_G _ _ _ h)

end Tile.Construction.Passes.Fup.StockG



end

-- source: Tile.Construction.Passes.Fup.RouteShift
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.RouteShift

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Fup.PieceGenerated

open Tile.Construction.Passes.Fup.Fup

open Tile.Construction.Passes.Fup.Tables

open Tile.Construction.Passes.Fup.RouteTables

open Tile.Construction.Passes.Fup.SeamTables

open Tile.Construction.Passes.Fup.TypedTables (stationT)

open Tile.Construction.Passes.Fup.TypedRows (headT_row_lt stationT_lu_cell segT_row_ne_lu firstT_row_ne_lu headT_row_ne_lu)

theorem shiftOK_of_rowShift {n : ℕ} {occupied : List Cell} {e : Entry}
    (hr : ∀ d, launchZmB e.row d = true ∨ RowShiftDir n e.row d)
    (hc : excCoveredB occupied e = true) : ShiftOK n occupied e := by
  intro d
  rcases hr d with hz | h
  · simp only [launchZmB, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hz
    obtain ⟨rfl, hl⟩ := hz
    left
    simp only [excCoveredB, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq,
      decide_eq_true_eq] at hc
    rcases hc with ⟨h0, h1⟩ | hc
    · rcases hl with hl | hl
      · exact absurd hl h0
      · exact absurd hl h1
    · exact hc
  · exact Or.inr h

theorem shiftOK_body (j : Fin 9) {occupied : List Cell} {e : Entry} (he : e ∈ bodyEntries)
    (hc : excCoveredB occupied e = true) : ShiftOK (876 * j.val) occupied e := by
  have hr : e.row < 876 := bodyEntries_row_lt e he
  have hne := bodyEntries_row_ne e he
  exact shiftOK_of_rowShift
    (Tile.Construction.Passes.Fup.StockG.rowShift_censusG j.val e.row hr
        (Or.inr ⟨by omega, hne.1, hne.2⟩)) hc

/-- Off the LU rows `0`, `433` an entry is covered. -/
theorem excCovered_of_row (occupied : List Cell) {e : Entry} (h0 : e.row ≠ 0) (h433 : e.row ≠ 433) :
    excCoveredB occupied e = true := by
  have a : (e.row != 0) = true := bne_iff_ne.mpr h0
  have b : (e.row != 433) = true := bne_iff_ne.mpr h433
  show ((e.row != 0 && e.row != 433) || decide (cellNbr e.cell zm ∈ occupied)) = true
  rw [a, b]
  rfl

/-- An entry whose `zm` neighbour is a blocker is covered. -/
theorem excCovered_of_nbr {occupied : List Cell} {e : Entry} (h : cellNbr e.cell zm ∈ occupied) :
    excCoveredB occupied e = true := by
  unfold excCoveredB
  rw [decide_eq_true h, Bool.or_true]

/-- A route entry (no LU row) is covered by any blockers. -/
theorem excCovered_route (occupied : List Cell) {l : List Entry}
    (h : ∀ e ∈ l, e.row ≠ 0 ∧ e.row ≠ 433) : l.all (excCoveredB occupied) = true :=
  List.all_eq_true.mpr fun e he => excCovered_of_row occupied (h e he).1 (h e he).2

/-- A station entry at an LU row is the launch `(-1,1,1)`, whose `zm` neighbour `(-1,1,0)` is a
station blocker. -/
theorem excCovered_station (q : Tile.Construction.Passes.Lift.Lift1J.Parity) (b final : Bool) :
    (stationT q b).all
      (excCoveredB [readGuardCell b, exitGuardCell final, ((-1 : ℤ), (1 : ℤ), (0 : ℤ))]) =
          true := by
  refine List.all_eq_true.mpr fun (e : Entry) he => ?_
  by_cases hr : e.row = 0 ∨ e.row = 433
  · obtain ⟨h1, h2, h3⟩ := stationT_lu_cell q b e he hr
    apply excCovered_of_nbr
    have hc : e.cell = ((-1 : ℤ), (1 : ℤ), (1 : ℤ)) := by
      show (e.1, e.2.1, e.2.2.1) = _
      rw [h1, h2, h3]
    have hz : cellNbr ((-1 : ℤ), (1 : ℤ), (1 : ℤ)) zm = ((-1 : ℤ), (1 : ℤ), (0 : ℤ)) := by
      first | rfl | decide
    rw [hc, hz]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons.mpr (Or.inl rfl)))
  · exact excCovered_of_row _ (fun h => hr (Or.inl h)) (fun h => hr (Or.inr h))

theorem covered_fast :
    (∀ p b final : Bool, (stationTable 0 p b).all
      (excCoveredB [readGuardCell b, exitGuardCell final, ((-1 : ℤ), (1 : ℤ), (0 : ℤ))]) =
        true) ∧
    (∀ p east final : Bool, (segTable 0 p east).all
      (excCoveredB [((31 : ℤ), (8 : ℤ), (5 : ℤ)),
        if final then ((-1 : ℤ), (8 : ℤ), (4 : ℤ)) else ((-1 : ℤ), (8 : ℤ), (6 : ℤ))]) =
        true) ∧
    (∀ p : Bool, (prefixTable 0 p).all
      (excCoveredB [((31 : ℤ), (1 : ℤ), (0 : ℤ)), ((31 : ℤ), (8 : ℤ), (6 : ℤ))]) =
        true) ∧
    (∀ p : Bool, (headTable 0 p).all (excCoveredB [((-1 : ℤ), (8 : ℤ), (5 : ℤ))]) =
      true) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p b final
    cases p <;> cases b
    · exact excCovered_station .even false final
    · exact excCovered_station .even true final
    · exact excCovered_station .odd false final
    · exact excCovered_station .odd true final
  · intro p east final
    apply excCovered_route
    intro e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    cases p <;> cases east
    · exact segT_row_ne_lu .even false e' he'
    · exact segT_row_ne_lu .even true e' he'
    · exact segT_row_ne_lu .odd false e' he'
    · exact segT_row_ne_lu .odd true e' he'
  · intro p
    apply excCovered_route
    intro e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    cases p
    · exact firstT_row_ne_lu .even e' he'
    · exact firstT_row_ne_lu .odd e' he'
  · intro p
    apply excCovered_route
    intro e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    cases p
    · exact headT_row_ne_lu .even e' he'
    · exact headT_row_ne_lu .odd e' he'

theorem shiftOK_prefix (j : Fin 9) (p : Bool) :
    ∀ e ∈ prefixTable 0 p, ShiftOK (876 * j.val)
      [((31 : ℤ), (1 : ℤ), (0 : ℤ)), ((31 : ℤ), (8 : ℤ), (6 : ℤ))] e := by
  intro e he
  apply shiftOK_body j _ (List.all_eq_true.mp (covered_fast.2.2.1 p) e he)
  cases p <;> simp only [bodyEntries, List.mem_append, he, true_or, or_true]

theorem shiftOK_headBody (j : Fin 9) (p : Bool) :
    ∀ e ∈ (headTable 0 p).dropLast,
      ShiftOK (876 * j.val) [((-1 : ℤ), (8 : ℤ), (5 : ℤ))] e := by
  intro e he
  apply shiftOK_body j _
    (List.all_eq_true.mp (covered_fast.2.2.2 p) e (List.dropLast_subset _ he))
  have he' : e ∈ headBody 0 p := he
  cases p <;> simp only [bodyEntries, List.mem_append, he', true_or, or_true]

end Tile.Construction.Passes.Fup.RouteShift



end

-- source: Tile.Construction.Passes.Fup.IdentityWalk
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.IdentityWalk

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace (directions)

open Tile.Construction.Passes.Fup.PieceGenerated

open Tile.Construction.Passes.Fup.Fup

open Tile.Construction.Passes.Lift.Lift1J (Parity dirF searchDir stationL)

open Tile.Construction.Passes.Lift.Lift1RouteJ (dirR TR LoR WR HR)

open Tile.Construction.Passes.Fup.G4Codec (isLaunch)

open Tile.Construction.Passes.Fup.TemplateTables (FLab Pl pl shP par stationP prefixP segP headP exitOf stepT walkT stationRt segRt prefixRt stationWalkB segWalkB prefixWalkB headWalkB dirFL idS)

open Tile.Construction.Passes.Fup.IdentityTiles (stationLab routeLab stL_eq rtL_eq IdState routeLab_state written_idS)

theorem dirFL_eq (γ : FLab) (h : IdState γ) : dirFL γ = idDir γ := by
  cases γ with
  | inl g =>
    cases g with
    | rdr _ _ l => exact Eq.refl (dirF l)
    | prv p s b l =>
      have hs : s = idS := h
      subst hs
      change searchDir p b (Tile.Construction.Passes.Lift.Lft1Control.written idS b) l =
        searchDir p b b l
      rw [written_idS]
  | inr r => exact Eq.refl (dirR r)

theorem stepT_eq (a b : Pl) (d : Direction 3) (ha : IdTile a) : stepT a b d = idStep a b d := by
  unfold stepT idStep
  cases h : a.2 d with
  | none => exact Eq.refl false
  | some γ => simp only [dirFL_eq γ (ha d γ h)]

theorem walkT_eq : ∀ (occupied : List Cell) (L : List Pl), (∀ x ∈ L, IdTile x) →
    walkT occupied L = idWalk occupied L
  | _, [], _ => by simp only [walkT, idWalk]
  | _, [_], _ => by simp only [walkT, idWalk]
  | occupied, a :: b :: rest, h => by
      have ih := walkT_eq (a.1 :: occupied) (b :: rest)
        (fun x hx => h x (List.mem_cons_of_mem _ hx))
      have hs := stepT_eq a b (cellDir a.1 b.1) (h a (List.mem_cons_self ..))
      simp only [walkT, idWalk, ih, hs]

theorem prefixP_eq (p : Parity) : prefixP p = idPrefixP p := by
  unfold prefixP idPrefixP
  rw [rtL_eq]

theorem segP_eq (p : Parity) (east : Bool) : segP p east = idSegP p east := by
  unfold segP idSegP
  rw [rtL_eq]

theorem headP_eq (p : Parity) : headP p = idHeadP p := by
  unfold headP idHeadP
  rw [rtL_eq]

theorem allId_pl {α : Type} (dx : ℤ) (g : α → FLab) (hg : ∀ l, IdState (g l))
    (l : List (Position 3 × Tile.Checker.FiniteSingletonTrace.PhysicalTile 3 α)) :
    AllId (l.map (pl dx g)) := by
  intro x hx d γ h
  obtain ⟨m, -, rfl⟩ := List.mem_map.mp hx
  change (m.2 d).map g = some γ at h
  cases hm : m.2 d with
  | none =>
    rw [hm] at h
    cases h
  | some l' =>
    have h' : some (g l') = some γ := by
      rw [hm] at h
      exact h
    cases h'
    exact hg l'

theorem allId_shP (sx : ℤ) {L : List Pl} (h : AllId L) : AllId (L.map (shP sx)) := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  exact h y hy

theorem allId_append {L L' : List Pl} (h : AllId L) (h' : AllId L') : AllId (L ++ L') := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact h x hx
  · exact h' x hx

theorem allId_exitOf {L : List Pl} (h : AllId L) (c : Cell) : AllId (exitOf L c) := by
  intro y hy
  cases L with
  | nil => cases hy
  | cons x L =>
    have hy' : y = (c, x.2) := List.mem_singleton.mp hy
    subst hy'
    exact h x (List.mem_cons_self ..)

theorem allId_prefixP (p : Parity) : AllId (idPrefixP p) :=
  allId_shP _ (allId_pl _ _ (routeLab_state p) _)

theorem allId_segP (p : Parity) (east : Bool) : AllId (idSegP p east) :=
  allId_shP _ (allId_pl _ _ (routeLab_state p) _)

theorem allId_headP (p : Parity) : AllId (idHeadP p) :=
  allId_shP _ (allId_pl _ _ (routeLab_state p) _)

theorem prefixRt_eq (p : Bool) : prefixRt p = idPrefixRt p := by
  unfold prefixRt idPrefixRt
  simp only [prefixP_eq, segP_eq]

theorem allId_prefixRt (p : Bool) : AllId (idPrefixRt p) :=
  allId_append (allId_prefixP _) (allId_exitOf (allId_segP _ _) _)

/-- **The return prefix walk is the walk at the identity transition.** -/
theorem prefixWalkB_eq (p : Bool) : prefixWalkB p = idPrefixWalk p := by
  unfold prefixWalkB idPrefixWalk
  rw [prefixRt_eq]
  exact walkT_eq _ _ (allId_prefixRt p)

/-- **The head walk is the walk at the identity transition.** -/
theorem headWalkB_eq (p : Bool) : headWalkB p = idHeadWalk p := by
  unfold headWalkB idHeadWalk
  rw [headP_eq]
  exact walkT_eq _ _ (allId_headP _)

end Tile.Construction.Passes.Fup.IdentityWalk



end

-- source: Tile.Construction.Passes.Fup.ReturnCheckE
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.ReturnCheckE

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Fup.PieceGenerated

open Tile.Construction.Passes.Fup.Tables

open Tile.Construction.Passes.Fup.RouteTables

open Tile.Construction.Passes.Fup.RouteShift

theorem idPrefixWalk_e : Tile.Construction.Passes.Fup.IdentityWalk.idPrefixWalk false =
    true := by
  decide +kernel

theorem prefixWalk_e : Tile.Construction.Passes.Fup.TemplateTables.prefixWalkB false =
    true := by
  rw [Tile.Construction.Passes.Fup.IdentityWalk.prefixWalkB_eq]
  exact idPrefixWalk_e

theorem idHeadWalk_e : Tile.Construction.Passes.Fup.IdentityWalk.idHeadWalk false =
    true := by
  decide +kernel

theorem headWalk_e : Tile.Construction.Passes.Fup.TemplateTables.headWalkB false =
    true := by
  rw [Tile.Construction.Passes.Fup.IdentityWalk.headWalkB_eq]
  exact idHeadWalk_e

theorem prefix_e (j : Fin 9) :
    rawRouteCheck [((31 : ℤ), (1 : ℤ), (0 : ℤ)), ((31 : ℤ), (8 : ℤ), (6 : ℤ))]
      (prefixTable j false ++ [prefixExit j false]) = true := by
  rw [prefixTable_shift, prefixExit_shift]
  exact rawRouteCheck_shift_append _ _ _ _ (shiftOK_prefix j false)
    (Tile.Construction.Passes.Fup.TemplateTables.prefix_route0 false prefixWalk_e)

theorem head_e (j : Fin 9) :
    rawRouteCheck [((-1 : ℤ), (8 : ℤ), (5 : ℤ))] (headTable j false) = true := by
  rw [headTable_shift]
  exact rawRouteCheck_shift _ _ _ (shiftOK_headBody j false)
    (Tile.Construction.Passes.Fup.TemplateTables.head_route0 false headWalk_e)

end Tile.Construction.Passes.Fup.ReturnCheckE



end

-- source: Tile.Construction.Passes.Fup.ReturnCheckO
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.ReturnCheckO

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Fup.PieceGenerated

open Tile.Construction.Passes.Fup.Tables

open Tile.Construction.Passes.Fup.RouteTables

open Tile.Construction.Passes.Fup.RouteShift

theorem idPrefixWalk_o : Tile.Construction.Passes.Fup.IdentityWalk.idPrefixWalk true =
    true := by
  decide +kernel

theorem prefixWalk_o : Tile.Construction.Passes.Fup.TemplateTables.prefixWalkB true =
    true := by
  rw [Tile.Construction.Passes.Fup.IdentityWalk.prefixWalkB_eq]
  exact idPrefixWalk_o

theorem idHeadWalk_o : Tile.Construction.Passes.Fup.IdentityWalk.idHeadWalk true =
    true := by
  decide +kernel

theorem headWalk_o : Tile.Construction.Passes.Fup.TemplateTables.headWalkB true = true := by
  rw [Tile.Construction.Passes.Fup.IdentityWalk.headWalkB_eq]
  exact idHeadWalk_o

theorem prefix_o (j : Fin 9) :
    rawRouteCheck [((31 : ℤ), (1 : ℤ), (0 : ℤ)), ((31 : ℤ), (8 : ℤ), (6 : ℤ))]
      (prefixTable j true ++ [prefixExit j true]) = true := by
  rw [prefixTable_shift, prefixExit_shift]
  exact rawRouteCheck_shift_append _ _ _ _ (shiftOK_prefix j true)
    (Tile.Construction.Passes.Fup.TemplateTables.prefix_route0 true prefixWalk_o)

theorem head_o (j : Fin 9) :
    rawRouteCheck [((-1 : ℤ), (8 : ℤ), (5 : ℤ))] (headTable j true) = true := by
  rw [headTable_shift]
  exact rawRouteCheck_shift _ _ _ (shiftOK_headBody j true)
    (Tile.Construction.Passes.Fup.TemplateTables.head_route0 true headWalk_o)

end Tile.Construction.Passes.Fup.ReturnCheckO



end

-- source: Tile.Construction.Passes.Fup.All
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.All

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Driver

open Tile.Construction.Passes.Fup.PieceGenerated

open Tile.Construction.Passes.Fup.Fup

open Tile.Construction.Passes.Fup.Tables

/-- **The whole-inventory route check of every station**: every state, parity,
bit and finality, with blockers the read guard, the exit guard and the
launch parent. -/
theorem stationTable_route (j : Fin 9) (p b final : Bool) :
    rawRouteCheck [readGuardCell b, exitGuardCell final, ((-1 : ℤ), (1 : ℤ), (0 : ℤ))]
      (stationTable j p b ++ [exitTable j p final]) = true := by
  cases p
  · exact Tile.Construction.Passes.Fup.StationCheckE.route_e j b final
  · exact Tile.Construction.Passes.Fup.StationCheckO.route_o j b final

end Tile.Construction.Passes.Fup.All



end

-- source: Tile.Construction.Passes.Fup.Route
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.Route

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Driver

open Tile.Construction.Passes.Fup.PieceGenerated

open Tile.Construction.Passes.Fup.Fup

open Tile.Construction.Passes.Fup.Tables

open Tile.Construction.Passes.Fup.RouteTables

theorem prefix_check (j : Fin 9) (p : Bool) :
    rawRouteCheck [((31 : ℤ), (1 : ℤ), (0 : ℤ)), ((31 : ℤ), (8 : ℤ), (6 : ℤ))]
      (prefixTable j p ++ [prefixExit j p]) = true := by
  cases p
  · exact Tile.Construction.Passes.Fup.ReturnCheckE.prefix_e j
  · exact Tile.Construction.Passes.Fup.ReturnCheckO.prefix_o j

theorem head_check (j : Fin 9) (p : Bool) :
    rawRouteCheck [((-1 : ℤ), (8 : ℤ), (5 : ℤ))] (headBody j p ++ [headLast j p]) = true := by
  rw [headBody_append]
  cases p
  · exact Tile.Construction.Passes.Fup.ReturnCheckE.head_e j
  · exact Tile.Construction.Passes.Fup.ReturnCheckO.head_o j

end Tile.Construction.Passes.Fup.Route



end

-- source: Tile.Construction.Passes.Fup.Stage
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.Stage

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Driver

open Tile.Construction.Passes.Fup.PieceGenerated

open Tile.Construction.Passes.Fup.Fup

open Tile.Construction.Passes.Fup.Tables

open Tile.Construction.Passes.Fup.All

open Tile.Construction.Passes.Fup.RouteTables

open Tile.Construction.Passes.Fup.Route

open Tile.Construction.Passes.Fup.SeamTables

open Tile.Construction.Passes.Fup.Seam

theorem succ_val (j : Fin 9) (h : j.val < 8) : (j + 1).val = j.val + 1 :=
  Fin.val_add_one_of_lt (by rw [Fin.lt_def, Fin.val_last]; exact h)

variable {S : System 3 Label} {b : Bool} {w : List Bool}

end Tile.Construction.Passes.Fup.Stage



end

-- source: Tile.Construction.Passes.Out.BtermLiftJ
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.BtermLiftJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.SelectKeyedRoute

/-- **Every face of the reference stock is either the receiving face of its
port or points the opposite way.**  The source paths are serial: a port is
carried on exactly one receiving face (`inDir`, by the role `recvR`), and every
other occurrence is a producing face pointing `(inDir p).opposite`. -/
theorem face_spec (t : RT) (e : Direction 3) (p : Port) (h : tileOf t e = some p) :
    (t = recvR p ∧ e = inDir p) ∨ e = (inDir p).opposite := by
  cases t with
  | lu =>
    simp only [tileOf, luTile] at h
    split_ifs at h with he
    cases h
    exact Or.inl ⟨rfl, he⟩
  | stand =>
    simp only [tileOf, standTile] at h
    split_ifs at h with he
    cases h
    right
    rw [he]
    rfl
  | role r =>
    cases r with
    | tailRest i =>
      rcases serial_elim _ _ _ _ h with ⟨rfl, rfl⟩ | ⟨he, hp⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · right
        unfold outgoing at he hp
        split_ifs at he hp with hi
        · subst he hp; simp [inDir]
        · subst he hp; rfl
    | tailFork =>
      simp only [tileOf, sourceFaces] at h
      split_ifs at h with h1 h2 h3 <;> cases h
      · exact Or.inl ⟨rfl, h1⟩
      · right; rw [h2]; rfl
      · right; rw [h3]; rfl
    | middleFork =>
      simp only [tileOf, sourceFaces] at h
      split_ifs at h with h1 h2 h3 <;> cases h
      · exact Or.inl ⟨rfl, h1⟩
      · right; rw [h2]; rfl
      · right; rw [h3]; rfl
    | lower ph i =>
      rcases serial_elim _ _ _ _ h with ⟨he, hp⟩ | ⟨he, hp⟩
      · left
        unfold incoming at he hp
        split_ifs at he hp with hi
        · subst he hp
          refine ⟨?_, rfl⟩
          simp only [recvR]
          congr 2
          exact Fin.ext hi
        · subst he hp
          refine ⟨?_, rfl⟩
          simp only [recvR]
          congr 2
          ext; simp; omega
      · right
        unfold outgoing at he hp
        split_ifs at he hp with hi
        · subst he hp; simp [inDir]
        · subst he hp; rfl
    | west i =>
      rcases serial_elim _ _ _ _ h with ⟨he, hp⟩ | ⟨he, hp⟩
      · left
        unfold incoming at he hp
        split_ifs at he hp with hi
        · subst he hp
          refine ⟨?_, rfl⟩
          simp only [recvR]
          congr 2
          exact Fin.ext hi
        · subst he hp
          refine ⟨?_, rfl⟩
          simp only [recvR]
          congr 2
          ext; simp; omega
      · right
        unfold outgoing at he hp
        split_ifs at he hp with hi
        · subst he hp; rfl
        · subst he hp; rfl
    | head i =>
      rcases serial_elim _ _ _ _ h with ⟨he, hp⟩ | ⟨he, hp⟩
      · left
        unfold incoming at he hp
        split_ifs at he hp with hi
        · subst he hp
          refine ⟨?_, rfl⟩
          simp only [recvR]
          congr 2
          exact Fin.ext hi
        · subst he hp
          refine ⟨?_, rfl⟩
          simp only [recvR]
          congr 2
          ext; simp; omega
      · right
        unfold outgoing at he hp
        split_ifs at he hp with hi
        · subst he hp; simp [inDir]
        · subst he hp; rfl

theorem refSys_tileSet : refSys.tileSet = refStock := rfl

theorem bond_pos_iff (a : GluePort Port) (p : Port) :
    0 < refSys.glue.interactionLaw.strength a (some p) ↔ a = some p := by
  cases a with
  | none => simp [refSys, Tile.Construction.Travel.TdnJ.oneTileSystem, GluePhysics.interactionLaw]
  | some a =>
    by_cases h : a = p
    · subst h
      simp [refSys, Tile.Construction.Travel.TdnJ.oneTileSystem, GluePhysics.interactionLaw,
        GluePhysics.bond, refPh]
    · simp [refSys, Tile.Construction.Travel.TdnJ.oneTileSystem, GluePhysics.interactionLaw,
        GluePhysics.bond, h]

/-- **The receivers of a producing face are exactly the port's receiver**
(no stock enumeration: `face_spec` decides every candidate by its face). -/
theorem recv_out (t : RT) (d : Direction 3) (p : Port) (ht : tileOf t d = some p)
    (hd : d = (inDir p).opposite) :
    incomingTiles refSys (tileOf t) d = {tileOf (recvR p)} := by
  ext u
  rw [mem_incomingTiles, Finset.mem_singleton, ht, bond_pos_iff, refSys_tileSet]
  constructor
  · rintro ⟨hu, hf⟩
    obtain ⟨t', -, rfl⟩ := Finset.mem_image.mp hu
    rcases face_spec t' _ p hf with ⟨rfl, -⟩ | h
    · rfl
    · rw [hd, Direction.opposite_opposite] at h
      exact absurd h.symm (Direction.opposite_ne_self _)
  · rintro rfl
    refine ⟨tileOf_mem _, ?_⟩
    rw [hd, Direction.opposite_opposite]
    exact recv_face p

/-- A blank face admits nothing. -/
theorem recv_blank (t : PhysicalTile 3 Port) (d : Direction 3) (ht : t d = none) :
    incomingTiles refSys t d = ∅ := by
  refine Finset.filter_eq_empty_iff.2 fun u _ hb => ?_
  have hb' : 0 < refSys.glue.bond (u d.opposite) (t d) := hb
  rw [ht] at hb'
  simp at hb'

section Good

variable {L : Type} [DecidableEq L] (S : System 3 L)

variable {S}

theorem GoodRoute.mono {B B' : Finset (Position 3)} (hB : B ⊆ B') :
    ∀ (pred : Position 3) (ms : List (PhysicalMove 3 L)),
      GoodRoute S B pred ms → GoodRoute S B' pred ms
  | _, [], _ => trivial
  | _, [_], _ => trivial
  | _, a :: b :: rest, ⟨⟨out, h1, h2, h3⟩, hr⟩ =>
    ⟨⟨out, h1, h2, fun e he => (h3 e he).imp_right (Or.imp_left (fun h => hB h))⟩,
      GoodRoute.mono hB a.1 (b :: rest) hr⟩

/-- **Good routes glue at a shared move**: a good route ending in `b`, and a
good route starting at `b` behind the last cell of the first, form one. -/
theorem GoodRoute.append {B : Finset (Position 3)} :
    ∀ (A : List (PhysicalMove 3 L)) (pred q : Position 3) (b : PhysicalMove 3 L)
      (C : List (PhysicalMove 3 L)),
      GoodRoute S B pred (A ++ [b]) → GoodRoute S B q (b :: C) →
      (A = [] → q = pred) → (∀ A0 x, A = A0 ++ [x] → q = x.1) →
      GoodRoute S B pred (A ++ b :: C)
  | [], _, q, b, C, _, h2, hq, _ => by
    rw [hq rfl] at h2; exact h2
  | [a], _, q, b, C, h1, h2, _, hl => by
    have hq := hl [] a rfl
    subst hq
    exact ⟨h1.1, h2⟩
  | a :: a' :: A, pred, q, b, C, h1, h2, _, hl => by
    refine ⟨h1.1, ?_⟩
    have := GoodRoute.append (a' :: A) a.1 q b C h1.2 h2 (by simp) (by
      intro A0 x hA
      exact hl (a :: A0) x (by rw [hA]; rfl))
    exact this

end Good

theorem mv_add (c s : Pt) (d : Direction 3) : mv (c + s) d = mv c d + s := by
  simp only [mv]; abel

theorem stepB_sound (Bl : List Pt) (pred : Pt) (a b : Pt × RT) (s : Pt)
    (h : stepB Bl pred a b = true) :
    GoodStep refSys (blk s Bl) (P (pred + s)) (toMove s a) (toMove s b) := by
  obtain ⟨d, -, hd⟩ := List.any_eq_true.mp h
  cases hp : tileOf a.2 d with
  | none => rw [hp] at hd; exact absurd hd (by simp)
  | some p =>
    rw [hp] at hd
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hd
    obtain ⟨⟨⟨hdir, hrecv⟩, hcell⟩, hall⟩ := hd
    refine ⟨d, ?_, ?_, fun e he => ?_⟩
    · simp only [toMove]; rw [nbr_P, mv_add, hcell]
    · simp only [toMove]; rw [recv_out a.2 d p hp hdir, hrecv]
    · have := hall e (mem_dirs e)
      simp only [Bool.or_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at this
      simp only [toMove]
      rcases this with ((h1 | h2) | h3) | h4
      · exact absurd h1 he
      · exact Or.inr (Or.inr (recv_blank _ _ h2))
      · left; rw [nbr_P, mv_add, h3]
      · right; left
        rw [nbr_P, mv_add]
        exact List.mem_toFinset.mpr (List.mem_map_of_mem h4)

theorem routeB_sound (Bl : List Pt) (s : Pt) :
    ∀ (pred : Pt) (xs : List (Pt × RT)), routeB Bl pred xs = true →
      GoodRoute refSys (blk s Bl) (P (pred + s)) (xs.map (toMove s))
  | _, [], _ => trivial
  | _, [_], _ => trivial
  | pred, a :: b :: rest, h => by
    simp only [routeB, Bool.and_eq_true] at h
    exact ⟨stepB_sound Bl pred a b s h.1, routeB_sound Bl s a.1 (b :: rest) h.2⟩

/-- The tail (after the `bterm` head) into the first lower path: checked
against the guide cell above the first fork. -/
theorem tail_checked :
    routeB [(0, 8, 6)] (0, 2, 0) (tailPiece ++ [((0, 8, 4), .role (.lower .first 0))]) = true := by
  decide

/-- A segment followed by another segment: its fork's upper branch is blocked
by the guide cell `(-32, 8, 6)`. -/
theorem seg_checked_cont (ph : Phase) :
    routeB [(-32, 8, 6)] (0, 8, 5)
      (segPiece ph ++ [((-32, 8, 4), .role (.lower .middle 0))]) = true := by
  cases ph <;> decide

/-- The last segment, followed by the head: its fork's lower branch is blocked
by the head guard `(-32, 8, 4)`. -/
theorem seg_checked_last (ph : Phase) :
    routeB [(-32, 8, 4)] (0, 8, 5) (segPiece ph ++ [((-32, 8, 6), .role (.head 0))]) = true := by
  cases ph <;> decide

/-- The head path, ending with LIFT_1's LU. -/
theorem head_checked : routeB [] (0, 8, 5) (headPiece ++ [luEntry]) = true := by
  decide

theorem segPiece_cons (ph : Phase) :
    segPiece ph = ((0, 8, 4), .role (.lower ph 0)) :: (segPiece ph).tail := by
  cases ph <;> rfl

theorem headPiece_cons : headPiece = ((0, 8, 6), .role (.head 0)) :: headPiece.tail := rfl

theorem tailPiece_cons : tailPiece = ((0, 2, 1), .role (.tailRest 0)) :: tailPiece.tail := rfl

theorem toMove_shift (y z : ℤ) (t : RT) (k : ℕ) :
    toMove (sh (k + 1)) ((-32, y, z), t) = toMove (sh k) ((0, y, z), t) := by
  simp only [toMove, sh]
  congr 2
  ext <;> simp <;> ring

theorem getLast_map_append {α β : Type} (f : α → β) (l : List α) (a : α) :
    ∀ A0 x, (l ++ [a]).map f = A0 ++ [x] → x = f a := by
  intro A0 x h
  rw [List.map_append, List.map_singleton] at h
  have := (List.append_inj' h rfl).2
  simp at this
  exact this.symm

theorem blk_sub {s : Pt} {Bl : List Pt} {B : Finset (Position 3)}
    (h : ∀ c ∈ Bl, P (c + s) ∈ B) : blk s Bl ⊆ B := by
  intro q hq
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hq)
  exact h c hc

theorem segsM_headM_cons (k : ℕ) : ∃ C, segsM k ++ headM =
    (if k = 0 then toMove (sh 0) ((0, 8, 6), .role (.head 0))
      else toMove (sh k) ((0, 8, 4), .role (.lower .middle 0))) :: C := by
  cases k with
  | zero => exact ⟨_, by rw [segsM, List.nil_append, headM, headPiece_cons]; rfl⟩
  | succ k =>
    refine ⟨((segPiece .middle).tail).map (toMove (sh (k + 1))) ++ segsM k ++ headM, ?_⟩
    rw [if_neg (Nat.succ_ne_zero k), segsM]
    conv_lhs => rw [segPiece_cons]
    simp only [List.cons_append, List.map_cons, List.append_assoc]

/-- **One segment in front of a good remainder**: segment `k + 1` (either
phase), then the good remainder behind fork `k`.  The fork of segment `k + 1`
is blocked upward by `(32 k - 1, 8, 6)` if `k ≥ 1`, downward by the head guard
`(-1, 8, 4)` if `k = 0`. -/
theorem good_seg_step (ph : Phase) (k : ℕ) (B : Finset (Position 3))
    (hB6 : 1 ≤ k → P ((0, 8, 6) + sh k) ∈ B) (hB4 : k = 0 → P ((0, 8, 4) + sh 0) ∈ B)
    (hrest : GoodRoute refSys B (P ((0, 8, 5) + sh k)) (segsM k ++ headM)) :
    GoodRoute refSys B (P ((0, 8, 5) + sh (k + 1)))
      ((segPiece ph).map (toMove (sh (k + 1))) ++ (segsM k ++ headM)) := by
  obtain ⟨C, hC⟩ := segsM_headM_cons k
  rw [hC] at hrest ⊢
  refine GoodRoute.append _ _ (P ((0, 8, 5) + sh k)) _ _ ?_ hrest (by simp [segPiece]) ?_
  · by_cases hk : k = 0
    · subst hk
      have h := routeB_sound _ (sh 1) _ _ (seg_checked_last ph)
      rw [List.map_append, List.map_singleton, toMove_shift 8 6 _ 0] at h
      rw [if_pos rfl]
      refine GoodRoute.mono (blk_sub ?_) _ _ h
      intro c hc
      simp only [List.mem_singleton] at hc
      subst hc
      convert hB4 rfl using 2
      simp [sh]
    · have h := routeB_sound _ (sh (k + 1)) _ _ (seg_checked_cont ph)
      rw [List.map_append, List.map_singleton, toMove_shift 8 4 _ k] at h
      rw [if_neg hk]
      refine GoodRoute.mono (blk_sub ?_) _ _ h
      intro c hc
      simp only [List.mem_singleton] at hc
      subst hc
      convert hB6 (Nat.one_le_iff_ne_zero.mpr hk) using 2
      simp only [sh]
      ext <;> simp <;> ring
  · intro A0 x hx
    rw [segPiece] at hx
    rw [getLast_map_append _ _ _ A0 x hx]
    simp only [toMove, sh]
    congr 1
    ext <;> simp <;> ring

/-- The middle segments `k, …, 1` and the head are a good route behind the
fork of segment `k`. -/
theorem good_segs (B : Finset (Position 3)) (hB4 : P ((0, 8, 4) + sh 0) ∈ B) :
    ∀ k : ℕ, (∀ j : ℕ, 1 ≤ j → j ≤ k → P ((0, 8, 6) + sh j) ∈ B) →
      GoodRoute refSys B (P ((0, 8, 5) + sh k)) (segsM k ++ headM)
  | 0, _ => by
    have h := routeB_sound [] (sh 0) _ _ head_checked
    exact GoodRoute.mono (blk_sub (by simp)) _ _ h
  | k + 1, hB6 => by
    rw [segsM, List.append_assoc]
    exact good_seg_step .middle k B (fun hk => hB6 k hk (Nat.le_succ k)) (fun _ => hB4)
      (good_segs B hB4 k fun j h1 h2 => hB6 j h1 (Nat.le_succ_of_le h2))

theorem mem_blockers (m : ℕ) (c : Pt) : P c ∈ blockers m ↔ c ∈ blockersL m := by
  simp only [blockers, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨c', hc', h⟩
    exact P_injective h ▸ hc'
  · intro h
    exact ⟨c, h, rfl⟩

/-- **The keyed return is a good route of the reference system** behind the
station's handoff head, against the blockers. -/
theorem good_route (m : ℕ) : GoodRoute refSys (blockers m) (P (headCell m)) (routeM m) := by
  have hB4 : P ((0, 8, 4) + sh 0) ∈ blockers m := by
    rw [mem_blockers]; simp [blockersL]
  have hB6 : ∀ j : ℕ, 1 ≤ j → j ≤ m + 1 → P ((0, 8, 6) + sh j) ∈ blockers m := by
    intro j h1 h2
    rw [mem_blockers]
    simp only [blockersL, List.mem_cons, List.mem_map, List.mem_range]
    right; right
    exact ⟨j - 1, by omega, by rw [Nat.sub_add_cancel h1]⟩
  have hfirst := good_seg_step .first m (blockers m) (fun h => hB6 m h (Nat.le_succ m))
    (fun _ => hB4) (good_segs _ hB4 m fun j h1 h2 => hB6 j h1 (Nat.le_succ_of_le h2))
  rw [routeM]
  have hcons : (segPiece .first).map (toMove (sh (m + 1))) ++ (segsM m ++ headM) =
      toMove (sh (m + 1)) ((0, 8, 4), .role (.lower .first 0)) ::
        (((segPiece .first).tail).map (toMove (sh (m + 1))) ++ (segsM m ++ headM)) := by
    conv_lhs => rw [segPiece_cons]
    rfl
  rw [hcons] at hfirst ⊢
  refine GoodRoute.append _ _ (P ((0, 8, 5) + sh (m + 1))) _ _ ?_ hfirst (by simp [tailPiece]) ?_
  · have h := routeB_sound _ (sh (m + 1)) _ _ tail_checked
    rw [List.map_append, List.map_singleton] at h
    refine GoodRoute.mono (blk_sub ?_) _ _ h
    intro c hc
    simp only [List.mem_singleton] at hc
    subst hc
    exact hB6 (m + 1) (by omega) le_rfl
  · intro A0 x hx
    rw [tailPiece] at hx
    rw [getLast_map_append _ _ _ A0 x hx]
    rfl

section Joint

variable {L' : Type} [DecidableEq L']

theorem routeM_eq (m : ℕ) : routeM m = bodyM m ++ [toMove (sh 0) luEntry] := by
  simp [routeM, bodyM, headM]

end Joint

end Tile.Construction.Passes.Out.BtermLiftJ



end

-- source: Tile.Construction.Intake.DeliveryLinkTypes
section

set_option autoImplicit false

namespace Tile.Construction.Intake.DeliveryLinks

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame)

theorem sLink_of_port {a b : Move} (e : Direction 3) (hpos : Position.translate e.step b.1 = a.1)
    (l : String) (hb : b.2 e = some l) (ha : a.2 e.opposite = some l) : SLink a b := by
  refine ⟨e, hpos, ?_⟩
  apply (GluePhysics.bond_pos_iff _ _ _).mpr
  refine ⟨l, hb, ha, ?_⟩
  exact Nat.zero_lt_one

theorem serial_nil : Serial [] := fun _ h => absurd h (by simp)

theorem serial_singleton (a : Move) : Serial [a] := fun _ h => absurd h (by simp)

/-- Two serial chains joined at a link of the last entry to the first. -/
theorem Serial.append {l₁ l₂ : List Move} (h₁ : Serial l₁) (h₂ : Serial l₂)
    (hj : ∀ (h₁ : 0 < l₁.length) (h₂ : 0 < l₂.length),
      SLink (l₁[l₁.length - 1]'(by omega)) (l₂[0]'h₂)) : Serial (l₁ ++ l₂) := by
  intro i h
  rw [List.length_append] at h
  by_cases hi : i + 1 < l₁.length
  · rw [List.getElem_append_left (by omega), List.getElem_append_left hi]
    exact h₁ i hi
  · by_cases hi' : i < l₁.length
    · have he : i = l₁.length - 1 := by omega
      rw [List.getElem_append_left hi', List.getElem_append_right (by omega)]
      have h0 : i + 1 - l₁.length = 0 := by omega
      simp only [h0]
      subst he
      exact hj (by omega) (by omega)
    · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      have h3 : i + 1 - l₁.length = (i - l₁.length) + 1 := by omega
      simp only [h3]
      exact h₂ (i - l₁.length) (by omega)

theorem place_step (f : NativeFrame) (p : Position 3) (e : Direction 3) :
    f.place (Position.translate e.step p) =
      Position.translate (Tile.Construction.Family.OwnedFrame.turnJ f.turn e).step (f.place p) := by
  unfold NativeFrame.place
  rw [QuarterTurn.rotate_step]
  show f.origin + ((QuarterTurn.rotateDirection _ e).step + _) =
    (QuarterTurn.rotateDirection _ e).step + (f.origin + _)
  exact add_left_comm _ _ _

/-- **Frame transport of a face match**: two raw tiles meeting with one label on the faces
`e`/`-e`, placed by a native frame with the frozen frame of its turn, are positively linked. -/
theorem frame_sLink (f : NativeFrame) (pa pb : Position 3)
    (ta tb : TileType 3 (GluePort String)) (e : Direction 3)
    (hpos : Position.translate e.step pb = pa) (l : String) (hb : tb e = some l)
    (ha : ta e.opposite = some l) :
    SLink (f.place pa, Tile.Construction.Frames.Frozen.tile f.turn ta)
        (f.place pb, Tile.Construction.Frames.Frozen.tile f.turn tb) := by
  refine sLink_of_port (Tile.Construction.Family.OwnedFrame.turnJ f.turn e) ?_
      (Tile.Construction.Frames.Frozen.label f.turn l) ?_ ?_
  · show Position.translate _ (f.place pb) = f.place pa
    rw [← place_step, hpos]
  · show Tile.Construction.Frames.Frozen.tile f.turn tb
      (Tile.Construction.Family.OwnedFrame.turnJ f.turn e) = _
    rw [Tile.Construction.Family.OwnedFrame.tile_face, hb]; rfl
  · show Tile.Construction.Frames.Frozen.tile f.turn ta
      (Tile.Construction.Family.OwnedFrame.turnJ f.turn e).opposite = _
    rw [Tile.Construction.Family.OwnedFrame.tile_face_opp, ha]; rfl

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

/-- **One checked route step is a face match**, at every offset. -/
theorem check_link {occ : List Cell} {a b : Entry} {rest : List Entry}
    (h : rawRouteCheck occ (a :: b :: rest) = true) (v : Position 3) :
    RLink (rawAt v a) (rawAt v b) := by
  simp only [rawRouteCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hstep, -⟩, hrecv⟩, -⟩, -⟩ := h
  have hmem : inventoryTileAt b.row ∈
      Tile.Construction.Passes.Fup.PieceGenerated.receivers (inventoryTileAt a.row)
        (Tile.Construction.Passes.Fup.PieceGenerated.cellDir a.cell b.cell) := by
    rw [Tile.Construction.Passes.Fup.PieceGenerated.receivers_indices, hrecv]
    simp
  unfold Tile.Construction.Passes.Fup.PieceGenerated.receivers at hmem
  cases ha : inventoryTileAt a.row (Tile.Construction.Passes.Fup.PieceGenerated.cellDir a.cell
      b.cell) with
  | none => rw [ha] at hmem; simp at hmem
  | some l =>
    rw [ha] at hmem
    dsimp only at hmem
    rw [← Tile.Construction.Passes.Fup.PieceGenerated.portIndex_lookup,
      Tile.Checker.FiniteSingletonTrace.PortIndex.mem_lookup_iff _
        Tile.Construction.Passes.Fup.PieceGenerated.tileSet
            Tile.Construction.Passes.Fup.PieceGenerated.portIndex_check] at hmem
    refine ⟨(Tile.Construction.Passes.Fup.PieceGenerated.cellDir a.cell b.cell).opposite, ?_, l,
        hmem.2, ?_⟩
    · have hb : cellPos b.cell =
          nbr (cellPos a.cell) (Tile.Construction.Passes.Fup.PieceGenerated.cellDir a.cell
              b.cell) := by
        rw [Tile.Construction.Passes.Fup.PieceGenerated.cellPos_nbr, hstep]
      show Position.translate _ (Position.translate v (cellPos b.cell)) =
        Position.translate v (cellPos a.cell)
      rw [hb]
      simp only [nbr, Position.translate, Direction.step_opposite]
      abel
    · show inventoryTileAt a.row
          (Tile.Construction.Passes.Fup.PieceGenerated.cellDir a.cell b.cell).opposite.opposite =
              some l
      rw [Direction.opposite_opposite]; exact ha

theorem check_tail {occ : List Cell} {a b : Entry} {rest : List Entry}
    (h : rawRouteCheck occ (a :: b :: rest) = true) :
    rawRouteCheck (a.cell :: occ) (b :: rest) = true := by
  simp only [rawRouteCheck, Bool.and_eq_true] at h
  exact h.2

/-- **A checked route is a raw chain**, at every offset. -/
theorem check_ch (v : Position 3) : ∀ {occ : List Cell} {a : Entry} {rest : List Entry},
    rawRouteCheck occ (a :: rest) = true → RCh (rawAt v a) (rest.map (rawAt v))
  | _, _, [], _ => trivial
  | _, _, _ :: _, h => ⟨check_link h v, check_ch v (check_tail h)⟩

/-- Every suffix of a checked route is checked (with a longer blocker list). -/
theorem check_suffix : ∀ {occ : List Cell} (l : List Entry) {m : List Entry},
    m ≠ [] → rawRouteCheck occ (l ++ m) = true → ∃ occ', rawRouteCheck occ' m = true
  | occ, [], _, _, h => ⟨occ, h⟩
  | occ, a :: l, m, hm, h => by
    obtain ⟨b, rest, hbr⟩ : ∃ b rest, l ++ m = b :: rest := by
      cases hl : l ++ m with
      | nil => exact absurd (List.append_eq_nil_iff.mp hl).2 hm
      | cons b rest => exact ⟨b, rest, rfl⟩
    have h' : rawRouteCheck occ (a :: b :: rest) = true := by
      rw [← hbr]; simpa using h
    have ht := check_tail h'
    rw [← hbr] at ht
    exact check_suffix l hm ht

/-- The last step of a checked route is a face match. -/
theorem check_last_link {occ : List Cell} (l : List Entry) {a b : Entry}
    (h : rawRouteCheck occ (l ++ [a, b]) = true) (v : Position 3) :
    RLink (rawAt v a) (rawAt v b) := by
  obtain ⟨occ', h'⟩ := check_suffix l (by simp) h
  exact check_link h' v

theorem cbpFrameIndex_eq_outerFrame (side : Fin 4) :
    Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side =
        Tile.Construction.Passes.Fup.String.outerFrame side := by
  fin_cases side <;> rfl

/-- **Frame transport**: a raw link of FUP tiles is a positive link of the placed tiles,
for a native frame with the FUP outer frame as its turn. -/
theorem sLink_phi {side : Fin 4} {f : NativeFrame}
    (hf : f.turn = Tile.Construction.Passes.Fup.String.outerFrame side)
    {a b : RawMove} (h : RLink a b) : SLink (phi side f a) (phi side f b) := by
  obtain ⟨e, hpos, l, hb, ha⟩ := h
  have hlink := Tile.Construction.Intake.DeliveryLinks.frame_sLink f a.1 b.1
    (GlueLift.liftTile (Tile.Construction.Passes.Fup.String.labelName side) a.2)
    (GlueLift.liftTile (Tile.Construction.Passes.Fup.String.labelName side) b.2) e hpos
        (Tile.Construction.Passes.Fup.String.labelName side l)
    (by simp [GlueLift.liftTile_apply, hb]) (by simp [GlueLift.liftTile_apply, ha])
  unfold phi fupTile
  rw [← hf]
  exact hlink

theorem ch_phi {side : Fin 4} {f : NativeFrame} (hf : f.turn =
    Tile.Construction.Passes.Fup.String.outerFrame side) :
    ∀ {x : RawMove} {l : List RawMove}, RCh x l → Ch (phi side f x) (l.map (phi side f))
  | _, [], _ => trivial
  | _, _ :: _, h => ⟨sLink_phi hf h.1, ch_phi hf h.2⟩

theorem serial_cons_iff : ∀ (x : Move) (l : List Move), Serial (x :: l) ↔ Ch x l
  | x, [] => ⟨fun _ => trivial, fun _ => Tile.Construction.Intake.DeliveryLinks.serial_singleton x⟩
  | x, y :: l => by
    have ih := serial_cons_iff y l
    constructor
    · intro h
      refine ⟨h 0 (by simp), ih.mp ?_⟩
      intro i hi
      exact h (i + 1) (by simp at hi ⊢; omega)
    · rintro ⟨hxy, hch⟩ i hi
      cases i with
      | zero => exact hxy
      | succ i =>
        have := ih.mpr hch i (by simp at hi ⊢; omega)
        simpa using this

theorem ch_glue : ∀ {x y : Move} {l m : List Move}, Ch x (l ++ [y]) → Ch y m → Ch x (l ++ y :: m)
  | _, _, [], _, h, hm => ⟨h.1, hm⟩
  | _, _, _ :: _, _, h, hm => ⟨h.1, ch_glue h.2 hm⟩

theorem path_glue {l m : List Move} {y z : Move} (hl : PathTo l y) (hm : PathTo m z)
    (hh : m.head? = some y) : PathTo (l ++ m) z := by
  cases m with
  | nil => simp at hh
  | cons y' m =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    cases l with
    | nil => simpa using hm
    | cons x t =>
      show Ch x ((t ++ y' :: m) ++ [z])
      rw [List.append_assoc, List.cons_append]
      exact ch_glue hl hm

theorem serial_of_path {l m : List Move} {y : Move} (hl : PathTo l y) (hm : Serial m)
    (hh : m.head? = some y) : Serial (l ++ m) := by
  cases m with
  | nil => simp at hh
  | cons y' m =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    cases l with
    | nil => simpa using hm
    | cons x t =>
      rw [List.cons_append, serial_cons_iff]
      exact ch_glue hl ((serial_cons_iff y' m).mp hm)

theorem head?_append_of {l m : List Move} {y : Move} (h : l.head? = some y) :
    (l ++ m).head? = some y := by
  cases l with
  | nil => simp at h
  | cons x t => simpa using h

/-- Serial pieces along `Fin (n+1)`, each ending at the first tile of the next. -/
theorem path_flatMap_succ : ∀ (n : Nat) (g : Fin (n+1) → List Move) (x : Fin (n+1) → Move),
    (∀ c, PathTo (g c) (x c)) → (∀ c : Fin n, (g c.succ).head? = some (x c.castSucc)) →
    PathTo ((List.finRange (n+1)).flatMap g) (x (Fin.last n))
  | 0, g, x, h1, _ => by
    simpa [List.finRange_succ] using h1 0
  | n + 1, g, x, h1, h2 => by
    rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
    have ih := path_flatMap_succ n (fun c => g c.succ) (fun c => x c.succ) (fun c => h1 c.succ)
      (fun c => by
        have h := h2 c.succ
        have hc : c.succ.castSucc = c.castSucc.succ := Fin.ext (by simp)
        rw [hc] at h
        exact h)
    have hlast : (Fin.last n).succ = Fin.last (n+1) := Fin.ext (by simp)
    rw [hlast] at ih
    refine path_glue (h1 0) ih ?_
    have h := h2 0
    have h0 : (0 : Fin (n+1)).castSucc = 0 := Fin.ext (by simp)
    rw [h0] at h
    rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
    exact head?_append_of h

/-- Serial pieces along `Fin n` (`0 < n`). -/
theorem path_flatMap {n : Nat} (hn : 0 < n) (g : Fin n → List Move) (x : Fin n → Move)
    (h1 : ∀ c, PathTo (g c) (x c))
    (h2 : ∀ c d : Fin n, d.val = c.val + 1 → (g d).head? = some (x c)) :
    PathTo ((List.finRange n).flatMap g) (x ⟨n-1, by omega⟩) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n-1, by omega⟩
  have h := path_flatMap_succ m g x h1 (fun c => h2 c.castSucc c.succ (by simp))
  have hl : (Fin.last m) = ⟨m + 1 - 1, by omega⟩ := Fin.ext (by simp)
  rwa [hl] at h

theorem head?_flatMap {n : Nat} (hn : 0 < n) (g : Fin n → List Move) {y : Move}
    (h : (g ⟨0, hn⟩).head? = some y) : ((List.finRange n).flatMap g).head? = some y := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n-1, by omega⟩
  rw [List.finRange_succ, List.flatMap_cons]
  have h0 : (⟨0, hn⟩ : Fin (m+1)) = 0 := Fin.ext (by simp)
  rw [h0] at h
  exact head?_append_of h

/-- A checked piece followed by its exit, at offset `v`, placed by `f`. -/
theorem path_of_check {side : Fin 4} {f : NativeFrame}
    (hf : f.turn = Tile.Construction.Passes.Fup.String.outerFrame side)
    {occ : List Cell} {tbl : List Entry} {ex : Entry} (v : Position 3)
    (h : rawRouteCheck occ (tbl ++ [ex]) = true) :
    PathTo ((tbl.map (rawAt v)).map (phi side f)) (phi side f (rawAt v ex)) := by
  cases tbl with
  | nil => trivial
  | cons a t =>
    have hc := ch_phi hf (check_ch v (show rawRouteCheck occ (a :: (t ++ [ex])) = true from h))
    simpa [PathTo, List.map_append] using hc

theorem serial_of_check {side : Fin 4} {f : NativeFrame}
    (hf : f.turn = Tile.Construction.Passes.Fup.String.outerFrame side)
    {occ : List Cell} {tbl : List Entry} (v : Position 3) (h : rawRouteCheck occ tbl = true) :
    Serial ((tbl.map (rawAt v)).map (phi side f)) := by
  cases tbl with
  | nil => exact Tile.Construction.Intake.DeliveryLinks.serial_nil
  | cons a t =>
    rw [List.map_cons, List.map_cons, serial_cons_iff]
    exact ch_phi hf (check_ch v h)

theorem head?_placed {side : Fin 4} {f : NativeFrame} {tbl : List Entry} {a : Entry}
    (v : Position 3) (h : tbl.head? = some a) :
    ((tbl.map (rawAt v)).map (phi side f)).head? = some (phi side f (rawAt v a)) := by
  cases tbl with
  | nil => simp at h
  | cons b t => simp only [List.head?_cons, Option.some.injEq] at h; subst h; rfl

theorem placed_fupMoves (side : Fin 4) (f : NativeFrame) (v : Position 3) (es : List Entry) :
    (fupMoves side v es).map (fun m => (f.place m.1, m.2)) =
        (es.map (rawAt v)).map (phi side f) := by
  simp only [fupMoves, List.map_map]
  rfl

section Root

variable (root : Root)

theorem fupFrame_turn (pass : Fin 9) :
    (root.fupFrame pass).turn = Tile.Construction.Passes.Fup.String.outerFrame root.side := by
  rw [← cbpFrameIndex_eq_outerFrame, ← root.frame_eq]
  rfl

theorem fupWord_length_pos (pass : Fin 9) : 0 < (root.fupWord pass).bits.length := by
  simp [Root.fupWord, Root.rawPhaseWord]

theorem origin_pos {Lb : Type} [DecidableEq Lb] {D : Tile.Construction.Passes.Driver.Driver 3 Lb}
    {s : ℤ}
    (h : D.shift = pos s 0 0) (k : ℕ) : D.origin k = pos ((k : ℤ) * s) 0 0 := by
  funext a
  rw [Tile.Construction.Passes.Driver.Driver.origin_apply, h]
  fin_cases a <;> simp [pos]

theorem stationOrigin_pos {Lb : Type} [DecidableEq Lb]
    {D : Tile.Construction.Passes.Driver.Driver 3 Lb}
    (h : D.shift = pos (-32) 0 0) {L c : ℕ} (hc : c < L) :
    stationOrigin D L c = pos (32 * (c : ℤ)) 0 0 := by
  unfold stationOrigin
  rw [origin_pos h, origin_pos h]
  funext a
  fin_cases a <;> simp [pos, Position.translate_apply] <;> omega

theorem fupStationOrigin (p : Bool) {L c : ℕ} (hc : c < L) :
    stationOrigin (Tile.Construction.Passes.Fup.All.fupDriver p) L c = pos (32 * (c : ℤ)) 0 0 :=
  stationOrigin_pos rfl hc

theorem columnOrigin_eq {L c : ℕ} (hc : c < L) : columnOrigin L c = pos (32 * (c : ℤ)) 0 0 :=
  stationOrigin_pos rfl hc

theorem routeOrigin (j : Fin 9) (p : Bool) (k : ℕ) :
    (Tile.Construction.Passes.Fup.Route.routeDriver j p).origin k = pos (32 * (k : ℤ)) 0 0 := by
  rw [origin_pos (s := 32) rfl]
  congr 1
  ring

theorem rawAt_eq (u u' x x' y z : ℤ) (r : ℕ) (h : u + x = u' + x') :
    rawAt (pos u 0 0) (x, y, z, r) = rawAt (pos u' 0 0) (x', y, z, r) := by
  apply Prod.ext
  · funext a
    fin_cases a <;> simp [rawAt, pos, Tile.Construction.Passes.Fup.PieceGenerated.pos, cellPos,
      Position.translate_apply, Tile.Construction.Passes.Fup.PieceGenerated.Entry.cell] <;> omega
  · rfl

theorem pos_zero : pos 0 0 0 = (0 : Position 3) := by
  funext a; fin_cases a <;> rfl

theorem exitTable_true (j : Fin 9) (p : Bool) :
    Tile.Construction.Passes.Fup.Tables.exitTable j p true =
        (31, 2, 0, Tile.Construction.Passes.Fup.Tables.resetRow j p) := rfl

theorem exitTable_false (j : Fin 9) (p : Bool) :
    Tile.Construction.Passes.Fup.Tables.exitTable j p false =
        (31, 1, 1, Tile.Construction.Passes.Fup.Tables.launchRow j p) := rfl

theorem station_placed (pass : Fin 9) (c : Fin (root.fupWord pass).bits.length) :
    placed (.fupStation root pass c) =
      ((Tile.Construction.Passes.Fup.Tables.stationTable pass (root.fupParity pass)
          ((root.fupWord pass).bits[c.val]'c.isLt)).map
        (rawAt (pos (32 * (c.val : ℤ)) 0 0))).map (phi root.side (root.fupFrame pass)) := by
  rw [← fupStationOrigin (root.fupParity pass) c.isLt]
  exact placed_fupMoves _ _ _ _

theorem station_path (pass : Fin 9) (c : Fin (root.fupWord pass).bits.length) :
    PathTo (placed (.fupStation root pass c))
      (phi root.side (root.fupFrame pass) (rawAt (pos (32 * (c.val : ℤ)) 0 0)
        (Tile.Construction.Passes.Fup.Tables.exitTable pass (root.fupParity pass)
          (decide (c.val + 1 = (root.fupWord pass).bits.length))))) := by
  rw [station_placed]
  exact path_of_check (fupFrame_turn root pass) _
    (Tile.Construction.Passes.Fup.All.stationTable_route pass (root.fupParity pass) _ _)

theorem station_head (pass : Fin 9) (c : Fin (root.fupWord pass).bits.length) :
    (placed (.fupStation root pass c)).head? =
      some (phi root.side (root.fupFrame pass) (rawAt (pos (32 * (c.val : ℤ)) 0 0)
        ((-1 : ℤ), (1 : ℤ), (1 : ℤ), Tile.Construction.Passes.Fup.Tables.launchRow pass
            (root.fupParity pass)))) := by
  rw [station_placed]
  exact head?_placed _ (Tile.Construction.Passes.Fup.Tables.stationTable_head _ _ _)

theorem stations_path (pass : Fin 9) :
    PathTo (stations root pass)
      (phi root.side (root.fupFrame pass)
        (rawAt (pos (32 * (((root.fupWord pass).bits.length - 1 : ℕ) : ℤ)) 0 0)
          ((31 : ℤ), (2 : ℤ), (0 : ℤ),
            Tile.Construction.Passes.Fup.Tables.resetRow pass (root.fupParity pass)))) := by
  have hL := fupWord_length_pos root pass
  have h := path_flatMap hL (fun c => placed (.fupStation root pass c))
    (fun c => phi root.side (root.fupFrame pass) (rawAt (pos (32 * (c.val : ℤ)) 0 0)
        (Tile.Construction.Passes.Fup.Tables.exitTable pass (root.fupParity pass)
          (decide (c.val + 1 = (root.fupWord pass).bits.length)))))
    (fun c => station_path root pass c)
    (fun c d hcd => by
      rw [station_head]
      have hne : ¬ (c.val + 1 = (root.fupWord pass).bits.length) := by
        have := d.isLt
        omega
      rw [decide_eq_false hne, exitTable_false]
      refine congrArg (fun m => some (phi root.side (root.fupFrame pass) m))
        (rawAt_eq _ _ _ _ _ _ _ ?_)
      rw [hcd]; push_cast; ring)
  simp only [stations]
  have hfin : decide ((root.fupWord pass).bits.length - 1 + 1 =
      (root.fupWord pass).bits.length) = true := by
    simp only [decide_eq_true_eq]; omega
  simp only at h
  rwa [hfin, exitTable_true] at h

theorem prefix_placed (pass : Fin 9) :
    placed (.fupPrefix root pass) =
      ((Tile.Construction.Passes.Fup.RouteTables.prefixTable pass (root.fupParity pass)).map
        (rawAt (pos (32 * (((root.fupWord pass).bits.length - 1 : ℕ) : ℤ)) 0 0))).map
        (phi root.side (root.fupFrame pass)) := by
  rw [← columnOrigin_eq (L := (root.fupWord pass).bits.length)
    (c := (root.fupWord pass).bits.length - 1) (by have := fupWord_length_pos root pass; omega)]
  exact placed_fupMoves _ _ _ _

theorem prefix_path (pass : Fin 9) :
    PathTo (placed (.fupPrefix root pass))
      (phi root.side (root.fupFrame pass)
        (rawAt (pos (32 * (((root.fupWord pass).bits.length - 1 : ℕ) : ℤ)) 0 0)
          (Tile.Construction.Passes.Fup.RouteTables.prefixExit pass (root.fupParity pass)))) := by
  rw [prefix_placed]
  exact path_of_check (fupFrame_turn root pass) _
    (Tile.Construction.Passes.Fup.Route.prefix_check pass (root.fupParity pass))

theorem prefix_head (pass : Fin 9) :
    (placed (.fupPrefix root pass)).head? =
      some (phi root.side (root.fupFrame pass)
        (rawAt (pos (32 * (((root.fupWord pass).bits.length - 1 : ℕ) : ℤ)) 0 0)
          ((31 : ℤ), (2 : ℤ), (0 : ℤ),
            Tile.Construction.Passes.Fup.Tables.resetRow pass (root.fupParity pass)))) := by
  rw [prefix_placed]
  exact head?_placed _ (Tile.Construction.Passes.Fup.RouteTables.prefixTable_head _ _)

theorem segment_placed (pass : Fin 9) (s : Fin (root.fupWord pass).bits.length) :
    placed (.fupSegment root pass s) =
      ((Tile.Construction.Passes.Fup.RouteTables.segTable pass (root.fupParity pass)
          (decide (s.val = 0))).map
        (rawAt (pos (32 * (((root.fupWord pass).bits.length - 1 - s.val : ℕ) : ℤ)) 0 0))).map
        (phi root.side (root.fupFrame pass)) := by
  rw [← routeOrigin pass (root.fupParity pass)]
  exact placed_fupMoves _ _ _ _

theorem segment_head (pass : Fin 9) (s : Fin (root.fupWord pass).bits.length) :
    (placed (.fupSegment root pass s)).head? =
      some (phi root.side (root.fupFrame pass)
        (rawAt (pos (32 * (((root.fupWord pass).bits.length - 1 - s.val : ℕ) : ℤ)) 0 0)
          ((31 : ℤ), (8 : ℤ), (4 : ℤ),
            Tile.Construction.Passes.Fup.RouteTables.segRow pass (root.fupParity pass)
                (decide (s.val = 0))))) := by
  rw [segment_placed]
  exact head?_placed _ (Tile.Construction.Passes.Fup.RouteTables.segTable_head _ _ _)

theorem head_placed (pass : Fin 9) :
    placed (.fupHead root pass) =
      ((Tile.Construction.Passes.Fup.RouteTables.headTable pass (root.fupParity pass)).map
          (rawAt 0)).map
        (phi root.side (root.fupFrame pass)) :=
  placed_fupMoves _ _ _ _

theorem head_serial (pass : Fin 9) : Serial (placed (.fupHead root pass)) := by
  rw [head_placed]
  have h := Tile.Construction.Passes.Fup.Route.head_check pass (root.fupParity pass)
  rw [Tile.Construction.Passes.Fup.RouteTables.headBody_append] at h
  exact serial_of_check (fupFrame_turn root pass) _ h

theorem head_head (pass : Fin 9) :
    (placed (.fupHead root pass)).head? =
      some (phi root.side (root.fupFrame pass)
        (rawAt 0 ((-1 : ℤ), (8 : ℤ), (6 : ℤ),
          Tile.Construction.Passes.Fup.RouteTables.headRow pass (root.fupParity pass)))) := by
  rw [head_placed]
  exact head?_placed _ (Tile.Construction.Passes.Fup.RouteTables.headTable_head _ _)

theorem segments_head (pass : Fin 9) :
    (segments root pass).head? =
      some (phi root.side (root.fupFrame pass)
        (rawAt (pos (32 * (((root.fupWord pass).bits.length - 1 : ℕ) : ℤ)) 0 0)
          ((31 : ℤ), (8 : ℤ), (4 : ℤ),
            Tile.Construction.Passes.Fup.RouteTables.segRow pass (root.fupParity pass) true))) := by
  have hL := fupWord_length_pos root pass
  refine head?_flatMap hL _ ?_
  rw [segment_head]
  simp

theorem stations_head (pass : Fin 9) :
    (stations root pass).head? =
      some (phi root.side (root.fupFrame pass) (rawAt 0
        ((-1 : ℤ), (1 : ℤ), (1 : ℤ), Tile.Construction.Passes.Fup.Tables.launchRow pass
            (root.fupParity pass)))) := by
  have hL := fupWord_length_pos root pass
  refine head?_flatMap hL _ ?_
  rw [station_head]
  simp only [Fin.val_mk, Nat.cast_zero, mul_zero, pos_zero]

/-- **Item D, one pass**: the FUP moves of every pass form one serial chain. -/
theorem fup_pass_serial (pass : Fin 9) : Serial (fupPass root pass) := by
  have hL := fupWord_length_pos root pass
  have hSH : Serial (segments root pass ++ placed (.fupHead root pass)) :=
    serial_of_path (segments_path root pass) (head_serial root pass) (head_head root pass)
  have hPSH : Serial (placed (.fupPrefix root pass) ++ (segments root pass ++
      placed (.fupHead root pass))) := by
    refine serial_of_path (prefix_path root pass) hSH ?_
    refine head?_append_of ?_
    rw [segments_head]
    simp only [Tile.Construction.Passes.Fup.RouteTables.prefixExit]
  have h := serial_of_path (stations_path root pass) hPSH
    (head?_append_of (prefix_head root pass))
  simpa only [fupPass, List.append_assoc] using h

theorem ofsAt_shift : ∀ (l : ℕ) (u : Position 3),
    Tile.Construction.Passes.Fup.Stage.ofsAt (Position.translate Tile.Construction.Passes.Fup.Seam.V
        u) l =
      Position.translate Tile.Construction.Passes.Fup.Seam.V
          (Tile.Construction.Passes.Fup.Stage.ofsAt u l)
  | 0, _ => rfl
  | l + 1, u => ofsAt_shift l (Position.translate Tile.Construction.Passes.Fup.Seam.V u)

theorem parAt_succ : ∀ (q : Bool) (k : ℕ),
    Tile.Construction.Passes.Fup.Stage.parAt q (k + 1) =
        !Tile.Construction.Passes.Fup.Stage.parAt q k
  | _, 0 => rfl
  | q, k + 1 => parAt_succ (!q) k

theorem shift_place (f : NativeFrame) (v u : Position 3) :
    (f.shift v).place u = f.place (v + u) := by
  simp only [NativeFrame.shift, NativeFrame.place, Position.translate,
    QuarterTurn.rotatePosition_add]
  abel

/-- The next pass's frame is this pass's frame shifted by `V = (0,17,7)`. -/
theorem fupFrame_succ (pass next : Fin 9) (step : next.val = pass.val + 1) (u : Position 3) :
    (root.fupFrame next).place u =
      (root.fupFrame pass).place (Position.translate Tile.Construction.Passes.Fup.Seam.V u) := by
  unfold Root.fupFrame
  rw [shift_place, shift_place, step]
  show root.fupFirstFrame.place (Tile.Construction.Passes.Fup.Stage.ofsAt (Position.translate
      Tile.Construction.Passes.Fup.Seam.V 0) pass.val + u) = _
  rw [ofsAt_shift]
  simp only [Position.translate]
  congr 1
  abel

theorem getLast?_head (pass : Fin 9) :
    (placed (.fupHead root pass)).getLast? =
      some (phi root.side (root.fupFrame pass)
        (rawAt 0 (Tile.Construction.Passes.Fup.RouteTables.headLast pass
            (root.fupParity pass)))) := by
  rw [head_placed, ← Tile.Construction.Passes.Fup.RouteTables.headBody_append]
  simp

/-- **Pass seam** (`PieceJoin.fupPass`): the last head tile of pass `pass` links to the first
tile of station column `0` of pass `pass+1`. -/
theorem fup_pass_seam (pass next : Fin 9) (step : next.val = pass.val + 1)
    (c : Fin (root.fupWord next).bits.length) (first : c.val = 0) :
    Seam (placed (.fupHead root pass)) (placed (.fupStation root next c)) := by
  intro a b ha hb
  rw [getLast?_head] at ha
  rw [station_head] at hb
  simp only [Option.some.injEq] at ha hb
  subst ha hb
  have hj : pass.val < 8 := by have := next.isLt; omega
  have hnext : next = pass + 1 := Fin.ext (by rw [Tile.Construction.Passes.Fup.Stage.succ_val pass
      hj, step])
  have hpar : root.fupParity next = !root.fupParity pass := by
    unfold Root.fupParity; rw [step, parAt_succ]
  have hcheck := Tile.Construction.Passes.Fup.HandoffCheck.handoff_check pass (root.fupParity pass)
      hj
  rw [← Tile.Construction.Passes.Fup.RouteTables.headBody_append, List.append_assoc] at hcheck
  have hl := sLink_phi (fupFrame_turn root pass)
    (check_last_link (Tile.Construction.Passes.Fup.RouteTables.headBody pass (root.fupParity pass))
        hcheck 0)
  convert hl using 1
  apply Prod.ext
  · show (root.fupFrame next).place _ = (root.fupFrame pass).place _
    rw [fupFrame_succ root pass next step]
    congr 1
    funext a
    fin_cases a <;> simp [rawAt, pos, Tile.Construction.Passes.Fup.PieceGenerated.pos, cellPos,
      Position.translate_apply, first,
      Tile.Construction.Passes.Fup.Seam.V, Tile.Construction.Passes.Fup.SeamTables.nextLU,
      Tile.Construction.Passes.Fup.PieceGenerated.Entry.cell]
  · show fupTile root.side _ = fupTile root.side _
    rw [hpar, hnext]
    rfl

theorem seam_congr {l l' m m' : List Move} (h : Seam l m) (hl : l'.getLast? = l.getLast?)
    (hm : m'.head? = m.head?) : Seam l' m' := by
  intro a b ha hb
  rw [hl] at ha; rw [hm] at hb
  exact h a b ha hb

theorem serial_append_of_seam {l m : List Move} (hl : Serial l) (hm : Serial m)
    (hs : Seam l m) : Serial (l ++ m) := by
  refine Tile.Construction.Intake.DeliveryLinks.Serial.append hl hm ?_
  intro h₁ h₂
  apply hs
  · rw [List.getLast?_eq_getElem?]; exact List.getElem?_eq_getElem _
  · cases m with
    | nil => simp at h₂
    | cons b t => rfl

theorem ne_nil_of_head? {l : List Move} {y : Move} (h : l.head? = some y) : l ≠ [] := by
  rintro rfl; simp at h

/-- Serial pieces with seams along `Fin (n+1)`. -/
theorem serial_flatMap_succ : ∀ (n : Nat) (g : Fin (n+1) → List Move),
    (∀ c, Serial (g c)) → (∀ c, g c ≠ []) → (∀ c : Fin n, Seam (g c.castSucc) (g c.succ)) →
    Serial ((List.finRange (n+1)).flatMap g) ∧
      ((List.finRange (n+1)).flatMap g).getLast? = (g (Fin.last n)).getLast?
  | 0, g, h1, _, _ => by
    simpa [List.finRange_succ] using h1 0
  | n + 1, g, h1, hne, h3 => by
    rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
    have ih := serial_flatMap_succ n (fun c => g c.succ) (fun c => h1 c.succ) (fun c => hne c.succ)
      (fun c => by
        have h := h3 c.succ
        have hc : c.succ.castSucc = c.castSucc.succ := Fin.ext (by simp)
        rw [hc] at h
        exact h)
    have hlast : (Fin.last n).succ = Fin.last (n+1) := Fin.ext (by simp)
    rw [hlast] at ih
    obtain ⟨y, hy⟩ : ∃ y, (g (1 : Fin (n+2))).head? = some y := by
      cases h : g (1 : Fin (n+2)) with
      | nil => exact absurd h (hne _)
      | cons y t => exact ⟨y, rfl⟩
    have hrest : ((List.finRange (n+1)).flatMap fun c => g c.succ).head? = some y := by
      rw [List.finRange_succ, List.flatMap_cons]
      exact head?_append_of hy
    refine ⟨serial_append_of_seam (h1 0) ih.1 ?_, ?_⟩
    · have h := h3 0
      have h0 : (0 : Fin (n+1)).castSucc = 0 := Fin.ext (by simp)
      have h1' : (0 : Fin (n+1)).succ = 1 := Fin.ext (by simp)
      rw [h0, h1'] at h
      exact seam_congr h rfl (hrest.trans hy.symm)
    · rw [List.getLast?_append, ih.2]
      cases hg : (g (Fin.last (n+1))).getLast? with
      | none =>
        exfalso
        exact hne _ (List.getLast?_eq_none_iff.mp hg)
      | some z => rfl

theorem fupPass_head (pass : Fin 9) :
    (fupPass root pass).head? =
      some (phi root.side (root.fupFrame pass) (rawAt 0
        ((-1 : ℤ), (1 : ℤ), (1 : ℤ), Tile.Construction.Passes.Fup.Tables.launchRow pass
            (root.fupParity pass)))) := by
  unfold fupPass
  rw [List.append_assoc, List.append_assoc]
  exact head?_append_of (stations_head root pass)

theorem station0_head (pass : Fin 9) (c : Fin (root.fupWord pass).bits.length) (first : c.val = 0) :
    (placed (.fupStation root pass c)).head? = (fupPass root pass).head? := by
  rw [fupPass_head, station_head, first, Nat.cast_zero, mul_zero, pos_zero]

theorem fupPass_getLast (pass : Fin 9) :
    (fupPass root pass).getLast? = (placed (.fupHead root pass)).getLast? := by
  unfold fupPass
  rw [List.getLast?_append, getLast?_head]
  rfl

/-- **Item D, the whole FUP part**: all nine passes, in order, form one serial chain. -/
theorem fup_trunk_serial :
    Serial ((List.finRange 9).flatMap (fupPass root)) := by
  refine (serial_flatMap_succ 8 (fupPass root) (fup_pass_serial root)
    (fun c => ne_nil_of_head? (fupPass_head root c)) ?_).1
  intro c
  have hL := fupWord_length_pos root c.succ
  refine seam_congr (fup_pass_seam root c.castSucc c.succ (by simp) ⟨0, hL⟩ rfl)
    (fupPass_getLast root _) ?_
  exact (station0_head root c.succ ⟨0, hL⟩ rfl).symm

end Root

end Tile.Construction.Passes.Fup.Links

open Tile.Construction.Passes.Fup.Links in
#print axioms check_link

open Tile.Construction.Passes.Fup.Links in
#print axioms sLink_phi

open Tile.Construction.Passes.Fup.Links in
#print axioms fup_pass_serial

open Tile.Construction.Passes.Fup.Links in
#print axioms fup_pass_seam

open Tile.Construction.Passes.Fup.Links in
#print axioms fup_trunk_serial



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

open Tile.Construction.Passes.Fup.Links (Ch PathTo Seam placed serial_cons_iff serial_of_path path_glue path_flatMap head?_flatMap head?_append_of serial_append_of_seam seam_congr ne_nil_of_head? phi rawAt RLink check_last_link pos_zero stationOrigin_pos shift_place ofsAt_shift)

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

open Tile.Construction.Passes.Fup.Links (Ch PathTo Seam placed serial_cons_iff serial_of_path path_glue path_flatMap head?_flatMap head?_append_of serial_append_of_seam seam_congr ne_nil_of_head? phi rawAt RLink check_last_link pos_zero stationOrigin_pos shift_place ofsAt_shift)

attribute [local irreducible] Tile.Construction.Passes.Fan.J.refFanS
    Tile.Construction.Passes.Fan.Route.headPoints
  Tile.Construction.Passes.Fan.StructuralCanonicalInventory.canonicalFanFamily
  Tile.Checker.FiniteSingletonTrace.canonicalIndex
  Tile.Construction.Passes.Fan.Route.segmentPiece
      Tile.Construction.Passes.Fan.LowerWestRoute.lowerWestRoute

open Tile.Construction.Passes.Fan.Spelling

open Tile.Construction.Labels.StringReplaceCertificate

open _root_.String String.Slice String.Slice.Pattern String.Slice.Pattern.Model

end Tile.Construction.Passes.Fan.Links.HeaderLabel

namespace Tile.Construction.Passes.Fan.Links

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos xm xp ym yp zm zp)

open Tile.Checker.FiniteSingletonTrace (PhysicalTile PhysicalMove RouteOK LocalStepOK SingletonRow translateMove indexedIncoming)

open Tile.Construction.Passes.Fan.Core (Label Parity Bay State)

open Tile.Construction.Intake.DeliveryLinks (Move SLink Serial)

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame StringMove stationOrigin)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root SourcePiece fanTile fupTile)

open Tile.Construction.Passes.Fup.Links (Ch PathTo Seam placed serial_cons_iff serial_of_path path_glue path_flatMap head?_flatMap head?_append_of serial_append_of_seam seam_congr ne_nil_of_head? phi rawAt RLink check_last_link pos_zero stationOrigin_pos shift_place ofsAt_shift)

attribute [local irreducible] Tile.Construction.Passes.Fan.J.refFanS
    Tile.Construction.Passes.Fan.Route.headPoints
  Tile.Construction.Passes.Fan.StructuralCanonicalInventory.canonicalFanFamily
  Tile.Checker.FiniteSingletonTrace.canonicalIndex
  Tile.Construction.Passes.Fan.Route.segmentPiece
      Tile.Construction.Passes.Fan.LowerWestRoute.lowerWestRoute

section Root

variable (root : Root)

theorem fanWord_length_pos : 0 < root.fanWord.bits.length := by
  simp [Root.fanWord, Root.rawPhaseWord]

theorem fanStation_placed (c : Fin root.fanWord.bits.length) :
    placed (.fanStation root c) =
      ((Tile.Construction.Passes.Fan.Station.stationPiece root.fanParity (root.fanStateAt c.val)
          (root.fanWord.bits[c.val]'c.isLt)).map (translateMove (pos (32 * (c.val : ℤ)) 0 0))).map
        (phiF root.side root.fanFrame) := by
  rw [← stationOrigin_pos (D := Tile.Construction.Passes.Fan.Driver.fanDriver root.fanParity) rfl
      c.isLt]
  simp only [placed, SourcePiece.moves, SourcePiece.frame, List.map_map]
  rfl

theorem fanStation_head (c : Fin root.fanWord.bits.length) :
    (placed (.fanStation root c)).head? =
      some (phiF root.side root.fanFrame (translateMove (pos (32 * (c.val : ℤ)) 0 0)
        (pos (-1) 1 1, Tile.Construction.Passes.Fan.StructuralReader.readerTile root.fanParity
            (root.fanStateAt c.val)
          false .lu))) := by
  rw [fanStation_placed, List.head?_map, List.head?_map]
  have h : (Tile.Construction.Passes.Fan.Station.stationPiece root.fanParity (root.fanStateAt c.val)
      (root.fanWord.bits[c.val]'c.isLt)).head? =
      some (pos (-1) 1 1, Tile.Construction.Passes.Fan.StructuralReader.readerTile root.fanParity
          (root.fanStateAt c.val)
        false .lu) :=
    Tile.Construction.Passes.Fan.Driver.template_head _ _ _
  rw [h]
  rfl

attribute [local irreducible] FCh

/-- The whole FUP+FAN trunk of a live root through the gate of `bay` is serial. -/
theorem fupFan_serial (live : root.fanFinalState = .done) (bay : Bay) :
    Serial ((List.finRange 9).flatMap (Tile.Construction.Passes.Fup.Links.fupPass root) ++
        fanTrunk root live bay) := by
  refine serial_append_of_seam (Tile.Construction.Passes.Fup.Links.fup_trunk_serial root)
      (fan_serial root live bay) ?_
  have hL := fanWord_length_pos root
  refine seam_congr (fup_fan_seam root 8 rfl ⟨0, hL⟩ rfl) ?_ ?_
  · rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_singleton,
      List.getLast?_append, Tile.Construction.Passes.Fup.Links.fupPass_getLast,
          Tile.Construction.Passes.Fup.Links.getLast?_head,
      Tile.Construction.Passes.Fup.Links.getLast?_head]
    rfl
  · rw [fanStation_head]
    unfold fanTrunk
    rw [List.append_assoc, List.append_assoc]
    exact head?_append_of (head?_flatMap hL _ (fanStation_head root ⟨0, hL⟩))

end Root

end Tile.Construction.Passes.Fan.Links

open Tile.Construction.Passes.Fan.Links in
#print axioms fan_serial

open Tile.Construction.Passes.Fan.Links in
#print axioms fup_fan_seam

open Tile.Construction.Passes.Fan.Links in
#print axioms fupFan_serial



end

-- source: Tile.Construction.Transport.TrunkTraces
section

set_option autoImplicit false

namespace Tile.Construction.Transport.TrunkTraces

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.PrefixEffect (OutputPath)

open Tile.Construction.Passes.Out.PrefixEffect (SameMachine lift lift_cons lift_nil lift_append bitsF_eq_lift pick_false)

open Tile.Construction.Select.TraceTable (Rec recTree keyT optsT TreeOK keyT_eq optsT_eq)

open Tile.Construction.Passes.Out.OutgoingSource (cbpData CbpColumn)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (CbpExit Root keyId SourcePiece PieceJoin)

section Generic

variable {σ : Type} [DecidableEq σ]

end Generic

open Tile.Construction.Align.Chain (sideTable phaseT)

section Columns

variable {side : Fin 4} {odd : Bool} {D : Data}

/-- The `cbpNext` join data: consecutive column traces continue each other. -/
theorem scanColumn_succ (hM : SameMachine (cbpData side odd) D) (start : Nat) (word : List Bool)
    (h : ScanRun D start word) (c d : Fin word.length) (hcd : d.val = c.val + 1) :
    (scanColumn hM start word h d).state = (scanColumn hM start word h c).row.t ∧
      (scanColumn hM start word h d).writtenPrefix =
        (scanColumn hM start word h c).writtenPrefix ++ [(scanColumn hM start word h
            c).row.bp] := by
  have hs := scan_take_succ (D := D) start word c
  simp only [scanColumn]
  rw [hcd, hs]
  exact ⟨rfl, rfl⟩

end Columns

section Root

variable (root : Root)

theorem phaseTrace_succ (phase : Fin (root.content.n + 1))
    (c d : Fin (root.phaseWord phase.val).bits.length) (hcd : d.val = c.val + 1) :
    (phaseTrace root phase d).state = (phaseTrace root phase c).row.t ∧
      (phaseTrace root phase d).writtenPrefix =
        (phaseTrace root phase c).writtenPrefix ++ [(phaseTrace root phase c).row.bp] :=
  scanColumn_succ _ _ _ _ c d hcd

end Root

end Tile.Construction.Transport.TrunkTraces



end

-- source: Tile.Construction.Passes.Cbp.Keys
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.Keys

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

open Tile.Construction.Platform.StaticContracts

open Tile.Construction.Select.Select (Data)

theorem installed_liveKeys (side : Fin 4) (odd : Bool) :
    (cbpData side odd).liveKeys = [0,1,2,3] := by
  fin_cases side <;> cases odd <;> rfl

end Tile.Construction.Passes.Cbp.Keys



end

-- source: Tile.Construction.Return.KeyedReturnLinks
section

set_option autoImplicit false

namespace Tile.Construction.Return.KeyedReturnLinks

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace (PhysicalMove PhysicalTile)

open Tile.Construction.Intake.DeliveryLinks

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame cbpData cbpStationOrigin StringMove)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (CbpExit Root keyId SourcePiece)

open Tile.Construction.Family.SelectKeyedRoute (Port Key Role)

open Tile.Construction.Transport.TrunkTraces (phaseTrace phaseExit)

/-- A good step of the reference system is a port step (its bonds are port equality). -/
theorem portStep_of_good {B : Finset (Position 3)} {pred : Position 3}
    {a b : PhysicalMove 3 Port}
    (h : Tile.Construction.Passes.Out.BtermLiftJ.GoodStep
      Tile.Construction.Passes.Out.BtermLiftJ.refSys B pred a b) : PortStep a b := by
  obtain ⟨out, h1, h2, -⟩ := h
  have hm : b.2 ∈ incomingTiles Tile.Construction.Passes.Out.BtermLiftJ.refSys a.2 out := by
    rw [h2]; exact Finset.mem_singleton_self _
  rw [mem_incomingTiles] at hm
  obtain ⟨p, hb, ha, -⟩ :=
    (GluePhysics.bond_pos_iff Tile.Construction.Passes.Out.BtermLiftJ.refPh _ _).mp hm.2
  exact ⟨out, p, h1, ha, hb⟩

theorem portChain_of_good {B : Finset (Position 3)} :
    ∀ (pred : Position 3) (l : List (PhysicalMove 3 Port)),
      Tile.Construction.Passes.Out.BtermLiftJ.GoodRoute
        Tile.Construction.Passes.Out.BtermLiftJ.refSys B pred l → PortChain l
  | _, [], _ => fun _ h => absurd h (by simp)
  | _, [_], _ => fun _ h => absurd h (by simp)
  | _, a :: b :: rest, ⟨hs, hr⟩ => by
    intro i h
    cases i with
    | zero => exact portStep_of_good hs
    | succ i =>
      have := portChain_of_good a.1 (b :: rest) hr i
        (by simp only [List.length_cons] at h ⊢; omega)
      simpa using this

theorem PortChain.last {l : List (PhysicalMove 3 Port)} {x : PhysicalMove 3 Port}
    (h : PortChain (l ++ [x])) (i : Nat) (hi : i + 1 = l.length) :
    PortStep (l[i]'(by omega)) x := by
  have := h i (by rw [List.length_append, List.length_singleton]; omega)
  rw [List.getElem_append_left (by omega)] at this
  have hx : (l ++ [x])[i + 1]'(by rw [List.length_append, List.length_singleton]; omega) = x := by
    rw [List.getElem_append_right (by omega)]
    simp [hi]
  rw [hx] at this
  exact this

/-- The keyed return with its LU is a port chain. -/
theorem route_chain (m : Nat) : PortChain (Tile.Construction.Passes.Out.BtermLiftJ.routeM m) :=
  portChain_of_good _ _ (Tile.Construction.Passes.Out.BtermLiftJ.good_route m)

/-- The first body cell is the tail cell `(0,2,1)` of the last station. -/
theorem bodyM_cons (m : Nat) : ∃ C, Tile.Construction.Passes.Out.BtermLiftJ.bodyM m =
    Tile.Construction.Passes.Out.BtermLiftJ.toMove (Tile.Construction.Passes.Out.BtermLiftJ.sh
        (m + 1))
      ((0, 2, 1), .role (.tailRest 0)) :: C :=
  ⟨_, by
    rw [Tile.Construction.Passes.Out.BtermLiftJ.bodyM,
        Tile.Construction.Passes.Out.BtermLiftJ.tailPiece_cons]
    rfl⟩

/-- **The last body cell launches the LU**: its `+z` face is `launch`, toward `(-1,18,1)`. -/
theorem body_last (m : Nat) (i : Nat) (hi : i + 1 =
    (Tile.Construction.Passes.Out.BtermLiftJ.bodyM m).length) :
    nbr ((Tile.Construction.Passes.Out.BtermLiftJ.bodyM m)[i]'(by omega)).1
        Tile.Construction.Family.SelectKeyedRoute.zp =
      Tile.Construction.Passes.Out.BtermLiftJ.P ((0, 18, 1) +
          Tile.Construction.Passes.Out.BtermLiftJ.sh 0) ∧
    ((Tile.Construction.Passes.Out.BtermLiftJ.bodyM m)[i]'(by omega)).2
        Tile.Construction.Family.SelectKeyedRoute.zp = some Port.launch := by
  have hr := route_chain m
  rw [Tile.Construction.Passes.Out.BtermLiftJ.routeM_eq] at hr
  obtain ⟨out, p, h1, h2, h3⟩ := hr.last i hi
  have h3' : Tile.Construction.Passes.Out.BtermLiftJ.luTile out.opposite = some p := h3
  unfold Tile.Construction.Passes.Out.BtermLiftJ.luTile at h3'
  split_ifs at h3' with hd
  have hout : out = Tile.Construction.Family.SelectKeyedRoute.zp := by
    rw [← Direction.opposite_opposite out, hd]; rfl
  subst hout
  refine ⟨h1, ?_⟩
  rw [h2, ← Option.some.inj h3']

/-- **Frame transport of a port chain**: a port chain renamed by `g`, framed by the frozen frame
`T` of the placing frame, is a serial chain. -/
theorem serial_of_chain (f : NativeFrame) (T : Fin 4) (hT : f.turn = T) (g : Port → String)
    (l : List (PhysicalMove 3 Port)) (h : PortChain l) :
    Serial (l.map fun m => (f.place m.1, Tile.Construction.Frames.Frozen.tile T
                            (GlueLift.liftTile g m.2))) := by
  intro i hi
  simp only [List.length_map] at hi
  simp only [List.getElem_map]
  obtain ⟨out, p, h1, h2, h3⟩ := h i hi
  subst hT
  refine frame_sLink f _ _ _ _ out.opposite ?_ (g p) ?_ ?_
  · rw [← h1]; exact nbr_nbr_opposite _ _
  · rw [GlueLift.liftTile_apply, h3]; rfl
  · rw [Direction.opposite_opposite, GlueLift.liftTile_apply, h2]; rfl

theorem placed_returnMoves {word : Tile.Construction.Passes.Out.OutgoingSource.WordVersion}
    {side : Fin 4} {odd : Bool} {start : Nat} (exit : CbpExit word side odd start)
        (f : NativeFrame) :
    placed f exit.returnMoves = (Tile.Construction.Passes.Out.BtermLiftJ.bodyM
        (word.bits.length - 1)).map
      fun m => (f.place m.1, Tile.Construction.Frames.Frozen.tile
                  (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
        (GlueLift.liftTile (Tile.Construction.Family.SelectKeyedRoute.spell side odd exit.key)
            m.2)) := by
  simp only [placed, Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit.returnMoves,
    List.map_map]
  rfl

/-- **(1) The placed keyed return is a serial chain.** -/
theorem return_serial {word : Tile.Construction.Passes.Out.OutgoingSource.WordVersion}
    {side : Fin 4} {odd : Bool} {start : Nat} (exit : CbpExit word side odd start) (f : NativeFrame)
    (hT : f.turn = Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side) :
        Serial (placed f exit.returnMoves) := by
  rw [placed_returnMoves]
  exact serial_of_chain f _ hT _ _ (body_chain _)

section Spell

open Tile.Construction.Native.CommonSelectSourceDecoder (StateName)

theorem nativeSpell_zero (odd : Bool) (c : Nat) (b : Bool) (T : String)
    (h : (if odd then Tile.Construction.Family.SelectSpelling.oddTemplates
      else Tile.Construction.Family.SelectSpelling.evenTemplates)[c]? = some (0, b, T)) :
    Tile.Construction.Family.SelectSpelling.nativeSpell? odd (c, []) = some T := by
  unfold Tile.Construction.Family.SelectSpelling.nativeSpell?
  dsimp only
  rw [h]
  rfl

theorem stationNames_al : Tile.Construction.Family.SelectSpelling.stationNames[0]? =
    some "H.al" := by
  simp only [Tile.Construction.Family.SelectSpelling.stationNames, Array.getElem?_map]
  change ((#[StateName.al, StateName.out, StateName.pa, StateName.sel, StateName.q 0] ++
    Tile.Construction.Family.SelectSpelling.stationPositiveQOrder.map
        (fun k => StateName.q (k + 1)))[0]?).map
      StateName.text = _
  rw [Array.getElem?_append_left (by simp)]
  rfl

theorem stationNames_pa : Tile.Construction.Family.SelectSpelling.stationNames[2]? =
    some "H.pa" := by
  simp only [Tile.Construction.Family.SelectSpelling.stationNames, Array.getElem?_map]
  change ((#[StateName.al, StateName.out, StateName.pa, StateName.sel, StateName.q 0] ++
    Tile.Construction.Family.SelectSpelling.stationPositiveQOrder.map
        (fun k => StateName.q (k + 1)))[2]?).map
      StateName.text = _
  rw [Array.getElem?_append_left (by simp)]
  rfl

/-- A station-name lookup that succeeds is in range. -/
theorem stationName_at {n : Nat} {x : String}
    (h : Tile.Construction.Family.SelectSpelling.stationNames[n]? = some x) :
    ∃ hn : n < Tile.Construction.Family.SelectSpelling.stationNames.size,
      Tile.Construction.Family.SelectSpelling.stationNames[n]'hn = x := by
  have hn : n < Tile.Construction.Family.SelectSpelling.stationNames.size := by
    by_contra hc
    rw [Array.getElem?_eq_none (Nat.le_of_not_gt hc)] at h
    cases h
  refine ⟨hn, ?_⟩
  rw [Array.getElem?_eq_getElem hn] at h
  exact Option.some.inj h

/-- The key-head classes `keyId key` of the exporter's template table: arity zero, the side-`0` prefix
and the structural text (one lookup per parity and key). -/
theorem tail_template (odd : Bool) (key : Key) :
    (if odd then Tile.Construction.Family.SelectSpelling.oddTemplates
      else Tile.Construction.Family.SelectSpelling.evenTemplates)[keyId key]? =
      some (0, false, "c43-r1-BF0" ++ tailText odd key) := by
  cases odd <;> cases key <;> decide +kernel

/-- The side-free string facts of the text: nonempty, no `B`, no `FUP0` inside. -/
theorem tailText_ok (odd : Bool) (key : Key) :
    0 < (tailText odd key).utf8ByteSize ∧
      Tile.Construction.Select.StoreSpelling.NoByte 66 (tailText odd key) ∧
      Tile.Construction.Select.SpellInj.NoOcc (tailText odd key) "FUP0" := by
  cases odd <;> cases key <;> decide +kernel

/-- **The key heads' `+z` labels** are the keyed returns' spelled `tailEdge 0`. -/
theorem spell_head (side : Fin 4) (odd : Bool) (key : Key) :
    Tile.Construction.Family.SelectSpelling.spell side (odd, (keyId key, [])) =
      Tile.Construction.Family.SelectKeyedRoute.spell side odd key (.tailEdge 0) := by
  have htoString : ∀ s : String, toString s = s := fun _ => rfl
  obtain ⟨h0, hB, hF⟩ := tailText_ok odd key
  change Tile.Construction.Family.SelectSpelling.sideSpell side
    ((Tile.Construction.Family.SelectSpelling.nativeSpell? odd (keyId key, [])).getD _) = _
  rw [nativeSpell_zero odd (keyId key) false _ (tail_template odd key), Option.getD_some,
    Tile.Construction.Select.SpellInj.side_tail side _ h0 hB hF]
  unfold Tile.Construction.Family.SelectKeyedRoute.spell
  simp only [htoString]
  rw [← show ("c43-r1-" : String) ++ "BF" = "c43-r1-BF" by decide]
  unfold tailText
  repeat rw [String.append_assoc]

/-- The LU launch class `5` of the exporter's template table: arity one, the side-`0` prefix,
the structural head, the placeholder and `,3]]]` (one lookup per parity). -/
theorem launch_template (p : Bool) :
    (if p then Tile.Construction.Family.SelectSpelling.oddTemplates else
                Tile.Construction.Family.SelectSpelling.evenTemplates)[5]? =
      some (1, false, ("c43-r1-BF0" ++ launchHead p) ++ ("{0}" ++ ",3]]]")) := by
  cases p <;> decide +kernel

/-- The side-free string facts of the launch head: no `{`, `B`, `F`; nonempty. -/
theorem launchHead_ok (p : Bool) :
    Tile.Construction.Select.StoreSpelling.NoB (launchHead p) ∧
      0 < (launchHead p).utf8ByteSize := by
  cases p <;> decide +kernel

/-- The class-`5` label of parity `p` at station `s`, spelled, for every side. -/
theorem launch_spelled (side : Fin 4) (p : Bool) (s : Nat)
    (hs : s < Tile.Construction.Family.SelectSpelling.stationNames.size) :
    Tile.Construction.Family.SelectSpelling.spell side (p, (5, [s])) =
      "c43-r1-" ++ (("BF" ++ toString side.val) ++
        (launchHead p ++ (Tile.Construction.Family.SelectSpelling.stationNames[s] ++
            ",3]]]"))) := by
  unfold Tile.Construction.Family.SelectSpelling.spell
  rw [Tile.Construction.Select.StoreSpelling.nativeSpell_one_station p 5 s _ (launch_template p) hs,
    Option.getD_some]
  exact Tile.Construction.Select.StoreSpelling.spell_one_exact side (launchHead p) ",3]]]" _
    (launchHead_ok p).1 (by decide) (Tile.Construction.Select.StoreSpelling.stationName_noB s hs)
    (launchHead_ok p).2 (by decide)

/-- **The ALIGN/PACE launch labels**: the `-z` label `(5, [s])` of the LU of parity `p` at the
ALIGN (`s = 0`) / PACE (`s = 2`) start state is the launch of a return of parity `!p`. -/
theorem spell_launch (side : Fin 4) (p : Bool) :
    Tile.Construction.Family.SelectSpelling.spell side (p, (5, [0])) =
        Tile.Construction.Family.SelectKeyedRoute.launchSpell side (!p) .align ∧
      Tile.Construction.Family.SelectSpelling.spell side (p, (5, [2])) =
        Tile.Construction.Family.SelectKeyedRoute.launchSpell side (!p) .pace := by
  have htoString : ∀ s : String, toString s = s := fun _ => rfl
  obtain ⟨h0, hal⟩ := stationName_at stationNames_al
  obtain ⟨h2, hpa⟩ := stationName_at stationNames_pa
  rw [launch_spelled side p 0 h0, launch_spelled side p 2 h2, hal, hpa]
  unfold Tile.Construction.Family.SelectKeyedRoute.launchSpell
  simp only [htoString, Bool.not_not]
  unfold launchHead
  constructor <;> repeat rw [String.append_assoc]

end Spell

/-- The key head's `+z` face is `(key, [])`. -/
theorem head_face (side : Fin 4) (odd : Bool) (key : Key) :
    (cbpData side odd).head (keyId key) Tile.Construction.Family.SelectKeyedRoute.zp =
      some (keyId key, []) := by
  fin_cases side <;> cases odd <;> cases key <;> decide +kernel

/-- The key head's `+z` face is the spelled `tailEdge 0` of the keyed return of that key. -/
theorem head_zp (side : Fin 4) (odd : Bool) (key : Key) :
    ((cbpData side odd).head (keyId key) Tile.Construction.Family.SelectKeyedRoute.zp).map
        (fun l => Tile.Construction.Family.SelectSpelling.spell side (odd, l)) =
      some (Tile.Construction.Family.SelectKeyedRoute.spell side odd key (.tailEdge 0)) := by
  rw [head_face, Option.map_some, spell_head]

/-- The first tail cell receives `tailEdge 0` on `-z`. -/
theorem tail0_zm :
    Tile.Construction.Passes.Out.BtermLiftJ.tileOf (.role (.tailRest 0))
      Tile.Construction.Family.SelectKeyedRoute.zm = some (.tailEdge 0) := by decide

/-- The LU's `-z` face is the launch class at the source state. -/
theorem lu_face (side : Fin 4) (odd : Bool) :
    (cbpData side odd).luKind.face Tile.Construction.Family.SelectKeyedRoute.zm =
      some ((cbpData side odd).launchClass, [Tile.Construction.Select.Select.Sel.s]) := by
  fin_cases side <;> cases odd <;> decide +kernel

theorem launch_data (side : Fin 4) (odd : Bool) :
    (cbpData side odd).launchClass = 5 ∧
      (Tile.Construction.Align.Chain.sideTable side odd).alignStart = 0 ∧
      (Tile.Construction.Align.Chain.sideTable side odd).paceStart = 2 := by
  fin_cases side <;> cases odd <;> exact ⟨rfl, rfl, rfl⟩

/-- The ALIGN launch of a return of parity `odd` is the `-z` label of the opposite-parity LU at
the ALIGN start state. -/
theorem launch_align (side : Fin 4) (odd : Bool) :
    Tile.Construction.Family.SelectSpelling.spell side (!odd, ((cbpData side (!odd)).launchClass,
        [(Tile.Construction.Align.Chain.sideTable side (!odd)).alignStart])) =
      Tile.Construction.Family.SelectKeyedRoute.launchSpell side odd .align := by
  obtain ⟨h1, h2, -⟩ := launch_data side (!odd)
  rw [h1, h2, (spell_launch side (!odd)).1, Bool.not_not]

/-- The PACE launch, at the PACE start state. -/
theorem launch_pace (side : Fin 4) (odd : Bool) :
    Tile.Construction.Family.SelectSpelling.spell side (!odd, ((cbpData side (!odd)).launchClass,
        [(Tile.Construction.Align.Chain.sideTable side (!odd)).paceStart])) =
      Tile.Construction.Family.SelectKeyedRoute.launchSpell side odd .pace := by
  obtain ⟨h1, -, h3⟩ := launch_data side (!odd)
  rw [h1, h3, (spell_launch side (!odd)).2, Bool.not_not]

theorem cbp_origin (side : Fin 4) (odd : Bool) (n : Nat) :
    (cbpData side odd).driver.origin n = Tile.Checker.TreeStock.pos (-32 * (n : Int)) 0 0 := by
  induction n with
  | zero =>
    change (0 : Position 3) = Tile.Checker.TreeStock.pos (-32 * (0 : Int)) 0 0
    funext axis
    fin_cases axis <;> simp [Tile.Checker.TreeStock.pos]
  | succ n ih =>
    change Position.translate (Tile.Construction.Select.Select.pos (-32) 0 0)
      ((cbpData side odd).driver.origin n) = _
    rw [ih]
    funext axis
    fin_cases axis <;>
      simp [Position.translate, Tile.Checker.TreeStock.pos,
          Tile.Construction.Select.Select.pos] <;> omega

theorem origin_val (side : Fin 4) (odd : Bool) (len c : Nat) (hc : c < len) :
    cbpStationOrigin side odd len c = Tile.Checker.TreeStock.pos (32 * (c : Int)) 0 0 := by
  simp only [cbpStationOrigin, cbp_origin]
  funext axis
  fin_cases axis <;> simp [Position.translate, Tile.Checker.TreeStock.pos] <;> omega

theorem origin_zero (side : Fin 4) (odd : Bool) (len : Nat) :
    cbpStationOrigin side odd len 0 = 0 := by
  simp only [cbpStationOrigin, Nat.sub_zero]
  funext axis
  simp [Position.translate]

theorem shift_place (f : NativeFrame) (v u : Position 3) :
    (f.shift v).place u = f.place (v + u) := by
  unfold NativeFrame.shift NativeFrame.place
  rw [QuarterTurn.rotatePosition_add]
  simp only [Position.translate]
  abel

theorem getElem_zero_of_eq {α : Type} {l : List α} {y : α} {rest : List α} (h : l = y :: rest)
    (hl : 0 < l.length) : l[0]'hl = y := by
  subst h; rfl

theorem getElem_map_eq {α β : Type} {l' : List β} {l : List α} {g : α → β} (e : l' = l.map g)
    (i : Nat) (h : i < l'.length) :
    l'[i]'h = g (l[i]'(by subst e; simpa using h)) := by
  subst e; simp

/-- **(2) Head seam**: the extra tile (the key head at `(31,2,0)` of the last column) links the
first return cell `(0,2,1) + sh L` on its `+z` face. -/
theorem head_link {word : Tile.Construction.Passes.Out.OutgoingSource.WordVersion}
    {side : Fin 4} {odd : Bool} {start : Nat} (exit : CbpExit word side odd start) (f : NativeFrame)
    (hT : f.turn = Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side) :
    SLink (f.place (Position.translate (cbpStationOrigin side odd word.bits.length exit.column.val)
          (Tile.Checker.TreeStock.pos 31 2 0)),
        Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
          (GlueLift.liftTile (fun l => Tile.Construction.Family.SelectSpelling.spell side (odd, l))
            ((cbpData side odd).head ((cbpData side odd).keyOf exit.trace.row.t))))
      (f.place (Tile.Construction.Passes.Out.BtermLiftJ.P
          ((0, 2, 1) + Tile.Construction.Passes.Out.BtermLiftJ.sh (word.bits.length - 1 + 1))),
        Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
          (GlueLift.liftTile (Tile.Construction.Family.SelectKeyedRoute.spell side odd exit.key)
            (Tile.Construction.Passes.Out.BtermLiftJ.tileOf (.role (.tailRest 0))))) := by
  rw [← hT]
  refine frame_sLink f _ _ _ _ Tile.Construction.Family.SelectKeyedRoute.zm ?_
    (Tile.Construction.Family.SelectKeyedRoute.spell side odd exit.key (.tailEdge 0)) ?_ ?_
  · have hf := exit.final
    rw [origin_val side odd _ _ exit.column.isLt]
    show nbr (Tile.Construction.Passes.Out.BtermLiftJ.P _)
        Tile.Construction.Family.SelectKeyedRoute.zm = _
    rw [Tile.Construction.Passes.Out.BtermLiftJ.nbr_P]
    funext axis
    fin_cases axis <;>
      simp [Tile.Construction.Passes.Out.BtermLiftJ.P, Tile.Construction.Passes.Out.BtermLiftJ.mv,
        Tile.Construction.Passes.Out.BtermLiftJ.dv, Tile.Construction.Passes.Out.BtermLiftJ.sh,
        Position.translate, Tile.Checker.TreeStock.pos] <;> omega
  · rw [GlueLift.liftTile_apply, tail0_zm]; rfl
  · show ((cbpData side odd).head ((cbpData side odd).keyOf exit.trace.row.t)
      Tile.Construction.Family.SelectKeyedRoute.zp).map _ = _
    rw [exit.live]
    exact head_zp side odd exit.key

/-- **(1)+(2) The extra tile followed by the placed keyed return is a serial chain.** -/
theorem extra_return_serial {word : Tile.Construction.Passes.Out.OutgoingSource.WordVersion}
    {side : Fin 4} {odd : Bool} {start : Nat} (exit : CbpExit word side odd start) (f : NativeFrame)
    (hT : f.turn = Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side) :
    Serial (placed f (exit.extraMoves ++ exit.returnMoves)) := by
  have hsplit : placed f (exit.extraMoves ++ exit.returnMoves) =
      placed f exit.extraMoves ++ placed f exit.returnMoves := List.map_append ..
  rw [hsplit]
  refine Serial.append (serial_singleton _) (return_serial exit f hT) ?_
  intro _ h2
  obtain ⟨C, hC⟩ := bodyM_cons (word.bits.length - 1)
  have hl : placed f exit.returnMoves =
      (f.place (Tile.Construction.Passes.Out.BtermLiftJ.P
          ((0, 2, 1) + Tile.Construction.Passes.Out.BtermLiftJ.sh (word.bits.length - 1 + 1))),
        Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
          (GlueLift.liftTile (Tile.Construction.Family.SelectKeyedRoute.spell side odd exit.key)
            (Tile.Construction.Passes.Out.BtermLiftJ.tileOf (.role (.tailRest 0))))) ::
        C.map fun m => (f.place m.1, Tile.Construction.Frames.Frozen.tile
                        (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
          (GlueLift.liftTile (Tile.Construction.Family.SelectKeyedRoute.spell side odd exit.key)
              m.2)) := by
    rw [placed_returnMoves, hC]; rfl
  rw [getElem_zero_of_eq hl]
  exact head_link exit f hT

/-- **The last return cell launches**: for any tile `tb` whose `-z` face is the spelled launch,
the last placed return cell links `tb` at `(-1,18,1)` of the return frame. -/
theorem return_launch {word : Tile.Construction.Passes.Out.OutgoingSource.WordVersion}
    {side : Fin 4} {odd : Bool} {start : Nat} (exit : CbpExit word side odd start) (f : NativeFrame)
    (hT : f.turn = Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
        (tb : PhysicalTile 3 String)
    (htb : tb Tile.Construction.Family.SelectKeyedRoute.zm =
      some (Tile.Construction.Family.SelectKeyedRoute.launchSpell side odd exit.key))
    (i : Nat) (hi : i + 1 = (placed f exit.returnMoves).length) :
    SLink ((placed f exit.returnMoves)[i]'(by omega))
      (f.place (Tile.Construction.Passes.Out.BtermLiftJ.P
          ((0, 18, 1) + Tile.Construction.Passes.Out.BtermLiftJ.sh 0)),
        Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
            tb) := by
  have hlen : (placed f exit.returnMoves).length =
      (Tile.Construction.Passes.Out.BtermLiftJ.bodyM (word.bits.length - 1)).length := by
    rw [placed_returnMoves, List.length_map]
  rw [getElem_map_eq (placed_returnMoves exit f) i]
  obtain ⟨h1, h2⟩ := body_last (word.bits.length - 1) i (by omega)
  have := frame_sLink f
    ((Tile.Construction.Passes.Out.BtermLiftJ.bodyM (word.bits.length - 1))[i]'(by omega)).1
    (Tile.Construction.Passes.Out.BtermLiftJ.P ((0, 18, 1) +
        Tile.Construction.Passes.Out.BtermLiftJ.sh 0))
    (GlueLift.liftTile (Tile.Construction.Family.SelectKeyedRoute.spell side odd exit.key)
      ((Tile.Construction.Passes.Out.BtermLiftJ.bodyM (word.bits.length - 1))[i]'(by omega)).2) tb
    Tile.Construction.Family.SelectKeyedRoute.zm
    (by rw [← h1]; exact nbr_nbr_opposite _ Tile.Construction.Family.SelectKeyedRoute.zp)
    (Tile.Construction.Family.SelectKeyedRoute.launchSpell side odd exit.key) htb
    (show (GlueLift.liftTile (Tile.Construction.Family.SelectKeyedRoute.spell side odd exit.key)
      ((Tile.Construction.Passes.Out.BtermLiftJ.bodyM (word.bits.length - 1))[i]'(by omega)).2)
        Tile.Construction.Family.SelectKeyedRoute.zp = _ by rw [GlueLift.liftTile_apply, h2]; rfl)
  rw [hT] at this
  exact this

/-- The next phase's start-state label is the launch of this phase's key. -/
theorem next_launch_label (root : Root) (phase next : Fin (root.content.n + 1))
    (hstep : next.val = phase.val + 1) :
    Tile.Construction.Family.SelectSpelling.spell root.side (root.phaseParity next.val,
        ((cbpData root.side (root.phaseParity next.val)).launchClass, [root.phaseStart next.val])) =
      Tile.Construction.Family.SelectKeyedRoute.launchSpell root.side (root.phaseParity phase.val)
        (root.phaseKey phase.val) := by
  have hn : phase.val + 1 ≤ root.content.n := by have := next.isLt; omega
  rw [hstep]
  have hpar : root.phaseParity (phase.val + 1) = !root.phaseParity phase.val := rfl
  have hT : Tile.Construction.Align.Chain.phaseT root.side root.parity (phase.val + 1) =
      Tile.Construction.Align.Chain.sideTable root.side (!root.phaseParity phase.val) := rfl
  simp only [Root.phaseStart, Root.phaseKey, Tile.Construction.Select.Select.BFTable.phaseStart,
    hT, hpar]
  split_ifs <;>
    first
    | exact launch_align root.side (root.phaseParity phase.val)
    | exact launch_pace root.side (root.phaseParity phase.val)
    | omega

/-- **(3) Phase seam**: the last cell of the keyed return of phase `phase` links the LU
`(-1,1,1)` of column `0` of phase `phase + 1` (frame shifted `(0,17,0)`, parity flipped). -/
theorem phase_seam (root : Root) (phase next : Fin (root.content.n + 1))
    (hstep : next.val = phase.val + 1)
    (c : Fin (root.phaseWord next.val).bits.length) (hc : c.val = 0) (i : Nat)
    (hi : i + 1 = (placed (root.phaseFrame phase.val)
      (SourcePiece.cbpReturn root phase (phaseExit root phase) rfl).moves).length)
    (h0 : 0 < (placed (root.phaseFrame next.val)
      (SourcePiece.cbpStation root next c (phaseTrace root next c)).moves).length) :
    SLink ((placed (root.phaseFrame phase.val)
        (SourcePiece.cbpReturn root phase (phaseExit root phase) rfl).moves)[i]'(by omega))
      ((placed (root.phaseFrame next.val)
        (SourcePiece.cbpStation root next c (phaseTrace root next c)).moves)[0]'h0) := by
  obtain ⟨rest, hslots⟩ := List.head?_eq_some_iff.mp (slots_head root.side
    (root.phaseParity next.val) (phaseTrace root next c).row.b (phaseTrace root next c).row.bp)
  obtain ⟨tl, hl⟩ : ∃ tl, placed (root.phaseFrame next.val)
      (SourcePiece.cbpStation root next c (phaseTrace root next c)).moves =
      ((root.phaseFrame next.val).place (Position.translate
          (cbpStationOrigin root.side (root.phaseParity next.val)
              (root.phaseWord next.val).bits.length
            c.val) (Tile.Construction.Select.Select.pos (-1) 1 1)),
        Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
            root.side)
          (GlueLift.liftTile (fun l => Tile.Construction.Family.SelectSpelling.spell root.side
            (root.phaseParity next.val, l))
            ((cbpData root.side (root.phaseParity next.val)).tile
              (cbpData root.side (root.phaseParity next.val)).luKind
                  (phaseTrace root next c).row))) ::
        tl := by
    refine ⟨?_, ?_⟩
    rotate_left
    show List.map _ (List.map _ _) = _
    rw [hslots]
    rfl
  rw [getElem_zero_of_eq hl]
  have hpos : (root.phaseFrame next.val).place (Position.translate
      (cbpStationOrigin root.side (root.phaseParity next.val) (root.phaseWord next.val).bits.length
        c.val) (Tile.Construction.Select.Select.pos (-1) 1 1)) =
      (root.phaseFrame phase.val).place (Tile.Construction.Passes.Out.BtermLiftJ.P
        ((0, 18, 1) + Tile.Construction.Passes.Out.BtermLiftJ.sh 0)) := by
    rw [hc, origin_zero]
    simp only [Root.phaseFrame, shift_place]
    congr 1
    funext axis
    fin_cases axis <;>
      simp [Tile.Construction.Passes.Out.BtermLiftJ.P, Tile.Construction.Passes.Out.BtermLiftJ.sh,
        Position.translate, Tile.Checker.TreeStock.pos, Tile.Construction.Select.Select.pos,
            hstep] <;> omega
  rw [hpos]
  refine return_launch (phaseExit root phase) (root.phaseFrame phase.val) root.frame_eq _ ?_ i hi
  have hs : (phaseTrace root next c).row.s = root.phaseStart next.val := by
    rw [(phaseTrace root next c).source_eq]
    simp only [phaseTrace, Tile.Construction.Transport.TrunkTraces.scanColumn, hc, List.take_zero]
    rfl
  rw [GlueLift.liftTile_apply, Tile.Construction.Select.Select.Data.tile_apply, lu_face]
  show some (Tile.Construction.Family.SelectSpelling.spell root.side (root.phaseParity next.val,
      ((cbpData root.side (root.phaseParity next.val)).launchClass,
        [(phaseTrace root next c).row.s]))) = _
  rw [hs, next_launch_label root phase next hstep]
  rfl

end Tile.Construction.Return.KeyedReturnLinks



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

end

end Tile.Construction.Tower.PredCell



end

-- source: Tile.Construction.Passes.Cbp.StationLinks
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.StationLinks

open Tile.ATAM Tile.Geometry

open Tile.Construction.Select.Select

open Tile.Construction.Intake.DeliveryLinks

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame cbpData cbpStationOrigin)

theorem dir_cases (q : Direction 3) :
    q = xm ∨ q = xp ∨ q = ym ∨ q = yp ∨ q = zm ∨ q = zp := by
  revert q; decide

theorem face_xp (κ : Kind) : κ.face xp = κ.fxp := rfl

theorem face_zp (κ : Kind) : κ.face zp = κ.fzp := rfl

theorem saKind_face (κ : Kind) (q : Direction 3) (h1 : q ≠ xm) (h2 : q ≠ zp) :
    (Tile.Construction.Passes.Cbp.Elbow.saKind κ).face q = κ.face q := by
  rcases dir_cases q with rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl h1
  · rfl
  · rfl
  · rfl
  · rfl
  · exact absurd rfl h2

theorem sbKind_face (κ2 κb : Kind) (q : Direction 3) (h1 : q ≠ zm) (h2 : q ≠ xp) :
    (Tile.Construction.Passes.Cbp.Elbow.sbKind κ2 κb).face q = κb.face q := by
  rcases dir_cases q with rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · exact absurd rfl h2
  · rfl
  · rfl
  · exact absurd rfl h1
  · rfl

theorem nbr_xm (p : Position 3) : nbr p xm = p + pos (-1) 0 0 := by
  funext i; fin_cases i <;>
    simp [nbr, Position.translate, Direction.step, xm, pos, AxisSign.coefficient, Pi.single_apply,
      add_comm]

theorem nbr_zp (p : Position 3) : nbr p zp = p + pos 0 0 1 := by
  funext i; fin_cases i <;>
    simp [nbr, Position.translate, Direction.step, zp, pos, AxisSign.coefficient, Pi.single_apply,
      add_comm]

theorem nbr_zm (p : Position 3) : nbr p zm = p + pos 0 0 (-1) := by
  funext i; fin_cases i <;>
    simp [nbr, Position.translate, Direction.step, zm, pos, AxisSign.coefficient, Pi.single_apply,
      add_comm]

theorem step_zm : zm.step = pos 0 0 (-1) := by
  funext i; fin_cases i <;> simp [Direction.step, zm, pos, AxisSign.coefficient, Pi.single_apply]

theorem step_ym : ym.step = pos 0 (-1) 0 := by
  funext i; fin_cases i <;> simp [Direction.step, ym, pos, AxisSign.coefficient, Pi.single_apply]

theorem pos_add (a b c d e g : ℤ) : pos a b c + pos d e g = pos (a + d) (b + e) (c + g) := by
  funext i; fin_cases i <;> rfl

theorem pos_ext {a b c a' b' c' : ℤ} (ha : a = a') (hb : b = b') (hc : c = c') :
    pos a b c = pos a' b' c' := by
  subst ha hb hc; rfl

theorem tpos (a b c : ℤ) : Tile.Checker.TreeStock.pos a b c = pos a b c := rfl

theorem kchain_get : ∀ (l : List Slot), KChain l →
    ∀ (i : Nat) (h : i + 1 < l.length), KLink (l[i]'(by omega)) (l[i + 1]'h)
  | [], _, _, h => absurd h (by simp)
  | [_], _, _, h => absurd h (by simp)
  | x :: y :: rest, hc, i, h => by
    have hc' : KLink x y ∧ KChain (y :: rest) := hc
    cases i with
    | zero => exact hc'.1
    | succ i =>
      simp only [List.getElem_cons_succ]
      exact kchain_get (y :: rest) hc'.2 i (by simp only [List.length_cons] at h ⊢; omega)

theorem uniqueB_face (D : Data) {o : Direction 3} {κ κ' : Kind} (h : D.uniqueB o κ κ' = true) :
    ∃ F, κ.face o = some F ∧ κ'.face o.opposite = some F := by
  unfold Data.uniqueB at h
  cases hf : κ.face o with
  | none => simp [hf] at h
  | some F =>
    obtain ⟨c, A⟩ := F
    simp only [hf, Bool.and_eq_true] at h
    exact ⟨(c, A), rfl, of_decide_eq_true h.1.1.1.2⟩

theorem uniqueRowB_face (D : Data) {b bp : Bool} {o : Direction 3} {κ κ' : Kind}
    (h : D.uniqueRowB b bp o κ κ' = true) :
    ∃ F, κ.face o = some F ∧ κ'.face o.opposite = some F := by
  unfold Data.uniqueRowB at h
  cases hf : κ.face o with
  | none => simp [hf] at h
  | some F =>
    obtain ⟨c, A⟩ := F
    simp only [hf, Bool.and_eq_true] at h
    exact ⟨(c, A), rfl, of_decide_eq_true h.1.1.1.2⟩

theorem choiceB_face (D : Data) {b : Bool} {o : Direction 3} {κ : Kind}
    (h : D.choiceB b o κ = true) (bp : Bool) :
    ∃ F, κ.face o = some F ∧ (D.choiceKind b bp).face o.opposite = some F := by
  unfold Data.choiceB at h
  cases hf : κ.face o with
  | none => simp [hf] at h
  | some F =>
    obtain ⟨c, A⟩ := F
    simp only [hf, Bool.and_eq_true] at h
    have hA : A = [Sel.s] := of_decide_eq_true h.1.1.1.1.1.1
    subst hA
    cases bp
    · exact ⟨(c, [Sel.s]), rfl, of_decide_eq_true h.1.2⟩
    · exact ⟨(c, [Sel.s]), rfl, of_decide_eq_true h.2⟩

/-- **A checked route is a symbolic chain.** -/
theorem routeB_chain (D : Data) (b bp final : Bool) :
    ∀ (l : List Slot) (occ : List (Position 3)),
      (∀ x ∈ l, x.2.2 = Mode.choice → x.2.1 = D.choiceKind b bp) →
      D.routeB b bp final occ l = true → KChain l
  | [], _, _, _ => trivial
  | [_], _, _, _ => trivial
  | x :: y :: rest, occ, hch, h => by
    simp only [Data.routeB, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨hpos, -⟩, hrecv⟩, -⟩, hrest⟩ := h
    refine ⟨⟨routeDirection x.1 y.1, hpos, ?_⟩,
      routeB_chain D b bp final (y :: rest) (x.1 :: occ)
        (fun z hz => hch z (List.mem_cons_of_mem _ hz)) hrest⟩
    cases hm : y.2.2 with
    | plain =>
      rw [hm, Bool.or_eq_true] at hrecv
      rcases hrecv with hrecv | hrecv
      · exact uniqueB_face D hrecv
      · exact uniqueRowB_face D hrecv
    | choice =>
      rw [hm] at hrecv
      rw [hch y (by simp) hm]
      exact choiceB_face D hrecv bp

/-- The last slot of a checked route passes the exit check. -/
theorem routeB_last (D : Data) (b bp final : Bool) :
    ∀ (l : List Slot) (occ : List (Position 3)), D.routeB b bp final occ l = true →
      ∀ last, l.getLast? = some last →
        (if final then D.exitHeadB last.2.1 else D.exitLUB last.2.1) = true
  | [], _, h, _, _ => by simp [Data.routeB] at h
  | [x], _, h, last, hl => by
    simp only [List.getLast?_singleton, Option.some.injEq] at hl
    subst hl
    simp only [Data.routeB, Bool.and_eq_true] at h
    exact h.1.2
  | x :: y :: rest, occ, h, last, hl => by
    simp only [Data.routeB, Bool.and_eq_true] at h
    exact routeB_last D b bp final (y :: rest) (x.1 :: occ) h.2 last
      (by rwa [List.getLast?_cons_cons] at hl)

theorem exitLUB_faces (D : Data) {κ : Kind} (h : D.exitLUB κ = true) :
    κ.face zp = some (D.launchClass, [Sel.t]) ∧ D.luKind.face zm =
        some (D.launchClass, [Sel.s]) := by
  unfold Data.exitLUB at h
  simp only [Bool.and_eq_true] at h
  exact ⟨of_decide_eq_true h.1.1.1.1.1, of_decide_eq_true h.1.2⟩

theorem exitHeadB_faces (D : Data) {κ : Kind} (h : D.exitHeadB κ = true) :
    κ.face yp = some (D.resetClass, [Sel.key]) ∧
      ∀ k ∈ D.liveKeys, D.head k ym = some (D.resetClass, [k]) := by
  unfold Data.exitHeadB at h
  simp only [Bool.and_eq_true] at h
  refine ⟨of_decide_eq_true h.1.1.1, fun k hk => ?_⟩
  have hf := of_decide_eq_true (List.all_eq_true.mp h.2 k hk)
  have hmem : D.head k ∈ D.extras.filter fun v => decide (v ym = some (D.resetClass, [k])) := by
    rw [hf]; exact List.mem_singleton_self _
  exact of_decide_eq_true (List.mem_filter.mp hmem).2

theorem wf_choice {D : Data} (hW : D.WF) (b bp : Bool) :
    ∀ x ∈ D.slots b bp, x.2.2 = Mode.choice → x.2.1 = D.choiceKind b bp := by
  intro x hx hm
  have := List.all_eq_true.mp (hW.choice b bp) x hx
  simpa [hm] using this

theorem wf_exits {D : Data} (hW : D.WF) (b bp : Bool) :
    ∃ x, (D.slots b bp).getLast? = some x ∧ x.1 = pos 31 1 0 ∧
      D.exitLUB x.2.1 = true ∧ D.exitHeadB x.2.1 = true := by
  have hl := hW.last b bp
  cases hx : (D.slots b bp).getLast? with
  | none => rw [hx] at hl; exact absurd hl (by simp)
  | some x =>
    rw [hx] at hl
    refine ⟨x, rfl, Option.some.inj hl, ?_, ?_⟩
    · simpa using routeB_last D b bp false _ _ (hW.routes b bp false) x hx
    · simpa using routeB_last D b bp true _ _ (hW.routes b bp true) x hx

theorem good_of_wf {D : Data} (hW : D.WF) : Good D where
  chain b bp := routeB_chain D b bp false _ _ (wf_choice hW b bp) (hW.routes b bp false)
  last b bp := by
    obtain ⟨x, hx, h1, hlu, hhd⟩ := wf_exits hW b bp
    exact ⟨x, hx, h1, (exitLUB_faces D hlu).1, (exitHeadB_faces D hhd).1⟩
  head b bp := by
    obtain ⟨x, -, -, hlu, -⟩ := wf_exits hW b bp
    exact ⟨_, hW.head b bp, rfl, (exitLUB_faces D hlu).2⟩
  headKey k hk := by
    obtain ⟨x, -, -, -, hhd⟩ := wf_exits hW false false
    exact (exitHeadB_faces D hhd).2 k hk

theorem storeMatch_spec {a b c : Slot} (h : Tile.Construction.Passes.Cbp.Elbow.storeMatch a b c =
    true) :
    b.1 = a.1 + pos (-1) 0 0 ∧ c.1 = a.1 + pos (-1) 0 1 ∧ a.2.1.fxm.isSome = true ∧
      b.2.1.fzp.isSome = true ∧ a.2.1.fzp = none ∧ c.2.1.fxp = none := by
  simp only [Tile.Construction.Passes.Cbp.Elbow.storeMatch, Bool.and_eq_true, decide_eq_true_eq]
      at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, -⟩, h4⟩, -⟩, h6⟩, h7⟩, h8⟩ := h
  exact ⟨h1, h2, h4, h6, Option.isNone_iff_eq_none.mp h7, Option.isNone_iff_eq_none.mp h8⟩

/-- **The elbow keeps the chain**, and a link into the first slot from a foreign cell. -/
theorem elbow_chain : ∀ xs : List Slot, (xs.map Prod.fst).Nodup → KChain xs →
    KChain (Tile.Construction.Passes.Cbp.Elbow.elbowSlots xs) ∧
      ∀ p : Slot, p.1 ∉ xs.map Prod.fst → (∀ a ∈ xs.head?, KLink p a) →
        ∀ a ∈ (Tile.Construction.Passes.Cbp.Elbow.elbowSlots xs).head?, KLink p a
  | [], _, _ => ⟨trivial, fun _ _ h => h⟩
  | [a], _, _ => ⟨trivial, fun _ _ h => h⟩
  | [a, b], _, hc => ⟨hc, fun _ _ h => h⟩
  | a :: b :: c :: rest, hnd, hc => by
    have hc' : KLink a b ∧ KLink b c ∧ KChain (c :: rest) := ⟨hc.1, hc.2.1, hc.2.2⟩
    by_cases hit : Tile.Construction.Passes.Cbp.Elbow.storeMatch a b c = true
    · obtain ⟨hb1, hc1, ha, hb, haz, hcx⟩ := storeMatch_spec hit
      obtain ⟨Fa, hFa⟩ := Option.isSome_iff_exists.mp ha
      obtain ⟨Fb, hFb⟩ := Option.isSome_iff_exists.mp hb
      simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hnd
      rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, if_pos hit]
      refine ⟨⟨⟨zp, nbr_zp a.1, Fa, hFa, hFa⟩, ⟨xm, ?_, Fb, hFb, hFb⟩, ?_⟩, ?_⟩
      · show nbr (a.1 + pos 0 0 1) xm = c.1
        rw [nbr_xm, hc1, add_assoc, pos_add]
        norm_num
      · -- the link out of `SB` keeps its face
        cases rest with
        | nil => trivial
        | cons d rest' =>
          have hcd : KLink c d ∧ KChain (d :: rest') := hc'.2.2
          refine ⟨?_, hcd.2⟩
          obtain ⟨o, hpos, F, hcF, hdF⟩ := hcd.1
          refine ⟨o, hpos, F, ?_, hdF⟩
          have hxp : o ≠ xp := by
            rintro rfl
            rw [face_xp, hcx] at hcF; exact absurd hcF (by simp)
          have hzm : o ≠ zm := by
            rintro rfl
            apply hnd.2.1.2
            refine List.mem_map.mpr ⟨d, by simp, ?_⟩
            rw [← hpos, nbr_zm, hc1, hb1, add_assoc, pos_add]
            norm_num
          show (Tile.Construction.Passes.Cbp.Elbow.sbKind b.2.1 c.2.1).face o = some F
          rw [sbKind_face _ _ o hzm hxp]; exact hcF
      · intro p hp hpa a' ha'
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at ha'
        subst ha'
        obtain ⟨o, hpos, F, hpF, haF⟩ := hpa a rfl
        refine ⟨o, hpos, F, hpF, ?_⟩
        have hzp : o.opposite ≠ zp := by
          intro h; rw [h, face_zp, haz] at haF; exact absurd haF (by simp)
        have hxm : o.opposite ≠ xm := by
          intro h
          apply hp
          simp only [List.map_cons, List.mem_cons]
          refine Or.inr (Or.inl ?_)
          rw [hb1, ← nbr_xm, ← h, ← hpos, nbr_nbr_opposite]
        show (Tile.Construction.Passes.Cbp.Elbow.saKind a.2.1).face o.opposite = some F
        rw [saKind_face _ _ hxm hzp]; exact haF
    · rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, if_neg hit]
      simp only [List.map_cons, List.nodup_cons] at hnd
      have ih := elbow_chain (b :: c :: rest) (by simpa using hnd.2) hc.2
      refine ⟨?_, fun p _ hpa a' ha' => ?_⟩
      · rcases hE : Tile.Construction.Passes.Cbp.Elbow.elbowSlots (b :: c :: rest) with _ | ⟨e, E⟩
        · trivial
        · rw [hE] at ih
          refine ⟨ih.2 a (by simpa using hnd.1) (fun a'' h'' => ?_) e rfl, ih.1⟩
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at h''
          subst h''; exact hc'.1
      · simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at ha'
        subst ha'
        exact hpa a rfl

/-- The elbow keeps the cell and the `+z`, `+y` faces of the last slot. -/
theorem elbow_last : ∀ (xs : List Slot) (y : Slot),
    (Tile.Construction.Passes.Cbp.Elbow.elbowSlots xs).getLast? = some y →
    ∃ x, xs.getLast? = some x ∧ y.1 = x.1 ∧ y.2.1.face zp = x.2.1.face zp ∧
      y.2.1.face yp = x.2.1.face yp
  | [], y, h => ⟨y, h, rfl, rfl, rfl⟩
  | [a], y, h => ⟨y, h, rfl, rfl, rfl⟩
  | [a, b], y, h => ⟨y, h, rfl, rfl, rfl⟩
  | a :: b :: c :: rest, y, h => by
    by_cases hit : Tile.Construction.Passes.Cbp.Elbow.storeMatch a b c = true
    · rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, if_pos hit, List.getLast?_cons_cons,
        List.getLast?_cons_cons] at h
      rw [List.getLast?_cons_cons, List.getLast?_cons_cons]
      cases rest with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at h ⊢
        subst h
        exact ⟨c, rfl, rfl, sbKind_face _ _ zp (by decide) (by decide),
          sbKind_face _ _ yp (by decide) (by decide)⟩
      | cons d rest' =>
        rw [List.getLast?_cons_cons] at h ⊢
        exact ⟨y, h, rfl, rfl, rfl⟩
    · rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, if_neg hit,
        Tile.Construction.Tower.PredCell.getLast?_cons_ne a
            (Tile.Construction.Tower.PredCell.elbow_ne_nil b (c :: rest))] at h
      rw [List.getLast?_cons_cons]
      exact elbow_last (b :: c :: rest) y h

/-- The elbow keeps the cell and the `-z` face of the first slot. -/
theorem elbow_head (xs : List Slot) (y : Slot) (h :
    (Tile.Construction.Passes.Cbp.Elbow.elbowSlots xs).head? = some y) :
    ∃ x, xs.head? = some x ∧ y.1 = x.1 ∧ y.2.1.face zm = x.2.1.face zm := by
  match xs, h with
  | [], h => exact ⟨y, h, rfl, rfl⟩
  | [a], h => exact ⟨y, h, rfl, rfl⟩
  | [a, b], h => exact ⟨y, h, rfl, rfl⟩
  | a :: b :: c :: rest, h =>
    by_cases hit : Tile.Construction.Passes.Cbp.Elbow.storeMatch a b c = true
    · rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, if_pos hit] at h
      simp only [List.head?_cons, Option.some.injEq] at h
      subst h
      exact ⟨a, rfl, rfl, saKind_face _ _ (by decide) (by decide)⟩
    · rw [Tile.Construction.Passes.Cbp.Elbow.elbowSlots, if_neg hit] at h
      simp only [List.head?_cons, Option.some.injEq] at h
      subst h
      exact ⟨_, rfl, rfl, rfl⟩

theorem good_elbow {D : Data} (hW : D.WF) : Good D.elbow where
  chain b bp := by
    have hnd : ((D.slots b bp).map Prod.fst).Nodup :=
      (List.nodup_append.mp (hW.nodup b bp false)).1
    exact (elbow_chain _ hnd ((good_of_wf hW).chain b bp)).1
  last b bp := by
    have hl : ((Tile.Construction.Passes.Cbp.Elbow.elbowSlots (D.slots b bp)).getLast?).map
        Prod.fst = some (pos 31 1 0) := by
      rw [Tile.Construction.Tower.PredCell.elbow_last_cell]; exact hW.last b bp
    cases hy : (Tile.Construction.Passes.Cbp.Elbow.elbowSlots (D.slots b bp)).getLast? with
    | none => rw [hy] at hl; exact absurd hl (by simp)
    | some y =>
      rw [hy] at hl
      obtain ⟨x, hx, -, hzp, hyp⟩ := elbow_last _ y hy
      obtain ⟨x', hx', -, hzp', hyp'⟩ := (good_of_wf hW).last b bp
      rw [hx, Option.some.injEq] at hx'
      subst hx'
      exact ⟨y, hy, Option.some.inj hl, hzp.trans hzp', hyp.trans hyp'⟩
  head b bp := by
    obtain ⟨x, hx, hx1, hxz⟩ := (good_of_wf hW).head b bp
    cases hy : (Tile.Construction.Passes.Cbp.Elbow.elbowSlots (D.slots b bp)).head? with
    | none =>
      exfalso
      rcases hs : D.slots b bp with _ | ⟨s, l⟩
      · rw [hs] at hx; exact absurd hx (by simp)
      · rw [hs] at hy
        rcases hE : Tile.Construction.Passes.Cbp.Elbow.elbowSlots (s :: l) with _ | ⟨e, E⟩
        · exact Tile.Construction.Tower.PredCell.elbow_ne_nil s l hE
        · rw [hE] at hy; exact absurd hy (by simp)
    | some y =>
      obtain ⟨x', hx', hy1, hyz⟩ := elbow_head _ y hy
      rw [hx, Option.some.injEq] at hx'
      subst hx'
      exact ⟨y, hy, hy1.trans hx1, hyz.trans hxz⟩
  headKey := (good_of_wf hW).headKey

theorem even_wf (side : Fin 4) : (Tile.Construction.Family.Select.evenData side).WF := by
  fin_cases side
  · exact BF.data_wf
  · exact BF1e.data_wf
  · exact BF2e.data_wf
  · exact BF3e.data_wf

/-- **The installed CBP data are good**: even data by its route certificate, odd data
through the elbow rewrite. -/
theorem cbp_good (side : Fin 4) (odd : Bool) : Good (cbpData side odd) := by
  unfold cbpData
  cases odd with
  | false => exact good_of_wf (even_wf side)
  | true => exact good_elbow (odd_wf side)

theorem frame_sLink_j (f : NativeFrame) (j : Fin 4) (hj : f.turn = j) (pa pb : Position 3)
    (ta tb : TileType 3 (GluePort String)) (e : Direction 3)
    (hpos : Position.translate e.step pb = pa) (l : String) (hb : tb e = some l)
    (ha : ta e.opposite = some l) :
    SLink (f.place pa, Tile.Construction.Frames.Frozen.tile j ta)
        (f.place pb, Tile.Construction.Frames.Frozen.tile j tb) := by
  subst hj; exact frame_sLink f pa pb ta tb e hpos l hb ha

theorem kLink_sLink (f : NativeFrame) (j : Fin 4) (hj : f.turn = j) (O : Position 3)
    (φ : ℕ × List Sel → String)
    (ev : Kind → TileType 3 (GluePort String)) (hev : ∀ κ q, ev κ q = (κ.face q).map φ)
    {x y : Slot} (h : KLink x y) :
    SLink (f.place (Position.translate O x.1), Tile.Construction.Frames.Frozen.tile j (ev x.2.1))
      (f.place (Position.translate O y.1), Tile.Construction.Frames.Frozen.tile j (ev y.2.1)) := by
  subst hj
  obtain ⟨o, hpos, F, hx, hy⟩ := h
  refine frame_sLink f _ _ _ _ o.opposite ?_ (φ F) ?_ ?_
  · rw [← hpos]
    simp only [nbr, Position.translate, Direction.step_opposite]
    abel
  · rw [hev, hy]; rfl
  · rw [hev, Direction.opposite_opposite, hx]; rfl

theorem spell_tile (side : Fin 4) (odd : Bool) (r : Row) (κ : Kind) (q : Direction 3) :
    GlueLift.liftTile (fun l => Tile.Construction.Family.SelectSpelling.spell side (odd,l))
        ((cbpData side odd).tile κ r) q =
      (κ.face q).map fun F => Tile.Construction.Family.SelectSpelling.spell side
        (odd, (F.1, F.2.map (evalSel (cbpData side odd).keyOf r))) := by
  rw [GlueLift.liftTile_apply, Data.tile_apply, Option.map_map]; rfl

theorem serial_map (g : Slot → Move) (l : List Slot) (hc : KChain l)
    (hg : ∀ x y, KLink x y → SLink (g x) (g y)) : Serial (l.map g) := by
  intro i h
  simp only [List.getElem_map]
  exact hg _ _ (kchain_get l hc i (by simpa using h))

/-- **(a) Every CBP station is a serial chain.** -/
theorem station_serial (side : Fin 4) (odd : Bool) (f : NativeFrame)
    (hf : f.turn = Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side) (L c : Nat) (r : Row) :
    Serial (stationMoves side odd f L c r) :=
  serial_map _ _ ((cbp_good side odd).chain r.b r.bp)
    (fun _ _ h => kLink_sLink f _ hf _ _ _ (spell_tile side odd r) h)

theorem map_last {α β : Type} (g : α → β) (l : List α) (x : α) (hx : l.getLast? = some x)
    (h : 0 < (l.map g).length) : (l.map g)[(l.map g).length - 1]'(by omega) = g x := by
  have hl : (l.map g).getLast? = some (g x) := by rw [List.getLast?_map, hx]; rfl
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hl
  exact Option.some.inj hl

theorem map_head {α β : Type} (g : α → β) (l : List α) (y : α) (hy : l.head? = some y)
    (h : 0 < (l.map g).length) : (l.map g)[0]'h = g y := by
  cases l with
  | nil => exact absurd hy (by simp)
  | cons a l =>
    simp only [List.head?_cons, Option.some.injEq] at hy
    subst hy; rfl

theorem station_last (side : Fin 4) (odd : Bool) (f : NativeFrame) (L c : Nat) (r : Row)
    (x : Slot) (hx : ((cbpData side odd).slots r.b r.bp).getLast? = some x)
    (h₁ : 0 < (stationMoves side odd f L c r).length) :
    (stationMoves side odd f L c r)[(stationMoves side odd f L c r).length - 1]'(by omega) =
      (f.place (Position.translate (cbpStationOrigin side odd L c) x.1),
        Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
          (GlueLift.liftTile (fun l => Tile.Construction.Family.SelectSpelling.spell side (odd,l))
            ((cbpData side odd).tile x.2.1 r))) :=
  map_last _ _ x hx h₁

theorem station_head (side : Fin 4) (odd : Bool) (f : NativeFrame) (L c : Nat) (r : Row)
    (y : Slot) (hy : ((cbpData side odd).slots r.b r.bp).head? = some y)
    (h₂ : 0 < (stationMoves side odd f L c r).length) :
    (stationMoves side odd f L c r)[0]'h₂ =
      (f.place (Position.translate (cbpStationOrigin side odd L c) y.1),
        Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
          (GlueLift.liftTile (fun l => Tile.Construction.Family.SelectSpelling.spell side (odd,l))
            ((cbpData side odd).tile y.2.1 r))) :=
  map_head _ _ y hy h₂

/-- **(b) Column seam**: the fork of column `c` links the launch of column `c+1`, for every
row `r'` read from the target `r.t`. -/
theorem column_seam (side : Fin 4) (odd : Bool) (f : NativeFrame)
    (hf : f.turn = Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side) (L c : Nat)
        (hc : c + 1 < L) (r r' : Row)
    (hs : r'.s = r.t) (h₁ : 0 < (stationMoves side odd f L c r).length)
    (h₂ : 0 < (stationMoves side odd f L (c + 1) r').length) :
    SLink ((stationMoves side odd f L c r)[(stationMoves side odd f L c r).length - 1]'(by omega))
      ((stationMoves side odd f L (c + 1) r')[0]'h₂) := by
  obtain ⟨x, hxl, hx1, hxzp, -⟩ := (cbp_good side odd).last r.b r.bp
  obtain ⟨y, hyh, hy1, hyzm⟩ := (cbp_good side odd).head r'.b r'.bp
  rw [station_last side odd f L c r x hxl h₁, station_head side odd f L (c + 1) r' y hyh h₂]
  refine frame_sLink_j f _ hf _ _ _ _ zm ?_
    (Tile.Construction.Family.SelectSpelling.spell side
        (odd, ((cbpData side odd).launchClass, [r.t]))) ?_ ?_
  · rw [hx1, hy1, Tile.Construction.Tower.PredCell.cbpStationOrigin_val side odd L c (by omega),
      Tile.Construction.Tower.PredCell.cbpStationOrigin_val side odd L (c + 1) hc, step_zm]
    simp only [Position.translate, tpos, pos_add]
    apply pos_ext <;> push_cast <;> ring
  · rw [spell_tile, hyzm]; simp [evalSel, hs]
  · rw [spell_tile, show zm.opposite = zp from rfl, hxzp]; simp [evalSel]

/-- **(c) Exit seam**: the fork links the handoff head of its live reset key. -/
theorem exit_seam (side : Fin 4) (odd : Bool) (f : NativeFrame)
    (hf : f.turn = Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side) (L c : Nat) (r : Row)
    (hlive : (cbpData side odd).keyOf r.t ∈ (cbpData side odd).liveKeys)
    (h₁ : 0 < (stationMoves side odd f L c r).length) :
    SLink ((stationMoves side odd f L c r)[(stationMoves side odd f L c r).length - 1]'(by omega))
      (headMove side odd f L c ((cbpData side odd).keyOf r.t)) := by
  obtain ⟨x, hxl, hx1, -, hxyp⟩ := (cbp_good side odd).last r.b r.bp
  rw [station_last side odd f L c r x hxl h₁]
  unfold headMove
  refine frame_sLink_j f _ hf _ _ _ _ ym ?_
    (Tile.Construction.Family.SelectSpelling.spell side
      (odd, ((cbpData side odd).resetClass, [(cbpData side odd).keyOf r.t]))) ?_ ?_
  · rw [hx1, step_ym]
    simp only [Position.translate, tpos]
    rw [add_left_comm, pos_add]
    norm_num
  · rw [GlueLift.liftTile_apply, (cbp_good side odd).headKey _ hlive]; rfl
  · rw [spell_tile, show ym.opposite = yp from rfl, hxyp]; simp [evalSel]

/-- `CbpExit.extraMoves`, placed by the frame, is the head move of the exit column. -/
theorem exit_extra {word : Tile.Construction.Passes.Out.OutgoingSource.WordVersion} {side : Fin 4}
    {odd : Bool}
    {start : Nat} (exit : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit word side odd
        start) (f : NativeFrame) :
    exit.extraMoves.map (fun m => (f.place m.1, m.2)) =
      [headMove side odd f word.bits.length exit.column.val
        ((cbpData side odd).keyOf exit.trace.row.t)] := by
  simp only [Tile.Construction.Passes.Out.OutgoingSource.Dispatch.CbpExit.extraMoves, headMove,
      List.map_cons,
    List.map_nil]

end Tile.Construction.Passes.Cbp.StationLinks



end

-- source: Tile.Construction.Intake.DeliveryMoves
section

set_option autoImplicit false

namespace Tile.Construction.Intake.DeliveryMoves

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0

open Tile.Construction.Intake.DeliveryLinks (Move)

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame StringMove cbpData cbpStationOrigin)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root SourcePiece CbpExit)

noncomputable section

section Select

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}
  {cert : LineageCertificate code hcode hseed G alpha} {x : Position 2}
  {u : TileType 2 (GluePort code.Label)}

open Tile.Construction.Intake.SourceSelection

end Select

section Trunk

variable (root : Root)

end Trunk

theorem stationRaw_eq_moves (root : Root) (phase : Fin (root.content.n + 1))
    (c : Fin (root.phaseWord phase.val).bits.length) :
    (SourcePiece.cbpStation root phase c (Tile.Construction.Transport.TrunkTraces.phaseTrace root
        phase c)).moves =
      stationRaw root.side (root.phaseParity phase.val) (root.phaseWord phase.val).bits.length c.val
        (Tile.Construction.Transport.TrunkTraces.phaseTrace root phase c).row := by
  simp only [Tile.Construction.Passes.Out.OutgoingSource.Dispatch.SourcePiece.moves, stationRaw]

end

end Tile.Construction.Intake.DeliveryMoves



end

-- source: Tile.Construction.Intake.DeliveryPrefixParents
section

set_option autoImplicit false

namespace Tile.Construction.Intake.DeliveryPrefixParents

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Intake.DeliveryMoves

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame StringMove cbpData cbpStationOrigin)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root CbpExit SourcePiece)

open Tile.Construction.Intake.DeliveryLinks (Move Serial SLink Linked)

open Tile.Construction.Passes.Fup.Links (Seam serial_append_of_seam seam_congr serial_flatMap_succ)

open Tile.Construction.Passes.Cbp.StationLinks (stationMoves)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

/-- Index endpoint links give the option-based seam used by trunk folds. -/
theorem seam_of_indices (l m : List Move)
    (h : ∀ (hl : 0 < l.length) (hm : 0 < m.length),
      SLink (l[l.length-1]'(by omega)) (m[0]'hm)) : Seam l m := by
  intro a b ha hb
  have hl : 0 < l.length := by
    by_contra hn
    have he : l=[] := List.length_eq_zero_iff.mp (by omega)
    simp only [he,List.getLast?_nil,reduceCtorEq] at ha
  have hm : 0 < m.length := by
    by_contra hn
    have he : m=[] := List.length_eq_zero_iff.mp (by omega)
    simp only [he,List.head?_nil,reduceCtorEq] at hb
  rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega)] at ha
  have hb' : m[0]'hm=b := by
    cases m with
    | nil => simp at hm
    | cons c tail => exact Option.some.inj hb
  rw [←Option.some.inj ha,←hb']
  exact h hl hm

/-- Every installed CBP station has at least its LU slot. -/
theorem station_pos (side : Fin 4) (odd : Bool) (f : NativeFrame) (L c : Nat)
    (r : Tile.Construction.Select.Select.Row) :
    0 < (stationMoves side odd f L c r).length := by
  obtain ⟨slot,hhead,-,-⟩ := (Tile.Construction.Passes.Cbp.StationLinks.cbp_good side odd).head r.b
      r.bp
  obtain ⟨tail,htail⟩ := List.head?_eq_some_iff.mp hhead
  simp only [stationMoves,htail,List.length_map,List.length_cons]
  omega

/-- The delivery spelling of a station agrees with its installed link spelling. -/
theorem placed_stationRaw (side : Fin 4) (odd : Bool) (f : NativeFrame) (L c : Nat)
    (r : Tile.Construction.Select.Select.Row) :
    placed f (stationRaw side odd L c r)=stationMoves side odd f L c r := by
  simp only [placed,stationRaw,stationMoves,List.map_map]
  rfl

/-- Coherent rows produce a serial whole CBP word, with its final endpoint
retained for the subsequent extra and keyed return. -/
theorem stations_serial (side : Fin 4) (odd : Bool) (f : NativeFrame)
    (hf : f.turn=Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side) (L : Nat) (hL : 0 < L)
    (rows : Fin L→Tile.Construction.Select.Select.Row)
    (hnext : ∀ c d : Fin L,d.val=c.val+1→(rows d).s=(rows c).t) :
    Serial ((List.finRange L).flatMap fun c => stationMoves side odd f L c.val (rows c)) ∧
    ((List.finRange L).flatMap fun c => stationMoves side odd f L c.val (rows c)).getLast?=
      (stationMoves side odd f L (L-1) (rows ⟨L-1,by omega⟩)).getLast? := by
  obtain ⟨n,rfl⟩ : ∃ n,L=n+1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  have hs := serial_flatMap_succ n
    (fun c => stationMoves side odd f (n+1) c.val (rows c))
    (fun c => Tile.Construction.Passes.Cbp.StationLinks.station_serial side odd f hf _ _ _)
    (fun c => List.ne_nil_of_length_pos (station_pos side odd f _ _ _))
    (fun c => seam_of_indices _ _ (fun hl hm =>
      Tile.Construction.Passes.Cbp.StationLinks.column_seam side odd f hf (n+1) c.val
          (by have := c.isLt; omega)
        (rows c.castSucc) (rows c.succ) (hnext _ _ rfl) hl hm))
  have he : (Fin.last n : Fin (n+1))=⟨n+1-1,by omega⟩ := Fin.ext (by simp)
  rw [he] at hs
  simpa only [Nat.add_sub_cancel] using hs

/-- Each of the three source keys occurs in the literal live-key metadata.
Only key constructors and the eight side/parity data projections are used. -/
theorem key_mem (side : Fin 4) (odd : Bool) (key : Tile.Construction.Family.SelectKeyedRoute.Key) :
    Tile.Construction.Passes.Out.OutgoingSource.Dispatch.keyId key∈(cbpData side odd).liveKeys := by
  rw [Tile.Construction.Passes.Cbp.Keys.installed_liveKeys]
  cases key <;> simp [Tile.Construction.Passes.Out.OutgoingSource.Dispatch.keyId]

/-- A coherent whole CBP word, its live extra, and its complete keyed return
form one serial list. The installed exit supplies the final row and key. -/
theorem cbpWord_serial {word : Tile.Construction.Passes.Out.OutgoingSource.WordVersion}
    {side : Fin 4}
    {odd : Bool} {start : Nat} (exit : CbpExit word side odd start)
    (f : NativeFrame) (hf : f.turn=Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
    (rows : Fin word.bits.length→Tile.Construction.Select.Select.Row)
    (hnext : ∀ c d : Fin word.bits.length,d.val=c.val+1→(rows d).s=(rows c).t)
    (htrace : rows exit.column=exit.trace.row) :
    Serial (((List.finRange word.bits.length).flatMap fun c =>
      stationMoves side odd f word.bits.length c.val (rows c)) ++
      placed f exit.extraMoves ++ placed f exit.returnMoves) := by
  have hL : 0 < word.bits.length := by have := exit.column.isLt; omega
  have hs := stations_serial side odd f hf word.bits.length hL rows hnext
  have hi : (⟨word.bits.length-1,by omega⟩ : Fin word.bits.length)=exit.column := by
    apply Fin.ext
    change word.bits.length-1=exit.column.val
    have hfinal := exit.final
    omega
  have hn : word.bits.length-1=exit.column.val := congrArg Fin.val hi
  have hlast :
      (stationMoves side odd f word.bits.length (word.bits.length-1)
        (rows ⟨word.bits.length-1,by omega⟩)).getLast?=
      (stationMoves side odd f word.bits.length exit.column.val exit.trace.row).getLast? := by
    rw [hi,htrace,hn]
  have hlive : (cbpData side odd).keyOf exit.trace.row.t∈(cbpData side odd).liveKeys := by
    rw [exit.live]
    exact key_mem side odd exit.key
  let extra := Tile.Construction.Passes.Cbp.StationLinks.headMove side odd f word.bits.length
      exit.column.val
    ((cbpData side odd).keyOf exit.trace.row.t)
  have he : placed f exit.extraMoves=[extra] := Tile.Construction.Passes.Cbp.StationLinks.exit_extra
      exit f
  have hm : placed f (exit.extraMoves++exit.returnMoves)=
      placed f exit.extraMoves++placed f exit.returnMoves := by exact List.map_append
  have hss : Seam (stationMoves side odd f word.bits.length exit.column.val exit.trace.row)
      [extra] := by
    apply seam_of_indices
    intro hlen hsingle
    exact Tile.Construction.Passes.Cbp.StationLinks.exit_seam side odd f hf word.bits.length
        exit.column.val
      exit.trace.row hlive hlen
  have hseam : Seam
      ((List.finRange word.bits.length).flatMap fun c =>
        stationMoves side odd f word.bits.length c.val (rows c))
      (placed f (exit.extraMoves++exit.returnMoves)) :=
    seam_congr hss (hs.2.trans hlast) (by rw [hm,he]; rfl)
  have hserial := serial_append_of_seam hs.1
    (Tile.Construction.Return.KeyedReturnLinks.extra_return_serial exit f hf) hseam
  simpa only [Tile.Construction.Return.KeyedReturnLinks.placed,placed,List.map_append,
      List.append_assoc] using hserial

/-- The native phase spelling, with its original stations, extra and return. -/
theorem phaseMoves_eq (root : Root) (phase : Fin (root.content.n+1)) :
    phaseMoves root phase=
      ((List.finRange (root.phaseWord phase.val).bits.length).flatMap fun c =>
        stationMoves root.side (root.phaseParity phase.val) (root.phaseFrame phase.val)
          (root.phaseWord phase.val).bits.length c.val
              (Tile.Construction.Transport.TrunkTraces.phaseTrace root phase c).row) ++
      placed (root.phaseFrame phase.val) (Tile.Construction.Transport.TrunkTraces.phaseExit root
          phase).extraMoves ++
      placed (root.phaseFrame phase.val) (Tile.Construction.Transport.TrunkTraces.phaseExit root
          phase).returnMoves := by
  unfold phaseMoves
  change ((List.finRange (root.phaseWord phase.val).bits.length).flatMap fun c =>
    placed (root.phaseFrame phase.val)
      (SourcePiece.cbpStation root phase c (Tile.Construction.Transport.TrunkTraces.phaseTrace root
          phase c)).moves) ++
    placed (root.phaseFrame phase.val) (Tile.Construction.Transport.TrunkTraces.phaseExit root
        phase).extraMoves ++
    placed (root.phaseFrame phase.val) (Tile.Construction.Transport.TrunkTraces.phaseExit root
        phase).returnMoves = _
  simp only [stationRaw_eq_moves,placed_stationRaw]

/-- Every installed keyed-return body contains its first tail cell. -/
theorem return_ne_nil {word : Tile.Construction.Passes.Out.OutgoingSource.WordVersion}
    {side : Fin 4}
    {odd : Bool} {start : Nat} (exit : CbpExit word side odd start) (f : NativeFrame) :
    placed f exit.returnMoves ≠ [] := by
  change Tile.Construction.Return.KeyedReturnLinks.placed f exit.returnMoves ≠ []
  rw [Tile.Construction.Return.KeyedReturnLinks.placed_returnMoves]
  obtain ⟨tail,htail⟩ := Tile.Construction.Return.KeyedReturnLinks.bodyM_cons (word.bits.length-1)
  rw [htail,List.map_cons]
  exact List.cons_ne_nil _ _

/-- A nonempty final block preserves the last move under concatenation. -/
theorem last_append_nonempty {α : Type} (l r : List α) (hr : r ≠ []) :
    (l++r).getLast?=r.getLast? := by
  rw [List.getLast?_append]
  cases he : r.getLast? with
  | none => exact False.elim (hr (List.getLast?_eq_none_iff.mp he))
  | some x => rfl

/-- The first move of a nonempty first block persists under concatenation. -/
theorem head_append_nonempty (l r : List Move) (hl : l ≠ []) :
    (l++r).head?=l.head? := by
  cases l with
  | nil => exact False.elim (hl rfl)
  | cons x xs => rfl

/-- A nonempty first station is the first move of the whole station word. -/
theorem head_flatMap_nonempty {L : Nat} (hL : 0 < L) (g : Fin L → List Move)
    (h0 : g ⟨0,hL⟩ ≠ []) :
    ((List.finRange L).flatMap g).head?=(g ⟨0,hL⟩).head? := by
  cases he : g ⟨0,hL⟩ with
  | nil => exact False.elim (h0 he)
  | cons x xs =>
    rw [List.head?_cons]
    exact Tile.Construction.Passes.Fup.Links.head?_flatMap hL g (by rw [he];rfl)

/-- The phase ends at the actual keyed-return endpoint. -/
theorem phaseMoves_last (root : Root) (phase : Fin (root.content.n+1)) :
    (phaseMoves root phase).getLast?=
      (placed (root.phaseFrame phase.val) (Tile.Construction.Transport.TrunkTraces.phaseExit root
          phase).returnMoves).getLast? := by
  rw [phaseMoves_eq]
  exact last_append_nonempty _ _ (return_ne_nil _ _)

/-- Each phase is nonempty, independently of its number of columns. -/
theorem phaseMoves_ne_nil (root : Root) (phase : Fin (root.content.n+1)) :
    phaseMoves root phase ≠ [] := by
  rw [phaseMoves_eq]
  intro he
  exact return_ne_nil (Tile.Construction.Transport.TrunkTraces.phaseExit root phase) _
      (List.append_eq_nil_iff.mp he).2

/-- The phase begins at column zero of its exact installed trace. -/
theorem phaseMoves_head (root : Root) (phase : Fin (root.content.n+1))
    (c : Fin (root.phaseWord phase.val).bits.length) (hc : c.val=0) :
    (phaseMoves root phase).head?=
      (pieceMoves (.cbpStation root phase c (Tile.Construction.Transport.TrunkTraces.phaseTrace root
          phase c))).head? := by
  have hL := Tile.Construction.Transport.TrunkTraces.phaseWord_pos root phase.val
  have hi : c=⟨0,hL⟩ := Fin.ext hc
  subst c
  rw [phaseMoves_eq]
  let g := fun c : Fin (root.phaseWord phase.val).bits.length =>
    stationMoves root.side (root.phaseParity phase.val) (root.phaseFrame phase.val)
      (root.phaseWord phase.val).bits.length c.val
          (Tile.Construction.Transport.TrunkTraces.phaseTrace root phase c).row
  have hn : g ⟨0,hL⟩ ≠ [] := List.ne_nil_of_length_pos (station_pos _ _ _ _ _ _)
  have hh := head_flatMap_nonempty hL g hn
  have hnall : (List.finRange (root.phaseWord phase.val).bits.length).flatMap g ≠ [] := by
    intro he
    rw [he] at hh
    have hh' : (g ⟨0,hL⟩).head?=none := hh.symm
    cases hg : g ⟨0,hL⟩ with
    | nil => exact hn hg
    | cons x xs => simp [hg] at hh'
  rw [head_append_nonempty _ _ (by intro he; exact hnall (List.append_eq_nil_iff.mp he).1),
    head_append_nonempty _ _ hnall]
  change _=(placed (root.phaseFrame phase.val)
    (SourcePiece.cbpStation root phase ⟨0,hL⟩ (Tile.Construction.Transport.TrunkTraces.phaseTrace
        root phase ⟨0,hL⟩)).moves).head?
  rw [stationRaw_eq_moves,placed_stationRaw]
  exact hh

/-- Every exact dispatch phase has positive consecutive parent bonds, using its
installed trace rows, live extra, and keyed return. -/
theorem phaseMoves_serial (root : Root) (phase : Fin (root.content.n+1)) :
    Serial (phaseMoves root phase) := by
  have hs := cbpWord_serial (Tile.Construction.Transport.TrunkTraces.phaseExit root phase)
    (root.phaseFrame phase.val) root.frame_eq
    (fun c => (Tile.Construction.Transport.TrunkTraces.phaseTrace root phase c).row)
    (fun c d hcd => by
      rw [(Tile.Construction.Transport.TrunkTraces.phaseTrace root phase d).source_eq]
      exact (Tile.Construction.Transport.TrunkTraces.phaseTrace_succ root phase c d hcd).1)
    rfl
  rw [phaseMoves_eq]
  exact hs

/-- The exact positive keyed-return handoff joins two consecutive dispatch phases. -/
theorem phaseMoves_seam (root : Root) (phase next : Fin (root.content.n+1))
    (hstep : next.val=phase.val+1) : Seam (phaseMoves root phase) (phaseMoves root next) := by
  have hL := Tile.Construction.Transport.TrunkTraces.phaseWord_pos root next.val
  let c : Fin (root.phaseWord next.val).bits.length := ⟨0,hL⟩
  have hs : Seam
      (placed (root.phaseFrame phase.val) (Tile.Construction.Transport.TrunkTraces.phaseExit root
          phase).returnMoves)
      (pieceMoves (.cbpStation root next c (Tile.Construction.Transport.TrunkTraces.phaseTrace root
          next c))) := by
    apply seam_of_indices
    intro hl hm
    have hi : (placed (root.phaseFrame phase.val)
        (Tile.Construction.Transport.TrunkTraces.phaseExit root phase).returnMoves).length-1+1=
      (placed (root.phaseFrame phase.val) (Tile.Construction.Transport.TrunkTraces.phaseExit root
          phase).returnMoves).length := by omega
    exact Tile.Construction.Return.KeyedReturnLinks.phase_seam root phase next hstep c rfl _
      (by simpa only [Tile.Construction.Return.KeyedReturnLinks.placed,placed,SourcePiece.moves]
              using hi) hm
  exact seam_congr hs (phaseMoves_last root phase) (phaseMoves_head root next c rfl)

/-- The complete phase trunk is serial and retains its actual final phase endpoint. -/
theorem phases_serial (root : Root) :
    Serial ((List.finRange (root.content.n+1)).flatMap (phaseMoves root)) ∧
    ((List.finRange (root.content.n+1)).flatMap (phaseMoves root)).getLast?=
      (phaseMoves root (Fin.last root.content.n)).getLast? :=
  serial_flatMap_succ root.content.n (phaseMoves root) (phaseMoves_serial root)
    (phaseMoves_ne_nil root) (fun c => phaseMoves_seam root c.castSucc c.succ rfl)

/-- The exact truncated FAN head and gate use the established FAN list. -/
theorem fanMoves_eq (root : Root) (bay : Fin 3) :
    fanMoves root bay=Tile.Construction.Passes.Fan.Links.fanTrunk root
        (Tile.Construction.Transport.BayWord.fanFinalState_done root) bay := by
  simp only [Tile.Construction.Intake.DeliveryMoves.fanMoves,
      Tile.Construction.Passes.Fan.Links.fanTrunk, Tile.Construction.Passes.Fan.Links.fanStations,
    Tile.Construction.Intake.DeliveryMoves.pieceMoves,
    Tile.Construction.Intake.DeliveryMoves.placed, Tile.Construction.Passes.Fup.Links.placed]

/-- The complete FUP/FAN suffix already has every positive internal link. -/
theorem fupFan_serial (root : Root) (bay : Fin 3) :
    Serial ((List.finRange 9).flatMap (fupMoves root)++fanMoves root bay) := by
  have he : fupMoves root=Tile.Construction.Passes.Fup.Links.fupPass root := funext (fun _ => rfl)
  simpa only [he,fanMoves_eq] using
    Tile.Construction.Passes.Fan.Links.fupFan_serial root
        (Tile.Construction.Transport.BayWord.fanFinalState_done root) bay

/-- The first FUP station is also the first move of the entire FUP/FAN suffix. -/
theorem fupFan_head (root : Root) (bay : Fin 3)
    (c : Fin (root.fupWord 0).bits.length) (hc : c.val=0) :
    ((List.finRange 9).flatMap (fupMoves root)++fanMoves root bay).head?=
      (pieceMoves (.fupStation root 0 c)).head? := by
  have he : fupMoves root=Tile.Construction.Passes.Fup.Links.fupPass root := funext (fun _ => rfl)
  rw [he]
  have hh := Tile.Construction.Passes.Fup.Links.head?_flatMap (by decide : 0<9)
    (Tile.Construction.Passes.Fup.Links.fupPass root)
        (Tile.Construction.Passes.Fup.Links.fupPass_head root 0)
  have hwhole := Tile.Construction.Passes.Fup.Links.head?_append_of (m := fanMoves root bay) hh
  exact hwhole.trans ((Tile.Construction.Passes.Fup.Links.station0_head root 0 c hc).trans
    (Tile.Construction.Passes.Fup.Links.fupPass_head root 0)).symm

/-- The final return of the phase trunk launches the exact first FUP station. -/
theorem phases_fupFan_seam (root : Root) (bay : Fin 3) :
    Seam ((List.finRange (root.content.n+1)).flatMap (phaseMoves root))
      ((List.finRange 9).flatMap (fupMoves root)++fanMoves root bay) := by
  let phase : Fin (root.content.n+1) := Fin.last root.content.n
  have hL := Tile.Construction.Passes.Fup.Links.fupWord_length_pos root 0
  let c : Fin (root.fupWord 0).bits.length := ⟨0,hL⟩
  have hs : Seam
      (placed (root.phaseFrame phase.val) (Tile.Construction.Transport.TrunkTraces.phaseExit root
          phase).returnMoves)
      (pieceMoves (.fupStation root 0 c)) := by
    apply seam_of_indices
    intro hl hm
    have hi : (placed (root.phaseFrame phase.val)
        (Tile.Construction.Transport.TrunkTraces.phaseExit root phase).returnMoves).length-1+1=
      (placed (root.phaseFrame phase.val) (Tile.Construction.Transport.TrunkTraces.phaseExit root
          phase).returnMoves).length := by omega
    exact Tile.Construction.Return.KeyedReturnLinks.fup_seam root phase rfl c rfl _
      (by simpa only [Tile.Construction.Return.KeyedReturnLinks.placed,placed,SourcePiece.moves]
              using hi) hm
  exact seam_congr hs ((phases_serial root).2.trans (phaseMoves_last root phase))
    (fupFan_head root bay c rfl)

/-- Every consecutive tile in the full dispatch trunk has its positive physical parent link. -/
theorem trunkMoves_serial_proof (root : Root) (bay : Fin 3) : Serial (trunkMoves root bay) := by
  unfold trunkMoves
  rw [List.append_assoc]
  exact serial_append_of_seam (phases_serial root).1 (fupFan_serial root bay)
    (phases_fupFan_seam root bay)

section Selection

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length=1}
    {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}
    {cert : LineageCertificate code hcode hseed G alpha} {x : Position 2}
    {u : TileType 2 (GluePort code.Label)}

open Tile.Construction.Intake.SourceSelection

end Selection

end

end Tile.Construction.Intake.DeliveryPrefixParents



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Intake in
open Tile.Construction.Intake.DeliveryPrefixParents in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Blocks in
open Tile.Simulation in
open Tile.Construction.Tower.History in
open Tile.Construction.Prefix.Source in
open Tile.Construction.Passes.Cbp.Adm0 in
open Tile.Construction.Intake.DeliveryMoves in
open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame StringMove cbpData cbpStationOrigin) in
open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root CbpExit SourcePiece) in
open Tile.Construction.Intake.DeliveryLinks (Move Serial SLink Linked) in
open Tile.Construction.Passes.Fup.Links (Seam) in
open Tile.Construction.Passes.Cbp.StationLinks (stationMoves) in
theorem solution :
    ∀ (root : Root) (bay : Fin 3),
    Serial (trunkMoves root bay) :=
  @Tile.Construction.Intake.DeliveryPrefixParents.trunkMoves_serial_proof
end
