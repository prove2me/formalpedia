-- Prove2me | solution 1 for Tile.Construction.Passes.Cbp.FiniteEnvelopeMove.caseNoHead_of_delivery
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-28T02:51:39.292393+00:00
-- url     : https://prove2.me/submissions/af6391ab-7a59-4564-8b74-5e14fc6a38f1

import Theorems.hex_3c.hex_77.Thm_Tile_Construction_Transport_SenderPrime_inv_all
import Theorems.hex_42.hex_50.Thm_Tile_Construction_Intake_ReceiverCube_receiverCube
import Definitions.hex_ce.hex_46.Def_Tile_Construction_Tower_HseExtraction_grp
import Theorems.hex_99.hex_d4.Thm_Tile_Construction_Return_Take_noPostSelectBeforeDecode_of_encoded
import Definitions.hex_91.hex_1e.Def_Tile_Construction_Passes_Cbp_MaterialStep_grp
import Definitions.hex_a5.hex_b5.Def_Tile_Construction_Invariant_CleanRoot_grp
import Theorems.hex_a5.hex_b7.Thm_Tile_Construction_Dispatch_Cube_registrationEnvelope_of_outgoing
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
import Aesop.Search.Queue
import Batteries.Data.Fin.Lemmas
import Init.Classical
import Init.Control.Id
import Init.Core
import Init.Data.Array.Basic
import Init.Data.Array.DecidableEq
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
import Init.Data.List.Attach
import Init.Data.List.Basic
import Init.Data.List.FinRange
import Init.Data.List.Lemmas
import Init.Data.List.OfFn
import Init.Data.List.Perm
import Init.Data.List.Zip
import Init.Data.Nat.Basic
import Init.Data.Nat.Bitwise.Basic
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
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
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
import Init.Ext
import Init.GetElem
import Init.Omega.Coeffs
import Init.Omega.Constraint
import Init.Omega.IntList
import Init.Omega.LinearCombo
import Init.Prelude
import Init.PropLemmas
import Init.SizeOf
import Init.WF
import Mathlib
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Notation.Prod
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Defs
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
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
import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.SuccPred
import Mathlib.Data.PNat.Basic
import Mathlib.Data.PNat.Xgcd
import Mathlib.Data.SProd
import Mathlib.Data.Set.CoeSort
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.String.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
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
import Mathlib.Topology.MetricSpace.Antilipschitz
import Aesop.Tree.UnsafeQueue
import Batteries.Data.MLList.Basic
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
import Init.Data.String.Lemmas.Splits
import Init.Data.String.Lemmas.StringOrder
import Init.Data.Sum.Basic
import Init.Data.UInt.Basic
import Init.Data.UInt.BasicAux
import Init.Data.Vector.Basic
import Init.System.IO
import Init.Tactics
import Init.Util
import Init.WFExtrinsicFix
import Lean
import Lean.Elab.DocString.Builtin
import Lean.Elab.Tactic.Omega
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Fin
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Int
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Nat
import Mathlib.Algebra.CharZero.Defs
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
import Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk
import Mathlib.Computability.ContextFreeGrammar
import Mathlib.Computability.Partrec
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.Finset.Attach
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Int.Init
import Mathlib.Data.Int.SuccPred
import Mathlib.Data.List.Monad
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
import Mathlib.Tactic.Tauto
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
import Std.Data.String.ToNat
import Std.Http.Protocol.H1
import Std.Http.Test.Helpers
import Mathlib.Data.Nat.Nth
import Lean.Elab.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Progress.FirstMissing
section

set_option autoImplicit false

namespace Tile.Construction.Progress.FirstMissing

open Tile.ATAM Tile.Geometry

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- **First-missing rule** (M4 §0.3). Under stock membership, per-entry parents
and compatibility, if some listed tile is not present exactly, the first such
entry is vacant in `X` and attachable there. -/
theorem first_missing_canAttach (S : System d Label) (X : S.State)
    (script : List (Position d × TileType d (GluePort Label)))
    (stock : ∀ a ∈ script, a.2 ∈ S.tileSet)
    (parent : ∀ i : Fin script.length, ParentAt S X.1 script i)
    (compatible : Compatible X.1 script)
    (missing : ∃ a ∈ script, X.1 a.1 ≠ some a.2) :
    ∃ a ∈ script, X.1 a.1 = none ∧ S.CanAttach X a.1 a.2 := by
  classical
  have hex : ∃ n, ∃ h : n < script.length,
      X.1 (script.get ⟨n,h⟩).1 ≠ some (script.get ⟨n,h⟩).2 := by
    obtain ⟨a,ha,hne⟩ := missing
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ha
    exact ⟨i.val,i.isLt,hne⟩
  let n := Nat.find hex
  obtain ⟨hn,hmiss⟩ := Nat.find_spec hex
  have hmin : ∀ m < n, ∀ h : m < script.length,
      X.1 (script.get ⟨m,h⟩).1 = some (script.get ⟨m,h⟩).2 := by
    intro m hm h
    by_contra hne
    exact Nat.find_min hex hm ⟨h,hne⟩
  let i : Fin script.length := ⟨n,hn⟩
  have hmem : script.get i ∈ script := List.get_mem script i
  have hvac : X.1 (script.get i).1 = none := by
    rcases compatible _ hmem with h | h
    · exact h
    · exact (hmiss h).elim
  refine ⟨script.get i,hmem,hvac,stock _ hmem,?_⟩
  obtain ⟨e,neighbor,hbond,hsrc⟩ := parent i
  have hnb : X.1 (Position.translate e.step (script.get i).1) = some neighbor := by
    rcases hsrc with ⟨j,hj,hpos,htile⟩ | h
    · rw [← hpos,← htile]
      exact hmin j.val hj j.isLt
    · exact h
  apply enabledAt_of_singleSideSufficient hvac
  refine ⟨e,?_⟩
  unfold contribution
  rw [hnb]
  exact hbond

end Tile.Construction.Progress.FirstMissing



end

-- source: Tile.Construction.Progress.DemandSupport
section

set_option autoImplicit false

namespace Tile.Construction.Progress.DemandSupport

open Tile.ATAM Tile.Geometry Tile.Blocks

variable {SL TL : Type} [DecidableEq SL] [DecidableEq TL] {scale : ℕ+}

/-- **Demand reduction** (M4 §1, line 72). At temperature one a raw demand at
`y` has `y` undecoded and a face neighbour decoded to `u` with a positive bond
between the demanded `t` and `u` on that face. -/
theorem demand_support
    (R : Blocks.Representation 3 2 scale (R5Service.Tile3 SL) (TileType 2 (GluePort TL)))
    (slice : Blocks.SliceEmbedding 2 3) (T : System 2 TL) (hone : T.temperature = 1)
    {X : RawAssembly 3 (GluePort SL)} {y : Position 2} {t : TileType 2 (GluePort TL)}
    (h : Tile.Construction.Model.Witness.RawDemand R slice T X y t) :
    t ∈ T.tileSet ∧ R.represented slice X y = none ∧
      ∃ (e : Direction 2) (u : TileType 2 (GluePort TL)),
        R.represented slice X (Position.translate e.step y) = some u ∧
          0 < bondStrength T.glue.interactionLaw t u e := by
  obtain ⟨ht,hen⟩ := h
  rw [hone] at hen
  obtain ⟨hvac,e,hside⟩ := (enabledAt_one_iff _ _ _ _).mp hen
  refine ⟨ht,hvac,e,?_⟩
  unfold SupportingSide contribution at hside
  rcases hx : R.represented slice X (Position.translate e.step y) with _ | u
  · rw [hx] at hside
    exact (Nat.lt_irrefl 0 hside).elim
  · rw [hx] at hside
    exact ⟨u,rfl,hside⟩

/-- `B(y) ⊆ E_y`. -/
theorem cells_subset_demandCells_self (slice : Blocks.SliceEmbedding 2 3) (y : Position 2) :
    Blocks.cells scale (slice.embed y) ⊆ Tile.Construction.Model.Witness.demandCells scale slice
        y := by
  intro p hp
  exact Finset.mem_biUnion.mpr ⟨y,mem_attachmentRegion_self y,hp⟩

/-- `B(y + e) ⊆ E_y` for every face `e` of the target lattice. -/
theorem cells_subset_demandCells_neighbor (slice : Blocks.SliceEmbedding 2 3) (y : Position 2)
    (e : Direction 2) :
    Blocks.cells scale (slice.embed (Position.translate e.step y)) ⊆
      Tile.Construction.Model.Witness.demandCells scale slice y := by
  intro p hp
  exact Finset.mem_biUnion.mpr ⟨_,mem_attachmentRegion_neighbor y e,hp⟩

/-- Membership in `B(y)` by block index. -/
theorem mem_demandCells_of_blockIndex (slice : Blocks.SliceEmbedding 2 3) (y : Position 2)
    {p : Position 3} (hp : Blocks.blockIndex scale p = slice.embed y) :
    p ∈ Tile.Construction.Model.Witness.demandCells scale slice y :=
  cells_subset_demandCells_self slice y ((Blocks.mem_cells_iff scale _ p).mpr hp)

/-- Membership in `B(y + e)` by block index. -/
theorem mem_demandCells_of_blockIndex_neighbor (slice : Blocks.SliceEmbedding 2 3)
    (y : Position 2) (e : Direction 2) {p : Position 3}
    (hp : Blocks.blockIndex scale p = slice.embed (Position.translate e.step y)) :
    p ∈ Tile.Construction.Model.Witness.demandCells scale slice y :=
  cells_subset_demandCells_neighbor slice y e ((Blocks.mem_cells_iff scale _ p).mpr hp)

end Tile.Construction.Progress.DemandSupport



end

-- source: Tile.Construction.Invariant.RootOwnership
section

set_option autoImplicit false

namespace Tile.Construction.Invariant.RootOwnership

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.DecoderWitness

open Tile.Construction.Prefix.Source Tile.Construction.Passes.Cbp.Adm0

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

section Layout

variable (code : CanonicalTargetCode 2) (hcode : code.Valid) (hseed : code.seed.length = 1)

end Layout

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- Every tile of the final state of an actual history is an initial seed
tile or the tile of one of its noninitial occurrences, at that cell. -/
theorem final_seed_or_occurrence {source : (simulator code hcode hseed).State}
    (history : SourceHistory code hcode hseed source)
    {p : Position 3} {t : TileType 3 (GluePort String)} (h : source.1 p = some t) :
    (simulator code hcode hseed).seed p = some t ∨
      ∃ o : history.NonseedOccurrence,
        (history.placement o).position = p ∧ (history.placement o).tile = t := by
  cases history with
  | finite placements run =>
    rcases run.start_value_or_exists_placement _ h with hstart | ⟨pl,hmem,hpos,htile⟩
    · left; rw [← seedState_raw]; exact hstart
    · obtain ⟨i,hi⟩ := List.mem_iff_get.mp hmem
      right
      refine ⟨i,?_,?_⟩
      · change (placements.get i).position = p
        rw [hi]; exact hpos
      · change (placements.get i).tile = t
        rw [hi]; exact htile
  | omega src trace finish_eq =>
    rw [← finish_eq,System.OmegaSequence.limitState_val] at h
    obtain ⟨stage,hstage⟩ := (src.limitRaw_eq_some_iff (simulator code hcode hseed) p t).mp h
    rcases (trace.prefixRun stage).start_value_or_exists_placement _ hstage with
      hstart | ⟨pl,hmem,hpos,htile⟩
    · left; rw [← seedState_raw]; exact hstart
    · unfold System.OmegaCausalProjection.OmegaPlacementTrace.prefixPlacements at hmem
      obtain ⟨i,hi⟩ := List.mem_ofFn.mp hmem
      right
      refine ⟨(i.val : Nat),?_,?_⟩
      · change (trace.placement i.val).position = p
        rw [hi]; exact hpos
      · change (trace.placement i.val).tile = t
        rw [hi]; exact htile

/-- The slice embedding is injective (it has a left inverse). -/
theorem embed_injective : Function.Injective (Tile.Construction.Encoding.GridLayout.slice.embed) :=
  Tile.Construction.Encoding.GridLayout.slice.project_embed.injective

end

end Tile.Construction.Invariant.RootOwnership



end

-- source: Tile.Construction.Progress.FiniteEnvelope
section

set_option autoImplicit false

namespace Tile.Construction.Progress.FiniteEnvelope

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.DecoderWitness

open Tile.Construction.Prefix.Source Tile.Construction.Passes.Cbp.Adm0

open Tile.Construction.Platform.Semantics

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

section State

variable {source : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed source} {raw : RawSkeleton history}

end State

/-- `B(y) ⊆ E_y`. -/
theorem inEnvelope_of_inCube {y : Position 2} {p : Position 3} (h : InCube code y p) :
    InEnvelope code y p :=
  Tile.Construction.Progress.DemandSupport.mem_demandCells_of_blockIndex
      Tile.Construction.Encoding.GridLayout.slice y h

end

end Tile.Construction.Progress.FiniteEnvelope



end

-- source: Tile.Construction.Progress.OwnerDescent
section

set_option autoImplicit false

namespace Tile.Construction.Progress.OwnerDescent

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Progress.FiniteEnvelope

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

section State

variable {source : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed source} {raw : RawSkeleton history}

end State

section Owner

open Tile.Construction.Passes.Out.OutgoingSource

end Owner

theorem postDescent_init (y : Position 2) (s : AuthSource code hcode hseed)
    (parent self : Tile.Construction.Passes.Out.OutgoingSource.EntryRef) (h : s.Initial parent self)
    (hP : PostDescent y s) : ReturnOf y s := by
  cases s with
  | receiver context role => exact (hP : False).elim
  | selectStation role choice => exact h.elim
  | selectReturn role choice => exact hP
  | dispatch role => exact h.elim
  | outgoing role => exact h.elim

theorem postDescent_edge (y : Position 2)
    (ref : Tile.Construction.Passes.Out.OutgoingSource.EntryRef)
    (s t : AuthSource code hcode hseed) (hedge : AuthSourceEdge ref s t)
    (hP : PostDescent y t) : ReturnOf y t ∨ PostDescent y s := by
  cases hedge with
  | receiver => exact (hP : False).elim
  | receiverSelect => exact (hP : False).elim
  | selectStation => exact (hP : False).elim
  | selectReset => exact Or.inl hP
  | selectReturn => exact Or.inl hP
  | selectDispatch before choice after root phase column trace piece body last word sender =>
    right
    change after.owner = y at hP
    change before.word.sender = y
    rw [dispatch_owner_root,piece] at hP
    rw [← sender]
    exact hP
  | dispatch before after edge =>
    right
    change after.owner = y at hP
    change before.owner = y
    rw [dispatch_successor_owner edge]; exact hP
  | dispatchOutgoing before after edge =>
    right
    change after.owner = y at hP
    change before.owner = y
    rw [dispatch_outgoing_owner edge]; exact hP
  | outgoing before after edge =>
    right
    change after.owner = y at hP
    change before.owner = y
    rw [outgoing_successor_owner edge]; exact hP
  | outgoingReceiver => exact (hP : False).elim

theorem returnOf_inv {y : Position 2} {s : AuthSource code hcode hseed} (hs : ReturnOf y s) :
    ∃ role choice, s = .selectReturn role choice ∧ role.word.sender = y := by
  cases s with
  | selectReturn role choice => exact ⟨role,choice,rfl,hs⟩
  | receiver => exact (hs : False).elim
  | selectStation => exact (hs : False).elim
  | dispatch => exact (hs : False).elim
  | outgoing => exact (hs : False).elim

section State2

variable {source : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed source} {raw : RawSkeleton history}

/-- Owner-`y` dispatch material has an earlier owner-`y` SELECT return. -/
theorem dispatch_selectPresent {ancestry : AuthenticatedAncestry raw} {y : Position 2}
    {child : history.NonseedOccurrence}
        {role : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence}
    (hreg : (ancestry.registration child).source = .dispatch role) (hy : role.owner = y) :
    SelectPresent ancestry y := by
  have hP : PostDescent y (ancestry.registration child).source := by rw [hreg]; exact hy
  obtain ⟨c,-,hQ⟩ := exists_ancestor (postDescent_init y) (postDescent_edge y) ancestry child hP
  obtain ⟨r,ch,hr,hs⟩ := returnOf_inv hQ
  exact ⟨c,Or.inr ⟨r,ch,hr,hs⟩⟩

end State2

end

end Tile.Construction.Progress.OwnerDescent



end

-- source: Tile.Construction.Progress.CaseHeadNoClaim
section

set_option autoImplicit false

namespace Tile.Construction.Progress.CaseHeadNoClaim

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Progress.FiniteEnvelope

open Tile.Construction.Progress.OwnerDescent

open Tile.Construction.Progress.ReceiverIdentity Tile.Construction.Invariant.RootOwnership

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

theorem embed_eq_of_cube {n : ℕ} {p : Position 3} {a b : Position 2}
    (ha : Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale n) p =
        Tile.Construction.Encoding.GridLayout.slice.embed a)
    (hb : Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale n) p =
        Tile.Construction.Encoding.GridLayout.slice.embed b) : a = b :=
  embed_injective (ha.symm.trans hb)

end

end Tile.Construction.Progress.CaseHeadNoClaim



end

-- source: Tile.Construction.Progress.CaseNoHead
section

set_option autoImplicit false

namespace Tile.Construction.Progress.CaseNoHead

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Progress.FiniteEnvelope

open Tile.Construction.Progress.OwnerDescent

open Tile.Construction.Progress.ReceiverIdentity Tile.Construction.Invariant.RootOwnership

open Tile.Construction.Progress.CaseHeadNoClaim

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

theorem parentAt_mono {S : System 3 String} {G X : RawAssembly 3 (GluePort String)}
    (hsub : Configuration.IsSubconfiguration G X)
    {script : List (Position 3 × TileType 3 (GluePort String))} {i : Fin script.length}
    (h : Tile.Construction.Progress.FirstMissing.ParentAt S G script i) :
        Tile.Construction.Progress.FirstMissing.ParentAt S X script i := by
  obtain ⟨e,nb,hb,hsrc⟩ := h
  refine ⟨e,nb,hb,?_⟩
  rcases hsrc with h | h
  · exact Or.inl h
  · exact Or.inr (hsub _ _ h)

/-- **Case §2.1** from its residuals. -/
theorem caseNoHead_of (h1 : code.temperature = 1)
    (envelope : RegistrationEnvelope code hcode hseed)
    (noPost : NoPostSelectBeforeDecode code hcode hseed)
    (extraction : DecodedOwnerExtraction code hcode hseed)
    (delivery : DeliveryScriptLocal code hcode hseed) :
    CaseNoHead code hcode hseed := by
  classical
  intro st placements run raw ancestry materials y t hdemand ⟨hnr,hnc,hns⟩
  obtain ⟨ht,hund,e,u,hx,hbond⟩ := Tile.Construction.Progress.DemandSupport.demand_support _ _ _
    (by rw [CanonicalTargetCode.system_temperature]; exact h1) hdemand
  obtain ⟨G,alpha,cert,hext⟩ :=
    extraction st placements run raw ancestry materials y hund hnr hnc hns e u hx
  obtain ⟨script,side,-,⟨pre,hpre⟩,hvacG,hstock,hpar,hcompatG,hin⟩ :=
    delivery st placements run raw ancestry materials y hund hnr hnc hns t ht e u hx hbond G alpha
        cert
      hext
  obtain ⟨-,hsub,hseedG,homit⟩ := hext
  set x := Position.translate e.step y with hxdef
  have hxdec : (representation code hcode hseed).represented
      Tile.Construction.Encoding.GridLayout.slice st.1 x ≠ none := by
    rw [hx]; exact Option.some_ne_none _
  /- Locality: every occupant of X on B(x) ∪ B(y) is in G. -/
  have retained : ∀ p τ, (InCube code x p ∨ InCube code y p) → st.1 p = some τ → G.1 p =
      some τ := by
    intro p τ hp hτ
    by_contra hG
    rcases final_seed_or_occurrence (SourceHistory.finite placements run) hτ with
        hsp | ⟨o,hpos,htile⟩
    · exact hG (hseedG p τ hsp)
    · have hund' := homit o (by rw [hpos,htile]; exact hG)
      have hnode := (ancestry.registration o).node_eq
      have henv := envelope st (SourceHistory.finite placements run) raw ancestry materials o
      rw [hpos] at henv
      -- an undecoded owner sitting in its own cube, inside B(x) ∪ B(y), is y
      have own : ∀ b : Position 2, (ancestry.registration o).source.owner = b →
          Blocks.blockIndex (Tile.Construction.Model.Repr.blockScale code.tiles.length) p =
            Tile.Construction.Encoding.GridLayout.slice.embed b → b = y := by
        intro b hb hcube
        rcases hp with hpx | hpy
        · exfalso
          have hbx : b = x := embed_eq_of_cube hcube hpx
          rw [hb,hbx] at hund'
          exact hxdec hund'
        · exact embed_eq_of_cube hcube hpy
      generalize hs : (ancestry.registration o).source = s at hnode henv hund' own
      cases s with
      | receiver c' r' =>
        have hmv : r'.move.1 = p := by
          have := congrArg Prod.fst hnode
          simp only [AuthSource.move] at this
          rw [this,hpos]
        have hy' := own c'.receiver rfl (hmv ▸ Tile.Construction.Intake.ReceiverCube.receiverCube c'
            r')
        exact hnr ⟨o,c',r',hs,hy'⟩
      | selectStation sr ch =>
        rcases henv with hin' | ⟨hf,-⟩
        · exact hns ⟨o,Or.inl ⟨sr,ch,hs,own _ rfl hin'⟩⟩
        · exact hf
      | selectReturn sr ch =>
        rcases henv with hin' | ⟨hf,-⟩
        · exact hns ⟨o,Or.inr ⟨sr,ch,hs,own _ rfl hin'⟩⟩
        · exact hf
      | dispatch dr =>
        rcases henv with hin' | ⟨hf,-⟩
        · exact hns (dispatch_selectPresent hs (own _ rfl hin'))
        · exact hf
      | outgoing orr =>
        have hP : PostDescent orr.owner (ancestry.registration o).source := by
          rw [hs]; rfl
        obtain ⟨c,-,hQ⟩ := exists_ancestor (postDescent_init orr.owner) (postDescent_edge orr.owner)
          ancestry o hP
        obtain ⟨r,ch,hr,hsender⟩ := returnOf_inv hQ
        have := noPost st placements run raw ancestry materials c r ch hr
        rw [hsender] at this
        exact this hund'
  have hcompat : Tile.Construction.Progress.FirstMissing.Compatible st.1 script := by
    intro a ha
    rcases hval : st.1 a.1 with _ | τ
    · exact Or.inl rfl
    · right
      have hG := retained a.1 τ (hin a ha) hval
      rcases hcompatG a ha with h | h
      · rw [h] at hG; cases hG
      · rw [h] at hG; exact hG.symm ▸ rfl
  have hheadMem : (headSite code.tiles.length y side,headTile side) ∈ script := by
    rw [hpre]; exact List.mem_append_right _ (List.mem_singleton_self _)
  have hmissing : ∃ a ∈ script, st.1 a.1 ≠ some a.2 := by
    refine ⟨_,hheadMem,?_⟩
    intro hval
    have hG := retained _ _ (hin _ hheadMem) hval
    rw [hvacG] at hG
    cases hG
  have hstock' : ∀ a ∈ script, a.2 ∈ (simulator code hcode hseed).tileSet := by
    intro a ha
    rw [Tile.Construction.Platform.Construction.simulator_stock]
    exact hstock a ha
  obtain ⟨a,ha,-,hcan⟩ := Tile.Construction.Progress.FirstMissing.first_missing_canAttach
    (simulator code hcode hseed) st script hstock' (fun i => parentAt_mono hsub (hpar i))
    hcompat hmissing
  refine ⟨a.1,a.2,?_,hcan⟩
  rcases hin a ha with hax | hay
  · exact Tile.Construction.Progress.DemandSupport.mem_demandCells_of_blockIndex_neighbor
      Tile.Construction.Encoding.GridLayout.slice y e hax
  · exact inEnvelope_of_inCube hay

end

end Tile.Construction.Progress.CaseNoHead



end

-- source: Tile.Construction.Progress.CaseAssembly
section

set_option autoImplicit false

namespace Tile.Construction.Progress.CaseAssembly

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Invariant.RootOwnership Tile.Construction.Progress.FiniteEnvelope

open Tile.Construction.Progress.CaseHeadNoClaim

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem caseNoHead_reduced (h1 : code.temperature = 1)
    (out : Tile.Construction.Dispatch.Anchor.OutgoingFromDispatch code hcode hseed)
    (roots : Tile.Construction.Dispatch.Anchor.RootsCanonical code hcode hseed)
    (noPost : Tile.Construction.Progress.CaseNoHead.NoPostSelectBeforeDecode code hcode hseed)
    (extraction : Tile.Construction.Progress.CaseNoHead.DecodedOwnerExtraction code hcode hseed)
    (delivery : Tile.Construction.Progress.CaseNoHead.DeliveryScriptLocal code hcode hseed) :
    CaseNoHead code hcode hseed :=
  Tile.Construction.Progress.CaseNoHead.caseNoHead_of h1
      (Tile.Construction.Dispatch.Cube.registrationEnvelope_of_outgoing out roots)
    noPost extraction delivery

end Tile.Construction.Progress.CaseAssembly



end

-- source: Tile.Construction.Progress.DecodedOwnerExtraction
section

set_option autoImplicit false

namespace Tile.Construction.Progress.DecodedOwnerExtraction

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Tower.KeptHistory

open Tile.Construction.Tower.HseKeep

open Tile.Construction.Tower.HseKeptAncestry Tile.Construction.Tower.HseKeptMaterials

open Tile.Construction.Tower.HseExtraction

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

/-- The represented image of a producible simulator state is the raw
assembly of a producible target state (decoded seed plus commit soundness). -/
theorem image_state (commit : RepresentationCommitSound.CommitAttachable
      (representation code hcode hseed) Tile.Construction.Encoding.GridLayout.slice
      (simulator code hcode hseed) (code.system hcode))
    (st : (simulator code hcode hseed).State)
    (hst : (simulator code hcode hseed).Producible st) :
    ∃ alpha : (code.system hcode).State, (code.system hcode).Producible alpha ∧
      alpha.1 = (representation code hcode hseed).represented
          Tile.Construction.Encoding.GridLayout.slice st.1 :=
  Tile.Simulation.Simulation.representedImageSound_of_paperOneStepCommitSound
    (Tile.Construction.Platform.Semantics.decodedSeed code hcode hseed)
    (RepresentationCommitSound.paperOneStepCommitSound_of_commitAttachable _ _ _ _ commit)
    st hst

/-- **`DecodedOwnerExtraction`** from the field premises `CleanAndRootOwnership`
and `CommitAttachable`: the kept history of the decoded-owner occurrences. -/
theorem decodedOwnerExtraction_of (clean : CleanAndRootOwnership code hcode hseed)
    (commit : RepresentationCommitSound.CommitAttachable
      (representation code hcode hseed) Tile.Construction.Encoding.GridLayout.slice
      (simulator code hcode hseed) (code.system hcode)) :
    Tile.Construction.Progress.CaseNoHead.DecodedOwnerExtraction code hcode hseed := by
  intro st placements run raw ancestry materials y _ _ _ _ e u _
  let cX := finiteCertificate clean ancestry materials
  let K := keptHistory cX.history cX.raw (Keep cX) (parentClosed cX)
  obtain ⟨alpha,-,halpha⟩ := image_state commit st (SourceHistory.finite placements run).producible
  refine ⟨K.state,alpha,lineageH cX K clean halpha.symm,halpha,K.state_le,
    fun p τ h => seed_sub K.hist.producible h,?_⟩
  intro o ho
  cases hown : (representation code hcode hseed).represented
      Tile.Construction.Encoding.GridLayout.slice st.1
      (ancestry.registration o).source.owner with
  | none => rfl
  | some t =>
    exfalso
    have hk : Keep cX o := ⟨t,hown⟩
    apply ho
    have hn := K.hist.nodeAtFinal (K.occ o hk)
    have hp : K.hist.placement (K.occ o hk) = (SourceHistory.finite placements run).placement o :=
      K.occ_placement o hk
    rw [hp] at hn
    exact hn

end

end Tile.Construction.Progress.DecodedOwnerExtraction



end

-- source: Tile.Construction.Transport.SenderPrime
section

set_option autoImplicit false

namespace Tile.Construction.Transport.SenderPrime

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Passes.Out.CarriedWord (Content Marks render stage selInMarks outMarks outSide digVal pfxMarks sTarget)

open Tile.Construction.Select.SiteIndex (bits)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Invariant.ParentPresent Tile.Construction.Invariant.SourceAncestry

open Tile.Construction.Prefix.DecoderWitness Tile.Construction.Transport.WitnessTransport Tile.Construction.Invariant.ReceiverInput

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (Certificate Valid)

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

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history}

/-- **`CdInputEncoded`** (consumer 2). -/
theorem cdInputEncoded (F : ChainFacts code hcode hseed) :
    Tile.Construction.Take.Decode.CdInputEncoded code hcode hseed := by
  intro st placements run raw ancestry _materials src context index hsrc
  have hinv := inv_all F ancestry src
  rw [hsrc] at hinv
  obtain ⟨-, -, -, -, p, s, -, hEnc, -⟩ := hinv
  exact ⟨p, s, hEnc⟩

/-- **`RootsCanonical`** (consumer 5, `RenderedEq` form). -/
theorem rootsCanonical (F : ChainFacts code hcode hseed) :
    Tile.Construction.Dispatch.Anchor.RootsCanonical code hcode hseed := by
  intro source history raw ancestry _materials child
  have hinv := inv_all F ancestry child
  generalize hs : (ancestry.registration child).source = s at hinv ⊢
  cases s with
  | dispatch d => exact hinv.2.1
  | _ => trivial

end

end Tile.Construction.Transport.SenderPrime



end

-- source: Tile.Construction.Passes.Cbp.FiniteEnvelopeMove
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.FiniteEnvelopeMove

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.DecoderWitness

open Tile.Construction.Prefix.Source Tile.Construction.Passes.Cbp.Adm0

open Tile.Construction.Platform.Semantics

open Tile.Construction.Progress.FiniteEnvelope Tile.Construction.Invariant.RootOwnership

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

/-- CaseNoHead with every input except the delivery prefix supplied. -/
theorem caseNoHead_of_delivery_proof {code : CanonicalTargetCode 2} {hcode : code.Valid}
    {hseed : code.seed.length = 1} (h1 : code.temperature = 1)
    (clean : CleanAndRootOwnership code hcode hseed)
    (commit : RepresentationCommitSound.CommitAttachable (representation code hcode hseed)
      Tile.Construction.Encoding.GridLayout.slice (simulator code hcode hseed) (code.system hcode))
    (delivery : Tile.Construction.Progress.CaseNoHead.DeliveryScriptLocal code hcode hseed) :
    CaseNoHead code hcode hseed :=
  Tile.Construction.Progress.CaseAssembly.caseNoHead_reduced h1
      Tile.Construction.Passes.Out.OutgoingEnvelope.outgoingFromDispatch
    (Tile.Construction.Transport.SenderPrime.rootsCanonical
        (Tile.Construction.Invariant.CleanRoot.chainFacts code hcode hseed))
    (Tile.Construction.Return.Take.noPostSelectBeforeDecode_of_encoded
      (Tile.Construction.Transport.SenderPrime.cdInputEncoded
          (Tile.Construction.Invariant.CleanRoot.chainFacts code hcode hseed)))
    (Tile.Construction.Progress.DecodedOwnerExtraction.decodedOwnerExtraction_of clean commit)
        delivery

end Tile.Construction.Passes.Cbp.FiniteEnvelopeMove




end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Cbp in
open Tile.Construction.Passes.Cbp.FiniteEnvelopeMove in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Blocks in
open Tile.Simulation in
open Tile.Construction.Tower.History in
open Tile.Construction.Prefix.DecoderWitness in
open Tile.Construction.Prefix.Source in
open Tile.Construction.Passes.Cbp.Adm0 in
open Tile.Construction.Progress.FiniteEnvelope in
theorem solution :
    ∀ {code : CanonicalTargetCode 2} {hcode : code.Valid}
    {hseed : code.seed.length = 1} (h1 : code.temperature = 1)
    (clean : CleanAndRootOwnership code hcode hseed)
    (commit : RepresentationCommitSound.CommitAttachable (representation code hcode hseed)
      Tile.Construction.Encoding.GridLayout.slice (simulator code hcode hseed) (code.system hcode))
    (delivery : Tile.Construction.Progress.CaseNoHead.DeliveryScriptLocal code hcode hseed),
    CaseNoHead code hcode hseed :=
  @Tile.Construction.Passes.Cbp.FiniteEnvelopeMove.caseNoHead_of_delivery_proof
end
