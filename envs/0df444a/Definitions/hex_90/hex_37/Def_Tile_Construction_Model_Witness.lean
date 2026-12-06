-- Prove2me | Definitions.hex_90.hex_37.Def_Tile_Construction_Model_Witness
-- name    : Tile_Construction_Model_Witness
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:59:59.557816+00:00
-- url     : https://prove2.me/theorems/90371a48-d6eb-472f-af97-431f224b5e08
-- title:
--   Tile.Construction.Model.Witness
-- statement:
--   The R5 witness skeleton: what is still owed for `t1u1_of_witnesses`.
--
--   Definition layer of module `Tile.Construction.Model.Witness` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Model/Witness.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_5f.hex_c0.Def_Tile_ATAM_PassService
import Definitions.hex_81.hex_95.Def_Tile_Simulation_ProgramData
import Definitions.hex_10.hex_e9.Def_Tile_Blocks_Content_part2
import Definitions.hex_c6.hex_77.Def_Tile_ATAM_Locality_part2
import Definitions.hex_ce.hex_8d.Def_Tile_Construction_Select_Sites
import Definitions.hex_e7.hex_34.Def_Tile_ATAM_PointwiseInvariant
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
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Hom.Basic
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
import Mathlib.Data.Finset.Basic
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
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.SuccPred
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.PNat.Xgcd
import Mathlib.Data.SProd
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.CoeSort
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.String.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Function.Defs
import Mathlib.Logic.Relation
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

set_option autoImplicit false

namespace Tile.Construction.Model.Witness

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Native.CommitDecoder

universe u

variable {L : Type} [DecidableEq L]

/-- **The per-code construction data (A0 and the A1 input).**

The seed is an emitted placement list (`ProgramData.seed`; the other two
fields of `ProgramData` are unused here, `decodeSeed_eq_of_seed_eq`) decoded
through the fixed numbering `index`, valid in the sense of
`ProgramData.SeedValid` (P13).  The scale is R5's `Tile.Construction.Model.Repr.blockScale n` (P14).
The representation is the §7 decoder (`Tile.Construction.Native.CommitLegal.positionalLayout`) on
the frozen R5 tables: centre cell, seed table, side gate, the SELECT commit cells of
`Tile.Construction.Select.Sites` (`4n²` flag sites per side, `station_coe`), take/pass classifiers,
and the positional entry table `Tile.Construction.Select.Sites.cand` (the candidate of a flag is its
ordinal in its segment; the SELECT row carries no tile-id bits).  The anchor of the
checkpoint normal form is the centre cell (P6/P15; `Tile.Construction.Model.Repr.centerOff n` in
R5). The propositions here are A1's seed-naming input, the pinning of the stations
and the P15 fact that no commit cell is the centre
(`station_ne_center_of_center_coe` discharges it for `center = centerOff n`). -/
structure R5CodeData (platform : TilePlatform 3 L) (index : PlatformTileIndex platform)
    (code : CanonicalTargetCode 2) (hcode : code.Valid) where
  /-- P14: the size parameter of the code. -/
  n : ℕ
  /-- P14: the block scale, a field so that the field types below do not unfold
  `Tile.Construction.Model.Repr.blockScale` (structure elaboration timed out on it). -/
  scale : ℕ+
  /-- P14: the block side is R5's `Tile.Construction.Model.Repr.blockScale n`. -/
  scale_eq : scale = Tile.Construction.Model.Repr.blockScale n
  /-- P13: the code's macroseed as an emitted placement list (SEEDC root at the
  race centre, the delivered DRP residues, anchors, scaffold and frame; R5.md
  §6.1).  Per the source analysis: the seed position `p₀` is arbitrary, every signed
  seed-centred cell `r` is placed at `Blocks.origin (blockScale n)
  (slice.embed p₀) + frameShift n + r` (never reduced modulo the block, so
  neighbour bands stay in neighbour blocks); the binding table `B(i,d,j)` is
  compiled from actual positive target bonds with the exporter's side
  convention made explicit (`comp.py` k = S,E,N,W names the receiving side and
  turns opposite to `Tile.Construction.Model.Scale.rot`); only the *productive* seed sides (a side
  with some binding partner) get a live branch, chosen by a four-bit branch
  mask with the hub's child-face subset rebuilt, so no unmatched side
  advertises a port whose chain could claim an anchor and stall undecoded.
  `macroseed.py` takes four bit words and is not this compiler. -/
  program : ProgramData
  /-- P13: the emitted seed is well formed, an assembly, and stable at
  temperature one on the platform (`ProgramSeedCertificate.checkB_sound`). -/
  seedValid : program.SeedValid index 1
  /-- P15/P6: the centre cell as a block offset (`Tile.Construction.Model.Repr.centerOff n` in
  R5). -/
  center : Blocks.Offset 3 scale
  /-- P15/P13: the seed table: which centre tile carries which target seed tile. -/
  seedOf : TileType 3 (GluePort L) → Option (TileType 2 (GluePort code.Label))
  /-- P15/P6: the side gate of a centre tile (`Tile.Construction.Model.Repr.raceSide` on the race
  stock). -/
  sideOf : TileType 3 (GluePort L) → Option (Fin 4)
  /-- P15/P9: the number of SELECT entries on each side. -/
  entryCount : Fin 4 → ℕ
  /-- P15/P9: every flag of the word is an entry: `4n²` sites per side. -/
  entryCount_eq : ∀ d, entryCount d = Tile.Construction.Select.Sites.siteCount n
  /-- P15/P9: the SELECT station cell of entry `k` on side `d`. -/
  station : Fin 4 → ℕ → Blocks.Offset 3 scale
  /-- P15/P9: the stations are the `R1_SA` commit cells of `Tile.Construction.Select.Sites`
  (coordinatewise, so that no field type mentions `Tile.Construction.Model.Repr.blockScale n`). -/
  station_coe : ∀ d k (i : Fin 3),
    ((station d k i : Fin scale) : ℕ) = ((Tile.Construction.Select.Sites.station n d k i : Fin _) :
        ℕ)
  /-- P15/P9: the take classifier of a station tile. -/
  IsTake : Fin 4 → ℕ → TileType 3 (GluePort L) → Prop
  /-- P15/P9: the pass classifier of a station tile. -/
  IsPass : Fin 4 → ℕ → TileType 3 (GluePort L) → Prop
  /-- P15/P9: take and pass are exclusive. -/
  take_not_pass : ∀ d k τ, IsTake d k τ → ¬ IsPass d k τ
  /-- P15: no in-range commit cell is the centre (different `z`;
  `station_ne_center_of_center_coe`). -/
  station_ne_center : ∀ d k, k < entryCount d → station d k ≠ center
  /-- **A1 (P15/P13)**: the seed table names tiles of the code's inventory. -/
  seed_names : ∀ τ t, seedOf τ = some t → t ∈ (code.system hcode).tileSet

namespace R5CodeData

variable {platform : TilePlatform 3 L} {index : PlatformTileIndex platform}
  {code : CanonicalTargetCode 2} {hcode : code.Valid}

/-- A0: the per-code simulator: the platform programmed with the code's seed
(`ProgramData.system`). -/
def simulator (D : R5CodeData platform index code hcode) : System 3 L :=
    D.program.system index 1 Nat.one_pos D.seedValid

/-- The §7 decoder on the frozen tables, with the positional entry table. -/
def layout (D : R5CodeData platform index code hcode) :
    CommitLayout (Blocks.Offset 3 D.scale) (TileType 3 (GluePort L)) (Fin 4)
      (TileType 2 (GluePort code.Label)) :=
  Tile.Construction.Native.CommitLegal.positionalLayout D.center D.seedOf D.sideOf D.entryCount
      D.station D.IsTake
    D.IsPass D.take_not_pass (Tile.Construction.Select.Sites.cand code D.n)

/-- A0: the representation is the §7 decoder read as a `Blocks.Representation`. -/
noncomputable def representation (D : R5CodeData platform index code hcode) :
    Blocks.Representation 3 2 D.scale (TileType 3 (GluePort L))
      (TileType 2 (GluePort code.Label)) :=
  D.layout.toRepresentation

/-- A0: the checkpoint anchor is the decoder's centre cell. -/
abbrev anchor (D : R5CodeData platform index code hcode) : Blocks.Offset 3 D.scale := D.center

/-- **A0 `programmed`**, by `ProgramData.system_programsAt`. -/
theorem programmed (D : R5CodeData platform index code hcode) : platform.ProgramsAt 1 D.simulator :=
  ProgramData.system_programsAt D.program index 1 Nat.one_pos D.seedValid

theorem temperatureOne (D : R5CodeData platform index code hcode) : D.simulator.TemperatureOne :=
    rfl

end R5CodeData

section Demand

variable {SL TL : Type} [DecidableEq SL] [DecidableEq TL] {scale : ℕ+} {U : System 3 SL}

/-- **The raw target demand** at `y`: `t` is an inventory tile of the target
and is enabled on the represented image, without packaging the image as a
target state (the source analysis §6). -/
def RawDemand (R : Blocks.Representation 3 2 scale (R5Service.Tile3 SL) (TileType 2 (GluePort TL)))
    (slice : Blocks.SliceEmbedding 2 3) (T : System 2 TL)
    (X : RawAssembly 3 (GluePort SL)) (y : Position 2) (t : TileType 2 (GluePort TL)) : Prop :=
  t ∈ T.tileSet ∧ EnabledAt T.temperature T.glue.interactionLaw (R.represented slice X) y t

/-- The physical cells that decide the target attachment test at `y`: the
macroblocks over `y` and its target neighbours. -/
def demandCells (scale : ℕ+) (slice : Blocks.SliceEmbedding 2 3) (y : Position 2) :
    Finset (Position 3) :=
  (attachmentRegion y).biUnion fun z => Blocks.cells scale (slice.embed z)

/-- The attachment views of every candidate move cell of an envelope. -/
def moveHalo (W : Finset (Position 3)) : Finset (Position 3) :=
  W.biUnion fun p => attachmentRegion p

omit [DecidableEq SL] in
/-- A raw demand reads only `demandCells`. -/
theorem rawDemand_iff_of_eqOn
    (R : Blocks.Representation 3 2 scale (R5Service.Tile3 SL) (TileType 2 (GluePort TL)))
    (slice : Blocks.SliceEmbedding 2 3) (T : System 2 TL)
    (y : Position 2) (t : TileType 2 (GluePort TL)) {X Y : RawAssembly 3 (GluePort SL)}
    (h : ∀ p ∈ demandCells scale slice y, X p = Y p) :
    RawDemand R slice T X y t ↔ RawDemand R slice T Y y t := by
  have hview : SameAttachmentView (R.represented slice X) (R.represented slice Y) y := by
    intro z hz
    show R.decode (Blocks.extract scale X (slice.embed z)) =
      R.decode (Blocks.extract scale Y (slice.embed z))
    exact congrArg R.decode (Blocks.extract_eq_of_eq_on_cells scale X Y (slice.embed z)
      fun p hp => h p (Finset.mem_biUnion.mpr ⟨z, hz, hp⟩))
  unfold RawDemand
  exact and_congr Iff.rfl (enabledAt_iff_of_sameAttachmentView hview t)

variable (R : Blocks.Representation 3 2 scale (R5Service.Tile3 SL) (TileType 2 (GluePort TL)))
  (slice : Blocks.SliceEmbedding 2 3)
  (M : R5Service.Model U (TileType 2 (GluePort TL))) (T : System 2 TL)

/-- **The omega step** (the source analysis §3, §6): stabilize the demand cells and the
envelope's attachment views at one finite stage *before* choosing the move,
transfer the limit demand down, take the finite-stage move inside the
envelope, and transfer its complete attachment view back up.  No monotonicity
of `CanAttach`, no fairness, no limit world.  Only the envelope is used. -/
theorem omega_move_of_finiteDemandMoves (E : Position 2 → Finset (Position 3))
    (hfinite : ∀ st : U.State, U.FiniteProduces U.seedState st →
      ∀ (y : Position 2) (t : TileType 2 (GluePort TL)), RawDemand R slice T st.1 y t →
        ∃ (p : Position 3) (tile : R5Service.Tile3 SL), p ∈ E y ∧ U.CanAttach st p tile)
    (run : U.OmegaSequence U.seedState) (y : Position 2) (t : TileType 2 (GluePort TL))
    (hdemand : RawDemand R slice T (run.limitRaw U) y t) :
    ∃ (p : Position 3) (tile : R5Service.Tile3 SL), U.CanAttach (run.limitState U) p tile := by
  obtain ⟨N, hN⟩ :=
    System.OmegaSequence.finite_eventually_eq_limitRaw U run
      (demandCells scale slice y ∪ moveHalo (E y))
  have hread : ∀ p ∈ demandCells scale slice y, (run.state N).1 p = run.limitRaw U p :=
    fun p hp => hN N le_rfl p (Finset.mem_union.mpr (Or.inl hp))
  have hdN : RawDemand R slice T (run.state N).1 y t :=
    (rawDemand_iff_of_eqOn R slice T y t hread).mpr hdemand
  obtain ⟨p, tile, hp, hcan⟩ :=
    hfinite (run.state N) (System.omega_stage_finiteProduces U run N) y t hdN
  have hview : SameAttachmentView (run.state N).1 (run.limitRaw U) p :=
    fun q hq => hN N le_rfl q
      (Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨p, hp, hq⟩)))
  exact ⟨p, tile, And.intro hcan.1 ((enabledAt_iff_of_sameAttachmentView hview tile).mp hcan.2)⟩

end Demand

section FiniteStep

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

variable {simulatorDim targetDim : ℕ} {scale : ℕ+} {TargetLabel : Type*}

end FiniteStep

namespace R5Residuals

variable {platform : TilePlatform 3 L} {index : PlatformTileIndex platform}
  {code : CanonicalTargetCode 2} {hcode : code.Valid}

end R5Residuals

end Tile.Construction.Model.Witness

namespace Tile.Construction.Model.Witness

end Tile.Construction.Model.Witness


