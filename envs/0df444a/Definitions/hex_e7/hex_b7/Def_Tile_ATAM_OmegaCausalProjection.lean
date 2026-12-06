-- Prove2me | Definitions.hex_e7.hex_b7.Def_Tile_ATAM_OmegaCausalProjection
-- name    : Tile_ATAM_OmegaCausalProjection
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:51:05.040811+00:00
-- url     : https://prove2.me/theorems/e7b7bc17-c083-4bfb-ba8a-de7d21374541
-- title:
--   Tile.ATAM.OmegaCausalProjection
-- statement:
--   Coherent causal projection of an omega placement history.
--
--   Definition layer of module `Tile.ATAM.OmegaCausalProjection` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/ATAM/OmegaCausalProjection.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_94.hex_ba.Def_Tile_ATAM_CausalSandwich
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Infix
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation

namespace Tile

namespace ATAM

namespace System

namespace OmegaCausalProjection

noncomputable section

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

variable {S : System d Label} {start : S.State}

variable {source : S.OmegaSequence start}

/-- A fixed placement presentation of every transition in one strict omega
run.  `state_succ` records that the selected placement is exactly the source
transition, rather than merely another enabled event at the same stage. -/
structure OmegaPlacementTrace (S : System d Label) {start : S.State}
    (source : S.OmegaSequence start) where
  /-- The globally selected placement performed at source time `n`. -/
  placement : ℕ → S.Placement
  /-- The selected placement is enabled in the corresponding source stage. -/
  enabled : ∀ n, S.CanAttach (source.state n)
    (placement n).position (placement n).tile
  /-- Attaching the selected placement gives exactly the next source stage. -/
  state_succ : ∀ n, source.state (n + 1) =
    S.attachState (source.state n) (placement n).position (placement n).tile
      (enabled n)

theorem placementEvent_nonempty (source : S.OmegaSequence start)
    (n : ℕ) :
    ∃ placement : S.Placement,
      ∃ enabled : S.CanAttach (source.state n)
          placement.position placement.tile,
        source.state (n + 1) =
          S.attachState (source.state n) placement.position placement.tile
            enabled := by
  rcases (S.oneStep_iff_exists_canAttach
      (source.state n) (source.state (n + 1))).mp (source.step n) with
    ⟨position, tile, enabled, hstate⟩
  exact ⟨⟨position, tile⟩, enabled, hstate⟩

/-- Select one global placement function from the transitions of an omega
run.  Choice occurs only here, before any finite prefix is inspected. -/
def OmegaPlacementTrace.ofOmega (source : S.OmegaSequence start) :
    OmegaPlacementTrace S source where
  placement n := Classical.choose (placementEvent_nonempty source n)
  enabled n := Classical.choose
    (Classical.choose_spec (placementEvent_nonempty source n))
  state_succ n := Classical.choose_spec
    (Classical.choose_spec (placementEvent_nonempty source n))

namespace OmegaPlacementTrace

variable {source : S.OmegaSequence start}

/-- The first `n` globally fixed source placements, in source order.  Writing
the list as `ofFn` makes occurrence index and omega time the same number. -/
def prefixPlacements (trace : OmegaPlacementTrace S source) (n : ℕ) :
    List S.Placement :=
  List.ofFn fun i : Fin n => trace.placement i.1

/-- A source prefix contains exactly one selected placement per source time
strictly below its endpoint. -/
@[simp]
theorem length_prefixPlacements (trace : OmegaPlacementTrace S source)
    (n : ℕ) :
    (trace.prefixPlacements n).length = n := by
  simp [prefixPlacements]

/-- The source prefix ending at time zero contains no placements. -/
@[simp]
theorem prefixPlacements_zero (trace : OmegaPlacementTrace S source) :
    trace.prefixPlacements 0 = [] := by
  simp [prefixPlacements]

/-- Extending a source prefix appends exactly the globally selected event at
the old endpoint. -/
@[simp]
theorem prefixPlacements_succ (trace : OmegaPlacementTrace S source)
    (n : ℕ) :
    trace.prefixPlacements (n + 1) =
      trace.prefixPlacements n ++ [trace.placement n] := by
  simp only [prefixPlacements, List.ofFn_succ']
  simp only [Fin.val_castSucc, Fin.val_last, List.concat_eq_append]

/-- Looking up an occurrence in a source prefix recovers the globally fixed
placement carrying the same `Nat` time. -/
@[simp]
theorem prefixPlacements_get (trace : OmegaPlacementTrace S source) (n : ℕ)
    (occurrence : S.PlacementOccurrence (trace.prefixPlacements n)) :
      (trace.prefixPlacements n).get occurrence =
      trace.placement occurrence.1 := by
  rw [List.get_eq_getElem]
  simp only [prefixPlacements]
  rw [List.getElem_ofFn]

/-- The first `n` selected source events form a genuine placement run to the
actual `n`th omega stage.  This is a presentation of the existing source
dynamics, not a second transition relation. -/
theorem prefixRun (trace : OmegaPlacementTrace S source) (n : ℕ) :
    S.PlacementRun start (trace.prefixPlacements n) (source.state n) := by
  induction n with
  | zero =>
      have hnil : S.PlacementRun start [] start := PlacementRun.nil start
      simpa only [trace.prefixPlacements_zero, source.start] using hnil
  | succ n ih =>
      have hrun := ih.snoc S (trace.enabled n) (trace.state_succ n)
      simpa only [trace.prefixPlacements_succ] using hrun

end OmegaPlacementTrace

/-- A physical support parent for one global omega occurrence. -/
inductive OmegaSupportParent {start : S.State}
    {source : S.OmegaSequence start}
    (trace : OmegaPlacementTrace S source)
    (child : ℕ) where
  /-- A support tile already present in the source start state. -/
  | initial
      (parent : Geometry.Position d × TileType d (GluePort Label))
      (present : start.1 parent.1 = some parent.2)
  /-- A support tile placed at an earlier global source time. -/
  | prior (parent : ℕ) (before : parent < child)

namespace OmegaSupportParent

/-- The labeled tile node denoted by a global support-parent witness. -/
def node {start : S.State} {source : S.OmegaSequence start}
    {trace : OmegaPlacementTrace S source} {child : ℕ}
    (parent : OmegaSupportParent trace child) :
    Geometry.Position d × TileType d (GluePort Label) :=
  match parent with
  | .initial node _ => node
  | .prior occurrence _ =>
      ((trace.placement occurrence).position,
        (trace.placement occurrence).tile)

/-- Return the global occurrence index of a noninitial support parent. -/
def occurrence? {start : S.State} {source : S.OmegaSequence start}
    {trace : OmegaPlacementTrace S source} {child : ℕ}
    (parent : OmegaSupportParent trace child) : Option ℕ :=
  match parent with
  | .initial _ _ => none
  | .prior occurrence _ => some occurrence

end OmegaSupportParent

/-- A globally selected parent whose oriented bond alone reaches the system
threshold for the child occurrence. -/
structure OmegaCertifiedSupportEdge {start : S.State}
    {source : S.OmegaSequence start}
    (trace : OmegaPlacementTrace S source)
    (child : ℕ) where
  /-- The globally fixed initial or prior support parent. -/
  parent : OmegaSupportParent trace child
  /-- The oriented parent bond reaches the system's attachment threshold. -/
  threshold : ThresholdRouteStep S.temperature S.glue.interactionLaw
    parent.node
    ((trace.placement child).position, (trace.placement child).tile)

/-- One fixed threshold-sufficient physical edge for every omega occurrence. -/
structure OmegaPlacementSupportCertificate
    {start : S.State} {source : S.OmegaSequence start}
    (trace : OmegaPlacementTrace S source) where
  /-- The globally fixed threshold-sufficient edge supporting each child. -/
  support : ∀ child, OmegaCertifiedSupportEdge trace child

/-- A global dependency certificate separates the selected physical support
edge from construction-defined semantic causality.  Both kinds of occurrence
dependency point strictly backward in the source clock. -/
structure OmegaPlacementDependencyCertificate
    {start : S.State} {source : S.OmegaSequence start}
    (trace : OmegaPlacementTrace S source) where
  /-- The globally fixed physical support certificate. -/
  physical : OmegaPlacementSupportCertificate trace
  /-- Construction-defined semantic parenthood on global occurrence times. -/
  SemanticPredecessor : ℕ → ℕ → Prop
  /-- Every semantic parent occurs strictly before its child. -/
  semantic_before : ∀ {parent child},
    SemanticPredecessor parent child → parent < child

namespace OmegaPlacementDependencyCertificate

/-- The selected global physical-parent relation on source occurrences. -/
def SupportPredecessor {start : S.State} {source : S.OmegaSequence start}
    {trace : OmegaPlacementTrace S source}
    (certificate : OmegaPlacementDependencyCertificate trace)
    (parent child : ℕ) : Prop :=
  (certificate.physical.support child).parent.occurrence? = some parent

/-- The union of globally fixed physical support and semantic dependencies. -/
def Predecessor {start : S.State} {source : S.OmegaSequence start}
    {trace : OmegaPlacementTrace S source}
    (certificate : OmegaPlacementDependencyCertificate trace)
    (parent child : ℕ) : Prop :=
  certificate.SupportPredecessor parent child ∨
    certificate.SemanticPredecessor parent child

/-- A global keep predicate is downward closed when retaining a child also
retains its fixed physical parent and every declared semantic parent. -/
def DownwardClosed {start : S.State} {source : S.OmegaSequence start}
    {trace : OmegaPlacementTrace S source}
    (certificate : OmegaPlacementDependencyCertificate trace)
    (keep : ℕ → Prop) : Prop :=
  ∀ {parent child}, certificate.Predecessor parent child →
    keep child → keep parent

end OmegaPlacementDependencyCertificate

namespace OmegaPlacementTrace

/-- The labeled node of a finite-prefix occurrence is the node of the global
source occurrence with the same natural-number index. -/
@[simp]
theorem prefixOccurrence_node (trace : OmegaPlacementTrace S source) (n : ℕ)
    (occurrence : S.PlacementOccurrence (trace.prefixPlacements n)) :
    occurrence.node =
      ((trace.placement occurrence.1).position,
        (trace.placement occurrence.1).tile) := by
  unfold PlacementOccurrence.node PlacementOccurrence.placement
  rw [trace.prefixPlacements_get]

end OmegaPlacementTrace

/-- The selected occurrences in prefix `n` are exactly those whose global
`Nat` indices satisfy the one fixed keep predicate. -/
def keptPrefix (trace : OmegaPlacementTrace S source)
    (keep : ℕ → Prop) (n : ℕ) :
    Finset (S.PlacementOccurrence (trace.prefixPlacements n)) := by
  classical
  exact Finset.univ.filter fun occurrence => keep occurrence.1

/-- Prefix selection is a literal restriction of the global keep predicate. -/
@[simp]
theorem mem_keptPrefix (trace : OmegaPlacementTrace S source)
    (keep : ℕ → Prop) (n : ℕ)
    (occurrence : S.PlacementOccurrence (trace.prefixPlacements n)) :
    occurrence ∈ keptPrefix trace keep n ↔ keep occurrence.1 := by
  classical
  simp [keptPrefix]

def restrictSupportParentAux
    (trace : OmegaPlacementTrace S source)
    (n : ℕ)
    (child : S.PlacementOccurrence (trace.prefixPlacements n))
    (parent : OmegaSupportParent trace child.1) :
    S.PlacementSupportParent start (trace.prefixPlacements n) child := by
  cases parent with
  | initial node present =>
      exact PlacementSupportParent.initial node present
  | prior parent before =>
      have hchild : child.1 < n := by
        simpa only [trace.length_prefixPlacements] using child.2
      let parentOccurrence :
          S.PlacementOccurrence (trace.prefixPlacements n) :=
        ⟨parent, by
          simpa only [trace.length_prefixPlacements] using
            (lt_trans before hchild)⟩
      refine PlacementSupportParent.prior parentOccurrence ?_
      change parent < child.1
      exact before

def restrictSupportEdgeAux
    (trace : OmegaPlacementTrace S source)
    (n : ℕ)
    (child : S.PlacementOccurrence (trace.prefixPlacements n))
    (edge : OmegaCertifiedSupportEdge trace child.1) :
    S.CertifiedSupportEdge start (trace.prefixPlacements n) child := by
  rcases edge with ⟨parent, threshold⟩
  cases parent with
  | initial node present =>
      refine ⟨restrictSupportParentAux trace n child
        (OmegaSupportParent.initial node present), ?_⟩
      change ThresholdRouteStep S.temperature S.glue.interactionLaw
        node child.node
      rw [trace.prefixOccurrence_node]
      exact threshold
  | prior parent before =>
      refine ⟨restrictSupportParentAux trace n child
        (OmegaSupportParent.prior parent before), ?_⟩
      have hparentNode :
          (restrictSupportParentAux trace n child
            (OmegaSupportParent.prior parent before)).node =
            ((trace.placement parent).position,
              (trace.placement parent).tile) := by
        exact trace.prefixOccurrence_node _ _
      rw [hparentNode, trace.prefixOccurrence_node]
      exact threshold

theorem restrictSupportEdgeAux_occurrence_val
    (trace : OmegaPlacementTrace S source)
    (n : ℕ)
    (child : S.PlacementOccurrence (trace.prefixPlacements n))
    (edge : OmegaCertifiedSupportEdge trace child.1) :
    (restrictSupportEdgeAux trace n child edge).parent.occurrence?.map Fin.val =
      edge.parent.occurrence? := by
  rcases edge with ⟨parent, threshold⟩
  cases parent <;>
    simp [restrictSupportEdgeAux, restrictSupportParentAux,
      PlacementSupportParent.occurrence?, OmegaSupportParent.occurrence?]

def restrictSupportEdge
    {trace : OmegaPlacementTrace S source}
    (certificate : OmegaPlacementDependencyCertificate trace)
    (n : ℕ)
    (child : S.PlacementOccurrence (trace.prefixPlacements n)) :
    S.CertifiedSupportEdge start (trace.prefixPlacements n) child :=
  restrictSupportEdgeAux trace n child
    (certificate.physical.support child.1)

/-- Restrict one global dependency certificate to prefix `n`.  Physical
parents and semantic edges are transported by index; neither is reselected. -/
def OmegaPlacementDependencyCertificate.restrictToPrefix
    {trace : OmegaPlacementTrace S source}
    (certificate : OmegaPlacementDependencyCertificate trace)
    (n : ℕ) :
    S.PlacementDependencyCertificate (trace.prefixRun n) where
  support := ⟨fun child => restrictSupportEdge certificate n child⟩
  SemanticPredecessor parent child :=
    certificate.SemanticPredecessor parent.1 child.1
  semantic_before := by
    intro parent child hsemantic
    exact certificate.semantic_before hsemantic

/-- Reading the occurrence index of a restricted physical parent recovers
exactly the globally selected parent index.  `none` denotes initial support. -/
@[simp]
theorem restrictToPrefix_support_occurrence_val
    {trace : OmegaPlacementTrace S source}
    (certificate : OmegaPlacementDependencyCertificate trace)
    (n : ℕ)
    (child : S.PlacementOccurrence (trace.prefixPlacements n)) :
    ((certificate.restrictToPrefix n).support.support child).parent.occurrence?.map
        Fin.val =
      (certificate.physical.support child.1).parent.occurrence? := by
  exact restrictSupportEdgeAux_occurrence_val trace n child
    (certificate.physical.support child.1)

/-- Semantic dependency restriction is exactly pullback along `Fin.val`. -/
@[simp]
theorem restrictToPrefix_semantic_iff
    {trace : OmegaPlacementTrace S source}
    (certificate : OmegaPlacementDependencyCertificate trace)
    (n : ℕ)
    (parent child : S.PlacementOccurrence (trace.prefixPlacements n)) :
    (certificate.restrictToPrefix n).SemanticPredecessor parent child ↔
      certificate.SemanticPredecessor parent.1 child.1 := by
  rfl

/-- Global downward closure restricts to dependency downward closure in every
finite prefix.  The proof consumes the exact transported parent identities,
not merely the existence of some valid finite support. -/
theorem OmegaPlacementDependencyCertificate.restrictToPrefix_downwardClosed
    {trace : OmegaPlacementTrace S source}
    {certificate : OmegaPlacementDependencyCertificate trace}
    {keep : ℕ → Prop}
    (hclosed : certificate.DownwardClosed keep) (n : ℕ) :
    (certificate.restrictToPrefix n).DownwardClosed
      (keptPrefix trace keep n) := by
  intro parent child hpredecessor hchild
  have hkeepChild : keep child.1 :=
    (mem_keptPrefix trace keep n child).mp hchild
  have hglobal : certificate.Predecessor parent.1 child.1 := by
    rcases hpredecessor with hphysical | hsemantic
    · left
      unfold PlacementDependencyCertificate.SupportPredecessor at hphysical
      unfold OmegaPlacementDependencyCertificate.SupportPredecessor
      have hmapped := congrArg (Option.map Fin.val) hphysical
      simpa only [Option.map_some,
        restrictToPrefix_support_occurrence_val] using hmapped
    · exact Or.inr hsemantic
  exact (mem_keptPrefix trace keep n parent).mpr
    (hclosed hglobal hkeepChild)

/-- The globally fixed retained placements before source time `n`. -/
def retainedPlacements (trace : OmegaPlacementTrace S source)
    (keep : ℕ → Prop) (n : ℕ) : List S.Placement := by
  classical
  exact ((List.range n).filter keep).map trace.placement

theorem map_ofFn_fin_val (n : ℕ) :
    List.map Fin.val (List.ofFn fun i : Fin n => i) = List.range n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.ofFn_succ']
      simp only [List.map_append, List.map_singleton,
        Fin.val_last, List.concat_eq_append, List.range_succ]
      have hcast :
          List.map (@Fin.val (n + 1))
              (List.ofFn fun i : Fin n => i.castSucc) =
            List.map (@Fin.val n) (List.ofFn fun i : Fin n => i) := by
        rw [List.ofFn_comp']
        simp only [List.map_map]
        apply List.map_congr_left
        intro i hi
        exact Fin.val_castSucc i
      rw [hcast]
      exact congrArg (fun values => values ++ [n]) ih

/-- The finite projector's retained list is exactly the direct global
retained history, not an independently selected subtrace. -/
theorem retainedPlacements_eq_finite
    (trace : OmegaPlacementTrace S source)
    (keep : ℕ → Prop) (n : ℕ) :
    S.retainedPlacements (trace.prefixPlacements n)
        (keptPrefix trace keep n) =
      retainedPlacements trace keep n := by
  classical
  unfold System.retainedPlacements
  unfold retainedPlacements
  change
    List.map (fun occurrence =>
      (trace.prefixPlacements n).get occurrence)
      (List.filter (fun occurrence =>
        decide (occurrence ∈ keptPrefix trace keep n))
        (List.ofFn fun occurrence :
          S.PlacementOccurrence (trace.prefixPlacements n) => occurrence)) =
    List.map trace.placement
      (List.filter (fun index => decide (keep index)) (List.range n))
  have hnodes :
      List.map (fun occurrence :
        S.PlacementOccurrence (trace.prefixPlacements n) => occurrence.1)
        (List.ofFn fun occurrence => occurrence) = List.range n := by
    simpa only [trace.length_prefixPlacements] using
      map_ofFn_fin_val (trace.prefixPlacements n).length
  have hfilter :
      List.filter (fun occurrence =>
        decide (occurrence ∈ keptPrefix trace keep n))
          (List.ofFn fun occurrence :
            S.PlacementOccurrence (trace.prefixPlacements n) => occurrence) =
      List.filter (fun occurrence => decide (keep occurrence.1))
          (List.ofFn fun occurrence :
            S.PlacementOccurrence (trace.prefixPlacements n) => occurrence) := by
    apply List.filter_congr
    intro occurrence hoccurrence
    exact decide_eq_decide.mpr
      (mem_keptPrefix trace keep n occurrence)
  calc
    List.map (fun occurrence =>
        (trace.prefixPlacements n).get occurrence)
        (List.filter (fun occurrence =>
          decide (occurrence ∈ keptPrefix trace keep n))
          (List.ofFn fun occurrence :
            S.PlacementOccurrence (trace.prefixPlacements n) => occurrence)) =
      List.map (fun occurrence => trace.placement occurrence.1)
        (List.filter (fun occurrence => decide (keep occurrence.1))
          (List.ofFn fun occurrence :
            S.PlacementOccurrence (trace.prefixPlacements n) => occurrence)) := by
          rw [hfilter]
          apply List.map_congr_left
          intro occurrence hoccurrence
          rw [trace.prefixPlacements_get]
    _ = List.map trace.placement
        (List.filter (fun index => decide (keep index))
          (List.map (fun occurrence :
            S.PlacementOccurrence (trace.prefixPlacements n) => occurrence.1)
            (List.ofFn fun occurrence => occurrence))) := by
          rw [List.filter_map]
          simp only [List.map_map]
          apply List.map_congr_left
          intro occurrence hoccurrence
          rfl
    _ = List.map trace.placement
        (List.filter (fun index => decide (keep index)) (List.range n)) := by
          rw [hnodes]

/-- The finite causal sandwich obtained by restricting the one global
certificate and one global keep predicate to source prefix `n`. -/
def prefixSandwich
    (trace : OmegaPlacementTrace S source)
    (certificate : OmegaPlacementDependencyCertificate trace)
    (keep : ℕ → Prop)
    (hclosed : certificate.DownwardClosed keep)
    (n : ℕ) :
    S.FiniteCausalSandwich (trace.prefixRun n) (keptPrefix trace keep n) :=
  Classical.choice
    ((trace.prefixRun n).exists_finiteCausalSandwich S
      (certificate.restrictToPrefix n) (keptPrefix trace keep n)
      (certificate.restrictToPrefix_downwardClosed hclosed n))

/-- The legal state reached by the globally retained placements before source
time `n`. -/
def prefixCore
    (trace : OmegaPlacementTrace S source)
    (certificate : OmegaPlacementDependencyCertificate trace)
    (keep : ℕ → Prop)
    (hclosed : certificate.DownwardClosed keep)
    (n : ℕ) : S.State :=
  (prefixSandwich trace certificate keep hclosed n).core

/-- The prefix core is reached by exactly the direct global retained list,
in source order. -/
theorem prefixCore_retainedRun
    (trace : OmegaPlacementTrace S source)
    (certificate : OmegaPlacementDependencyCertificate trace)
    (keep : ℕ → Prop)
    (hclosed : certificate.DownwardClosed keep)
    (n : ℕ) :
    S.PlacementRun start (retainedPlacements trace keep n)
      (prefixCore trace certificate keep hclosed n) := by
  simpa only [prefixCore, retainedPlacements_eq_finite] using
    (prefixSandwich trace certificate keep hclosed n).retainedRun

end

end OmegaCausalProjection

end System

end ATAM

end Tile


