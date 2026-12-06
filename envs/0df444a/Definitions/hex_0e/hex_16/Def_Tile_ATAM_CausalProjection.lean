-- Prove2me | Definitions.hex_0e.hex_16.Def_Tile_ATAM_CausalProjection
-- name    : Tile_ATAM_CausalProjection
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:36:22.005197+00:00
-- url     : https://prove2.me/theorems/0e161cad-797b-4663-a523-0f2a05759499
-- title:
--   Tile.ATAM.CausalProjection
-- statement:
--   Causal projection of finite placement histories.
--
--   Definition layer of module `Tile.ATAM.CausalProjection` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/ATAM/CausalProjection.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_bb.hex_dc.Def_Tile_ATAM_FiniteRun_part3
import Definitions.hex_38.hex_ce.Def_Tile_ATAM_Replay_part3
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

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- An occurrence is an index in one fixed placement history.  Equal-looking
placement values at different list positions remain distinct occurrences. -/
abbrev PlacementOccurrence (S : System d Label)
    (placements : List S.Placement) := Fin placements.length

namespace PlacementOccurrence

/-- The placement stored at a chronological occurrence. -/
def placement {S : System d Label} {placements : List S.Placement}
    (occurrence : S.PlacementOccurrence placements) : S.Placement :=
  placements.get occurrence

/-- The position and tile label carried by a chronological occurrence. -/
def node {S : System d Label} {placements : List S.Placement}
    (occurrence : S.PlacementOccurrence placements) :
    Geometry.Position d × TileType d (GluePort Label) :=
  (occurrence.placement.position, occurrence.placement.tile)

/-- Strict chronological precedence between two occurrences of one run. -/
def Before {S : System d Label} {placements : List S.Placement}
    (first second : S.PlacementOccurrence placements) : Prop :=
  first.1 < second.1

end PlacementOccurrence

/-- A physical parent of an event is either present initially or is a strictly
earlier event in the same chronological history. -/
inductive PlacementSupportParent (S : System d Label) (start : S.State)
    (placements : List S.Placement)
    (child : S.PlacementOccurrence placements) where
  | initial
      (parent : Geometry.Position d × TileType d (GluePort Label))
      (present : start.1 parent.1 = some parent.2)
  | prior
      (parent : S.PlacementOccurrence placements)
      (before : parent.Before child)

namespace PlacementSupportParent

/-- The labeled physical node represented by a support-parent witness. -/
def node {S : System d Label} {start : S.State}
    {placements : List S.Placement} {child : S.PlacementOccurrence placements}
    (parent : S.PlacementSupportParent start placements child) :
    Geometry.Position d × TileType d (GluePort Label) :=
  match parent with
  | .initial node _ => node
  | .prior occurrence _ => occurrence.node

/-- Return the parent occurrence when the support parent was placed by the
run, and `none` when it was already present in the initial state. -/
def occurrence? {S : System d Label} {start : S.State}
    {placements : List S.Placement} {child : S.PlacementOccurrence placements}
    (parent : S.PlacementSupportParent start placements child) :
    Option (S.PlacementOccurrence placements) :=
  match parent with
  | .initial _ _ => none
  | .prior occurrence _ => some occurrence

end PlacementSupportParent

/-- A chosen physical parent whose single oriented bond reaches the system's
actual attachment threshold. -/
structure CertifiedSupportEdge (S : System d Label) (start : S.State)
    (placements : List S.Placement)
    (child : S.PlacementOccurrence placements) where
  /-- The initial-state node or earlier placement chosen to support `child`. -/
  parent : S.PlacementSupportParent start placements child
  /-- The chosen oriented bond alone reaches the system attachment threshold. -/
  threshold : ThresholdRouteStep S.temperature S.glue.interactionLaw
    parent.node child.node

/-- One threshold-sufficient physical support edge for every occurrence of a
genuine placement run. -/
structure PlacementSupportCertificate {S : System d Label}
    {start finish : S.State} {placements : List S.Placement}
    (run : S.PlacementRun start placements finish) where
  /-- A threshold-sufficient physical parent for every placement occurrence. -/
  support : ∀ child : S.PlacementOccurrence placements,
    S.CertifiedSupportEdge start placements child

namespace PlacementRun

end PlacementRun

/-- A dependency certificate stores physical support separately from
construction-specific semantic prerequisites, while requiring every semantic
edge to point strictly forward in the source chronology. -/
structure PlacementDependencyCertificate {S : System d Label}
    {start finish : S.State} {placements : List S.Placement}
    (run : S.PlacementRun start placements finish) where
  /-- The physical support certificate extracted from the placement run. -/
  support : S.PlacementSupportCertificate run
  /-- Construction-supplied semantic prerequisite edges between occurrences. -/
  SemanticPredecessor : S.PlacementOccurrence placements →
    S.PlacementOccurrence placements → Prop
  /-- Every semantic prerequisite is strictly earlier in the source chronology. -/
  semantic_before : ∀ {parent child}, SemanticPredecessor parent child →
    parent.Before child

namespace PlacementDependencyCertificate

/-- The direct physical predecessor relation selected by the support
certificate. -/
def SupportPredecessor {S : System d Label} {start finish : S.State}
    {placements : List S.Placement} {run : S.PlacementRun start placements finish}
    (certificate : S.PlacementDependencyCertificate run)
    (parent child : S.PlacementOccurrence placements) : Prop :=
  (certificate.support.support child).parent.occurrence? = some parent

/-- The union of physical support and explicit semantic predecessor edges. -/
def Predecessor {S : System d Label} {start finish : S.State}
    {placements : List S.Placement} {run : S.PlacementRun start placements finish}
    (certificate : S.PlacementDependencyCertificate run)
    (parent child : S.PlacementOccurrence placements) : Prop :=
  certificate.SupportPredecessor parent child ∨
    certificate.SemanticPredecessor parent child

/-- Physical support closure retains the chosen run occurrence supporting
every retained child. -/
def SupportClosed {S : System d Label} {start finish : S.State}
    {placements : List S.Placement} {run : S.PlacementRun start placements finish}
    (certificate : S.PlacementDependencyCertificate run)
    (keep : Finset (S.PlacementOccurrence placements)) : Prop :=
  ∀ {parent child}, certificate.SupportPredecessor parent child →
    child ∈ keep → parent ∈ keep

/-- Full downward closure retains both physical parents and declared semantic
predecessors of every retained child. -/
def DownwardClosed {S : System d Label} {start finish : S.State}
    {placements : List S.Placement} {run : S.PlacementRun start placements finish}
    (certificate : S.PlacementDependencyCertificate run)
    (keep : Finset (S.PlacementOccurrence placements)) : Prop :=
  ∀ {parent child}, certificate.Predecessor parent child →
    child ∈ keep → parent ∈ keep

/-- Full dependency closure implies the physical support closure required by
the generic projection theorem. -/
theorem DownwardClosed.supportClosed {S : System d Label}
    {start finish : S.State} {placements : List S.Placement}
    {run : S.PlacementRun start placements finish}
    {certificate : S.PlacementDependencyCertificate run}
    {keep : Finset (S.PlacementOccurrence placements)}
    (hclosed : certificate.DownwardClosed keep) :
    certificate.SupportClosed keep := by
  intro parent child hsupport hchild
  exact hclosed (Or.inl hsupport) hchild

/-- Every selected physical support predecessor is strictly earlier than its
child in the source history. -/
theorem support_before {S : System d Label} {start finish : S.State}
    {placements : List S.Placement} {run : S.PlacementRun start placements finish}
    (certificate : S.PlacementDependencyCertificate run)
    {parent child : S.PlacementOccurrence placements}
    (hsupport : certificate.SupportPredecessor parent child) :
    parent.Before child := by
  unfold SupportPredecessor at hsupport
  cases hparent : (certificate.support.support child).parent with
  | initial node present =>
      simp [hparent, PlacementSupportParent.occurrence?] at hsupport
  | prior occurrence hbefore =>
      simp [hparent, PlacementSupportParent.occurrence?] at hsupport
      subst parent
      exact hbefore

end PlacementDependencyCertificate

def placementOccurrences (S : System d Label)
    (placements : List S.Placement) : List (S.PlacementOccurrence placements) :=
  List.ofFn id

def retainedOccurrences (S : System d Label)
    (placements : List S.Placement)
    (keep : Finset (S.PlacementOccurrence placements)) :
    List (S.PlacementOccurrence placements) :=
  (placementOccurrences S placements).filter fun occurrence => occurrence ∈ keep

/-- Retain exactly the chosen occurrences, enumerated in increasing source
index order, and forget their indices back to ordinary placements. -/
def retainedPlacements (S : System d Label) (placements : List S.Placement)
    (keep : Finset (S.PlacementOccurrence placements)) : List S.Placement :=
  (retainedOccurrences S placements keep).map PlacementOccurrence.placement

theorem occurrence_eq_of_position_eq (S : System d Label)
    {start finish : S.State} {placements : List S.Placement}
    (run : S.PlacementRun start placements finish)
    {first second : S.PlacementOccurrence placements}
    (hposition : first.placement.position = second.placement.position) :
    first = second := by
  apply Fin.ext
  have hfirst : first.1 <
      (placements.map Placement.position).length := by
    simp [first.2]
  have hsecond : second.1 <
      (placements.map Placement.position).length := by
    simp [second.2]
  apply ((run.positions_nodup S).getElem_inj_iff
    (hi := hfirst) (hj := hsecond)).mp
  simpa [PlacementOccurrence.placement] using hposition

theorem retainedOccurrences_pairwise (S : System d Label)
    (placements : List S.Placement)
    (keep : Finset (S.PlacementOccurrence placements)) :
    (retainedOccurrences S placements keep).Pairwise
      PlacementOccurrence.Before := by
  have hall : (placementOccurrences S placements).Pairwise
      PlacementOccurrence.Before := by
    unfold placementOccurrences
    rw [List.pairwise_ofFn]
    intro first second hbefore
    simpa [PlacementOccurrence.Before] using hbefore
  exact hall.filter _

theorem mem_retainedOccurrences_iff (S : System d Label)
    {placements : List S.Placement}
    (keep : Finset (S.PlacementOccurrence placements))
    (occurrence : S.PlacementOccurrence placements) :
    occurrence ∈ retainedOccurrences S placements keep ↔
      occurrence ∈ keep := by
  simp [retainedOccurrences, placementOccurrences]

/-- A legal retained subtrace together with its final state and its inclusion
in the source run's final assembly. -/
structure FiniteSubtraceProjection {S : System d Label}
    {start sourceFinish : S.State} {placements : List S.Placement}
    (run : S.PlacementRun start placements sourceFinish)
    (keep : Finset (S.PlacementOccurrence placements)) where
  /-- The final state reached after replaying exactly the retained placements. -/
  state : S.State
  /-- The retained placement list is a genuine run from the original start. -/
  projectedRun : S.PlacementRun start
    (S.retainedPlacements placements keep) state
  /-- The projected final assembly is contained in the source final assembly. -/
  belowSource : Configuration.IsSubconfiguration state.1 sourceFinish.1

theorem exists_projectedRun_of_selected (S : System d Label)
    {start sourceFinish : S.State} {placements : List S.Placement}
    (run : S.PlacementRun start placements sourceFinish)
    (certificate : S.PlacementDependencyCertificate run)
    (selected : List (S.PlacementOccurrence placements))
    (hordered : selected.Pairwise PlacementOccurrence.Before)
    (hclosed : ∀ {parent child},
      certificate.SupportPredecessor parent child →
        child ∈ selected → parent ∈ selected) :
    ∃ state : S.State,
      S.PlacementRun start
        (selected.map PlacementOccurrence.placement) state ∧
      Configuration.IsSubconfiguration state.1 sourceFinish.1 := by
  induction selected using List.reverseRec with
  | nil =>
      exact ⟨start, PlacementRun.nil start, run.isSubconfiguration S⟩
  | append_singleton leading child ih =>
      have hparts := List.pairwise_append.mp hordered
      have hleadingOrder : leading.Pairwise PlacementOccurrence.Before :=
        hparts.1
      have hbeforeChild : ∀ occurrence ∈ leading,
          occurrence.Before child := by
        intro occurrence hoccurrence
        exact hparts.2.2 occurrence hoccurrence child (by simp)
      have hleadingClosed : ∀ {parent descendant},
          certificate.SupportPredecessor parent descendant →
            descendant ∈ leading → parent ∈ leading := by
        intro parent descendant hsupport hdescendant
        have hparentSelected : parent ∈ leading ++ [child] :=
          hclosed hsupport (List.mem_append_left [child] hdescendant)
        rcases List.mem_append.mp hparentSelected with hparent | hparent
        · exact hparent
        · have hparentEq : parent = child := by simpa using hparent
          subst parent
          have hleft := certificate.support_before hsupport
          have hright := hbeforeChild descendant hdescendant
          exact (Nat.lt_asymm hleft hright).elim
      rcases ih hleadingOrder hleadingClosed with
        ⟨current, projected, hbelow⟩
      have hchildNotLeading : child ∉ leading := by
        intro hchild
        exact (Nat.lt_irrefl child.1 (hbeforeChild child hchild)).elim
      let edge := certificate.support.support child
      have hparentCurrent : current.1 edge.parent.node.1 =
          some edge.parent.node.2 := by
        cases hparent : edge.parent with
        | initial parent hpresent =>
            exact projected.isSubconfiguration S parent.1 parent.2 hpresent
        | prior parent hparentBefore =>
            have hsupport : certificate.SupportPredecessor parent child := by
              unfold PlacementDependencyCertificate.SupportPredecessor
              change edge.parent.occurrence? = some parent
              simp [hparent, PlacementSupportParent.occurrence?]
            have hparentSelected : parent ∈ leading ++ [child] :=
              hclosed hsupport (by simp)
            have hparentLeading : parent ∈ leading := by
              rcases List.mem_append.mp hparentSelected with hmem | hmem
              · exact hmem
              · have heq : parent = child := by simpa using hmem
                subst parent
                exact (Nat.lt_irrefl child.1 hparentBefore).elim
            have hplacement : parent.placement ∈
                leading.map PlacementOccurrence.placement :=
              List.mem_map.mpr ⟨parent, hparentLeading, rfl⟩
            change current.1 parent.placement.position =
              some parent.placement.tile
            exact projected.final_value_of_mem S hplacement
      have hchildInventory : child.node.2 ∈ S.tileSet := by
        exact run.tile_mem S (List.get_mem placements child)
      have hchildFree : Configuration.Vacant current.1 child.node.1 := by
        unfold Configuration.Vacant
        cases hvalue : current.1 child.node.1 with
        | none => rfl
        | some occupied =>
            exfalso
            rcases projected.start_value_or_exists_placement S hvalue with
              hstart | ⟨earlierPlacement, hearlierMem, hearlierPosition,
                hearlierTile⟩
            · have hne := run.position_ne_of_start_value S hstart
                (List.get_mem placements child)
              exact hne (by
                simp [PlacementOccurrence.node,
                  PlacementOccurrence.placement])
            · rcases List.mem_map.mp hearlierMem with
                ⟨earlier, hearlier, hearlierEq⟩
              have heq : earlier = child := occurrence_eq_of_position_eq S run
                (by
                  calc
                    earlier.placement.position = earlierPlacement.position :=
                      congrArg Placement.position hearlierEq
                    _ = child.node.1 := hearlierPosition
                    _ = child.placement.position := rfl)
              subst earlier
              exact hchildNotLeading hearlier
      have hattach : S.CanAttach current child.node.1 child.node.2 :=
        CanAttach.of_thresholdRouteStep S current hparentCurrent
          hchildInventory hchildFree edge.threshold
      let next := S.attachState current child.node.1 child.node.2 hattach
      have hprojectedNext : S.PlacementRun start
          ((leading ++ [child]).map PlacementOccurrence.placement) next := by
        have hsnoc := projected.snoc S hattach rfl
        simpa [List.map_append, next, PlacementOccurrence.node] using hsnoc
      have hsourceValue : sourceFinish.1 child.node.1 = some child.node.2 := by
        exact run.final_value_of_mem S (List.get_mem placements child)
      have hnextBelow : Configuration.IsSubconfiguration next.1 sourceFinish.1 := by
        rw [S.attachState_val]
        exact Configuration.place_le_of_le_of_value hbelow child.node.1
          child.node.2 hsourceValue
      exact ⟨next, hprojectedNext, hnextBelow⟩

namespace PlacementRun

/-- Physical support closure alone suffices to replay a retained subtrace.
This is the minimal generic legality theorem; semantic dependencies do not
participate in the aTAM attachment calculation. -/
theorem exists_projection_of_supportClosed (S : System d Label)
    {start sourceFinish : S.State} {placements : List S.Placement}
    (run : S.PlacementRun start placements sourceFinish)
    (certificate : S.PlacementDependencyCertificate run)
    (keep : Finset (S.PlacementOccurrence placements))
    (hkeep : certificate.SupportClosed keep) :
    Nonempty (S.FiniteSubtraceProjection run keep) := by
  let selected := retainedOccurrences S placements keep
  have hordered : selected.Pairwise PlacementOccurrence.Before :=
    retainedOccurrences_pairwise S placements keep
  have hclosed : ∀ {parent child},
      certificate.SupportPredecessor parent child →
        child ∈ selected → parent ∈ selected := by
    intro parent child hsupport hchild
    have hchildKeep : child ∈ keep :=
      (mem_retainedOccurrences_iff S keep child).mp hchild
    have hparentKeep : parent ∈ keep := hkeep hsupport hchildKeep
    exact (mem_retainedOccurrences_iff S keep parent).mpr hparentKeep
  rcases exists_projectedRun_of_selected S run certificate selected
      hordered hclosed with ⟨state, projected, hbelow⟩
  exact ⟨⟨state, by simpa [retainedPlacements, selected] using projected,
    hbelow⟩⟩

end PlacementRun

namespace FiniteSubtraceProjection

/-- A projected subtrace can replay every skipped source event and reaches the
exact source finish by the generic finite skip-replay theorem. -/
theorem replaySourceFinish {S : System d Label}
    {start sourceFinish : S.State} {placements : List S.Placement}
    {run : S.PlacementRun start placements sourceFinish}
    {keep : Finset (S.PlacementOccurrence placements)}
    (projection : S.FiniteSubtraceProjection run keep) :
    S.FiniteProduces projection.state sourceFinish :=
  (run.toFiniteProduces S).replayFromIntermediate S
    (projection.projectedRun.isSubconfiguration S) projection.belowSource

end FiniteSubtraceProjection

end System

end ATAM

end Tile


