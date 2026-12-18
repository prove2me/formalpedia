-- Prove2me | Definitions.hex_8c.hex_ac.Def_DynamicPFClustering_Replacement
-- name    : DynamicPFClustering_Replacement
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:57:12.65454+00:00
-- url     : https://prove2.me/theorems/8caca643-c447-5ceb-bec5-ae2c1fa52dde
-- title:
--   Definition 4.1 and Algorithms 1-4 — qualified groups and Recourse2Replacement
-- statement:
--   A group is qualified when it has at least $h$ agents and its enclosing radius is at most twice every member's local $h$-radius. QualifiedGroupCapture is the operational Algorithm 1 relation: it repeatedly chooses a minimum-radius $h$-group, removes tightness violators, or outputs the group. Replacement states and rounds encode Algorithms 2-4, including the insertion and deletion phases, serving centers, distinct dummy centers, and one open/drop operation in each phase.
--
--   **Formalization Note.** The transition relations retain every arbitrary tie and dummy/drop choice. No qualification, maximality, center-distance bound, PF guarantee, or center-count invariant is assumed in an algorithm state.
-- source:
--   Micha, Panda and Varsamis, arXiv:2612.10239v1, Definition 4.1 and Algorithms 1-4, pp. 8-11 (PDF 8-11)

import Mathlib
import Definitions.hex_30.hex_17.Def_DynamicPFClustering_Model

set_option autoImplicit false

open Classical

namespace DynamicPFClustering

variable {Agent X : Type*} [DecidableEq Agent] [MetricSpace X] [DecidableEq X]

/-- Pairwise disjoint family of agent groups. -/
def PairwiseDisjoint (groups : GroupFamily Agent) : Prop :=
  ∀ G ∈ groups, ∀ H ∈ groups, G ≠ H → Disjoint G H

/-- Agents covered by a family of groups. -/
def covered (groups : GroupFamily Agent) : Population Agent :=
  groups.biUnion id

/-- Definition 4.1. -/
def IsQualified (P : Problem Agent X) (N : Population Agent) (h : ℕ)
    (G : Group Agent) : Prop :=
  G ⊆ N ∧ h ≤ G.card ∧ ∀ i ∈ G, P.ballRadius G ≤ 2 * P.localRadius N h i

/-- Maximality means that no qualified group remains among the unassigned agents. -/
def IsMaximalQualifiedFamily (P : Problem Agent X) (N : Population Agent) (h : ℕ)
    (groups : GroupFamily Agent) : Prop :=
  PairwiseDisjoint groups ∧
    (∀ G ∈ groups, IsQualified P N h G) ∧
    ¬ ∃ S : Group Agent, S ⊆ N \ covered groups ∧ IsQualified P N h S

/-- A minimum-radius `h`-agent group in a working set, the choice made in Algorithm 1. -/
def IsMinimumHGroup (P : Problem Agent X) (working : Population Agent) (h : ℕ)
    (B : Group Agent) : Prop :=
  B ⊆ working ∧ B.card = h ∧
    ∀ S : Group Agent, S ⊆ working → S.card = h → P.ballRadius B ≤ P.ballRadius S

structure QualifiedCaptureState (Agent : Type*) where
  working : Population Agent
  groups : GroupFamily Agent

/-- One literal iteration of Algorithm 1.  On failure it deletes all tightness violators from
the chosen minimum-radius group; on success it outputs that group. -/
def QualifiedCaptureStep (P : Problem Agent X) (N : Population Agent) (h : ℕ)
    (s s' : QualifiedCaptureState Agent) : Prop :=
  ∃ B : Group Agent, IsMinimumHGroup P s.working h B ∧
    let bad := B.filter fun i => 2 * P.localRadius N h i < P.ballRadius B
    (bad.Nonempty ∧ s'.working = s.working \ bad ∧ s'.groups = s.groups) ∨
    (bad = ∅ ∧ s'.working = s.working \ B ∧ s'.groups = insert B s.groups)

/-- The input/output relation of Algorithm 1, without building Lemma 4.2's invariants into the
definition. -/
def QualifiedGroupCapture (P : Problem Agent X) (N input : Population Agent) (h : ℕ)
    (groups : GroupFamily Agent) : Prop :=
  ∃ final : QualifiedCaptureState Agent,
    Relation.ReflTransGen (QualifiedCaptureStep P N h)
      { working := input, groups := ∅ } final ∧
    final.working.card < h ∧ groups = final.groups

/-- The selected serving centers of a group family. -/
def servingCenters (serve : Group Agent → X) (groups : GroupFamily Agent) : CenterSet X :=
  groups.image serve

structure ReplacementState (Agent X : Type*) where
  population : Population Agent
  groups : GroupFamily Agent
  centers : CenterSet X
  serve : Group Agent → X

/-- Initialization in Algorithm 2.  `centers` may contain arbitrary distinct dummy feasible
centers, but it contains every group's true center and has exactly `k` elements. -/
def IsReplacementInitialization (P : Problem Agent X) (k h : ℕ)
    (s : ReplacementState Agent X) : Prop :=
  QualifiedGroupCapture P s.population s.population h s.groups ∧
  (∀ G ∈ s.groups, s.serve G = P.ballCenter G) ∧
  servingCenters s.serve s.groups ⊆ s.centers ∧
  P.IsCenterSolution s.centers k

/-- The one-center open/close operation used in Algorithms 3 and 4.  If `openCenter` is already
selected, no set change is needed; otherwise exactly one currently unassigned center is removed. -/
def OpenAndDrop (old : CenterSet X) (openCenter : X) (required : CenterSet X)
    (out : CenterSet X) : Prop :=
  (openCenter ∈ old ∧ out = old) ∨
  (openCenter ∉ old ∧ ∃ dropped ∈ insert openCenter old,
    dropped ∉ required ∧ out = (insert openCenter old).erase dropped)

/-- Phase 1 (Algorithm 3), including dissolution of newly unqualified groups, a complete call to
QualifiedGroupCapture on the unassigned set, and its single center replacement. -/
def ReplacementInsertionPhase (P : Problem Agent X) (k h : ℕ) (a : Agent)
    (before after : ReplacementState Agent X) : Prop :=
  IsInsertion before.population after.population a ∧
  let survivors := before.groups.filter fun G => IsQualified P after.population h G
  let unassigned := after.population \ covered survivors
  ∃ fresh : GroupFamily Agent,
    QualifiedGroupCapture P after.population unassigned h fresh ∧
    after.groups = survivors ∪ fresh ∧
    (∀ G ∈ survivors, after.serve G = before.serve G) ∧
    (∀ G ∈ fresh, after.serve G = P.nearestCenter a) ∧
    (fresh = ∅ ∧ after.centers = before.centers ∨
      fresh.Nonempty ∧ OpenAndDrop before.centers (P.nearestCenter a)
        (servingCenters after.serve after.groups) after.centers)

/-- Phase 2 of Algorithm 4, including the size-triggered dissolution, regrouping, and its single
center replacement. -/
def ReplacementDeletionPhase (P : Problem Agent X) (k h : ℕ) (d : Agent)
    (before after : ReplacementState Agent X) : Prop :=
  IsDeletion before.population after.population d ∧
  let survivors := before.groups.filter fun G => h ≤ (G.erase d).card
  let survivors' := survivors.image fun G => G.erase d
  let unassigned := after.population \ covered survivors'
  ∃ fresh : GroupFamily Agent,
    QualifiedGroupCapture P after.population unassigned h fresh ∧
    after.groups = survivors' ∪ fresh ∧
    (∀ G ∈ survivors, after.serve (G.erase d) = before.serve G) ∧
    (∀ G ∈ fresh, after.serve G = P.nearestCenter d) ∧
    (fresh = ∅ ∧ after.centers = before.centers ∨
      fresh.Nonempty ∧ OpenAndDrop before.centers (P.nearestCenter d)
        (servingCenters after.serve after.groups) after.centers)

structure ReplacementRound (Agent X : Type*) where
  before : ReplacementState Agent X
  afterInsertion : ReplacementState Agent X
  after : ReplacementState Agent X
  added : Agent
  deleted : Agent

/-- One complete replacement round: the new identity is inserted first and the old identity is
then deleted, as in Algorithm 4. -/
def IsReplacementRound (P : Problem Agent X) (k h : ℕ)
    (r : ReplacementRound Agent X) : Prop :=
  r.deleted ∈ r.before.population ∧ r.added ∉ r.before.population ∧
  ReplacementInsertionPhase P k h r.added r.before r.afterInsertion ∧
  ReplacementDeletionPhase P k h r.deleted r.afterInsertion r.after

/-- A complete execution of Recourse2Replacement.  Nondeterminism is precisely the arbitrary
tie-breaking and dummy/drop choices in Algorithms 1--4. -/
structure ReplacementExecution (P : Problem Agent X) (k : ℕ) where
  h : ℕ
  round : ℕ → ReplacementRound Agent X
  k_pos : 0 < k
  threshold_eq : h = Problem.proportionalThreshold (round 0).before.population k
  initial : IsReplacementInitialization P k h (round 0).before
  valid : ∀ t, IsReplacementRound P k h (round t)
  continuous : ∀ t, (round (t + 1)).before = (round t).after

/-- Mission item name for Algorithms 1--4 and their execution relation. -/
abbrev Replacement (P : Problem Agent X) (k : ℕ) := ReplacementExecution P k

/-- Groups created in the insertion phase of a round. -/
def phase1Groups (r : ReplacementRound Agent X) : GroupFamily Agent :=
  r.afterInsertion.groups \ r.before.groups

/-- Groups created in the deletion phase of a round (`G_2(t)`, p. 11).  A surviving group that
lost the deleted agent is the shrunk set `G \ {i_d}`; it is not a created group and is excluded. -/
def phase2Groups (r : ReplacementRound Agent X) : GroupFamily Agent :=
  r.after.groups \ r.afterInsertion.groups.image fun G => G.erase r.deleted

end DynamicPFClustering


