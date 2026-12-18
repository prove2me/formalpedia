-- Prove2me | Definitions.hex_68.hex_00.Def_DynamicPFClustering_Dynamic
-- name    : DynamicPFClustering_Dynamic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:57:58.197941+00:00
-- url     : https://prove2.me/theorems/6800efdc-84cc-5268-9b01-9b7740fae9be
-- title:
--   Algorithms 5-8 — GreedyCapture, ValidGroupUpdate, and Recourse2Dynamic
-- statement:
--   GreedyCapture is the non-truncated ball-growing relation of Algorithm 8. A dynamic state records the actual population, insertion working population, deletion buffer, maintained and reset groups, selected and serving centers, and current and previous thresholds. The relations `ValidGroupUpdate`, `BufferedDeletion`, `CycleReset`, and `GradualReplacement` encode Algorithms 5-7 and assemble complete incremental or fully dynamic executions, including the short incremental prefix before regular $k$-round cycles.
--
--   **Formalization Note.** `ValidGroupUpdate` is parameterized by $\beta$, as required by the Section 5 prose and Lemmas 5.5-5.9; Algorithm 5's printed constant $2$ is recovered in Theorem 5.1. Algorithm states do not assume any later PF or distance conclusion.
-- source:
--   Micha, Panda and Varsamis, arXiv:2612.10239v1, Algorithms 5-7, pp. 17-20, and Algorithm 8, p. 31 (PDF 17-20, 31)

import Mathlib
import Definitions.hex_8c.hex_ac.Def_DynamicPFClustering_Replacement

set_option autoImplicit false

open Classical

namespace DynamicPFClustering

variable {Agent X : Type*} [DecidableEq Agent] [MetricSpace X] [DecidableEq X]

structure GreedyCaptureState (Agent X : Type*) where
  delta : ℝ
  working : Population Agent
  groups : GroupFamily Agent
  serve : Group Agent → X

def NoGreedyEventBefore (P : Problem Agent X) (h : ℕ)
    (s : GreedyCaptureState Agent X) (nextDelta : ℝ) : Prop :=
  ∀ r, s.delta ≤ r → r < nextDelta →
    (∀ H ∈ s.groups,
      (s.working.filter fun i => dist (P.location i) (s.serve H) ≤ r) = ∅) ∧
    ∀ y ∈ P.feasible,
      (s.working.filter fun i => dist (P.location i) y ≤ r).card < h

/-- One event of the non-truncated ball-growing Algorithm 8.  At the next radius either agents
reached by already open centers are discarded, or a feasible center whose ball contains at least
`h` working agents opens and those agents become a group. -/
def GreedyCaptureStep (P : Problem Agent X) (h : ℕ)
    (s s' : GreedyCaptureState Agent X) : Prop :=
  s.delta ≤ s'.delta ∧ 0 ≤ s'.delta ∧
  ((∃ G ∈ s.groups,
      let hit := s.working.filter fun i => dist (P.location i) (s.serve G) ≤ s'.delta
      NoGreedyEventBefore P h s s'.delta ∧ hit.Nonempty ∧
      s'.working = s.working \ hit ∧ s'.groups = s.groups ∧ s'.serve = s.serve) ∨
   (∃ c ∈ P.feasible,
      let B := s.working.filter fun i => dist (P.location i) c ≤ s'.delta
      h ≤ B.card ∧ NoGreedyEventBefore P h s s'.delta ∧
      s'.working = s.working \ B ∧ s'.groups = insert B s.groups ∧
      s'.serve B = c ∧ ∀ H ∈ s.groups, s'.serve H = s.serve H))

/-- Input/output relation of the paper's non-truncated GreedyCapture. -/
def GreedyCapture (P : Problem Agent X) (N : Population Agent) (h : ℕ)
    (groups : GroupFamily Agent) (serve : Group Agent → X) : Prop :=
  ∃ final : GreedyCaptureState Agent X,
    Relation.ReflTransGen (GreedyCaptureStep P h)
      { delta := 0, working := N, groups := ∅, serve := fun G => P.ballCenter G } final ∧
    final.working.card < h ∧ groups = final.groups ∧ serve = final.serve

/-- A selected center nearest to the true center of a group, as used at a cycle reset. -/
def IsNearestSelectedCenter (P : Problem Agent X) (C : CenterSet X)
    (G : Group Agent) (c : X) : Prop :=
  c ∈ C ∧ ∀ c' ∈ C, dist c (P.ballCenter G) ≤ dist c' (P.ballCenter G)

structure DynamicState (Agent X : Type*) where
  population : Population Agent
  working : Population Agent
  deleted : Population Agent
  groups : GroupFamily Agent
  resetGroups : GroupFamily Agent
  centers : CenterSet X
  serve : Group Agent → X
  h : ℕ
  hOld : ℕ

/-- Algorithm 6. -/
def IsDynamicInitialization (P : Problem Agent X) (k : ℕ)
    (s : DynamicState Agent X) : Prop :=
  s.working = s.population ∧ s.deleted = ∅ ∧
  s.h = Problem.proportionalThreshold s.population k ∧ s.hOld = s.h ∧
  ∃ gcServe : Group Agent → X, GreedyCapture P s.population s.h s.groups gcServe ∧
    s.resetGroups = s.groups ∧
    (∀ G ∈ s.groups, s.serve G = P.ballCenter G) ∧
    servingCenters s.serve s.groups ⊆ s.centers ∧
    P.IsCenterSolution s.centers k

/-- Algorithm 5 read with the parameter `beta` used by the surrounding prose and analysis.
The printed pseudocode's literal `2` is recovered by `beta = 2` in Theorem 5.1. -/
def ValidGroupUpdate (P : Problem Agent X) (beta : ℝ) (k : ℕ) (a : Agent)
    (before after : DynamicState Agent X) : Prop :=
  IsInsertion before.population after.population a ∧
  after.working = insert a before.working ∧ after.deleted = before.deleted ∧
  after.h = before.h ∧ after.hOld = before.hOld ∧ after.resetGroups = before.resetGroups ∧
  let B := P.localBall after.working before.h a
  let overlap := before.groups.filter fun G => ¬ Disjoint G B
  ((overlap = ∅ ∧ after.groups = insert B before.groups ∧
      after.serve B = P.ballCenter B ∧
      (∀ G ∈ before.groups, after.serve G = before.serve G) ∧
      OpenAndDrop before.centers (P.ballCenter B)
        (servingCenters after.serve after.groups) after.centers) ∨
   (overlap.Nonempty ∧ ∃ Gstar ∈ overlap,
      (∀ G ∈ overlap, P.ballRadius Gstar ≤ P.ballRadius G) ∧
      ((beta * P.localRadius after.working before.h a < P.ballRadius Gstar ∧
          after.groups = insert B (before.groups \ overlap) ∧
          after.serve B = P.ballCenter B ∧
          (∀ G ∈ before.groups \ overlap, after.serve G = before.serve G) ∧
          OpenAndDrop before.centers (P.ballCenter B)
            (servingCenters after.serve after.groups) after.centers) ∨
       (P.ballRadius Gstar ≤ beta * P.localRadius after.working before.h a ∧
          after.groups = before.groups ∧ after.serve Gstar = P.ballCenter Gstar ∧
          (∀ G ∈ before.groups, G ≠ Gstar → after.serve G = before.serve G) ∧
          OpenAndDrop before.centers (P.ballCenter Gstar)
            (servingCenters after.serve after.groups) after.centers))))

/-- Lazy deletion within a cycle. -/
def BufferedDeletion (d : Agent) (before after : DynamicState Agent X) : Prop :=
  IsDeletion before.population after.population d ∧
  after.working = before.working ∧ after.deleted = insert d before.deleted ∧
  after.groups = before.groups ∧ after.resetGroups = before.resetGroups ∧
  after.centers = before.centers ∧ after.serve = before.serve ∧
  after.h = before.h ∧ after.hOld = before.hOld

/-- The reset at the beginning of a regular `k`-round cycle. -/
def CycleReset (P : Problem Agent X) (k : ℕ)
    (before after : DynamicState Agent X) : Prop :=
  after.population = before.population ∧ after.working = before.population ∧ after.deleted = ∅ ∧
  after.hOld = before.h ∧
  after.h = (before.population.card + k + k - 1) / k ∧
  after.centers = before.centers ∧
  ∃ gcServe : Group Agent → X, GreedyCapture P after.working after.h after.groups gcServe ∧
    after.resetGroups = after.groups ∧
    (∀ G ∈ after.groups, IsNearestSelectedCenter P before.centers G (after.serve G))

/-- Phase 2 of Algorithm 7: at most one surviving reset group has its temporary serving center
replaced by its true center. -/
def GradualReplacement (P : Problem Agent X) (before after : DynamicState Agent X) : Prop :=
  after.population = before.population ∧ after.working = before.working ∧
  after.deleted = before.deleted ∧ after.groups = before.groups ∧
  after.h = before.h ∧ after.hOld = before.hOld ∧
  ((before.resetGroups ∩ before.groups = ∅ ∧ after = before) ∨
   ∃ G ∈ before.resetGroups ∩ before.groups,
      after.resetGroups = before.resetGroups.erase G ∧
      after.serve G = P.ballCenter G ∧
      (∀ H ∈ before.groups, H ≠ G → after.serve H = before.serve H) ∧
      OpenAndDrop before.centers (P.ballCenter G)
        (servingCenters after.serve after.groups) after.centers)

inductive DynamicMode where
  | incremental
  | fullyDynamic
deriving DecidableEq

structure DynamicRound (Agent X : Type*) where
  before : DynamicState Agent X
  afterReset : DynamicState Agent X
  afterUpdate : DynamicState Agent X
  after : DynamicState Agent X
  updateKind : UpdateKind
  changedAgent : Agent

def IsDynamicRound (P : Problem Agent X) (beta : ℝ) (k : ℕ) (startsCycle : Prop)
    (r : DynamicRound Agent X) : Prop :=
  (startsCycle ∧ CycleReset P k r.before r.afterReset ∨
    ¬ startsCycle ∧ r.afterReset = r.before) ∧
  ((r.updateKind = .insertion ∧
      ValidGroupUpdate P beta k r.changedAgent r.afterReset r.afterUpdate) ∨
   (r.updateKind = .deletion ∧
      BufferedDeletion r.changedAgent r.afterReset r.afterUpdate)) ∧
  GradualReplacement P r.afterUpdate r.after

/-- A complete run of Algorithm 7, including the paper's short incremental prefix before the
first regular cycle when the initial population size is not a multiple of `k`. -/
structure DynamicExecution (P : Problem Agent X) (mode : DynamicMode) (k : ℕ) where
  beta : ℝ
  firstCycle : ℕ
  round : ℕ → DynamicRound Agent X
  k_pos : 0 < k
  beta_ge_one : 1 ≤ beta
  initial : IsDynamicInitialization P k (round 0).before
  prefix_length : mode = .incremental →
    firstCycle = k * (round 0).before.h - (round 0).before.population.card
  fully_starts_immediately : mode = .fullyDynamic → firstCycle = 0
  valid : ∀ t,
    if t < firstCycle then
      (round t).updateKind = .insertion ∧
        (round t).afterReset = (round t).before ∧
        ValidGroupUpdate P beta k (round t).changedAgent (round t).before (round t).afterUpdate ∧
        (round t).after = (round t).afterUpdate
    else IsDynamicRound P beta k ((t - firstCycle) % k = 0) (round t)
  mode_updates : ∀ t, mode = .incremental → (round t).updateKind = .insertion
  continuous : ∀ t, (round (t + 1)).before = (round t).after

/-- Mission item name for Algorithms 5--8 and their execution relation. -/
abbrev Dynamic (P : Problem Agent X) (mode : DynamicMode) (k : ℕ) :=
  DynamicExecution P mode k

end DynamicPFClustering


