-- Prove2me | Definitions.hex_5c.hex_53.Def_DynamicPFClustering_Negative
-- name    : DynamicPFClustering_Negative
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:58:44.615555+00:00
-- url     : https://prove2.me/theorems/5c53c2d2-6f4d-5d03-8ba6-08533c46268e
-- title:
--   Section 3 — LSC and truncated/non-truncated GCCC with explicit tie-breaking
-- statement:
--   `NaturalRule` distinguishes LSC, truncated GCCC, and non-truncated GCCC. LSC assigns agents to nearest temporary centers and drops an under-supported center. GCCC grows balls around the temporary candidate centers, with already-open balls continuing only in the non-truncated variant, and pads the selected set from remaining candidates when fewer than $k$ balls open. After each arrival, the rule responds exactly when the arrival creates a new blocking coalition: if some coalition of at least $\lceil|N|/k\rceil$ agents containing the new agent strictly prefers a feasible center $c^*$ to every current center, $c^*$ is added to form the $k+1$ temporary candidates and the rule removes one; otherwise the centers are unchanged. Replacement adversaries may adapt to the center history; incremental executions fix a sequence and one allowed tie-breaking execution.
--
--   **Formalization Note.** Section 3 (p. 7) says the algorithm must open a center $c^*$ for the newly created coalition; `IsNewBlockingCenter` reads "newly created coalition" as a blocking coalition that contains the arriving agent (in both update models, any coalition that becomes blocking at an arrival contains the new agent). When several such centers exist, the adversary's move names one.
-- source:
--   Micha, Panda and Varsamis, arXiv:2612.10239v1, Section 3, pp. 6-7, and Appendix A, pp. 28-30 (PDF 6-7, 28-30)

import Mathlib
import Definitions.hex_68.hex_00.Def_DynamicPFClustering_Dynamic

set_option autoImplicit false

open Classical

namespace DynamicPFClustering

variable {Agent X : Type*} [DecidableEq Agent] [MetricSpace X] [DecidableEq X]

inductive NaturalRule where
  | lsc
  | gcccTruncated
  | gcccNontruncated
deriving DecidableEq

/-- Mission item name for the three natural rules in Section 3. -/
abbrev Negative := NaturalRule

/-- An assignment to closest temporary centers; equality permits arbitrary tie-breaking. -/
def IsNearestAssignment (P : Problem Agent X) (N : Population Agent) (C : CenterSet X)
    (assign : Agent → X) : Prop :=
  ∀ i ∈ N, assign i ∈ C ∧ ∀ c ∈ C,
    dist (P.location i) (assign i) ≤ dist (P.location i) c

def support (N : Population Agent) (assign : Agent → X) (c : X) : ℕ :=
  (N.filter fun i => assign i = c).card

/-- The LSC selection from `k+1` temporary centers. -/
def LSCSelection (P : Problem Agent X) (N : Population Agent) (k : ℕ)
    (candidates out : CenterSet X) : Prop :=
  ∃ assign : Agent → X, IsNearestAssignment P N candidates assign ∧
    ∃ dropped ∈ candidates,
      support N assign dropped * k < N.card ∧ out = candidates.erase dropped

structure CurrentCaptureState (Agent X : Type*) where
  delta : ℝ
  working : Population Agent
  selected : CenterSet X

def NoCurrentEventBefore (P : Problem Agent X) (candidates : CenterSet X) (h : ℕ)
    (truncated : Bool) (s : CurrentCaptureState Agent X) (nextDelta : ℝ) : Prop :=
  ∀ r, s.delta ≤ r → r < nextDelta →
    (truncated = true ∨ ∀ c ∈ s.selected,
      (s.working.filter fun i => dist (P.location i) c ≤ r) = ∅) ∧
    ∀ c ∈ candidates \ s.selected,
      (s.working.filter fun i => dist (P.location i) c ≤ r).card < h

/-- One ball-growing event for GCCC on the finite temporary candidate set.  In the non-truncated
variant, already selected centers continue growing and discard newly reached agents. -/
def CurrentCaptureStep (P : Problem Agent X) (candidates : CenterSet X) (h : ℕ)
    (truncated : Bool) (s s' : CurrentCaptureState Agent X) : Prop :=
  s.delta ≤ s'.delta ∧ 0 ≤ s'.delta ∧
  ((truncated = false ∧ ∃ c ∈ s.selected,
      let hit := s.working.filter fun i => dist (P.location i) c ≤ s'.delta
      NoCurrentEventBefore P candidates h truncated s s'.delta ∧ hit.Nonempty ∧
      s'.working = s.working \ hit ∧ s'.selected = s.selected) ∨
   (∃ c ∈ candidates \ s.selected,
      let B := s.working.filter fun i => dist (P.location i) c ≤ s'.delta
      NoCurrentEventBefore P candidates h truncated s s'.delta ∧ h ≤ B.card ∧
      s'.working = s.working \ B ∧ s'.selected = insert c s.selected))

/-- GCCC output.  If ball growing stops with fewer than `h` agents, arbitrary remaining temporary
centers pad the output to `k`, exactly as used in Appendix A. -/
def GCCCSelection (P : Problem Agent X) (N : Population Agent) (k : ℕ)
    (truncated : Bool) (candidates out : CenterSet X) : Prop :=
  let h := Problem.proportionalThreshold N k
  ∃ final : CurrentCaptureState Agent X,
    Relation.ReflTransGen (CurrentCaptureStep P candidates h truncated)
      { delta := 0, working := N, selected := ∅ } final ∧
    final.working.card < h ∧ final.selected ⊆ out ∧ out ⊆ candidates ∧ out.card = k

def NaturalSelection (P : Problem Agent X) (rule : NaturalRule) (N : Population Agent) (k : ℕ)
    (candidates out : CenterSet X) : Prop :=
  match rule with
  | .lsc => LSCSelection P N k candidates out
  | .gcccTruncated => GCCCSelection P N k true candidates out
  | .gcccNontruncated => GCCCSelection P N k false candidates out

structure NaturalMove (Agent X : Type*) where
  removed : Option Agent
  added : Agent
  forcedCenter : Option X

/-- `y` is a center that a newly arrived agent `a` makes necessary: some coalition of at least
`ceil(|N|/k)` agents containing `a` strictly prefers `y` to every current center.  This is the
"newly created coalition" of Section 3, p. 7, and its center `c*`. -/
def IsNewBlockingCenter (P : Problem Agent X) (N : Population Agent) (k : ℕ)
    (C : CenterSet X) (a : Agent) (y : X) : Prop :=
  y ∈ P.feasible ∧ ∃ S : Group Agent, S ⊆ N ∧ a ∈ S ∧
    Problem.proportionalThreshold N k ≤ S.card ∧
    ∀ i ∈ S, ∀ c ∈ C, dist (P.location i) y < dist (P.location i) c

/-- The response of a natural rule to an arrival (p. 7): if the arrival creates no new blocking
coalition the centers are unchanged; otherwise the center `c*` of a newly created coalition is
added to form the `k+1` temporary candidates and the rule removes one. -/
def NaturalResponse (P : Problem Agent X) (rule : NaturalRule) (k : ℕ)
    (move : NaturalMove Agent X) (N' : Population Agent) (C C' : CenterSet X) : Prop :=
  (move.forcedCenter = none ∧ C' = C ∧
      ¬ ∃ y, IsNewBlockingCenter P N' k C move.added y) ∨
    ∃ forced, move.forcedCenter = some forced ∧
      IsNewBlockingCenter P N' k C move.added forced ∧
      NaturalSelection P rule N' k (insert forced C) C'

/-- A replacement step for one of the natural rules. -/
def NaturalReplacementStep (P : Problem Agent X) (rule : NaturalRule) (k : ℕ)
    (move : NaturalMove Agent X) (N N' : Population Agent) (C C' : CenterSet X) : Prop :=
  ∃ d, move.removed = some d ∧ IsReplacement N N' d move.added ∧
    NaturalResponse P rule k move N' C C'

/-- An insertion step for a natural rule. -/
def NaturalInsertionStep (P : Problem Agent X) (rule : NaturalRule) (k : ℕ)
    (move : NaturalMove Agent X) (N N' : Population Agent) (C C' : CenterSet X) : Prop :=
  move.removed = none ∧ IsInsertion N N' move.added ∧
    NaturalResponse P rule k move N' C C'

/-- An adaptive replacement adversary may choose the next move from the entire center history;
the lower bound quantifies over every execution allowed by the algorithm's tie-breaking. -/
abbrev ReplacementAdversary (Agent X : Type*) := (ℕ → CenterSet X) → ℕ → NaturalMove Agent X

def IsNaturalReplacementRun (P : Problem Agent X) (rule : NaturalRule) (k : ℕ)
    (A : ReplacementAdversary Agent X) (N : ℕ → Population Agent) (C : ℕ → CenterSet X) : Prop :=
  (∀ t, NaturalReplacementStep P rule k (A C t) (N t) (N (t + 1)) (C t) (C (t + 1))) ∧
  ∀ t, P.IsCenterSolution (C t) k

/-- A fixed insertion sequence together with a particular tie-breaking execution. -/
def IsNaturalInsertionRun (P : Problem Agent X) (rule : NaturalRule) (k : ℕ)
    (moves : ℕ → NaturalMove Agent X) (N : ℕ → Population Agent) (C : ℕ → CenterSet X) : Prop :=
  (∀ t, NaturalInsertionStep P rule k (moves t) (N t) (N (t + 1)) (C t) (C (t + 1))) ∧
  ∀ t, P.IsCenterSolution (C t) k

end DynamicPFClustering


