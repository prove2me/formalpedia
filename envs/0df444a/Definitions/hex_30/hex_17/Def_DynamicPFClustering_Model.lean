-- Prove2me | Definitions.hex_30.hex_17.Def_DynamicPFClustering_Model
-- name    : DynamicPFClustering_Model
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:56:08.582043+00:00
-- url     : https://prove2.me/theorems/301758c9-4526-53d7-a1d8-85ba58e95f35
-- title:
--   Section 2 — metric PF clustering, attained ball choices, recourse, and update streams
-- statement:
--   A clustering problem has distinguishable finite agent populations, a location map into an arbitrary metric space, a set of feasible centers, and attained choices for the minimum enclosing feasible-center ball, each local $h$-ball, and each nearest feasible center. Distinct agents may share a location. `SatisfiesPF` is Definition 2.1 at an explicit threshold, `IsCenterSolution` requires exactly $k$ distinct feasible centers, and recourse counts removed and added centers separately. Replacement, incremental, and fully dynamic streams perform exactly the paper's one-agent updates.
--
--   **Formalization Note.** The choice fields expose the attainment silently used by the paper's `min`/`arg min` notation without restricting the metric space or feasible set to be finite or Euclidean. Non-attaining inputs are the only excluded cases.
-- source:
--   Micha, Panda and Varsamis, arXiv:2612.10239v1, Definition 2.1 and Section 2, pp. 5-6 (PDF 5-6)

import Mathlib

set_option autoImplicit false

open Classical

namespace DynamicPFClustering

/-! Core model from Sections 2 and 5 of arXiv:2612.10239v1.  Agents are identities,
not locations, so distinct agents may be co-located as in Appendix A. -/

abbrev Population (Agent : Type*) := Finset Agent
abbrev Group (Agent : Type*) := Finset Agent
abbrev CenterSet (X : Type*) := Finset X
abbrev GroupFamily (Agent : Type*) := Finset (Group Agent)

/-- The metric clustering data together with the attained choices used by the paper's algorithms.
The choice fields formalize the minima denoted by `c_ball`, `B_h`, and `M_min` on p. 6.
They add no finiteness or Euclidean restriction. -/
structure Problem (Agent X : Type*) [DecidableEq Agent] [MetricSpace X] [DecidableEq X] where
  location : Agent → X
  feasible : Set X
  ballCenter : Group Agent → X
  ballRadius : Group Agent → ℝ
  ballCenter_feasible : ∀ G, ballCenter G ∈ feasible
  ballRadius_nonneg : ∀ G, 0 ≤ ballRadius G
  ball_contains : ∀ G i, i ∈ G → dist (location i) (ballCenter G) ≤ ballRadius G
  ball_minimal : ∀ G y r, G.Nonempty → y ∈ feasible →
    (∀ i ∈ G, dist (location i) y ≤ r) → ballRadius G ≤ r
  localBall : Population Agent → ℕ → Agent → Group Agent
  localBall_subset : ∀ N h i, localBall N h i ⊆ N
  localBall_mem : ∀ N h i, i ∈ N → h ≤ N.card → i ∈ localBall N h i
  localBall_card : ∀ N h i, i ∈ N → h ≤ N.card → h ≤ (localBall N h i).card
  localBall_minimal : ∀ N h i S, i ∈ N → h ≤ N.card → S ⊆ N → i ∈ S → h ≤ S.card →
    ballRadius (localBall N h i) ≤ ballRadius S
  nearestCenter : Agent → X
  nearestCenter_feasible : ∀ i, nearestCenter i ∈ feasible
  nearestCenter_minimal : ∀ i y, y ∈ feasible →
    dist (location i) (nearestCenter i) ≤ dist (location i) y

/-- Mission item name for the Section 2 model. -/
abbrev Model (Agent X : Type*) [DecidableEq Agent] [MetricSpace X] [DecidableEq X] :=
  Problem Agent X

namespace Problem

variable {Agent X : Type*} [DecidableEq Agent] [MetricSpace X] [DecidableEq X]

/-- `R_h(i;N)`. -/
def localRadius (P : Problem Agent X) (N : Population Agent) (h : ℕ) (i : Agent) : ℝ :=
  P.ballRadius (P.localBall N h i)

/-- A set of selected centers is feasible and has exactly `k` distinct members. -/
def IsCenterSolution (P : Problem Agent X) (C : CenterSet X) (k : ℕ) : Prop :=
  (∀ c ∈ C, c ∈ P.feasible) ∧ C.card = k

/-- Definition 2.1 at an explicitly supplied threshold.  Cardinality of the center solution is
kept separate in `IsCenterSolution`, because Lemma 4.9 explicitly allows `|C| ≤ k`. -/
def SatisfiesPF (P : Problem Agent X) (N : Population Agent) (C : CenterSet X)
    (gamma alpha : ℝ) (h : ℕ) : Prop :=
  1 ≤ gamma ∧ 1 ≤ alpha ∧
    ∀ S : Group Agent, S ⊆ N → gamma * h ≤ S.card →
      ∀ y ∈ P.feasible, ∃ i ∈ S, ∃ c ∈ C,
        dist (P.location i) c ≤ alpha * dist (P.location i) y

/-- The paper's threshold `ceil(|N|/k)`, used only under the explicit premise `0 < k`. -/
def proportionalThreshold (N : Population Agent) (k : ℕ) : ℕ :=
  (N.card + k - 1) / k

end Problem

/-- Recourse counts removals and additions separately.  This is not symmetric-difference
cardinality; for equal-sized center sets the two counts coincide. -/
def RecourseAtMost {X : Type*} [DecidableEq X] (r : ℕ) (C C' : CenterSet X) : Prop :=
  (C \ C').card ≤ r ∧ (C' \ C).card ≤ r

inductive UpdateKind where
  | insertion
  | deletion
  | replacement
deriving DecidableEq

/-- One insertion of a fresh agent identity.  Its location may equal another agent's location. -/
def IsInsertion {Agent : Type*} [DecidableEq Agent]
    (N N' : Population Agent) (a : Agent) : Prop :=
  a ∉ N ∧ N' = insert a N

/-- One deletion. -/
def IsDeletion {Agent : Type*} [DecidableEq Agent]
    (N N' : Population Agent) (d : Agent) : Prop :=
  d ∈ N ∧ N' = N.erase d

/-- One replacement: delete one identity and insert one fresh identity, preserving population size. -/
def IsReplacement {Agent : Type*} [DecidableEq Agent]
    (N N' : Population Agent) (d a : Agent) : Prop :=
  d ∈ N ∧ a ∉ N ∧ N' = insert a (N.erase d)

/-- An incremental population stream. -/
def IsIncrementalStream {Agent : Type*} [DecidableEq Agent]
    (N : ℕ → Population Agent) : Prop :=
  ∀ t, ∃ a, IsInsertion (N t) (N (t + 1)) a

/-- A fully dynamic population stream. -/
def IsFullyDynamicStream {Agent : Type*} [DecidableEq Agent]
    (N : ℕ → Population Agent) : Prop :=
  ∀ t, (∃ a, IsInsertion (N t) (N (t + 1)) a) ∨
    (∃ d, IsDeletion (N t) (N (t + 1)) d)

/-- A replacement stream. -/
def IsReplacementStream {Agent : Type*} [DecidableEq Agent]
    (N : ℕ → Population Agent) : Prop :=
  ∀ t, ∃ d a, IsReplacement (N t) (N (t + 1)) d a

end DynamicPFClustering


