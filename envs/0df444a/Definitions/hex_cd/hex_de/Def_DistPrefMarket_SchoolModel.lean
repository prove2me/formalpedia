-- Prove2me | Definitions.hex_cd.hex_de.Def_DistPrefMarket_SchoolModel
-- name    : DistPrefMarket_SchoolModel
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:35:40.608486+00:00
-- url     : https://prove2.me/theorems/cddefb5d-f9ea-565d-bec2-f05873190c8e
-- title:
--   Single-school distributional choice model, frontier, axioms, and structural properties
-- statement:
--   A single-school model has a finite nonempty student population, a positive capacity, a strict priority ranking, and a reflexive transitive (not necessarily complete) distributional preference over cohorts. The module defines non-wasteful sets $NW(A)$, the maximal frontier $F(A)$, valid choice rules, Axioms 1–5, the completed priority-greedy distributional rule $Ch^\pi$, Definitions 1–4, priority dominance, and the proof-local minimal base-exchange violation used by Claim 1.
--
--   **Formalization Note** Students are a finite type, cohorts are finite sets, and a strict ranking is a `LinearOrder` with smaller elements interpreted as higher priority. Priority dominance is encoded by the equivalent cumulative-count condition at every priority cutoff. The greedy fold always tests extendability to a frontier member of the original pool.
--
--   Differences from the source:
--   - encoding: finite sets and strict rankings are represented by `Finset` and `LinearOrder`; rank-by-rank dominance is represented by its finite-order cumulative-count equivalent.
-- source:
--   Echenique, Mekonnen and Yenmez, arXiv:2602.08035v3, pp. 8, 11–19 and 49

import Mathlib

namespace DistPrefMarket

/-- The paper's single-school primitives: a positive capacity and a (possibly incomplete)
preorder over finite cohorts. The finite, nonempty student population and the strict priority
ranking are supplied separately. -/
structure SchoolModel (Student : Type*) [Fintype Student] [DecidableEq Student] where
  q : ℕ
  q_pos : 0 < q
  pref : Finset Student → Finset Student → Prop
  pref_refl : ∀ A, pref A A
  pref_trans : ∀ {A B C}, pref A B → pref B C → pref A C

variable {Student : Type*} [Fintype Student] [DecidableEq Student]

def StrictPref (M : SchoolModel Student) (A B : Finset Student) : Prop :=
  M.pref A B ∧ ¬ M.pref B A

def Indifferent (M : SchoolModel Student) (A B : Finset Student) : Prop :=
  M.pref A B ∧ M.pref B A

def Incomparable (M : SchoolModel Student) (A B : Finset Student) : Prop :=
  ¬ M.pref A B ∧ ¬ M.pref B A

/-- `NW(A)`: the maximum feasible-cardinality subsets of the applicant pool. -/
def nonwastefulSets (M : SchoolModel Student) (A : Finset Student) : Set (Finset Student) :=
  {B | B ⊆ A ∧ B.card = min M.q A.card}

/-- `F(A)`: the maximal, rather than maximum, members of `NW(A)`. -/
def frontier (M : SchoolModel Student) (A : Finset Student) : Set (Finset Student) :=
  {B | B ∈ nonwastefulSets M A ∧
    ¬ ∃ C, C ∈ nonwastefulSets M A ∧ StrictPref M C B}

abbrev ChoiceRule (Student : Type*) := Finset Student → Finset Student

/-- A choice rule selects a capacity-feasible subset of every applicant pool. -/
def IsChoiceRule (M : SchoolModel Student) (Ch : ChoiceRule Student) : Prop :=
  ∀ A, Ch A ⊆ A ∧ (Ch A).card ≤ M.q

def NonWasteful (M : SchoolModel Student) (Ch : ChoiceRule Student) : Prop :=
  ∀ A, (Ch A).card = min M.q A.card

def DistributionallyMaximal (M : SchoolModel Student) (Ch : ChoiceRule Student) : Prop :=
  ∀ A B, B ⊆ A → B.card = (Ch A).card → ¬ StrictPref M B (Ch A)

/-- A strict priority ranking is represented by a `LinearOrder`; smaller means higher priority. -/
def priorityList (π : LinearOrder Student) (A : Finset Student) : List Student :=
  letI := π
  A.sort (· ≤ ·)

def PriorityAbove (π : LinearOrder Student) (a b : Student) : Prop :=
  a = b ∨ (letI := π; a < b)

/-- The number of members of `A` weakly above the cutoff student `x`. -/
def priorityUpperCount (π : LinearOrder Student) (A : Finset Student) (x : Student) : ℕ :=
  letI := π
  (A.filter (· ≤ x)).card

/-- Definition 3. Cumulative counts above every priority cutoff are the finite-order
equivalent of rank-by-rank weak priority dominance. -/
def PriorityDominates (π : LinearOrder Student) (A B : Finset Student) : Prop :=
  B.card ≤ A.card ∧
    ∀ x, priorityUpperCount π B x ≤ priorityUpperCount π A x

def FreeOfJustifiedEnvy (M : SchoolModel Student) (π : LinearOrder Student)
    (Ch : ChoiceRule Student) : Prop :=
  ∀ A s s', s ∈ Ch A → s' ∈ A \ Ch A →
    M.pref (insert s' ((Ch A).erase s)) (Ch A) → PriorityAbove π s s'

def PathIndependent (Ch : ChoiceRule Student) : Prop :=
  ∀ A B, Ch (A ∪ B) = Ch (Ch A ∪ B)

/-- The universal uniqueness clause in Theorem 1. -/
def IsUniqueAxiomaticChoice (M : SchoolModel Student) (π : LinearOrder Student)
    (Ch₀ : ChoiceRule Student) : Prop :=
  IsChoiceRule M Ch₀ ∧ NonWasteful M Ch₀ ∧ DistributionallyMaximal M Ch₀ ∧
    FreeOfJustifiedEnvy M π Ch₀ ∧
    ∀ Ch, IsChoiceRule M Ch → NonWasteful M Ch → DistributionallyMaximal M Ch →
      FreeOfJustifiedEnvy M π Ch → Ch = Ch₀

/-- One step of the paper's priority greedy rule. Admission is tested by extendability to a
frontier member of the original applicant pool `A`. -/
noncomputable def greedyStep (M : SchoolModel Student) (A B : Finset Student)
    (s : Student) : Finset Student := by
  classical
  exact if ∃ F, F ∈ frontier M A ∧ insert s B ⊆ F then insert s B else B

/-- The completed greedy output `Ch^π(A)`, scanning every applicant from highest to lowest
priority and using `frontier M A` throughout. -/
noncomputable def distributionalChoice (M : SchoolModel Student)
    (π : LinearOrder Student) : ChoiceRule Student :=
  fun A => (priorityList π A).foldl (greedyStep M A) ∅

/-- Definition 1 (upper-bound property). -/
def HasUpperBound (M : SchoolModel Student) : Prop :=
  ∀ A B, A.card = M.q → B.card = M.q → Incomparable M A B →
    ∃ C, C ∈ nonwastefulSets M (A ∪ B) ∧
      (StrictPref M C A ∨ StrictPref M C B)

/-- Definition 2 (maximizer property), including both simultaneous indifferences. -/
def HasMaximizer (M : SchoolModel Student) : Prop :=
  ∀ A B, A ≠ B → A.card = M.q → B.card = M.q →
    (∀ C, C ∈ nonwastefulSets M (A ∪ B) → M.pref A C ∧ M.pref B C) →
    ∃ a ∈ A \ B, ∃ b ∈ B \ A,
      Indifferent M (insert b (A.erase a)) A ∧
      Indifferent M (insert a (B.erase b)) B

/-- Definition 4 (coherence), with the essential-student premise and its three differently
scoped dominance hypotheses. -/
def HasCoherence (M : SchoolModel Student) : Prop :=
  ∀ A B, A ≠ B → A.card = M.q → B.card = M.q →
    ∀ ŝ ∈ A \ B, ((A \ B).erase ŝ).Nonempty →
      (∀ C, C ∈ nonwastefulSets M (A ∪ B) → ŝ ∉ C → StrictPref M A C) →
      (∀ C, C ∈ nonwastefulSets M (A ∪ B) → ŝ ∈ C → M.pref A C) →
      (∀ C, C ∈ nonwastefulSets M ((A ∪ B).erase ŝ) → M.pref B C) →
      ∃ a ∈ (A \ B).erase ŝ, ∃ b ∈ B \ A,
        Indifferent M (insert b (A.erase a)) A ∧
        Indifferent M (insert a (B.erase b)) B

/-- The selected-over-rejected replacement relation revealed by a choice rule. -/
def RevealsPriority (M : SchoolModel Student) (Ch : ChoiceRule Student) (s s' : Student) : Prop :=
  ∃ A, s ∈ Ch A ∧ s' ∈ A \ Ch A ∧
    M.pref (insert s' ((Ch A).erase s)) (Ch A)

/-- Axiom 5: the revealed-priority relation has no nonempty finite directed cycle. -/
def RevealedPriorityAcyclic (M : SchoolModel Student) (Ch : ChoiceRule Student) : Prop :=
  ∀ s, ¬ Relation.TransGen (RevealsPriority M Ch) s s

/-- The base-family axioms on the stated ground set. This does not add a nonempty-ground-set
condition; a nonempty family of bases is the paper's only nonemptiness requirement. -/
def IsMatroidBases (E : Finset Student) (B : Set (Finset Student)) : Prop :=
  (∃ X, X ∈ B) ∧ (∀ X, X ∈ B → X ⊆ E) ∧
    ∀ X, X ∈ B → ∀ Y, Y ∈ B → ∀ e ∈ X \ Y,
      ∃ f ∈ Y \ X, insert f (X.erase e) ∈ B

/-- A violation of base exchange of `F(T)` at the distinguished element `i`. -/
def BaseExchangeViolation (M : SchoolModel Student) (T A B : Finset Student)
    (i : Student) : Prop :=
  A ∈ frontier M T ∧ B ∈ frontier M T ∧ A ≠ B ∧ i ∈ A \ B ∧
    ∀ b ∈ B \ A, insert b (A.erase i) ∉ frontier M T

/-- The proof-local choice of `(T,A,B,i)` minimizing `|A\B|` among all base-exchange
violations. -/
def IsMinimalBaseExchangeViolation (M : SchoolModel Student) (T A B : Finset Student)
    (i : Student) : Prop :=
  BaseExchangeViolation M T A B i ∧
    ∀ T' A' B' i', BaseExchangeViolation M T' A' B' i' →
      (A \ B).card ≤ (A' \ B').card

end DistPrefMarket


