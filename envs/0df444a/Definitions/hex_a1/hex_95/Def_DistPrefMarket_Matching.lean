-- Prove2me | Definitions.hex_a1.hex_95.Def_DistPrefMarket_Matching
-- name    : DistPrefMarket_Matching
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:36:49.90894+00:00
-- url     : https://prove2.me/theorems/a19597e4-9f77-5a34-aa92-86adab2fc556
-- title:
--   Finite matching markets, Axioms 6–10, and operational deferred acceptance
-- statement:
--   A finite matching market assigns each school a positive capacity, an incomplete distributional preorder, and a strict student priority, while each student reports a strict order over schools and the outside option. The module defines capacity-feasible matchings and mechanisms, individual rationality, matching non-wastefulness, distributional maximality, freedom from justified envy, strategy-proofness, and student-proposing deferred acceptance with permanent rejections and accumulated proposals.
--
--   **Formalization Note** DA is an operational finite-state transition relation. A DA outcome is the matching realized by a reachable fixed point of the deterministic proposal/holding update; this is the terminal state reached when a round creates no further rejection or proposal.
--
--   Differences from the source:
--   - encoding: the iterative DA pseudocode is represented by its deterministic finite-state transition and terminal fixed-point outcome relation.
-- source:
--   Echenique, Mekonnen and Yenmez, arXiv:2602.08035v3, pp. 20–22

import Mathlib
import Definitions.hex_cd.hex_de.Def_DistPrefMarket_SchoolModel

namespace DistPrefMarket

variable {Student School : Type*} [Fintype Student] [DecidableEq Student]
  [Fintype School] [DecidableEq School]

/-- A matching market with positive school capacities, possibly incomplete distributional
preorders, and a strict priority ranking at every school. -/
structure Market (Student School : Type*) [Fintype Student] [DecidableEq Student]
    [Fintype School] [DecidableEq School] where
  capacity : School → ℕ
  capacity_pos : ∀ c, 0 < capacity c
  distPref : School → Finset Student → Finset Student → Prop
  distPref_refl : ∀ c A, distPref c A A
  distPref_trans : ∀ c {A B C}, distPref c A B → distPref c B C → distPref c A C
  priority : School → LinearOrder Student

def Market.schoolModel (M : Market Student School) (c : School) : SchoolModel Student where
  q := M.capacity c
  q_pos := M.capacity_pos c
  pref := M.distPref c
  pref_refl := M.distPref_refl c
  pref_trans := M.distPref_trans c

/-- A profile of strict student preferences over schools and the outside option `none`. -/
abbrev PreferenceProfile (Student School : Type*) := Student → LinearOrder (Option School)

def studentPrefers (P : PreferenceProfile Student School) (s : Student)
    (a b : Option School) : Prop :=
  letI := P s
  a < b

def studentWeaklyPrefers (P : PreferenceProfile Student School) (s : Student)
    (a b : Option School) : Prop :=
  letI := P s
  a ≤ b

abbrev Matching (Student School : Type*) := Student → Option School

def assignedTo (μ : Matching Student School) (c : School) : Finset Student :=
  Finset.univ.filter (fun s => μ s = some c)

def IsMatching (M : Market Student School) (μ : Matching Student School) : Prop :=
  ∀ c, (assignedTo μ c).card ≤ M.capacity c

def IndividuallyRational (P : PreferenceProfile Student School)
    (μ : Matching Student School) : Prop :=
  ∀ s, studentWeaklyPrefers P s (μ s) none

def MatchingNonWasteful (M : Market Student School) (P : PreferenceProfile Student School)
    (μ : Matching Student School) : Prop :=
  ∀ c s, studentPrefers P s (some c) (μ s) →
    (assignedTo μ c).card = M.capacity c

noncomputable def demandAt (P : PreferenceProfile Student School)
    (μ : Matching Student School) (c : School) : Finset Student := by
  classical
  exact Finset.univ.filter (fun s => studentWeaklyPrefers P s (some c) (μ s))

def MatchingDistributionallyMaximal (M : Market Student School)
    (P : PreferenceProfile Student School) (μ : Matching Student School) : Prop :=
  ∀ c A, A ⊆ demandAt P μ c → A.card = (assignedTo μ c).card →
    ¬ StrictPref (M.schoolModel c) A (assignedTo μ c)

def MatchingFreeOfJustifiedEnvy (M : Market Student School)
    (P : PreferenceProfile Student School) (μ : Matching Student School) : Prop :=
  ∀ c s s', s ≠ s' → μ s = some c → studentPrefers P s' (some c) (μ s') →
    (M.schoolModel c).pref (insert s' ((assignedTo μ c).erase s)) (assignedTo μ c) →
      PriorityAbove (M.priority c) s s'

abbrev Mechanism (Student School : Type*) :=
  PreferenceProfile Student School → Matching Student School

def IsMechanism (M : Market Student School) (φ : Mechanism Student School) : Prop :=
  ∀ P, IsMatching M (φ P)

def MechanismIndividuallyRational (φ : Mechanism Student School) : Prop :=
  ∀ P, IndividuallyRational P (φ P)

def MechanismNonWasteful (M : Market Student School) (φ : Mechanism Student School) : Prop :=
  ∀ P, MatchingNonWasteful M P (φ P)

def MechanismDistributionallyMaximal (M : Market Student School)
    (φ : Mechanism Student School) : Prop :=
  ∀ P, MatchingDistributionallyMaximal M P (φ P)

def MechanismFreeOfJustifiedEnvy (M : Market Student School)
    (φ : Mechanism Student School) : Prop :=
  ∀ P, MatchingFreeOfJustifiedEnvy M P (φ P)

/-- Axiom 10: no student gains, according to the truthful order, by replacing only their
reported strict order. -/
def StrategyProof (φ : Mechanism Student School) : Prop :=
  ∀ P s (P's : LinearOrder (Option School)),
    studentWeaklyPrefers P s (φ P s) (φ (Function.update P s P's) s)

abbrev SchoolChoiceProfile (Student School : Type*) := School → ChoiceRule Student

/-- State of student-proposing DA. Rejections are permanent. -/
structure DAState (Student School : Type*) where
  held : School → Finset Student
  rejected : Student → Finset School

def initialDAState : DAState Student School where
  held := fun _ => ∅
  rejected := fun _ => ∅

def isHeld (st : DAState Student School) (s : Student) : Prop :=
  ∃ c, s ∈ st.held c

/-- `c` is the best acceptable school that has not permanently rejected `s`. -/
def IsNextProposal (P : PreferenceProfile Student School) (st : DAState Student School)
    (s : Student) (c : School) : Prop :=
  ¬ isHeld st s ∧ c ∉ st.rejected s ∧ studentPrefers P s (some c) none ∧
    ∀ d, d ∉ st.rejected s → studentPrefers P s (some d) none →
      studentWeaklyPrefers P s (some c) (some d)

noncomputable def proposalsTo (P : PreferenceProfile Student School)
    (st : DAState Student School) (c : School) : Finset Student := by
  classical
  exact Finset.univ.filter (fun s => IsNextProposal P st s c)

noncomputable def proposalPool (P : PreferenceProfile Student School) (st : DAState Student School)
    (c : School) : Finset Student :=
  st.held c ∪ proposalsTo P st c

/-- One synchronous DA round: all currently unheld students make their next proposal,
schools apply their complete choice rules to accumulated proposals, and all nonheld proposals
are permanently rejected. -/
noncomputable def nextDAState (Ch : SchoolChoiceProfile Student School)
    (P : PreferenceProfile Student School) (st : DAState Student School) :
    DAState Student School := by
  classical
  exact {
    held := fun c => Ch c (proposalPool P st c)
    rejected := fun s => st.rejected s ∪
      Finset.univ.filter (fun c => s ∈ proposalPool P st c \ Ch c (proposalPool P st c)) }

def DATerminal (Ch : SchoolChoiceProfile Student School)
    (P : PreferenceProfile Student School) (st : DAState Student School) : Prop :=
  nextDAState Ch P st = st

def DAReachable (Ch : SchoolChoiceProfile Student School)
    (P : PreferenceProfile Student School) (st : DAState Student School) : Prop :=
  Relation.ReflTransGen (fun x y => y = nextDAState Ch P x) initialDAState st

def StateRealizesMatching (st : DAState Student School) (μ : Matching Student School) : Prop :=
  (∀ s c, μ s = some c ↔ s ∈ st.held c) ∧
    (∀ s, μ s = none ↔ ¬ ∃ c, s ∈ st.held c)

/-- The outcome relation of the finite DA algorithm. It records permanent rejection,
accumulated proposals, terminal tentative holdings, and the outside option. -/
def IsDAOutcome (Ch : SchoolChoiceProfile Student School)
    (P : PreferenceProfile Student School) (μ : Matching Student School) : Prop :=
  ∃ st, DAReachable Ch P st ∧ DATerminal Ch P st ∧ StateRealizesMatching st μ

def IsDeferredAcceptanceMechanism (Ch : SchoolChoiceProfile Student School)
    (φ : Mechanism Student School) : Prop :=
  ∀ P, IsDAOutcome Ch P (φ P)

noncomputable def distributionalChoiceProfile (M : Market Student School) :
    SchoolChoiceProfile Student School :=
  fun c => distributionalChoice (M.schoolModel c) (M.priority c)

end DistPrefMarket


