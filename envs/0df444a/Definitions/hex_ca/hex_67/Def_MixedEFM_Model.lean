-- Prove2me | Definitions.hex_ca.hex_67.Def_MixedEFM_Model
-- name    : MixedEFM_Model
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:00:30.560412+00:00
-- url     : https://prove2.me/theorems/ca67c9e5-3b37-53c5-9c57-8bd3f60bcd98
-- title:
--   Finite additive mixed-manna instances, cake allocations, EF1, EFM, and envy-freeability
-- statement:
--   A finite instance has one or more agents, finitely many indivisible items, and arbitrary real additive item values. Cake preferences are non-negative measurable integrable densities on $[0,1]$. Indivisible and mixed allocations are complete partitions; mixed cake pieces are measurable, disjoint, and cover $[0,1]$. The bundle also defines EF, EF1, EFM, EFM with money, envy-freeability, meta-goods, interest sets, chore-maximality, remaining-chore-maximality, good-minimality, and canonical binary codes for rational instances and allocations.
-- source:
--   Haris Aziz, Xinhang Lu, Simon Mackenzie and Mashbat Suzuki, Fair Division with Indivisible Goods, Chores, and Cake, arXiv:2511.04891v2, Sections 2 and 4, pp. 5-8, 13, 20

import Mathlib
import Definitions.hex_7c.hex_6b.Def_CookPvsNP_defs

noncomputable section

namespace MixedEFM

open MeasureTheory

/-- A finite additive instance.  Item values are arbitrary real numbers: an item can be a
good for one agent and a chore for another. -/
structure Model (Agent Item : Type) where
  value : Agent → Item → ℝ

namespace Model

variable {Agent Item : Type} [Fintype Item] [DecidableEq Item]

/-- Additive utility of a bundle. -/
def utility (I : Model Agent Item) (i : Agent) (S : Finset Item) : ℝ :=
  ∑ g ∈ S, I.value i g

/-- A subjective good is non-negative for at least one agent. -/
def IsSubjectiveGood [Fintype Agent] (I : Model Agent Item) (g : Item) : Prop :=
  ∃ i, 0 ≤ I.value i g

/-- An objective chore is strictly negative for every agent. -/
def IsObjectiveChore [Fintype Agent] (I : Model Agent Item) (g : Item) : Prop :=
  ∀ i, I.value i g < 0

end Model

/-- Cake preferences are represented by densities on `[0,1]`. -/
structure Cake (Agent : Type) where
  density : Agent → ℝ → ℝ

namespace Cake

variable {Agent : Type}

/-- The paper's density assumptions.  Integrability is explicit because Lean's integral is zero
for a non-integrable function. -/
def Valid (C : Cake Agent) : Prop :=
  ∀ i, Measurable (C.density i) ∧
    IntegrableOn (C.density i) (Set.Icc (0 : ℝ) 1) ∧
    ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ C.density i x

/-- Utility of a measurable cake piece. -/
def utility (C : Cake Agent) (i : Agent) (S : Set ℝ) : ℝ :=
  ∫ x in S, C.density i x

/-- The paper's normalization `u_i(C) ∈ {0,1}`. -/
def Normalized (C : Cake Agent) : Prop :=
  ∀ i, C.utility i (Set.Icc (0 : ℝ) 1) = 0 ∨ C.utility i (Set.Icc (0 : ℝ) 1) = 1

end Cake

/-- A complete allocation of the indivisible items.  Empty bundles are allowed. -/
structure Allocation (Agent Item : Type) where
  owner : Item → Agent

namespace Allocation

variable {Agent Item : Type} [Fintype Item] [DecidableEq Item] [DecidableEq Agent]

def bundle (A : Allocation Agent Item) (i : Agent) : Finset Item :=
  Finset.univ.filter fun g => A.owner g = i

end Allocation

/-- A complete mixed allocation: an owner for every item and a measurable partition of the
entire cake. -/
structure MixedAllocation (Agent Item : Type) [Fintype Agent] where
  items : Allocation Agent Item
  piece : Agent → Set ℝ
  measurable_piece : ∀ i, MeasurableSet (piece i)
  piece_subset : ∀ i, piece i ⊆ Set.Icc (0 : ℝ) 1
  disjoint_piece : ∀ i j, i ≠ j → Disjoint (piece i) (piece j)
  cover_cake : (⋃ i, piece i) = Set.Icc (0 : ℝ) 1

namespace Fairness

variable {Agent Item : Type} [Fintype Agent] [Nonempty Agent] [DecidableEq Agent]
  [Fintype Item] [DecidableEq Item]

/-- The pairwise EF1 condition of Definition 2.2.  The exceptional item may be in either
bundle and is removed from both. -/
def EF1Toward (I : Model Agent Item) (A : Allocation Agent Item) (i j : Agent) : Prop :=
  I.utility i (A.bundle i) ≥ I.utility i (A.bundle j) ∨
    ∃ g ∈ A.bundle i ∪ A.bundle j,
      I.utility i ((A.bundle i).erase g) ≥ I.utility i ((A.bundle j).erase g)

def EF1 (I : Model Agent Item) (A : Allocation Agent Item) : Prop :=
  ∀ i j, EF1Toward I A i j

/-- Envy-freeness after non-negative payments.  Requiring non-negative payments is equivalent
to allowing arbitrary transfers, since a common constant may be added to all payments. -/
def EnvyFreeable (I : Model Agent Item) (A : Allocation Agent Item) : Prop :=
  ∃ p : Agent → ℝ, (∀ i, 0 ≤ p i) ∧
    ∀ i j, I.utility i (A.bundle i) + p i ≥ I.utility i (A.bundle j) + p j

/-- Definition 2.3, including the requirement that agent `i` values `j`'s cake at zero. -/
def EFM (I : Model Agent Item) (C : Cake Agent) (A : MixedAllocation Agent Item) : Prop :=
  ∀ i j,
    I.utility i (A.items.bundle i) + C.utility i (A.piece i) ≥
        I.utility i (A.items.bundle j) + C.utility i (A.piece j) ∨
      (C.utility i (A.piece j) = 0 ∧
        ∃ g ∈ A.items.bundle i ∪ A.items.bundle j,
          I.utility i ((A.items.bundle i).erase g) ≥
            I.utility i ((A.items.bundle j).erase g))

/-- EFM with money, where the fallback requires that the envied agent gets no money. -/
def EFMWithMoney (I : Model Agent Item) (A : Allocation Agent Item) (p : Agent → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ ∀ i j,
    I.utility i (A.bundle i) + p i ≥ I.utility i (A.bundle j) + p j ∨
      (p j = 0 ∧ ∃ g ∈ A.bundle i ∪ A.bundle j,
        I.utility i ((A.bundle i).erase g) ≥ I.utility i ((A.bundle j).erase g))

/-- EFM with money restricted to a specified group of agents, as in Claim 3.3. -/
def EFMWithMoneyOn (I : Model Agent Item) (A : Allocation Agent Item)
    (p : Agent → ℝ) (S : Finset Agent) : Prop :=
  (∀ i ∈ S, 0 ≤ p i) ∧ ∀ i ∈ S, ∀ j ∈ S,
    I.utility i (A.bundle i) + p i ≥ I.utility i (A.bundle j) + p j ∨
      (p j = 0 ∧ ∃ g ∈ A.bundle i ∪ A.bundle j,
        I.utility i ((A.bundle i).erase g) ≥ I.utility i ((A.bundle j).erase g))

end Fairness

namespace Bundles

variable {Agent Item : Type} [Fintype Agent] [Fintype Item] [DecidableEq Item]

def IsMetaGood (I : Model Agent Item) (S : Finset Item) : Prop :=
  S.Nonempty ∧ ∃ i, 0 ≤ I.utility i S

def InterestSet (I : Model Agent Item) (S : Finset Item) : Finset Agent :=
  Finset.univ.filter fun i => 0 ≤ I.utility i S

/-- Definition 4.4 as printed. -/
def ChoreMaximal (I : Model Agent Item) (S : Finset Item) : Prop :=
  IsMetaGood I S ∧ ∀ c, c ∉ S → I.IsObjectiveChore c →
    ∀ i, I.utility i (insert c S) < 0

/-- The source-backed repaired notion used by Lemmas 4.5 and 4.13: maximality relative to the
chores that remain after the algorithm. -/
def ChoreMaximalWithin (I : Model Agent Item) (S Z : Finset Item) : Prop :=
  IsMetaGood I S ∧ ∀ c ∈ Z, ∀ i, I.utility i (insert c S) < 0

def GoodMinimal (I : Model Agent Item) (S : Finset Item) : Prop :=
  IsMetaGood I S ∧ ∀ i g, g ∈ S → 0 ≤ I.value i g →
    I.utility i (S.erase g) ≤ 0

end Bundles

/-! ### Binary rational input and output codes -/

/-- A rational additive instance with its dimensions included in the record. -/
structure RatInstance where
  n : ℕ
  m : ℕ
  value : Fin n → Fin m → ℚ

namespace RatInstance

def toModel (I : RatInstance) : Model (Fin I.n) (Fin I.m) :=
  ⟨fun i g => (I.value i g : ℝ)⟩

/-- Self-delimiting binary natural-number code (least significant bit first). -/
def encNat (a : ℕ) : List Bool :=
  (Nat.bits a).flatMap (fun b => [true, b]) ++ [false]

/-- A reduced rational is encoded by a sign bit and the binary absolute numerator and positive
denominator, each self-delimited. -/
def encRat (q : ℚ) : List Bool :=
  decide (q.num < 0) :: encNat q.num.natAbs ++ encNat q.den

/-- Binary row-major code of a rational instance. -/
def code (I : RatInstance) : List Bool :=
  encNat I.n ++ encNat I.m ++
    (List.finRange I.n).flatMap fun i =>
      (List.finRange I.m).flatMap fun g => encRat (I.value i g)

/-- Code of an allocation: the owner index of each item in item order. -/
def allocationCode {n m : ℕ} (A : Allocation (Fin n) (Fin m)) : List Bool :=
  (List.finRange m).flatMap fun g => encNat (A.owner g).val

/-- A uniform polynomial-time selector for a semantic property of allocations of rational
instances.  The function is total on bit strings; correctness is required on every canonical
code of an instance with at least one agent (the paper's `N = {1, …, n}`; with no agent and at
least one item no allocation exists). -/
def HasPolytimeSelector
    (P : ∀ I : RatInstance, Allocation (Fin I.n) (Fin I.m) → Prop) : Prop :=
  ∃ f : List Bool → List Bool, CookPvsNP.PolyTimeComputable f ∧
    ∀ I : RatInstance, 0 < I.n → ∃ A : Allocation (Fin I.n) (Fin I.m),
      f I.code = allocationCode A ∧ P I A

end RatInstance

end MixedEFM


