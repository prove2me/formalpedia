-- Prove2me | Definitions.hex_26.hex_f8.Def_MixedEFM_Algorithm2Output
-- name    : MixedEFM_Algorithm2Output
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-18T16:55:36.544705+00:00
-- url     : https://prove2.me/theorems/26f8deea-7abb-58fe-b5bd-9c19d31ef243
-- title:
--   Algorithms 2, 5, and 6 — item merging, IMWM, and refinement
-- statement:
--   Algorithm 2 first merges an arbitrarily chosen agent's whole non-negative neighbourhood while its degree is at least two, then absorbs a remaining chore whenever some enlarged meta-good is non-negative. Algorithm 5 splits until good-minimal and runs iterative maximum-weight matching with maximum-cardinality tie-breaking. Algorithm 6 gives priority to a good-minimality split, otherwise absorbs a chore together with a sub-collection of whole loose goods and whole meta-goods, and after either branch exhausts its merging loop before the next outer iteration.
-- source:
--   arXiv:2511.04891v2, Algorithms 2, 5, and 6, pp. 14, 21, 24

import Definitions.hex_ca.hex_67.Def_MixedEFM_Model

noncomputable section

namespace MixedEFM

open Bundles

attribute [local instance] Classical.propDecidable

section General

variable {Agent Item : Type} [Fintype Agent] [Nonempty Agent] [DecidableEq Agent]
  [Fintype Item] [DecidableEq Item]

/-- A partition state used by Algorithms 2 and 6. -/
structure BundleState (Item : Type) where
  blocks : Finset (Finset Item)
  chores : Finset Item

def blocksDisjoint (B : Finset (Finset Item)) : Prop :=
  ∀ S ∈ B, ∀ T ∈ B, S ≠ T → Disjoint S T

def covers (B : Finset (Finset Item)) (Z : Finset Item) : Prop :=
  B.biUnion id ∪ Z = Finset.univ

/-- Initial state of Algorithm 2: singleton subjective goods and all objective chores. -/
def algorithm2Initial (I : Model Agent Item) : BundleState Item where
  blocks := (Finset.univ.filter (I.IsSubjectiveGood)).image fun g => {g}
  chores := Finset.univ.filter I.IsObjectiveChore

/-- One line-2--8 neighbourhood merge of Algorithm 2. -/
def Algorithm2MergeStep (I : Model Agent Item) (s t : BundleState Item) : Prop :=
  ∃ i : Agent,
    let N := s.blocks.filter fun S => 0 ≤ I.utility i S
    2 ≤ N.card ∧
      t.blocks = (s.blocks \ N) ∪ {N.biUnion id} ∧ t.chores = s.chores

/-- One line-10--12 absorption of a remaining chore. -/
def Algorithm2AbsorbStep (I : Model Agent Item) (s t : BundleState Item) : Prop :=
  ∃ S ∈ s.blocks, ∃ c ∈ s.chores, (∃ i, 0 ≤ I.utility i (insert c S)) ∧
    t.blocks = insert (insert c S) (s.blocks.erase S) ∧
    t.chores = s.chores.erase c

def MergeTerminal (I : Model Agent Item) (s : BundleState Item) : Prop :=
  ∀ i : Agent, (s.blocks.filter fun S => 0 ≤ I.utility i S).card ≤ 1

def AbsorbTerminal (I : Model Agent Item) (s : BundleState Item) : Prop :=
  ∀ S ∈ s.blocks, ∀ c ∈ s.chores, ∀ i, I.utility i (insert c S) < 0

/-- The exact two-phase free-choice execution relation of Algorithm 2. -/
def Algorithm2Output (I : Model Agent Item) (out : BundleState Item) : Prop :=
  ∃ mid,
    Relation.ReflTransGen (Algorithm2MergeStep I) (algorithm2Initial I) mid ∧
    MergeTerminal I mid ∧
    Relation.ReflTransGen (Algorithm2AbsorbStep I) mid out ∧
    AbsorbTerminal I out

/-! ### Algorithm 5 and IMWM -/

def BlockMatching := Agent → Option (Finset Item)

def MatchingValid (I : Model Agent Item) (R : Finset (Finset Item))
    (mu : BlockMatching (Agent := Agent) (Item := Item)) : Prop :=
  (∀ i S, mu i = some S → S ∈ R ∧ 0 ≤ I.utility i S) ∧
  ∀ i j S, mu i = some S → mu j = some S → i = j

def matchingWeight (I : Model Agent Item)
    (mu : BlockMatching (Agent := Agent) (Item := Item)) : ℝ :=
  ∑ i, (mu i).elim 0 (I.utility i)

def matchingCard (mu : BlockMatching (Agent := Agent) (Item := Item)) : ℕ :=
  (Finset.univ.filter fun i => (mu i).isSome).card

/-- Maximum weight, then maximum cardinality as required by footnote 7. -/
def ChosenMatching (I : Model Agent Item) (R : Finset (Finset Item))
    (mu : BlockMatching (Agent := Agent) (Item := Item)) : Prop :=
  MatchingValid I R mu ∧ ∀ nu, MatchingValid I R nu →
    matchingWeight I nu ≤ matchingWeight I mu ∧
      (matchingWeight I nu = matchingWeight I mu → matchingCard nu ≤ matchingCard mu)

structure IMWMState (Agent Item : Type) where
  remaining : Finset (Finset Item)
  partialOwner : Item → Option Agent

def IMWMStep (I : Model Agent Item) (s t : IMWMState Agent Item) : Prop :=
  ∃ mu, ChosenMatching I s.remaining mu ∧
    (∃ i, (mu i).isSome) ∧
    t.remaining = s.remaining.filter (fun S => ∀ i, mu i ≠ some S) ∧
    (∀ g i, (∃ S, mu i = some S ∧ g ∈ S) → t.partialOwner g = some i) ∧
    (∀ g, (∀ i S, mu i = some S → g ∉ S) →
      t.partialOwner g = s.partialOwner g)

/-- `A` agrees with a terminating IMWM run on every item of the input meta-goods `B`; items
outside `B` are not constrained (Case II.2 runs IMWM only on the residual meta-goods). -/
def IsIMWMOutput (I : Model Agent Item) (B : Finset (Finset Item))
    (A : Allocation Agent Item) : Prop :=
  ∃ last,
    Relation.ReflTransGen (IMWMStep I)
      (⟨B, fun _ => none⟩ : IMWMState Agent Item) last ∧
    last.remaining = ∅ ∧ ∀ g ∈ B.biUnion id, last.partialOwner g = some (A.owner g)

def SplitStep (I : Model Agent Item) (B C : Finset (Finset Item)) : Prop :=
  ∃ S ∈ B, ∃ i g, g ∈ S ∧ 0 ≤ I.value i g ∧ 0 < I.utility i (S.erase g) ∧
    C = insert {g} (insert (S.erase g) (B.erase S))

def SplitTerminal (I : Model Agent Item) (B : Finset (Finset Item)) : Prop :=
  ∀ S ∈ B, GoodMinimal I S

/-- Algorithm 5: singletonize `X`, split until good-minimal, then run IMWM. -/
def Algorithm5Output (I : Model Agent Item) (input : Finset (Finset Item))
    (X : Finset Item) (A : Allocation Agent Item) : Prop :=
  ∃ refined,
    Relation.ReflTransGen (SplitStep I)
      (input ∪ X.image (fun g => {g})) refined ∧
    SplitTerminal I refined ∧ IsIMWMOutput I refined A

/-! ### Algorithm 6 -/

structure RefineState (Item : Type) where
  blocks : Finset (Finset Item)
  looseGoods : Finset Item
  chores : Finset Item

def goodViolation (I : Model Agent Item) (s : RefineState Item) : Prop :=
  ∃ S ∈ s.blocks, ∃ i g, g ∈ S ∧ 0 ≤ I.value i g ∧ 0 < I.utility i (S.erase g)

/-- The items of a sub-collection `S ⊆ X ∪ M` of Algorithm 6: some loose goods `Xs ⊆ X` and
some whole meta-goods `Bs ⊆ M`. -/
def subUnion (Xs : Finset Item) (Bs : Finset (Finset Item)) : Finset Item :=
  Xs ∪ Bs.biUnion id

/-- The second disjunct of line 5: `|Ẑ| ≠ 0` and some agent values `S ∪ {c}` non-negatively for
a sub-collection `S ⊆ X ∪ M` (whole meta-goods and loose goods) and a chore `c ∈ Ẑ`. -/
def absorbWitness (I : Model Agent Item) (s : RefineState Item) : Prop :=
  s.chores.Nonempty ∧ ∃ i c, c ∈ s.chores ∧
    ∃ Xs ⊆ s.looseGoods, ∃ Bs ⊆ s.blocks, 0 ≤ I.utility i (insert c (subUnion Xs Bs))

def RefineBranch (I : Model Agent Item) (s t : RefineState Item) : Prop :=
  (∃ S ∈ s.blocks, ∃ i g, g ∈ S ∧ 0 ≤ I.value i g ∧
      0 < I.utility i (S.erase g) ∧
      t.blocks = insert (S.erase g) (s.blocks.erase S) ∧
      t.looseGoods = insert g s.looseGoods ∧ t.chores = s.chores) ∨
  (¬ goodViolation I s ∧ ∃ i c, c ∈ s.chores ∧
      ∃ Xs ⊆ s.looseGoods, ∃ Bs ⊆ s.blocks,
      0 ≤ I.utility i (insert c (subUnion Xs Bs)) ∧
      t.blocks = insert (insert c (subUnion Xs Bs)) (s.blocks \ Bs) ∧
      t.looseGoods = s.looseGoods \ Xs ∧ t.chores = s.chores.erase c)

def MergeBlockStep (I : Model Agent Item) (s t : RefineState Item) : Prop :=
  ∃ S ∈ s.blocks, ∃ T ∈ s.blocks, S ≠ T ∧
    (∃ i, 0 ≤ I.utility i S ∧ 0 ≤ I.utility i T) ∧
    t.blocks = insert (S ∪ T) ((s.blocks.erase S).erase T) ∧
    t.looseGoods = s.looseGoods ∧ t.chores = s.chores

/-- One outer iteration of Algorithm 6, including the lines-15--17 merge loop after either
branch. -/
def Algorithm6OuterStep (I : Model Agent Item) (s t : RefineState Item) : Prop :=
  ∃ mid, RefineBranch I s mid ∧ Relation.ReflTransGen (MergeBlockStep I) mid t ∧
    ¬ ∃ a, MergeBlockStep I t a

def Algorithm6Output (I : Model Agent Item) (input : BundleState Item)
    (out : RefineState Item) : Prop :=
  Relation.ReflTransGen (Algorithm6OuterStep I)
      (⟨input.blocks, ∅, input.chores⟩ : RefineState Item) out ∧
    ¬ goodViolation I out ∧ ¬ absorbWitness I out

/-! Binary encodings for the algorithmic clauses. -/

def encItemSet {m : ℕ} (S : Finset (Fin m)) : List Bool :=
  RatInstance.encNat S.card ++ S.toList.flatMap fun g => RatInstance.encNat g.val

def encBlocks {m : ℕ} (B : Finset (Finset (Fin m))) : List Bool :=
  RatInstance.encNat B.card ++ B.toList.flatMap encItemSet

def bundleStateCode {m : ℕ} (s : BundleState (Fin m)) : List Bool :=
  encBlocks s.blocks ++ encItemSet s.chores

def refineStateCode {m : ℕ} (s : RefineState (Fin m)) : List Bool :=
  encBlocks s.blocks ++ encItemSet s.looseGoods ++ encItemSet s.chores

end General

end MixedEFM


