-- Prove2me | Definitions.hex_78.hex_a5.Def_MixedEFM_Algorithm4Execution
-- name    : MixedEFM_Algorithm4Execution
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-18T17:03:02.774895+00:00
-- url     : https://prove2.me/theorems/78a5b88c-9f9e-54a2-ab9a-3f267c69ee6f
-- title:
--   Algorithm 4 — roundwise optimal pairing and the flow network $F_t$
-- statement:
--   A Case-I execution of Algorithm 4 records, for $T=\lceil k/n\rceil$ rounds, the remaining chores $Z_t$ and unattached meta-goods $B_t$ (starting from Algorithm 2's output and removing what each round selects), $q_1=n-r$ and $q_t=n$ afterwards, the slack $b_t=|Z_t|-|B_t|$, an integral flow of value $q_t$ satisfying every capacity of Figure 1 with maximum profit among all such flows, its decoded round (dummies for agents with no flow), and the induced owner of every recorded item. Maximality of a round in $H[N,R^t]$ compares with every injective choice of objects recorded in rounds $\ge t$.
-- source:
--   arXiv:2511.04891v2, Section 4.1, Figure 1 and Algorithm 4, pp. 15-18

import Definitions.hex_26.hex_f8.Def_MixedEFM_Algorithm2Output

noncomputable section

namespace MixedEFM

attribute [local instance] Classical.propDecidable

variable {Agent Item : Type} [Fintype Agent] [Nonempty Agent] [DecidableEq Agent]
  [Fintype Item] [DecidableEq Item]

/-- A candidate real-object round in the flow construction of pp.16--17. -/
structure CandidateRound (Agent Item : Type) where
  chore : Agent → Option Item
  metaGood : Agent → Option (Finset Item)

namespace CandidateRound

def realCount (R : CandidateRound Agent Item) : ℕ :=
  (Finset.univ.filter fun i => (R.chore i).isSome).card

def attachedCount (R : CandidateRound Agent Item) : ℕ :=
  (Finset.univ.filter fun i => (R.metaGood i).isSome).card

def Valid (R : CandidateRound Agent Item) (Z : Finset Item)
    (B : Finset (Finset Item)) (q b : ℕ) : Prop :=
  R.realCount = q ∧
  (∀ i c, R.chore i = some c → c ∈ Z) ∧
  (∀ i S, R.metaGood i = some S → S ∈ B ∧ (R.chore i).isSome) ∧
  (∀ i j c, R.chore i = some c → R.chore j = some c → i = j) ∧
  (∀ i j S, R.metaGood i = some S → R.metaGood j = some S → i = j) ∧
  q - R.attachedCount ≤ b

def value (I : Model Agent Item) (R : CandidateRound Agent Item) : ℝ :=
  Finset.univ.sum fun i =>
    (R.chore i).elim 0 (I.value i) + (R.metaGood i).elim 0 (I.utility i)

end CandidateRound

/-- An integral flow of value `q` in Figure 1, recorded by its unit paths.  The fields are the
arc-capacity constraints, including the capacity `b` of `v₀ → z`. -/
structure RoundFlow (Agent Item : Type) where
  route : Agent → Option (Item × Option (Finset Item))

namespace RoundFlow

def value (F : RoundFlow Agent Item) : ℕ :=
  (Finset.univ.filter fun i => (F.route i).isSome).card

def unpaired (F : RoundFlow Agent Item) : ℕ :=
  (Finset.univ.filter fun i => ∃ c, F.route i = some (c, none)).card

def Feasible (F : RoundFlow Agent Item) (Z : Finset Item)
    (B : Finset (Finset Item)) (q b : ℕ) : Prop :=
  F.value = q ∧ F.unpaired ≤ b ∧
  (∀ i c S, F.route i = some (c, S) → c ∈ Z ∧ ∀ T, S = some T → T ∈ B) ∧
  (∀ i j c S T, F.route i = some (c, S) → F.route j = some (c, T) → i = j) ∧
  (∀ i j c d S, F.route i = some (c, some S) →
    F.route j = some (d, some S) → i = j)

def profit (I : Model Agent Item) (F : RoundFlow Agent Item) : ℝ :=
  ∑ i, (F.route i).elim 0 fun p => I.value i p.1 + p.2.elim 0 (I.utility i)

def Encodes (F : RoundFlow Agent Item) (R : CandidateRound Agent Item) : Prop :=
  ∀ i, F.route i = Option.map (fun c => (c, R.metaGood i)) (R.chore i)

end RoundFlow

/-- An execution of Algorithm 4 (p.18) with its free choices (which maximum-profit flow is
taken in each round).  Round `t` (0-based here, `t + 1` in the paper) is built on the network
`F_t` of Figure 1 for the current remaining chores `Z_t` and unattached meta-goods `B_t`, with
`T = ⌈k/n⌉`, `r = T·n − k`, `q_1 = n − r`, `q_t = n` for later rounds and `b_t = |Z_t| − |B_t|`
(Equation (1)); the flow is integral of value `q_t` and of maximum profit among all such flows; it
is decoded into the round's objects (an agent carrying no flow gets a dummy item); and `Z_{t+1}`,
`B_{t+1}` remove the selected chores and attached meta-goods.  `A` gives every original item in
a recorded object to the agent that received that object.  Completeness of the allocation is
not assumed. -/
structure Algorithm4Execution (I : Model Agent Item) (input : BundleState Item)
    (A : Allocation Agent Item) where
  caseI : Fintype.card Agent ≤ input.chores.card
  T : ℕ
  T_eq : T = (input.chores.card + Fintype.card Agent - 1) / Fintype.card Agent
  rounds : Fin T → CandidateRound Agent Item
  flow : Fin T → RoundFlow Agent Item
  remainingChores : Fin T → Finset Item
  unattached : Fin T → Finset (Finset Item)
  q : Fin T → ℕ
  b : Fin T → ℕ
  q_first : ∀ t : Fin T, (t : ℕ) = 0 →
    q t = Fintype.card Agent - (T * Fintype.card Agent - input.chores.card)
  q_later : ∀ t : Fin T, (t : ℕ) ≠ 0 → q t = Fintype.card Agent
  chores_first : ∀ t : Fin T, (t : ℕ) = 0 → remainingChores t = input.chores
  blocks_first : ∀ t : Fin T, (t : ℕ) = 0 → unattached t = input.blocks
  chores_next : ∀ s t : Fin T, (t : ℕ) = (s : ℕ) + 1 →
    remainingChores t = (remainingChores s).filter fun c => ∀ i, (rounds s).chore i ≠ some c
  blocks_next : ∀ s t : Fin T, (t : ℕ) = (s : ℕ) + 1 →
    unattached t = (unattached s).filter fun S => ∀ i, (rounds s).metaGood i ≠ some S
  counts : ∀ t, b t = (remainingChores t).card - (unattached t).card
  feasible : ∀ t, (flow t).Feasible (remainingChores t) (unattached t) (q t) (b t)
  decoded : ∀ t, (flow t).Encodes (rounds t)
  maximumProfit : ∀ t, ∀ G : RoundFlow Agent Item,
    RoundFlow.Feasible G (remainingChores t) (unattached t) (q t) (b t) →
    RoundFlow.profit I G ≤ RoundFlow.profit I (flow t)
  output_owner : ∀ g t i,
    ((rounds t).chore i = some g ∨ ∃ S, (rounds t).metaGood i = some S ∧ g ∈ S) →
      A.owner g = i

namespace Algorithm4Execution

/-- The original items of the object `µ^t_i` that agent `i` receives in round `t`: a chore with
its attached meta-good, a singleton chore, or `∅` for a dummy item. -/
def object {I : Model Agent Item} {input : BundleState Item} {A : Allocation Agent Item}
    (E : Algorithm4Execution I input A)
    (t : Fin E.T) (i : Agent) : Finset Item :=
  (E.rounds t).chore i |>.elim ∅ fun c => insert c ((E.rounds t).metaGood i |>.getD ∅)

/-- `µ^t` is a maximum-weight perfect matching in `H[N, R^t]`, where `R^t` is the set of objects
(under the final pairing `φ*`, dummies included) not assigned before round `t`.  Every object of
`J̃_{φ*}` is recorded exactly once as `µ^s_j` for a round `s` and its recipient `j`, so a perfect
matching of `H[N, R^t]` is an injective choice `i ↦ (s_i, j_i)` with `t ≤ s_i`, giving agent `i`
the object `µ^{s_i}_{j_i}` (distinct dummies are distinct objects). -/
def IsMaximumRound {I : Model Agent Item} {input : BundleState Item}
    {A : Allocation Agent Item} (E : Algorithm4Execution I input A)
    (t : Fin E.T) : Prop :=
  ∀ alt : Agent → Fin E.T × Agent, Function.Injective alt →
    (∀ i, t ≤ (alt i).1) →
    (∑ i, I.utility i (E.object (alt i).1 (alt i).2)) ≤ ∑ i, I.utility i (E.object t i)

/-- Every recorded round is a maximum-weight perfect matching on the remaining objects. -/
def IsIMWPM {I : Model Agent Item} {input : BundleState Item}
    {A : Allocation Agent Item} (E : Algorithm4Execution I input A) : Prop :=
  ∀ t, E.IsMaximumRound t

end Algorithm4Execution

end MixedEFM


