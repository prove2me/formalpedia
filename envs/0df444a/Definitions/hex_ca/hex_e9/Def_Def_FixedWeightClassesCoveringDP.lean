-- Prove2me | Definitions.hex_ca.hex_e9.Def_Def_FixedWeightClassesCoveringDP
-- name    : Def_FixedWeightClassesCoveringDP
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T13:09:41.247767+00:00
-- url     : https://prove2.me/theorems/cae95bf1-0a6c-531a-9e1d-a702ad973fbf
-- title:
--   Adaptive finite weighted single-mark algorithms and their exact coverage DP
-- statement:
--   Defines arbitrary adaptive per-class/per-seed query policies on coordinate-answer histories, bounded-fuel execution including repeated queries, all-zero false-positive mass and worst-coordinate false-negative mass; a distinct-query zero-path plan; exact bounded class-vector enumeration and cumulative DP; the minimum budget; and explicit enumeration-cost/binary-input-size expressions. Includes M=0 and caps budgets at min(q,M).
-- source:
--   Research candidate event P03:322; source commit 9aedc3e9ecd183d23c7b6b5fc1ba18b9a4ba30b4; research-archive/math-seats/live/2026-11-29/P03v220261129T133730Z01-P03v220261129T133730Z01.jsonl line 1.

import Mathlib.Data.Finset.Pi
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Rat.Lemmas

set_option autoImplicit false

namespace FixedWeightClassesCoveringDP

/-- Explicit finite single-mark model: class `j` contains `seeds j` equally
weighted seeds, each of mass `weight j`; all seed masses sum to one. -/
structure Instance (k : ℕ) where
  coordinates : ℕ
  seeds : Fin k → ℕ
  weight : Fin k → ℚ
  weight_pos : ∀ j, 0 < weight j
  weights_distinct : ∀ i j, i ≠ j → weight i ≠ weight j
  normalized : (∑ j : Fin k, (seeds j : ℚ) * weight j) = 1

/-- For each class and seed, an arbitrary deterministic adaptive policy on
coordinate/answer histories. Repeated queries are permitted and consume steps. -/
structure AdaptiveAlgorithm {k : ℕ} (I : Instance k) where
  next : ∀ j : Fin k, Fin (I.seeds j) →
    List (Fin I.coordinates × Bool) → Option (Fin I.coordinates)
  answer : ∀ j : Fin k, Fin (I.seeds j) →
    List (Fin I.coordinates × Bool) → Bool

def AdaptiveAlgorithm.run {k : ℕ} {I : Instance k}
    (alg : AdaptiveAlgorithm I) (j : Fin k) (seed : Fin (I.seeds j))
    (oracle : Fin I.coordinates → Bool) :
    ℕ → List (Fin I.coordinates × Bool) → Bool
  | 0, history => alg.answer j seed history
  | fuel + 1, history =>
      match alg.next j seed history with
      | none => alg.answer j seed history
      | some i =>
          AdaptiveAlgorithm.run alg j seed oracle fuel
            (history ++ [(i, oracle i)])

def zeroOracle {k : ℕ} {I : Instance k} : Fin I.coordinates → Bool :=
  fun _ => false

def markedOracle {k : ℕ} {I : Instance k} (marked : Fin I.coordinates) :
    Fin I.coordinates → Bool :=
  fun i => decide (i = marked)

def adaptiveFalsePositiveMass {k : ℕ} {I : Instance k}
    (alg : AdaptiveAlgorithm I) (q : ℕ) : ℚ :=
  ∑ j : Fin k, I.weight j *
    (((Finset.univ.filter fun seed : Fin (I.seeds j) =>
      AdaptiveAlgorithm.run alg j seed zeroOracle q [] = true).card : ℚ))

def adaptiveFalseNegativeMass {k : ℕ} {I : Instance k}
    (alg : AdaptiveAlgorithm I) (q : ℕ) (marked : Fin I.coordinates) : ℚ :=
  ∑ j : Fin k, I.weight j *
    (((Finset.univ.filter fun seed : Fin (I.seeds j) =>
      AdaptiveAlgorithm.run alg j seed (markedOracle marked) q [] = false).card : ℚ))

def AdaptiveFeasible {k : ℕ} (I : Instance k) (q : ℕ)
    (alpha beta : ℚ) : Prop :=
  ∃ alg : AdaptiveAlgorithm I,
    adaptiveFalsePositiveMass alg q ≤ alpha ∧
    ∀ marked : Fin I.coordinates,
      adaptiveFalseNegativeMass alg q marked ≤ beta

/-- A zero-path schedule for a randomized single-mark test. A seed either
accepts on the all-zero input, or queries the indicated distinct coordinates
and accepts exactly when one queried coordinate is marked. -/
structure SeedPlan {k : ℕ} (I : Instance k) (q : ℕ) where
  acceptsZero : ∀ j : Fin k, Finset (Fin (I.seeds j))
  checks : ∀ j : Fin k, Fin (I.seeds j) → Finset (Fin I.coordinates)
  checks_size : ∀ j s, s ∉ acceptsZero j → (checks j s).card = q

def zeroAcceptanceMass {k : ℕ} {I : Instance k} {q : ℕ}
    (plan : SeedPlan I q) : ℚ :=
  ∑ j : Fin k, ((plan.acceptsZero j).card : ℚ) * I.weight j

def hitMass {k : ℕ} {I : Instance k} {q : ℕ}
    (plan : SeedPlan I q) (i : Fin I.coordinates) : ℚ :=
  ∑ j : Fin k, I.weight j *
    (((Finset.univ.filter fun s : Fin (I.seeds j) =>
      s ∉ plan.acceptsZero j ∧ i ∈ plan.checks j s).card : ℚ))

def PlanFeasible {k : ℕ} (I : Instance k) (q : ℕ) (alpha beta : ℚ) : Prop :=
  ∃ plan : SeedPlan I (min q I.coordinates),
    zeroAcceptanceMass plan ≤ alpha ∧
    ∀ i : Fin I.coordinates, 1 - beta ≤ zeroAcceptanceMass plan + hitMass plan i

def effectiveBudget {k : ℕ} (I : Instance k) (q : ℕ) : ℕ :=
  min q I.coordinates

def explicitSeedCount {k : ℕ} (I : Instance k) : ℕ :=
  ∑ j : Fin k, I.seeds j

/-- Binary bit length of a natural numeral, including the one-bit encoding of zero. -/
def natBitLength (n : ℕ) : ℕ := Nat.log2 n + 1

/-- Reduced rational encoding length up to a fixed delimiter constant. -/
def rationalBitLength (r : ℚ) : ℕ :=
  natBitLength r.num.natAbs + natBitLength r.den

/-- Input length charges every explicitly listed coordinate and seed, as well
as binary numerator/denominator encodings of all rational weights and bounds. -/
def binaryInputLength {k : ℕ} (I : Instance k) (alpha beta : ℚ) : ℕ :=
  I.coordinates + explicitSeedCount I + k +
    (∑ j : Fin k, rationalBitLength (I.weight j)) +
    rationalBitLength alpha + rationalBitLength beta
/-- The finite box of integer class-count vectors bounded coordinatewise by
`bound`; this is the state/choice universe used by the executable DP. -/
def box {k : ℕ} (bound : Fin k → ℕ) : Finset (Fin k → ℕ) :=
  (Finset.univ.pi (fun j => Finset.range (bound j + 1))).image
    (fun f j => f j (Finset.mem_univ j))

def weightedCount {k : ℕ} (weight : Fin k → ℚ) (v : Fin k → ℕ) : ℚ :=
  ∑ j : Fin k, weight j * (v j : ℚ)


/-- One executable cumulative-vector transition: append one coordinate whose
coverage vector is in the bounded box and meets its exact rational threshold. -/
def dpStep {k : ℕ} (weight : Fin k → ℚ) (remaining : Fin k → ℕ)
    (needed : ℚ) (states : Finset (Fin k → ℕ)) : Finset (Fin k → ℕ) :=
  ((states.product (box remaining)).filter
    (fun pair : (Fin k → ℕ) × (Fin k → ℕ) =>
      needed ≤ weightedCount weight pair.2)).image
    (fun pair : (Fin k → ℕ) × (Fin k → ℕ) => pair.1 + pair.2)

def dpRunAndCost {k : ℕ} (coordinates : ℕ) (weight : Fin k → ℚ)
    (remaining : Fin k → ℕ) (needed : ℚ) :
    Finset (Fin k → ℕ) × ℕ :=
  (List.range coordinates).foldl
    (fun (acc : Finset (Fin k → ℕ) × ℕ) _ =>
      (dpStep weight remaining needed acc.1,
        acc.2 + acc.1.card * (box remaining).card))
    ({0}, 0)

def dpStates {k : ℕ} (coordinates : ℕ) (weight : Fin k → ℚ)
    (remaining : Fin k → ℕ) (needed : ℚ) : Finset (Fin k → ℕ) :=
  (dpRunAndCost coordinates weight remaining needed).1

/-- Exact finite class-count feasibility test for a hard per-seed query budget;
accepted class-count vectors are enumerated from the finite box. -/
def dpFeasibleBool {k : ℕ} (I : Instance k) (q : ℕ) (alpha beta : ℚ) : Bool :=
  decide (0 < ((box I.seeds).filter
    (fun accepted =>
      weightedCount I.weight accepted ≤ alpha ∧
        (fun j => effectiveBudget I q * (I.seeds j - accepted j)) ∈
          dpStates I.coordinates I.weight
            (fun j => I.seeds j - accepted j)
            (1 - weightedCount I.weight accepted - beta))).card)

/-- Exact finite class-count feasibility test, executable by finite enumeration. -/
def DPFeasible {k : ℕ} (I : Instance k) (q : ℕ) (alpha beta : ℚ) : Prop :=
  dpFeasibleBool I q alpha beta = true

def minimumBudget {k : ℕ} (I : Instance k) (alpha beta : ℚ) : Option ℕ :=
  (List.range (I.coordinates + 1)).find? (fun q => dpFeasibleBool I q alpha beta)

def decisionEnumerationCount {k : ℕ} (I : Instance k) (alpha beta : ℚ) : ℕ :=
  (box I.seeds).card * (I.coordinates + 1) +
    ∑ accepted ∈ (box I.seeds).filter
        (fun accepted => weightedCount I.weight accepted ≤ alpha),
      (I.coordinates + 1) *
        (dpRunAndCost I.coordinates I.weight
          (fun j => I.seeds j - accepted j)
          (1 - weightedCount I.weight accepted - beta)).2

/-- Every DP state has class coordinate at most `coordinates * seeds j`. -/
def stateBound {k : ℕ} (I : Instance k) : ℕ :=
  ∏ j : Fin k, (I.coordinates * I.seeds j + 1)

/-- Upper bound for actual outer visits plus all state/coverage pairs
inspected by the DP for every eligible accepted-count vector and budget. -/
def transitionBound {k : ℕ} (I : Instance k) : ℕ :=
  (I.coordinates + 1) ^ 2 *
      (∏ j : Fin k, (I.seeds j + 1)) ^ 2 * stateBound I +
    (I.coordinates + 1) * (∏ j : Fin k, (I.seeds j + 1))

/-- Fixed-class polynomial bound in binary input length, including explicit
coordinate/seed records and binary rational encodings. -/
def FixedClassPolynomialTransitionBound : Prop :=
  ∀ k, ∀ I : Instance k, ∀ alpha beta : ℚ,
    decisionEnumerationCount I alpha beta ≤ transitionBound I ∧
    transitionBound I ≤
      (binaryInputLength I alpha beta + 1) ^ (4 * k + 3)

/-- Complete open characterization: unrestricted adaptive algorithms reduce
to zero-path plans, plans are equivalent to the cumulative coverage DP, the
minimum budget is exact, and enumeration is polynomial for fixed class count. -/
def ExactDecisionAndMinimum : Prop :=
  (∀ k, ∀ I : Instance k, ∀ q : ℕ, ∀ alpha beta : ℚ,
    0 ≤ alpha → alpha ≤ 1 → 0 ≤ beta → beta ≤ 1 →
      (AdaptiveFeasible I q alpha beta ↔ PlanFeasible I q alpha beta) ∧
      (PlanFeasible I q alpha beta ↔ DPFeasible I q alpha beta)) ∧
  (∀ k, ∀ I : Instance k, ∀ alpha beta : ℚ,
    0 ≤ alpha → alpha ≤ 1 → 0 ≤ beta → beta ≤ 1 →
      ∀ q, minimumBudget I alpha beta = some q ↔
        q ≤ I.coordinates ∧ DPFeasible I q alpha beta ∧
        ∀ q' < q, ¬ DPFeasible I q' alpha beta) ∧
  FixedClassPolynomialTransitionBound


end FixedWeightClassesCoveringDP


