-- Prove2me | Definitions.hex_a4.hex_db.Def_T69P02FixedWeight
-- name    : T69P02FixedWeight
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T11:45:22.413648+00:00
-- url     : https://prove2.me/theorems/a4db6ee0-385e-5db7-9896-d70ab5221c58
-- title:
--   Real-weight randomized adaptive query policies and exact-weight promises
-- statement:
--   Defines deterministic adaptive policies on coordinate-answer histories, a validity condition enforcing at most q distinct queries, their execution, the empty and fixed-weight oracles, arbitrary finite-support probability mixtures with nonnegative real weights summing to one, error probabilities, feasibility, and the exact proposed two-way characterization.
-- source:
--   Research candidate fixed-weight-asymmetric-blackbox-detection, events P02:144 and P02:145, source commit 9aedc3e9ecd183d23c7b6b5fc1ba18b9a4ba30b4.

import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Real.Basic

namespace FixedWeightAsymmetricDetection

/-- A deterministic adaptive black-box policy: after each list of distinct
coordinate/answer observations it either queries the next coordinate or stops.
The output function is consulted whenever it stops or exhausts its budget. -/
structure Algorithm (N : ℕ) where
  next : List (Fin N × Bool) → Option (Fin N)
  output : List (Fin N × Bool) → Bool

/-- Histories possible for some oracle, with no repeated query coordinates. -/
def admissibleHistory {N : ℕ} (history : List (Fin N × Bool)) : Prop :=
  (history.map Prod.fst).Nodup

/-- The policy respects the budget and never repeats a coordinate on any
possible query transcript. -/
def ValidAlgorithm {N : ℕ} (q : ℕ) (alg : Algorithm N) : Prop :=
  ∀ history, admissibleHistory history → history.length ≤ q →
    (if history.length = q then alg.next history = none else
      match alg.next history with
      | none => True
      | some i => i ∉ history.map Prod.fst)

def run {N : ℕ} (alg : Algorithm N) (oracle : Fin N → Bool) :
    ℕ → List (Fin N × Bool) → Bool
  | 0, history => alg.output history
  | fuel + 1, history =>
      match alg.next history with
      | none => alg.output history
      | some i => run alg oracle fuel (history ++ [(i, oracle i)])

def emptyOracle {N : ℕ} : Fin N → Bool := fun _ => false

def fixedWeightOracle {N : ℕ} (marked : Finset (Fin N)) : Fin N → Bool :=
  fun i => decide (i ∈ marked)

/-- A finite-support probability distribution over arbitrary deterministic
adaptive policies. Its weights are arbitrary nonnegative real numbers, not
uniform probabilities induced by a finite random seed. -/
structure RandomizedAlgorithm (N : ℕ) where
  support : List (Algorithm N × ℝ)
  nonnegative : ∀ entry ∈ support, 0 ≤ entry.2
  normalized : support.foldl (fun total entry => total + entry.2) 0 = 1
def positiveProbability {N : ℕ} (alg : RandomizedAlgorithm N) (q : ℕ)
    (oracle : Fin N → Bool) : ℝ :=
  alg.support.foldl (fun total entry =>
    total + entry.2 * (if run entry.1 oracle q [] then 1 else 0)) 0

def falsePositiveProbability {N : ℕ} (alg : RandomizedAlgorithm N) (q : ℕ) : ℝ :=
  positiveProbability alg q emptyOracle

def falseNegativeProbability {N : ℕ} (alg : RandomizedAlgorithm N) (q : ℕ)
    (marked : Finset (Fin N)) : ℝ :=
  alg.support.foldl (fun total entry =>
    total + entry.2 * (if run entry.1 (fixedWeightOracle marked) q [] then 0 else 1)) 0

/-- Feasibility under the empty-versus-exactly-r promise, with worst-case
false-negative control over every promised marked set. -/
def Feasible {N r : ℕ} (q : ℕ) (α β : ℝ) : Prop :=
  ∃ alg : RandomizedAlgorithm N,
    (∀ entry ∈ alg.support, ValidAlgorithm q entry.1) ∧
    falsePositiveProbability alg q ≤ α ∧
    ∀ marked : Finset (Fin N), marked.card = r →
      falseNegativeProbability alg q marked ≤ β

/-- Exact worst-case query/error characterization for arbitrary real-weight
randomized adaptive strategies. -/
def ExactCharacterization : Prop :=
  ∀ N r q : ℕ, 1 ≤ r → r ≤ N →
  ∀ α β : ℝ, 0 ≤ α → α < 1 → 0 ≤ β → β ≤ 1 →
    (Feasible (N := N) (r := r) q α β ↔
      (1 - α) * ((Nat.choose (N - q) r : ℝ) / (Nat.choose N r : ℝ)) ≤ β)

end FixedWeightAsymmetricDetection


