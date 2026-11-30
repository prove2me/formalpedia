-- Prove2me | Definitions.hex_b0.hex_5f.Def_T69P03FiniteSeed
-- name    : T69P03FiniteSeed
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T11:39:10.979065+00:00
-- url     : https://prove2.me/theorems/b05f602f-47a8-5d60-8648-768bc0c6fb1b
-- title:
--   Adaptive finite-seed algorithms and single-mark error counts
-- statement:
--   Defines arbitrary seed-indexed adaptive query and output policies, their run with a hard query budget, the all-zero and singleton oracles, per-input false-positive and false-negative seed counts, and the explicit proposed minimum budget. The ceiling is encoded by integer arithmetic in the branch with positive denominator.
-- source:
--   Research events P03:317 and P03:318, source commit 9aedc3e9ecd183d23c7b6b5fc1ba18b9a4ba30b4

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Basic

namespace FiniteSeedSingleMark

/-- Each of `2^b` equiprobable seeds determines a deterministic, adaptive
query policy and output policy. A policy sees all answers obtained so far. -/
structure Algorithm (M b : ℕ) where
  next : Fin (2 ^ b) → List Bool → Option (Fin M)
  answer : Fin (2 ^ b) → List Bool → Bool

/-- Run at most `budget` oracle queries, stopping early if the policy returns
`none`. Repeated queries are allowed and still count against the budget. -/
def run {M b : ℕ} (alg : Algorithm M b) (seed : Fin (2 ^ b))
    (oracle : Fin M → Bool) : ℕ → List Bool → Bool
  | 0, history => alg.answer seed history
  | budget + 1, history =>
      match alg.next seed history with
      | none => alg.answer seed history
      | some i => run alg seed oracle budget (history ++ [oracle i])

def zeroOracle {M : ℕ} : Fin M → Bool := fun _ => false

def markedOracle {M : ℕ} (marked : Fin M) : Fin M → Bool :=
  fun i => decide (i = marked)

/-- Number of seeds yielding an erroneous positive on the all-zero input. -/
def falsePositives {M b : ℕ} (alg : Algorithm M b) (q : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin (2 ^ b))).filter
    fun seed => run alg seed zeroOracle q [] = true).card

/-- Number of seeds yielding an erroneous negative on one marked input. -/
def falseNegatives {M b : ℕ} (alg : Algorithm M b) (q : ℕ)
    (marked : Fin M) : ℕ :=
  ((Finset.univ : Finset (Fin (2 ^ b))).filter
    fun seed => run alg seed (markedOracle marked) q [] = false).card

def feasible (M b A B q : ℕ) : Prop :=
  ∃ alg : Algorithm M b,
    falsePositives alg q ≤ A ∧ ∀ marked : Fin M, falseNegatives alg q marked ≤ B

/-- The proposed exact minimum worst-case number of queries. -/
def claimedMinimum (M b A B : ℕ) : ℕ :=
  let N := 2 ^ b
  if N ≤ A + B then 0 else (M * (N - A - B) + (N - A) - 1) / (N - A)

def ExactBudgetStatement : Prop :=
  ∀ M b A B : ℕ, A ≤ 2 ^ b → B ≤ 2 ^ b →
    ∀ q : ℕ, feasible M b A B q ↔ claimedMinimum M b A B ≤ q

end FiniteSeedSingleMark


