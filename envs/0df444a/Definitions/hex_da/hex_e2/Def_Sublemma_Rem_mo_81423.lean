-- Prove2me | Definitions.hex_da.hex_e2.Def_Sublemma_Rem_mo_81423
-- name    : Sublemma_Rem_mo_81423
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:55:25.137974+00:00
-- url     : https://prove2.me/theorems/dae2e84c-2a4c-5d24-adc6-45a7b4ef5fb0
-- title:
--   Helpers for mo:81423
-- statement:
--   Lean definitions for Secretary problem extensions (MathOverflow 81423).
--
--   Source: https://mathoverflow.net/questions/81423 (asked by Jean-Pierre, 2011).
-- source:
--   https://mathoverflow.net/questions/81423 (asked by Jean-Pierre, 2011).

import Mathlib

set_option autoImplicit false

namespace Problem

open Filter Topology

/-- An arrival order of `n` candidates: `σ i` is the absolute rank of the `i`-th arrival
(`0` = best, `n - 1` = worst). -/
abbrev Arrival (n : ℕ) : Type := Equiv.Perm (Fin n)

/-- A selection rule: `s σ k = true` means that arrival `k` is accepted when the order is `σ`
(provided a selection is still available). -/
abbrev Rule (n : ℕ) : Type := Arrival n → Fin n → Bool

/-- The orders `σ` and `τ` show the same thing up to arrival `k`: arrivals `0, …, k` are in the
same relative order. -/
def SameUpTo {n : ℕ} (σ τ : Arrival n) (k : Fin n) : Prop :=
  ∀ i j : Fin n, i ≤ k → j ≤ k → (σ i < σ j ↔ τ i < τ j)

/-- The rule `s` decides on each arrival using only the relative ranks seen so far. -/
def Adapted {n : ℕ} (s : Rule n) : Prop :=
  ∀ (σ τ : Arrival n) (k : Fin n), SameUpTo σ τ k → s σ k = s τ k

/-- The set of absolute ranks of the candidates chosen by the rule `s` in the order `σ` when `m`
selections are allowed: the ranks of the first `m` accepted arrivals. -/
def chosenRanks {n : ℕ} (m : ℕ) (s : Rule n) (σ : Arrival n) : Finset (Fin n) :=
  ((((List.finRange n).filter fun k => s σ k).take m).map σ).toFinset

/-- The probability, for a uniformly random arrival order, that the set of absolute ranks of
the candidates chosen by `s` (with `m` selections allowed) satisfies `goal`. -/
def successProb {n : ℕ} (m : ℕ) (goal : Finset (Fin n) → Prop) [DecidablePred goal]
    (s : Rule n) : ℚ :=
  ((Finset.univ.filter fun σ : Arrival n => goal (chosenRanks m s σ)).card : ℚ) / n.factorial

/-- The optimal probability of success with `m` selections: the supremum of `successProb` over
all rules that use only the relative ranks seen so far. -/
noncomputable def optValue {n : ℕ} (m : ℕ) (goal : Finset (Fin n) → Prop) [DecidablePred goal] :
    ℝ :=
  sSup ((fun s : Rule n => (successProb m goal s : ℝ)) '' {s | Adapted s})

/-- Problem 1: exactly one candidate is chosen, and she is the best or the worst. -/
abbrev BestOrWorst (n : ℕ) : Finset (Fin n) → Prop :=
  fun A => ∃ r : Fin n, A = {r} ∧ (r.val = 0 ∨ r.val + 1 = n)

/-- Problem 2: exactly one candidate is chosen, and she is the median: as many candidates are
better than her as are worse (such a candidate exists only when `n` is odd). -/
abbrev Median (n : ℕ) : Finset (Fin n) → Prop :=
  fun A => ∃ r : Fin n, A = {r} ∧ 2 * r.val + 1 = n

/-- Problem 3: the candidates chosen are the best and the worst. -/
abbrev BestAndWorst (n : ℕ) : Finset (Fin n) → Prop :=
  fun A => ∃ b w : Fin n, b.val = 0 ∧ w.val + 1 = n ∧ A = {b, w}

/-- The rule for Problem 1: reject the first `⌊n / 2⌋` arrivals, then accept the first arrival
that is better than all earlier arrivals or worse than all earlier arrivals. -/
def halfRule (n : ℕ) : Rule n := fun σ k =>
  decide (n / 2 ≤ k.val ∧ ((∀ j : Fin n, j < k → σ k < σ j) ∨ (∀ j : Fin n, j < k → σ j < σ k)))

end Problem


