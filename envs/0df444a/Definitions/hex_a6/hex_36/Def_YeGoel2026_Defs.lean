-- Prove2me | Definitions.hex_a6.hex_36.Def_YeGoel2026_Defs
-- name    : YeGoel2026_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T00:21:50.781891+00:00
-- url     : https://prove2.me/theorems/a6366dec-f71b-590d-a7e1-5f8c8b82fcdf
-- title:
--   Hegselmann-Krause rule (unweighted and weighted), chain configurations, and cut tensions
-- statement:
--   Agents i in Fin n sit at x i on the real line and see each other when |x i - x j| <= 1. seen x i is the set N_i of agents i sees, itself included. hkStep x moves every agent to the average of the agents it sees; hkIter x t is the configuration after t rounds. IsChainConfig x: the agents are sorted and two agents at different locations see each other exactly when no agent lies strictly between them. For masses mu, seenMass x mu j is sigma_j, the mass agent j sees, and wStep x mu moves j to the mu-weighted average of the agents it sees. cutTension x mu m is the sum of mu_j mu_k |x_j - x_k| over pairs j < m <= k that see each other; the paper's F_i is cutTension x mu (i+1).
-- source:
--   Q. Ye and A. Goel, A Hegselmann-Krause Chain with Cubic Freezing Time, arXiv:2612.23998 (2026), Section 1 (model) and Section 2 (Definition 2.1, tensions)

import Mathlib

/-!
# Definitions for Ye and Goel (2026), "A Hegselmann-Krause Chain with Cubic Freezing Time"

arXiv:2612.23998. Agents sit on the real line; agent `i` is at `x i`. Two agents *see each other*
when they are within distance `1`. Agents are numbered `0, ..., n-1` (type `Fin n`); the paper
numbers them from left to right, which in Lean is the hypothesis `Monotone x`.

* `seen x i`: the agents that agent `i` sees, itself included (`N_i` in the paper).
* `hkStep x`: one round of the original (unweighted) Hegselmann-Krause rule,
  `x_i(t+1) = (1 / |N_i(t)|) * sum_{j in N_i(t)} x_j(t)`.
* `hkIter x t`: the configuration after `t` rounds.
* `IsChainConfig x`: the interaction graph is a chain: agents are sorted, and two agents at
  different locations see each other exactly when no agent lies strictly between them
  (agents at one location count as one merged agent, as in the paper).
* `seenMass x μ j`: the mass `σ_j` that agent `j` sees, itself included, for masses `μ`.
* `wStep x μ`: one round of the weighted rule used for merged agents with masses `μ`,
  `x_j ↦ (sum_{k sees j} μ_k x_k) / σ_j`.
* `cutTension x μ m`: the tension of the cut that separates the agents with index `< m` from
  those with index `≥ m`, i.e. the sum of `μ_j μ_k |x_j - x_k|` over pairs `j < m ≤ k` that see
  each other. The paper's `F_i` (the cut between agents `i` and `i+1`) is `cutTension x μ (i+1)`,
  and its `F_{-1} = 0` is `cutTension x μ 0`.
-/

open Finset

namespace YeGoel2026

variable {n : ℕ}

/-- The agents that agent `i` sees (within distance `1`), itself included. -/
noncomputable def seen (x : Fin n → ℝ) (i : Fin n) : Finset (Fin n) :=
  univ.filter (fun j => |x i - x j| ≤ 1)

/-- One round of the original Hegselmann-Krause rule. -/
noncomputable def hkStep (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => (∑ j ∈ seen x i, x j) / ((seen x i).card : ℝ)

/-- The configuration after `t` rounds. -/
noncomputable def hkIter (x : Fin n → ℝ) (t : ℕ) : Fin n → ℝ := hkStep^[t] x

/-- The interaction graph of `x` is a chain (merged agents at one location count once). -/
def IsChainConfig (x : Fin n → ℝ) : Prop :=
  Monotone x ∧ ∀ i j : Fin n, x i < x j →
    (|x i - x j| ≤ 1 ↔ ∀ k : Fin n, ¬ (x i < x k ∧ x k < x j))

/-- The total mass `σ_j` that agent `j` sees, itself included. -/
noncomputable def seenMass (x μ : Fin n → ℝ) (j : Fin n) : ℝ := ∑ k ∈ seen x j, μ k

/-- One round of the weighted Hegselmann-Krause rule with masses `μ`. -/
noncomputable def wStep (x μ : Fin n → ℝ) : Fin n → ℝ :=
  fun j => (∑ k ∈ seen x j, μ k * x k) / seenMass x μ j

/-- The tension of the cut between the agents with index `< m` and those with index `≥ m`. -/
noncomputable def cutTension (x μ : Fin n → ℝ) (m : ℕ) : ℝ :=
  ∑ j : Fin n, ∑ k : Fin n,
      if (j : ℕ) < m ∧ m ≤ (k : ℕ) ∧ |x j - x k| ≤ 1 then μ j * μ k * |x j - x k| else 0

end YeGoel2026


