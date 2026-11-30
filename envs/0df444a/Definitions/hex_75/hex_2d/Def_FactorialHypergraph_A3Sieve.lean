-- Prove2me | Definitions.hex_75.hex_2d.Def_FactorialHypergraph_A3Sieve
-- name    : FactorialHypergraph_A3Sieve
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T14:22:51.31188+00:00
-- url     : https://prove2.me/theorems/752dfaf6-9fd1-5ff2-ad99-150da9207103
-- title:
--   A3 Sieve
-- statement:
--   Definitions and structural lemmas for A3 Sieve, from Aakash Gurung (GrgAakash/factorial-hypergraph-auxiliary-erdos; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Factorial-residue hypergraphs and a quantitative auxiliary problem of Erdos (Problem 1059) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3Sieve.lean

import Mathlib
set_option autoImplicit true
namespace FactorialHypergraph
open Finset
def sieveDivisors (P : Finset ℕ) : Finset ℕ := P.powerset.image (fun t => ∏ ℓ ∈ t, ℓ)
open scoped Classical in
/-- **The dimension-one upper-bound sieve (fundamental lemma).**

For all absolute constants `C₁ ≥ 0`, `k ≥ 1` and `0 < ε < 1` there is an absolute constant
`C > 0` with the following property.  Let

* `A` be a finite set of positive integers weighted by `a : ℕ → ℝ` with `a ≥ 0`, vanishing off
  `A`, of total mass `X = ∑_{n ∈ A} a n`;
* `P` a finite set of primes, all at most `z ≥ 2`;
* `rho : ℕ → ℝ` a local density which is multiplicative on the squarefree products of primes
  of `P` and satisfies `0 ≤ rho ℓ ≤ k`, `rho ℓ / ℓ ≤ 1 - ε` for `ℓ ∈ P`;
* the *dimension-one conditions* (anchored and interval form)
  `∑_{ℓ ∈ P, ℓ ≤ w} rho ℓ · log ℓ / ℓ ≤ log w + C₁` for all `w ≥ 2` and
  `∑_{ℓ ∈ P, w₁ < ℓ ≤ w₂} rho ℓ · log ℓ / ℓ ≤ log (w₂/w₁) + C₁` for all `2 ≤ w₁ ≤ w₂`;
* `D ≥ z ^ 10` a level of distribution.

Then the sifted sum is bounded by `C` times the main term `X · ∏_{ℓ ∈ P} (1 - rho ℓ / ℓ)` plus
the remainder sum `∑_{d ≤ D, d | ∏ P} |∑_{n ∈ A, d | n} a n - X · rho d / d|`. -/
def UpperBoundSieveDimOne : Prop :=
  ∀ C₁ k ε : ℝ, 0 ≤ C₁ → 1 ≤ k → 0 < ε → ε < 1 →
    ∃ C : ℝ, 0 < C ∧
      ∀ (A : Finset ℕ) (a : ℕ → ℝ) (P : Finset ℕ) (rho : ℕ → ℝ) (X z D : ℝ),
        (∀ n ∈ A, 0 < n) →
        (∀ n, 0 ≤ a n) →
        (∀ n, n ∉ A → a n = 0) →
        X = ∑ n ∈ A, a n →
        (∀ ℓ ∈ P, Nat.Prime ℓ) →
        (∀ ℓ ∈ P, (ℓ : ℝ) ≤ z) →
        (2 : ℝ) ≤ z →
        (∀ ℓ ∈ P, 0 ≤ rho ℓ) →
        (∀ ℓ ∈ P, rho ℓ ≤ k) →
        (∀ ℓ ∈ P, rho ℓ / (ℓ : ℝ) ≤ 1 - ε) →
        (∀ t ⊆ P, rho (∏ ℓ ∈ t, ℓ) = ∏ ℓ ∈ t, rho ℓ) →
        (∀ w : ℝ, 2 ≤ w →
          ∑ ℓ ∈ P with (((ℓ : ℕ) : ℝ) ≤ w), rho ℓ * Real.log ℓ / (ℓ : ℝ) ≤ Real.log w + C₁) →
        (∀ w₁ w₂ : ℝ, 2 ≤ w₁ → w₁ ≤ w₂ →
          ∑ ℓ ∈ P with (w₁ < ((ℓ : ℕ) : ℝ) ∧ ((ℓ : ℕ) : ℝ) ≤ w₂),
              rho ℓ * Real.log ℓ / (ℓ : ℝ)
            ≤ Real.log (w₂ / w₁) + C₁) →
        z ^ (10 : ℕ) ≤ D →
        ∑ n ∈ A with (∀ ℓ ∈ P, ¬ (ℓ ∣ n)), a n
          ≤ C * (X * ∏ ℓ ∈ P, (1 - rho ℓ / (ℓ : ℝ))
              + ∑ d ∈ sieveDivisors P with (((d : ℕ) : ℝ) ≤ D),
                  |(∑ n ∈ A with (d ∣ n), a n) - X * rho d / (d : ℝ)|)
end FactorialHypergraph


