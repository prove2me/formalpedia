-- Prove2me | Definitions.hex_da.hex_d5.Def_FactorialHypergraph_A3SieveAudit
-- name    : FactorialHypergraph_A3SieveAudit
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T14:32:59.199316+00:00
-- url     : https://prove2.me/theorems/dad5acb2-7f64-5289-b95d-9b5501577935
-- title:
--   A3 Sieve Audit
-- statement:
--   Definitions and structural lemmas for A3 Sieve Audit, from Aakash Gurung (GrgAakash/factorial-hypergraph-auxiliary-erdos; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Factorial-residue hypergraphs and a quantitative auxiliary problem of Erdos (Problem 1059) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/A3SieveAudit.lean

import Definitions.hex_75.hex_2d.Def_FactorialHypergraph_A3Sieve
set_option autoImplicit true
namespace FactorialHypergraph
open Finset
open scoped Classical in
/-- The interface `UpperBoundSieveDimOne` with the (redundant) anchored dimension hypothesis
removed.  Only the interval form — the source's Axiom 2 / Axiom 2′ shape — is assumed. -/
def UpperBoundSieveDimOneInterval : Prop :=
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


