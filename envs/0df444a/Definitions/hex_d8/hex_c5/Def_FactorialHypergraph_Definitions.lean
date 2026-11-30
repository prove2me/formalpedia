-- Prove2me | Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
-- name    : FactorialHypergraph_Definitions
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T14:19:18.378359+00:00
-- url     : https://prove2.me/theorems/d8c5c746-1664-59e5-9cc0-f7d98fa85380
-- title:
--   Definitions
-- statement:
--   Definitions and structural lemmas for Definitions, from Aakash Gurung (GrgAakash/factorial-hypergraph-auxiliary-erdos; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Factorial-residue hypergraphs and a quantitative auxiliary problem of Erdos (Problem 1059) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/Definitions.lean

import Mathlib
set_option autoImplicit true
namespace FactorialHypergraph
open Finset
def V (L : ℕ) : Finset ℕ := Finset.Icc 2 L
def fiber (L q a : ℕ) : Finset ℕ := (V L).filter (fun k => k.factorial ≡ a [MOD q])
structure RainbowCover (L : ℕ) where
  /-- The set of colours (primes) used by the cover. -/
  Q : Finset ℕ
  /-- The residue selected for each colour. -/
  res : ℕ → ℕ
  prime_mem : ∀ q ∈ Q, Nat.Prime q
  lt_mem : ∀ q ∈ Q, L < q
  mem_lt_factorial : ∀ q ∈ Q, q < L.factorial
  fiber_nonempty : ∀ q ∈ Q, (fiber L q (res q)).Nonempty
  covers : ∀ k ∈ V L, ∃ q ∈ Q, k ∈ fiber L q (res q)
namespace RainbowCover
variable {L : ℕ}
def modulus (C : RainbowCover L) : ℕ := ∏ q ∈ C.Q, q
noncomputable def weight (C : RainbowCover L) : ℝ := ∑ q ∈ C.Q, Real.log q
end RainbowCover
noncomputable def coverWeights (L : ℕ) : Set ℝ := {w | ∃ C : RainbowCover L, C.weight = w}
noncomputable def kappa (L : ℕ) : ℝ := sInf (coverWeights L)
def IsRough (L n : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ n → L < p
open scoped Classical in
/-- The finite set of integers counted in the quantitative theorem: those
`n ∈ (2·L!, (L+1)!]` that are `L`-rough and for which `n - k!` is composite
(i.e. `1 < n - k!` and `n - k!` is not prime) for every `1 ≤ k ≤ L`.

Natural subtraction is harmless here because `n > 2·L! ≥ 2·k!` for `k ≤ L`;
the conjunct `1 < n - k!` is part of the definition of compositeness and is
recorded explicitly. -/
noncomputable def goodSet (L : ℕ) : Finset ℕ :=
  (Finset.Ioc (2 * L.factorial) ((L + 1).factorial)).filter
    (fun n => IsRough L n ∧ ∀ k, 1 ≤ k → k ≤ L → ¬ (n - k.factorial).Prime ∧ 1 < n - k.factorial)
def fq (i : ℕ) : ℕ := i ^ 2 + 3 * i + 1
end FactorialHypergraph


