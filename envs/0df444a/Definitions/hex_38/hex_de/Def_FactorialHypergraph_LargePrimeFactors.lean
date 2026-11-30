-- Prove2me | Definitions.hex_38.hex_de.Def_FactorialHypergraph_LargePrimeFactors
-- name    : FactorialHypergraph_LargePrimeFactors
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T14:41:00.459437+00:00
-- url     : https://prove2.me/theorems/38de4588-48bc-4583-8893-d0a89d6938be
-- title:
--   Large Prime Factors
-- statement:
--   Definitions and structural lemmas for Large Prime Factors, from Aakash Gurung (GrgAakash/factorial-hypergraph-auxiliary-erdos; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Factorial-residue hypergraphs and a quantitative auxiliary problem of Erdos (Problem 1059) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/LargePrimeFactors.lean

import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
import Definitions.hex_70.hex_1f.Def_FactorialHypergraph_AnalyticInputs
import Definitions.hex_f0.hex_ae.Def_FactorialHypergraph_Estimates
import Definitions.hex_76.hex_b7.Def_FactorialHypergraph_PrimeSupply
set_option autoImplicit true
namespace FactorialHypergraph
open Finset
def primesLE (n : ℕ) : Finset ℕ := (Finset.range (n + 1)).filter Nat.Prime
def rootCount (p : ℕ) : ℕ := ((Finset.range p).filter (fun a => p ∣ fq a)).card
structure LargePrimeInputs : Prop where
  /-- **Mertens' estimate weighted by the root counts of `f`.**  Since
  `ρ(p) = 1 + χ₅(p)`, this is Mertens' second theorem `∑_{p≤N} log p/(p-1) = log N + O(1)`
  together with the bound `∑_{p≤N} χ₅(p) log p/(p-1) = O(1)` coming from
  `L(1, χ₅) ≠ 0` (prime equidistribution modulo `5`). -/
  mertensRoots : ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 2 ≤ N →
    ∑ p ∈ primesLE N, (rootCount p : ℝ) * Real.log p / ((p : ℝ) - 1) ≤ Real.log N + C
  /-- **A Chebyshev-type upper bound for `π` with a constant below `1.08`.**
  `π(y) ≤ 1.02 · y / log y` for all large `y`.  This is weaker than the prime number
  theorem (any constant `≤ 1.08` would do for the bookkeeping below), but it is stronger
  than the Chebyshev bound available in mathlib, whose constant is `log 4 = 1.386…`. -/
  primeCountingUpper : ∃ y₀ : ℕ, ∀ y : ℕ, y₀ ≤ y →
    ((primesLE y).card : ℝ) ≤ 1.02 * (y : ℝ) / Real.log y
open scoped Classical in
/-- `E_N = { i : N/log N < i ≤ N, P⁺(f(i)) ≤ i }`, the set of "smooth" indices in the
manuscript's proof of Lemma 3.2. -/
noncomputable def smoothSet (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter
    (fun i => (N : ℝ) / Real.log N < (i : ℝ) ∧ ∀ q : ℕ, q.Prime → q ∣ fq i → q ≤ i)
open scoped Classical in
/-- The indices discarded in the last step of the proof of Lemma 3.2. -/
noncomputable def discardSet (N y : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun i => ∃ q : ℕ, q.Prime ∧ q ∣ fq i ∧ i < q ∧ q ≤ y)
end FactorialHypergraph


