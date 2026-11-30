-- Prove2me | Definitions.hex_70.hex_1f.Def_FactorialHypergraph_AnalyticInputs
-- name    : FactorialHypergraph_AnalyticInputs
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T14:26:13.574089+00:00
-- url     : https://prove2.me/theorems/701f07c4-809e-5096-8275-0f78b361f517
-- title:
--   Analytic Inputs
-- statement:
--   Definitions and structural lemmas for Analytic Inputs, from Aakash Gurung (GrgAakash/factorial-hypergraph-auxiliary-erdos; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Factorial-residue hypergraphs and a quantitative auxiliary problem of Erdos (Problem 1059) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/AnalyticInputs.lean

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
import Definitions.hex_f0.hex_ae.Def_FactorialHypergraph_Estimates
set_option autoImplicit true
namespace FactorialHypergraph
open Finset
def primesIn (a b : ℕ) : Finset ℕ := (Finset.Ioc a b).filter Nat.Prime
open scoped Classical in
/-- `{ i ≤ N : P⁺(f(i)) > i·log i / c }`, the set counted in Lemma 3.2, with the threshold
constant `c` left as a parameter.  The manuscript states Lemma 3.2 with `c = 8`. -/
noncomputable def largePrimeFactorSetC (c : ℝ) (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter
    (fun i => ∃ q : ℕ, q.Prime ∧ q ∣ fq i ∧ (i : ℝ) * Real.log i / c < q)
open scoped Classical in
/-- `{ i ≤ N : P⁺(f(i)) > (1/40)·i·log i }`, the set counted in the version of Lemma 3.2
used in this development.

**Deviation from the manuscript, stated explicitly.**  The manuscript uses the threshold
`(1/8) i log i`; here the weaker threshold `(1/40) i log i` is used, i.e.
`largePrimeFactorSetC 40`.  The reason is quantitative and is recorded in
`FactorialHypergraph/LargePrimeFactors.lean`: with the threshold constant `c`, the discard step
of the proof of Lemma 3.2 removes `2κ/c · N` indices, where `κ` is the constant in an upper
bound `π(y) ≤ κ y / log y`.  With `c = 8` one needs `κ ≤ 1.08`, which is beyond what
mathlib supplies: its Chebyshev input is `θ(x) ≤ (log 4) x`, and the passage to `π` gives
only `π(y) ≤ (log 4 + ε) y / log y`, so no `κ` below `1.3863` is available here.  With
`c = 40` the safe explicit value `κ = 2` (`primeCountingUpper_two`) suffices
(`2·2/40 = 0.1 ≤ 0.27`), and Lemma 3.2 becomes **unconditional**
(`largePrimeFactor_fortieth`).  The manuscript's own statement, with `c = 8`, is retained
and proved (conditionally on the sharper `π`-bound) as `largePrimeFactor_eighth`.

The weakening is harmless downstream: the only property of the threshold used in
Proposition 5.1 is that `i log i / c > L` when `L/10 ≤ i ≤ L` and `L` is large, which holds
for every fixed `c`.  Consequently every final statement of the development is unchanged. -/
noncomputable def largePrimeFactorSet (N : ℕ) : Finset ℕ := largePrimeFactorSetC 40 N
open scoped Classical in
/-- `E_α(L) = #{ i ≤ L : f(i) = m q with q > L prime and m ≤ L^α }`, the set counted in
Lemma 4.2. -/
noncomputable def smallCofactorSet (α : ℝ) (L : ℕ) : Finset ℕ :=
  (Finset.Icc 1 L).filter
    (fun i => ∃ m q : ℕ, q.Prime ∧ fq i = m * q ∧ (m : ℝ) ≤ (L : ℝ) ^ α ∧ L < q)
structure AnalyticInputs : Prop where
  /-- **(A1) Prime supply.**  For all large `L` there are more than `2L` primes in
  `(L, 20 L log L]`.  (Manuscript: prime number theorem.) -/
  primeSupply : ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
    2 * L ≤ (primesIn L ⌈20 * (L : ℝ) * Real.log L⌉₊).card
  /-- **(A2) Large prime factors of the quadratic** (Lemma 3.2, with the threshold constant
  `40`; proved unconditionally by `largePrimeFactor_fortieth`, see `FactorialHypergraph/A2Assembly.lean`.
  The manuscript's own constant `8` is `largePrimeFactor_eighth`, which stays conditional). -/
  largePrimeFactor : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    (N : ℝ) / 5 ≤ ((largePrimeFactorSet N).card : ℝ)
  /-- **(A3) Uniform small-complementary-factor sieve estimate** (Lemma 4.2). -/
  smallCofactorSieve : ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∃ L₀ : ℕ, ∀ α : ℝ, 0 < α → α ≤ 1 / 2 →
    ∀ L : ℕ, L₀ ≤ L →
      ((smallCofactorSet α L).card : ℝ)
        ≤ C₀ * (α * L + (L : ℝ) / Real.log L + (L : ℝ) ^ ((1 + α) / 2) * (Real.log L) ^ 2)
end FactorialHypergraph


