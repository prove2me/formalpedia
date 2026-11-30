-- Prove2me | Definitions.hex_49.hex_28.Def_FactorialHypergraph_PrimeCountingUpper
-- name    : FactorialHypergraph_PrimeCountingUpper
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T14:48:10.665816+00:00
-- url     : https://prove2.me/theorems/4928f138-df89-5de4-8718-8048f67a69ae
-- title:
--   Prime Counting Upper
-- statement:
--   Definitions and structural lemmas for Prime Counting Upper, from Aakash Gurung (GrgAakash/factorial-hypergraph-auxiliary-erdos; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Factorial-residue hypergraphs and a quantitative auxiliary problem of Erdos (Problem 1059) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/PrimeCountingUpper.lean

import Definitions.hex_38.hex_de.Def_FactorialHypergraph_LargePrimeFactors
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LSeries.PrimesInAP
set_option autoImplicit true
namespace FactorialHypergraph
open Filter Chebyshev
def WienerIkeharaTheorem : Prop :=
  ∀ (f : ℕ → ℝ) (A : ℝ) (F : ℂ → ℂ), (∀ n, 0 ≤ f n) →
    (∀ s : ℂ, 1 < s.re → LSeriesSummable (fun n => (f n : ℂ)) s) →
    Set.EqOn F (fun s => LSeries (fun n => (f n : ℂ)) s - (A : ℂ) / (s - 1)) {s | 1 < s.re} →
    ContinuousOn F {s | 1 ≤ s.re} →
    Filter.Tendsto (fun x : ℝ => (∑ n ∈ Finset.range ⌊x⌋₊, f n) / x) atTop (nhds A)
end FactorialHypergraph


