-- Prove2me | solution 1 for FactorialHypergraph.largePrimeInputs_of_primeCountingUpper
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:26:02.655982+00:00
-- url     : https://prove2.me/submissions/77624a6b-99d0-4f25-bb62-94865387f334

import Definitions.hex_1f.hex_e3.Def_FactorialHypergraph_MertensCharacter
import Definitions.hex_44.hex_22.Def_FactorialHypergraph_MertensRoots
import Theorems.hex_72.hex_30.Thm_FactorialHypergraph_mertensRoots_unconditional

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution
    (h : ∃ y₀ : ℕ, ∀ y : ℕ, y₀ ≤ y → ((primesLE y).card : ℝ) ≤ 1.02 * (y : ℝ) / Real.log y) :
    LargePrimeInputs :=
  { mertensRoots := mertensRoots_unconditional
    primeCountingUpper := h }
end FactorialHypergraph
