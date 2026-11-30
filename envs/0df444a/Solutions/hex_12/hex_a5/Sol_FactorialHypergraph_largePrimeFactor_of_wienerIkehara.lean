-- Prove2me | solution 1 for FactorialHypergraph.largePrimeFactor_of_wienerIkehara
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:11:14.200349+00:00
-- url     : https://prove2.me/submissions/d4be785f-d216-4415-92ad-f981935aa7a1

import Definitions.hex_44.hex_22.Def_FactorialHypergraph_MertensRoots
import Definitions.hex_49.hex_28.Def_FactorialHypergraph_PrimeCountingUpper
import Definitions.hex_62.hex_72.Def_FactorialHypergraph_A2Assembly
import Theorems.hex_65.hex_97.Thm_FactorialHypergraph_largePrimeInputs_of_wienerIkehara
import Theorems.hex_73.hex_4f.Thm_FactorialHypergraph_largePrimeFactor_of_inputs


set_option autoImplicit true
open FactorialHypergraph
namespace FactorialHypergraph
theorem _root_.solution (hWI : WienerIkeharaTheorem) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → (N : ℝ) / 5 ≤ ((largePrimeFactorSet N).card : ℝ) :=
  largePrimeFactor_of_inputs (largePrimeInputs_of_wienerIkehara hWI)
end FactorialHypergraph
