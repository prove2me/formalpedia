-- Prove2me | solution 1 for FactorialHypergraph.main_quantitative_of_sieve_theorem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:42:38.335836+00:00
-- url     : https://prove2.me/submissions/708d9e3d-40d1-4982-84d7-8b7fc260fe30

import Definitions.hex_62.hex_72.Def_FactorialHypergraph_A2Assembly
import Definitions.hex_20.hex_fb.Def_FactorialHypergraph_A3Main
import Definitions.hex_4c.hex_31.Def_FactorialHypergraph_MainConditional
import Definitions.hex_54.hex_55.Def_FactorialHypergraph_Assembly
import Theorems.hex_17.hex_66.Thm_FactorialHypergraph_AnalyticInputs_of_sieve_theorem
import Theorems.hex_ad.hex_44.Thm_FactorialHypergraph_main_quantitative


set_option autoImplicit true
open FactorialHypergraph
namespace FactorialHypergraph
theorem _root_.solution (hs : UpperBoundSieveDimOne) :
    ∃ η : ℝ, 0 < η ∧ ∃ L₁ : ℕ, ∀ L : ℕ, L₁ ≤ L →
      ((L + 1).factorial : ℝ) ^ η / (100 * Real.log L) ≤ ((goodSet L).card : ℝ) :=
  main_quantitative (AnalyticInputs.of_sieve_theorem hs)
end FactorialHypergraph
