-- Prove2me | solution 1 for FactorialHypergraph.largePrimeFactor_of_inputs_eight
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:17:47.014128+00:00
-- url     : https://prove2.me/submissions/72f248ab-7d03-4f72-b30a-c84b0277d2fb

import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
import Definitions.hex_70.hex_1f.Def_FactorialHypergraph_AnalyticInputs
import Definitions.hex_f0.hex_ae.Def_FactorialHypergraph_Estimates
import Definitions.hex_76.hex_b7.Def_FactorialHypergraph_PrimeSupply
import Definitions.hex_38.hex_de.Def_FactorialHypergraph_LargePrimeFactors
import Theorems.hex_4d.hex_63.Thm_FactorialHypergraph_largePrimeFactor_of_estimates

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution (h : LargePrimeInputs) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → (N : ℝ) / 5 ≤ ((largePrimeFactorSetC 8 N).card : ℝ) :=
  largePrimeFactor_of_estimates (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) h.mertensRoots h.primeCountingUpper
end FactorialHypergraph
