-- Prove2me | solution 1 for FactorialHypergraph.mem_goodSet_329
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:32:26.762142+00:00
-- url     : https://prove2.me/submissions/2e9da32c-3392-4859-a49a-72952b4a8022

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
import Definitions.hex_a4.hex_f0.Def_FactorialHypergraph_Example329
import Theorems.hex_67.hex_d1.Thm_FactorialHypergraph_isRough_five_329
import Theorems.hex_e2.hex_d9.Thm_FactorialHypergraph_factorial_differences_329
import Theorems.hex_12.hex_60.Thm_FactorialHypergraph_mem_goodSet


set_option autoImplicit true
open FactorialHypergraph
namespace FactorialHypergraph
theorem _root_.solution : 329 ∈ goodSet 5 := by
  rw [mem_goodSet]
  refine ⟨⟨by decide, by decide⟩, isRough_five_329, factorial_differences_329⟩
end FactorialHypergraph
