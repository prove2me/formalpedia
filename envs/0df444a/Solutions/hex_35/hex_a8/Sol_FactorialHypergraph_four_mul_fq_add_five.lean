-- Prove2me | solution 1 for FactorialHypergraph.four_mul_fq_add_five
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T15:20:46.784381+00:00
-- url     : https://prove2.me/submissions/09ff3bd5-13b9-43b7-a619-bee6d0a8b6d4

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution (i : ℕ) : 4 * fq i + 5 = (2 * i + 3) ^ 2 := by
  simp only [fq]; ring
end FactorialHypergraph
