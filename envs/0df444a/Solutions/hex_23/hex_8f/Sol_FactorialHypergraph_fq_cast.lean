-- Prove2me | solution 1 for FactorialHypergraph.fq_cast
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:04:01.647407+00:00
-- url     : https://prove2.me/submissions/721785da-7205-44d0-b0b9-38c5163781ec

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution (i : ℕ) : ((fq i : ℕ) : ℤ) = (i : ℤ) ^ 2 + 3 * (i : ℤ) + 1 := by
  simp only [fq]; push_cast; ring
end FactorialHypergraph
