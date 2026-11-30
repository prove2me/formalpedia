-- Prove2me | solution 2 for FactorialHypergraph.fq_one_add_five_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:55:29.151437+00:00
-- url     : https://prove2.me/submissions/33cdb935-708f-40d0-812b-1cc9523a8555

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution (t : ℕ) : fq (1 + 5 * t) = 5 * (1 + 5 * t + 5 * t ^ 2) := by
  simp only [fq]; ring
end FactorialHypergraph
