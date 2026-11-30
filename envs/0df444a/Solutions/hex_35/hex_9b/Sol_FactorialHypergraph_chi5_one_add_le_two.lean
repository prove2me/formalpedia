-- Prove2me | solution 1 for FactorialHypergraph.chi5_one_add_le_two
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:03:20.658146+00:00
-- url     : https://prove2.me/submissions/3f4e0b45-2292-4d25-b785-5dc557e7fcf8

import Definitions.hex_29.hex_b3.Def_FactorialHypergraph_MertensAux
import Definitions.hex_1f.hex_e3.Def_FactorialHypergraph_MertensCharacter

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution (n : ℕ) : 1 + chi5 n ≤ 2 := by
  simp only [chi5]
  split_ifs <;> norm_num
end FactorialHypergraph
