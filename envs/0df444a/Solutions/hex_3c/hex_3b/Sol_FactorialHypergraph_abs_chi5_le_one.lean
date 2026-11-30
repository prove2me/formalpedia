-- Prove2me | solution 1 for FactorialHypergraph.abs_chi5_le_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T15:40:38.920037+00:00
-- url     : https://prove2.me/submissions/ce4502fe-b912-441e-abf1-79015a2f3aa2

import Definitions.hex_29.hex_b3.Def_FactorialHypergraph_MertensAux
import Definitions.hex_1f.hex_e3.Def_FactorialHypergraph_MertensCharacter

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution (n : ℕ) : |chi5 n| ≤ 1 := by
  simp only [chi5]
  split_ifs <;> simp
end FactorialHypergraph
