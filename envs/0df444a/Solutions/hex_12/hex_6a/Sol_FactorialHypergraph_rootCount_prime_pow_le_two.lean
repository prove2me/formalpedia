-- Prove2me | solution 1 for FactorialHypergraph.rootCount_prime_pow_le_two
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:01:25.960197+00:00
-- url     : https://prove2.me/submissions/35f3c9ea-fb71-49b2-b4ee-2c1966c448e6

import Definitions.hex_47.hex_5c.Def_FactorialHypergraph_A3Mertens
import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
import Definitions.hex_44.hex_22.Def_FactorialHypergraph_MertensRoots
import Definitions.hex_25.hex_e6.Def_FactorialHypergraph_A3Roots
import Theorems.hex_c4.hex_8b.Thm_FactorialHypergraph_rootCount_five
import Theorems.hex_b1.hex_62.Thm_FactorialHypergraph_rootCount_five_pow
import Theorems.hex_3b.hex_d9.Thm_FactorialHypergraph_rootCount_prime_pow_le
import Theorems.hex_aa.hex_0d.Thm_FactorialHypergraph_rootCount_le_two


set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    rootCount (p ^ e) ≤ 2 := by
  by_cases hp5 : p = 5
  · subst hp5
    rcases Nat.lt_or_ge e 2 with h | h
    · have : e = 1 := by omega
      subst this; simp [rootCount_five]
    · simp [rootCount_five_pow h]
  · exact le_trans (rootCount_prime_pow_le hp hp5 he) (rootCount_le_two hp)
end FactorialHypergraph
