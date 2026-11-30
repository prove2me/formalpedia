-- Prove2me | solution 1 for FactorialHypergraph.eleven_le_of_chi5_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T15:19:55.328981+00:00
-- url     : https://prove2.me/submissions/6cdfe95b-8f28-4b20-bf23-e8da3ac3c73b

import Definitions.hex_a8.hex_0e.Def_FactorialHypergraph_MertensSecond
import Definitions.hex_47.hex_5c.Def_FactorialHypergraph_A3Mertens
import Theorems.hex_5f.hex_39.Thm_FactorialHypergraph_chi5_eq_one_iff

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution {p : ℕ} (hp : p.Prime) (h : chi5 p = 1) : 11 ≤ p := by
  by_contra hlt
  push_neg at hlt
  interval_cases p <;> simp_all (config := { decide := true }) [chi5_eq_one_iff]
end FactorialHypergraph
