-- Prove2me | solution 2 for FactorialHypergraph.fq_cast
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:23:32.587483+00:00
-- url     : https://prove2.me/submissions/a3dd75d6-2725-4770-9621-0fc98fa4db1d

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
set_option autoImplicit true
open FactorialHypergraph
open Finset
theorem solution (i : ℕ) : ((fq i : ℕ) : ℤ) = (i : ℤ) ^ 2 + 3 * (i : ℤ) + 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
