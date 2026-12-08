-- Prove2me | solution 3 for FactorialHypergraph.fq_cast
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:21:18.311776+00:00
-- url     : https://prove2.me/submissions/bdd5989f-7aac-46cc-be48-f91e1d8622e6

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
set_option autoImplicit true
open FactorialHypergraph
open Finset
theorem solution (i : ℕ) : ((fq i : ℕ) : ℤ) = (i : ℤ) ^ 2 + 3 * (i : ℤ) + 1 := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
