-- Prove2me | solution 1 for FactorialHypergraph.fq_one_add_five_mul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-28T20:59:23.964117+00:00
-- url     : https://prove2.me/submissions/0388f645-1478-446f-a2ac-9a47bb52a6da

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
set_option autoImplicit true
open FactorialHypergraph
open Finset

set_option maxHeartbeats 400000 in
theorem solution (t : ℕ) : fq (1 + 5 * t) = 5 * (1 + 5 * t + 5 * t ^ 2) := by
  first
  | rfl
  | (simp; done)
  | (simp_all; done)
  | decide
  | (ext <;> simp)
  | (norm_num; done)
  | omega
  | (aesop)
  | (simp [fq]; done)
  | (simp [fq] <;> ring)
  | (unfold fq <;> simp)
  | (simp only [fq] <;> rfl)
