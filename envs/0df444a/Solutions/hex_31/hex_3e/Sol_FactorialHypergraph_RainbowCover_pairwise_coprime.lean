-- Prove2me | solution 1 for FactorialHypergraph.RainbowCover.pairwise_coprime
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:55:09.302005+00:00
-- url     : https://prove2.me/submissions/e6a8a4d8-e668-4b23-b6f7-38057e1a5dc6

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
import Definitions.hex_6b.hex_1c.Def_FactorialHypergraph_CRTCover

set_option autoImplicit true
open FactorialHypergraph
open Finset
variable {L : ℕ}
open FactorialHypergraph.RainbowCover
namespace FactorialHypergraph.RainbowCover
theorem _root_.solution (C : RainbowCover L) :
    (↑C.Q : Set ℕ).Pairwise (Function.onFun Nat.Coprime id) := by
  intro x hx y hy hxy
  exact (Nat.coprime_primes (C.prime_mem x hx) (C.prime_mem y hy)).mpr hxy
end FactorialHypergraph.RainbowCover
