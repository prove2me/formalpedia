-- Prove2me | solution 1 for FactorialHypergraph.not_prime_of_proper_divisor
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:37:05.165675+00:00
-- url     : https://prove2.me/submissions/0dd12810-bb4d-47e8-a18e-8f44a45f2845

import Definitions.hex_6b.hex_1c.Def_FactorialHypergraph_CRTCover
import Definitions.hex_f0.hex_ae.Def_FactorialHypergraph_Estimates
import Definitions.hex_d9.hex_7a.Def_FactorialHypergraph_Transference

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution {N d : ℕ} (hd : d ∣ N) (h1 : 1 < d) (h2 : d < N) :
    ¬ N.Prime := by
  intro hN
  rcases (Nat.Prime.eq_one_or_self_of_dvd hN d hd) with h | h <;> omega
end FactorialHypergraph
