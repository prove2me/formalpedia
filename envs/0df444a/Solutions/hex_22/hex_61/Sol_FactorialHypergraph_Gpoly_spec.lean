-- Prove2me | solution 1 for FactorialHypergraph.Gpoly_spec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:31:03.30413+00:00
-- url     : https://prove2.me/submissions/47179243-6bfd-485e-90be-d5b123c09a77

import Definitions.hex_25.hex_e6.Def_FactorialHypergraph_A3Roots
import Definitions.hex_61.hex_3d.Def_FactorialHypergraph_A3Local
import Theorems.hex_05.hex_0b.Thm_FactorialHypergraph_dvd_fq_add_mul

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution {m a : ℕ} (hdvd : m ∣ fq a) (t : ℕ) :
    m * Gpoly m a t = fq (a + m * t) :=
  Nat.mul_div_cancel' (dvd_fq_add_mul hdvd t)
end FactorialHypergraph
